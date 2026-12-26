-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.WallBase
public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Components
public import HardBallsBox.Proofs.SimpleCrossings
public import HardBallsBox.Proofs.Conormal
public import HardBallsBox.Proofs.Stable

/-!
# Liouville's theorem for the unfolded billiard flow

For a fixed time `t > 0` let `S` be the map of the lifted states that follows the trajectory of
`(q, V)` for the time `t / ‖V‖`. On the open set of the states whose word ends in the interior, `S`
is injective by backward uniqueness of regular trajectories, and its derivative is a product of
involutions, so that `S` preserves the volume.

The lifted states with positions in a box of `n` periods and velocities in the solid unit ball
project to a multiple, proportional to `n ^ d`, of the Liouville measure. The map `S` moves every
position by a bounded distance, so it maps the box into a slightly larger one. For `n → ∞` this shows
that the measure of the preimage of a set under the time-`t` map is at most the measure of the set,
and the complement gives the equality.

This works for almost every `t > 0`, namely when the states with a collision at the time `t` are a
null set. The other times follow from the group property.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal Pointwise

namespace Model

namespace Liou

/-! ### Determinants -/

section Det

variable {E E₁ E₂ : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup E₁] [Module ℝ E₁]
  [AddCommGroup E₂] [Module ℝ E₂]

theorem flo_det_invol {f : E →ₗ[ℝ] E} (h : ∀ x, f (f x) = x) : |LinearMap.det f| = 1 := by
  have h1 : f ∘ₗ f = LinearMap.id := LinearMap.ext h
  have h2 : LinearMap.det f * LinearMap.det f = 1 := by
    rw [← LinearMap.det_comp, h1, LinearMap.det_id]
  have h3 : |LinearMap.det f| * |LinearMap.det f| = 1 := by rw [← abs_mul, h2, abs_one]
  exact (mul_self_eq_one_iff.1 h3).resolve_right (by linarith [abs_nonneg (LinearMap.det f)])

theorem flo_det_comp {f g : E →ₗ[ℝ] E} (hf : |LinearMap.det f| = 1) (hg : |LinearMap.det g| = 1) :
    |LinearMap.det (f ∘ₗ g)| = 1 := by
  rw [LinearMap.det_comp, abs_mul, hf, hg, one_mul]

/-- A shear is a product of two involutions. -/
theorem flo_det_shear {f : E₁ × E₂ →ₗ[ℝ] E₁ × E₂} (A : E₂ →ₗ[ℝ] E₁)
    (h : ∀ x, f x = (x.1 + A x.2, x.2)) : |LinearMap.det f| = 1 := by
  set g₁ : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ :=
    (LinearMap.fst ℝ E₁ E₂ - A ∘ₗ LinearMap.snd ℝ E₁ E₂).prod (-LinearMap.snd ℝ E₁ E₂) with hg₁
  set g₂ : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ :=
    (LinearMap.fst ℝ E₁ E₂).prod (-LinearMap.snd ℝ E₁ E₂) with hg₂
  have h1 : f = g₁ ∘ₗ g₂ := by
    refine LinearMap.ext fun x => ?_
    rw [h]
    simp [hg₁, hg₂]
  rw [h1]
  exact flo_det_comp (flo_det_invol fun x => by simp [hg₁]) (flo_det_invol fun x => by simp [hg₂])

theorem flo_det_shear' {f : E₁ × E₂ →ₗ[ℝ] E₁ × E₂} (A : E₁ →ₗ[ℝ] E₂)
    (h : ∀ x, f x = (x.1, x.2 + A x.1)) : |LinearMap.det f| = 1 := by
  set g₁ : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ :=
    (-LinearMap.fst ℝ E₁ E₂).prod (LinearMap.snd ℝ E₁ E₂ - A ∘ₗ LinearMap.fst ℝ E₁ E₂) with hg₁
  set g₂ : E₁ × E₂ →ₗ[ℝ] E₁ × E₂ :=
    (-LinearMap.fst ℝ E₁ E₂).prod (LinearMap.snd ℝ E₁ E₂) with hg₂
  have h1 : f = g₁ ∘ₗ g₂ := by
    refine LinearMap.ext fun x => ?_
    rw [h]
    simp [hg₁, hg₂]
  rw [h1]
  exact flo_det_comp (flo_det_invol fun x => by simp [hg₁]) (flo_det_invol fun x => by simp [hg₂])

end Det

/-- Comparison of boxes: the ratio of the volumes of the boxes with `n + 2 k` and `n` periods tends
to one. -/
theorem flo_limit {a b : ℝ} (d k : ℕ)
    (h : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ d * a ≤ ((n : ℝ) + 2 * k) ^ d * b) : a ≤ b := by
  have h1 : Tendsto (fun n : ℕ => (1 + (2 * k : ℝ) / (n : ℝ)) ^ d * b) atTop
      (𝓝 ((1 + 0) ^ d * b)) :=
    ((tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (2 * k : ℝ))).pow d).mul_const b
  rw [add_zero, one_pow, one_mul] at h1
  refine ge_of_tendsto h1 ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h2 := h n hn
  have h3 : ((n : ℝ) + 2 * k) ^ d = (n : ℝ) ^ d * (1 + (2 * k : ℝ) / (n : ℝ)) ^ d := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [h3, mul_assoc] at h2
  exact le_of_mul_le_mul_left h2 (by positivity)

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The tangent maps on the lifted states -/

/-- The linear map `A` of the pairs restricts to the lifted states, and the restriction has a
determinant of absolute value one. -/
@[expose] def FloUnimod (M : Model ι ν)
    (A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)) : Prop :=
  ∃ B : M.LState →ₗ[ℝ] M.LState, (∀ x, ((B x).1, (B x).2.1) = A (x.1, x.2.1)) ∧
    |LinearMap.det B| = 1

theorem FloUnimod.comp {A A' : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)}
    (h : FloUnimod M A) (h' : FloUnimod M A') : FloUnimod M (A ∘ₗ A') := by
  obtain ⟨B, h1, h2⟩ := h
  obtain ⟨B', h1', h2'⟩ := h'
  exact ⟨B ∘ₗ B', fun x => (h1 (B' x)).trans (congrArg A (h1' x)), flo_det_comp h2 h2'⟩

theorem flo_unimod_free (s : ℝ) : FloUnimod M (freeMap ι ν s) := by
  refine ⟨(LinearMap.fst ℝ (Conf ι ν) M.velSpace +
    (s • M.velSpace.subtype) ∘ₗ LinearMap.snd ℝ (Conf ι ν) M.velSpace).prod
      (LinearMap.snd ℝ (Conf ι ν) M.velSpace), fun x => rfl, ?_⟩
  exact flo_det_shear (s • M.velSpace.subtype) fun x => rfl

theorem flo_unimod_tangent (c : M.Contact) (q V : Conf ι ν) (h : ‖c.rel q‖ = 2 * M.radius) :
    FloUnimod M (c.tangent q V) := by
  set R : Conf ι ν →ₗ[ℝ] Conf ι ν := c.e.refl ((2 * M.radius)⁻¹ • c.rel q) with hR
  have hRR : ∀ w, R (R w) = w := fun w => out_out c q w h
  have hRm : ∀ w ∈ M.velSpace, R w ∈ M.velSpace := fun w hw => out_mem c q hw
  set K : Conf ι ν →ₗ[ℝ] M.velSpace :=
    LinearMap.codRestrict M.velSpace (R ∘ₗ c.kick q V) fun p => hRm _ (kick_mem c q V p) with hK
  set B₁ : M.LState →ₗ[ℝ] M.LState := R.prodMap (R.restrict hRm) with hB₁
  set B₂ : M.LState →ₗ[ℝ] M.LState := (LinearMap.fst ℝ (Conf ι ν) M.velSpace).prod
    (LinearMap.snd ℝ (Conf ι ν) M.velSpace + K ∘ₗ LinearMap.fst ℝ (Conf ι ν) M.velSpace) with hB₂
  refine ⟨B₁ ∘ₗ B₂, fun x => ?_, flo_det_comp (flo_det_invol fun x => ?_)
    (flo_det_shear' K fun x => rfl)⟩
  · refine Prod.ext rfl ?_
    change R (x.2.1 + R (c.kick q V x.1)) = R x.2.1 + c.kick q V x.1
    rw [map_add, hRR]
  · exact Prod.ext (hRR x.1) (Subtype.ext (hRR x.2.1))

/-- The derivative of the flow preserves the volume of the lifted states. -/
theorem flo_unimod_tangentMap (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → FloUnimod M (tangentMap q V s l) := by
  induction l with
  | nil => intro q V s _; exact flo_unimod_free s
  | cons a l ih =>
    intro q V s hF
    exact (ih _ _ _ hF.2.2.2.2).comp
      ((flo_unimod_tangent a.1 (q + s • V) V hF.2.2.1.1).comp (flo_unimod_free s))

/-! ### The end of a word -/

theorem flo_endState_mem (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    V ∈ M.velSpace → (endState q V s l).2 ∈ M.velSpace := by
  induction l with
  | nil => intro q V s hV; exact hV
  | cons a l ih => intro q V s hV; exact ih _ _ _ (out_mem a.1 _ hV)

theorem flo_endState_massNorm (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → M.massNorm (endState q V s l).2 = M.massNorm V := by
  induction l with
  | nil => intro q V s _; rfl
  | cons a l ih =>
    intro q V s hF
    refine (ih _ _ _ hF.2.2.2.2).trans ?_
    rw [massNorm, massNorm, mInner_out a.1 _ _ _ hF.2.2.1.1]

/-- The position moves with a speed that is bounded by a multiple of the mass norm. -/
theorem flo_endState_dist {K : ℝ} (hK : ∀ x : Conf ι ν, ‖x‖ ≤ K * M.massNorm x)
    (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ‖(endState q V s l).1 - q‖ ≤ totalTime s l * (K * M.massNorm V) := by
  have h0 : ∀ (s : ℝ) (V : Conf ι ν), 0 < s → ‖s • V‖ ≤ s * (K * M.massNorm V) := by
    intro s V hs
    rw [norm_smul, Real.norm_of_nonneg hs.le]
    exact mul_le_mul_of_nonneg_left (hK V) hs.le
  induction l with
  | nil =>
    intro q V s hF
    have h1 : (endState q V s ([] : List (M.Contact × ℝ))).1 - q = s • V := by
      simp [endState]
    rw [h1, stab_totalTime_nil]
    exact h0 s V hF.1
  | cons a l ih =>
    intro q V s hF
    have h1 := ih _ _ _ hF.2.2.2.2
    have h2 : M.massNorm (a.1.out (q + s • V) V) = M.massNorm V := by
      rw [massNorm, massNorm, mInner_out a.1 _ _ _ hF.2.2.1.1]
    rw [h2] at h1
    have h3 : (endState q V s (a :: l)).1 - q =
        ((endState (q + s • V) (a.1.out (q + s • V) V) a.2 l).1 - (q + s • V)) + s • V := by
      change (endState (q + s • V) (a.1.out (q + s • V) V) a.2 l).1 - q = _
      abel
    rw [h3, totalTime_cons, add_comm s, add_mul]
    exact (norm_add_le _ _).trans (add_le_add h1 (h0 s V hF.1))

/-! ### Translations, changes of the clock and backward uniqueness -/

/-- A translation of the unfolded torus permutes the contacts and keeps their symbols. -/
theorem flo_exists_perm {h : Conf ι ν} (hh : h ∈ M.utranslations) :
    ∃ φ : M.Contact ≃ M.Contact, (∀ c, (φ c).e = c.e) ∧ ∀ c q, c.rel (q + h) = (φ c).rel q := by
  obtain ⟨d, h1, -⟩ := exists_crossLattice hh
  set k : M.Symbol → Fin ν → ℤ := fun e s => d e.i s - (e.ε s : ℤ) * d e.j s with hk
  have h2 : ∀ e : M.Symbol, e.relVel h = M.shiftVec (k e) := by
    intro e
    have h3 := h1 e
    rw [map_sub, sub_eq_zero] at h3
    rw [h3]
    ext s
    rw [relVel_apply, crossLattice_apply, crossLattice_apply]
    change _ = ((k e s : ℤ) : ℝ) * M.period s
    rw [hk]
    push_cast
    ring
  refine ⟨⟨fun c => ⟨c.e, c.n - k c.e, c.lt⟩, fun c => ⟨c.e, c.n + k c.e, c.lt⟩,
    fun c => Contact.ext' rfl (sub_add_cancel _ _),
    fun c => Contact.ext' rfl (add_sub_cancel_right _ _)⟩,
    fun c => rfl, fun c q => ?_⟩
  change c.e.relVel (q + h) - M.shiftVec c.n = c.e.relVel q - M.shiftVec (c.n - k c.e)
  rw [map_add, h2]
  ext s
  change (c.e.relVel q s + ((k c.e s : ℤ) : ℝ) * M.period s) - (c.n s : ℝ) * M.period s =
    c.e.relVel q s - ((c.n s - k c.e s : ℤ) : ℝ) * M.period s
  push_cast
  ring

/-- Regular times are carried to regular times by translations and linear changes of the clock. -/
theorem flo_regular_transform {q v : ℝ → Conf ι ν} {u r a : ℝ} (hr : 0 < r) {h : Conf ι ν}
    (hh : h ∈ M.utranslations) (hreg : M.RegularAt q v (r * u + a)) :
    M.RegularAt (fun w => q (r * w + a) + h) (fun w => r • v (r * w + a)) u := by
  obtain ⟨φ, hφ, hrel⟩ := flo_exists_perm hh
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := hreg
  have hd : ∀ w, r * w + a - (r * u + a) = (w - u) * r := fun w => by ring
  have he : r * (ε / r) = ε := by field_simp
  refine ⟨r • vm, ε / r, by positivity, fun w hw => ?_, fun w hw => ?_, ?_⟩
  · obtain ⟨h4, h5⟩ := h1 (r * w + a) ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩
    refine ⟨by simp only [h4], ?_⟩
    simp only [h5, hd, smul_smul]
    abel
  · obtain ⟨h4, h5⟩ := h2 (r * w + a) ⟨by nlinarith [hw.1], by nlinarith [hw.2]⟩
    refine ⟨by simp only [h4], ?_⟩
    simp only [h5, hd, smul_smul]
    abel
  · rcases h3 with ⟨h4, h5⟩ | ⟨c, h4, h5, h6⟩
    · refine Or.inl ⟨by simp only [h4], fun c => ?_⟩
      rw [hrel]
      exact h5 _
    · refine Or.inr ⟨φ.symm c, ⟨?_, fun c' hc' => ?_⟩, ?_, ?_⟩
      · rw [hrel, Equiv.apply_symm_apply]
        exact h4.1
      · rw [hrel]
        exact h4.2 _ fun h7 => hc' (by rw [← h7, Equiv.symm_apply_apply])
      · have h7 : (φ.symm c).e = c.e := by rw [← hφ, Equiv.apply_symm_apply]
        rw [hrel, Equiv.apply_symm_apply, h7, map_smul, real_inner_smul_right]
        exact mul_neg_of_pos_of_neg hr h5
      · have h7 : (φ.symm c).e = c.e := by rw [← hφ, Equiv.apply_symm_apply]
        simp only [h6]
        rw [Contact.out, Contact.out, hrel, Equiv.apply_symm_apply, h7, map_smul]

/-- Two trajectories that are regular at `τ` and agree at `τ` agree shortly before `τ`. -/
theorem flo_left_of_eq {q v q' v' : ℝ → Conf ι ν} {τ : ℝ} (h : M.RegularAt q v τ)
    (h' : M.RegularAt q' v' τ) (hq : q τ = q' τ) (hv : v τ = v' τ) :
    ∃ ε > 0, ∀ u ∈ Ioo (τ - ε) τ, q u = q' u ∧ v u = v' u := by
  obtain ⟨vm, ε, hε, h1, -, h2⟩ := h
  obtain ⟨vm', ε', hε', h1', -, h2'⟩ := h'
  have hvm : vm = vm' := by
    rw [← hq, ← hv] at h2'
    rcases h2 with ⟨h7, h8⟩ | ⟨c, h7, h8, h9⟩ <;> rcases h2' with ⟨h7', h8'⟩ | ⟨c', h7', h8', h9'⟩
    · rw [← h7, ← h7']
    · exact absurd h8 (stab_not_strict h7')
    · exact absurd h8' (stab_not_strict h7)
    · have hcc : c = c' := by
        by_contra hne
        exact (h7'.2 c hne).ne' h7.1
      subst hcc
      rw [← out_out c (q τ) vm h7.1, ← h9, h9', out_out c (q τ) vm' h7.1]
  subst hvm
  refine ⟨min ε ε', lt_min hε hε', fun u hu => ?_⟩
  obtain ⟨h3, h4⟩ := h1 u ⟨by linarith [hu.1, min_le_left ε ε'], hu.2⟩
  obtain ⟨h3', h4'⟩ := h1' u ⟨by linarith [hu.1, min_le_right ε ε'], hu.2⟩
  exact ⟨by rw [h4, h4', hq], by rw [h3, h3']⟩

/-- Two regular trajectories with the same final state agree. -/
theorem flo_unique_back {q v q' v' : ℝ → Conf ι ν} {a b : ℝ}
    (h : ∀ τ ∈ Icc a b, M.RegularAt q v τ) (h' : ∀ τ ∈ Icc a b, M.RegularAt q' v' τ)
    (hq : q b = q' b) (hv : v b = v' b) : ∀ τ ∈ Icc a b, q τ = q' τ ∧ v τ = v' τ := by
  by_contra hcon
  push Not at hcon
  obtain ⟨τ₀, hτ₀, hne⟩ := hcon
  set S : Set ℝ := {τ | τ ∈ Icc a b ∧ ¬ (q τ = q' τ ∧ v τ = v' τ)} with hS
  have hbdd : BddAbove S := ⟨b, fun x hx => hx.1.2⟩
  have hmem : τ₀ ∈ S := ⟨hτ₀, fun h1 => hne h1.1 h1.2⟩
  have hneS : S.Nonempty := ⟨τ₀, hmem⟩
  set m := sSup S with hm
  have hmb : m ≤ b := csSup_le hneS fun x hx => hx.1.2
  have ham : a ≤ m := hτ₀.1.trans (le_csSup hbdd hmem)
  have hafter : ∀ u ∈ Ioc m b, q u = q' u ∧ v u = v' u := by
    intro u hu
    by_contra h1
    exact absurd (le_csSup hbdd ⟨⟨ham.trans hu.1.le, hu.2⟩, h1⟩) (not_le.2 hu.1)
  have hat : q m = q' m ∧ v m = v' m := by
    rcases hmb.eq_or_lt with h1 | h1
    · rw [h1]; exact ⟨hq, hv⟩
    · obtain ⟨_, ε, hε, -, h2, -⟩ := h m ⟨ham, hmb⟩
      obtain ⟨_, ε', hε', -, h2', -⟩ := h' m ⟨ham, hmb⟩
      obtain ⟨u, hu1, hu2⟩ := exists_between
        (lt_min h1 (lt_min (lt_add_of_pos_right m hε) (lt_add_of_pos_right m hε')))
      have hu3 := hu2.trans_le (min_le_right _ _)
      obtain ⟨h3, h4⟩ := h2 u ⟨hu1.le, hu3.trans_le (min_le_left _ _)⟩
      obtain ⟨h3', h4'⟩ := h2' u ⟨hu1.le, hu3.trans_le (min_le_right _ _)⟩
      obtain ⟨h5, h6⟩ := hafter u ⟨hu1, (hu2.trans_le (min_le_left _ _)).le⟩
      have h7 : v m = v' m := by rw [← h3, ← h3', h6]
      rw [h4, h4', h7] at h5
      exact ⟨add_right_cancel h5, h7⟩
  obtain ⟨ε, hε, h1⟩ := flo_left_of_eq (h m ⟨ham, hmb⟩) (h' m ⟨ham, hmb⟩) hat.1 hat.2
  obtain ⟨x, hxS, hx⟩ := exists_lt_of_lt_csSup hneS (sub_lt_self m hε)
  rcases (le_csSup hbdd hxS).eq_or_lt with h2 | h2
  · exact hxS.2 (by rw [h2]; exact hat)
  · exact hxS.2 (h1 x ⟨hx, h2⟩)

/-- Two regular trajectories that agree at the time zero agree at all times. -/
theorem flo_unique {q v q' v' : ℝ → Conf ι ν} (h : ∀ τ, M.RegularAt q v τ)
    (h' : ∀ τ, M.RegularAt q' v' τ) (hq : q 0 = q' 0) (hv : v 0 = v' 0) (b : ℝ) :
    q b = q' b ∧ v b = v' b := by
  rcases le_total 0 b with hb | hb
  · exact stab_regular_unique (fun τ _ => h τ) (fun τ _ => h' τ) hq hv b ⟨hb, le_rfl⟩
  · exact flo_unique_back (fun τ _ => h τ) (fun τ _ => h' τ) hq hv b ⟨le_rfl, hb⟩

/-- Almost no time is a collision time of a regular trajectory. -/
theorem flo_ae_strict {q v : ℝ → Conf ι ν} (h : ∀ τ, M.RegularAt q v τ) :
    ∀ᵐ τ ∂(volume : Measure ℝ), M.UStrict (q τ) := by
  rw [ae_iff]
  refine measure_null_of_locally_null _ fun t _ => ?_
  obtain ⟨vm, ε, hε, h1, h2, -⟩ := h t
  refine ⟨{t}, ?_, by simp⟩
  filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
    (Ioo_mem_nhds (sub_lt_self t hε) (lt_add_of_pos_right t hε))] with u hu hu'
  by_contra hne
  refine hu ?_
  rcases lt_or_gt_of_ne (show u ≠ t from hne) with hlt | hlt
  · exact (h u).strict hu'.1 fun w hw => by
      rw [(h1 w ⟨hw.1, hw.2.trans hlt⟩).1, (h1 u ⟨hu'.1, hlt⟩).1]
  · exact (h u).strict hlt fun w hw => by
      rw [(h2 w ⟨hw.1.le, hw.2.trans hu'.2⟩).1, (h2 u ⟨hlt.le, hu'.2⟩).1]

/-! ### The flow of the lifted states with unit speed -/

/-- The state `y` follows a word of the total time `τ` that ends at the state `z`. -/
@[expose] def FloLands (τ : ℝ) (y z : M.LState) : Prop :=
  ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows y.1 y.2.1 s l ∧ totalTime s l = τ ∧
    endState y.1 y.2.1 s l = (z.1, z.2.1)

theorem FloLands.unique {τ : ℝ} {y z z' : M.LState} (h : FloLands τ y z) (h' : FloLands τ y z') :
    z = z' := by
  obtain ⟨s, l, h1, h2, h3⟩ := h
  obtain ⟨s', l', h1', h2', h3'⟩ := h'
  obtain ⟨rfl, rfl⟩ := h1.stab_unique l _ _ _ _ _ h1' (h2.trans h2'.symm)
  rw [h3] at h3'
  exact Prod.ext (Prod.ext_iff.1 h3').1 (Subtype.ext (Prod.ext_iff.1 h3').2)

theorem FloLands.injective {τ : ℝ} {y y' z : M.LState} (hy : M.UStrict y.1) (hy' : M.UStrict y'.1)
    (h : FloLands τ y z) (h' : FloLands τ y' z) : y = y' := by
  obtain ⟨s, l, h1, rfl, h3⟩ := h
  obtain ⟨s', l', h1', h2', h3'⟩ := h'
  obtain ⟨q, v, h4, h5, h6, h7⟩ := exists_trajectory_of_follows hy h1
  obtain ⟨q', v', h4', h5', h6', h7'⟩ := exists_trajectory_of_follows hy' h1'
  rw [h3] at h7
  rw [h3', h2'] at h7'
  rw [h2'] at h4'
  have h8 := h7.trans h7'.symm
  obtain ⟨h9, h10⟩ := flo_unique_back ((regularOn_iff _ _ _).1 h4) ((regularOn_iff _ _ _).1 h4')
    (congrArg Prod.fst h8) (congrArg Prod.snd h8) 0 ⟨le_rfl, h1.totalTime_pos.le⟩
  rw [h5, h5'] at h9
  rw [h6, h6'] at h10
  exact Prod.ext h9 (Subtype.ext h10)

open Classical in
/-- The flow with unit speed for the time `t`, on the lifted states of all speeds. -/
noncomputable def floMap (t : ℝ) (y : M.LState) : M.LState :=
  if h : ∃ z, FloLands (t / M.massNorm y.2.1) y z then h.choose else y

theorem FloLands.floMap_eq {t : ℝ} {y z : M.LState} (h : FloLands (t / M.massNorm y.2.1) y z) :
    floMap t y = z := by
  have h1 : ∃ z, FloLands (t / M.massNorm y.2.1) y z := ⟨z, h⟩
  rw [floMap, dite_eq_left h1]
  exact h1.choose_spec.unique h

variable (M) in
/-- The interior states that are in the interior at the time `t` and have regular collisions
before. -/
@[expose] def floDomain (t : ℝ) : Set M.LState :=
  {y | y ∈ M.interiorStates ∧ ∃ z, FloLands (t / M.massNorm y.2.1) y z}

theorem floLands_floMap {t : ℝ} {y : M.LState} (h : y ∈ floDomain M t) :
    FloLands (t / M.massNorm y.2.1) y (floMap t y) := by
  obtain ⟨z, hz⟩ := h.2
  rwa [hz.floMap_eq]

theorem FloLands.massNorm_eq {τ : ℝ} {y z : M.LState} (h : FloLands τ y z) :
    M.massNorm z.2.1 = M.massNorm y.2.1 := by
  obtain ⟨s, l, h1, -, h3⟩ := h
  have h4 := flo_endState_massNorm l _ _ _ h1
  rwa [h3] at h4

theorem flo_injOn (t : ℝ) : InjOn (floMap (M := M) t) (floDomain M t) := by
  intro y hy y' hy' h
  have h1 := floLands_floMap hy
  have h2 := floLands_floMap hy'
  have h3 : M.massNorm y.2.1 = M.massNorm y'.2.1 := by
    rw [← h1.massNorm_eq, ← h2.massNorm_eq, h]
  rw [← h, ← h3] at h2
  exact h1.injective hy.1.1 hy'.1.1 h2

/-- The flow with unit speed is differentiable on its open domain and preserves the volume. -/
theorem flo_hasFDerivAt {t : ℝ} {y : M.LState} (hy : y ∈ floDomain M t) :
    (∀ᶠ z in 𝓝 y, z ∈ floDomain M t) ∧
      ∃ D : M.LState →L[ℝ] M.LState, HasFDerivAt (floMap t) D y ∧ |D.det| = 1 := by
  obtain ⟨⟨hy1, hy2⟩, z₀, s, l, hF, hT, hE⟩ := hy
  have hV : y.2.1 ≠ 0 := fun h => hy2 (Subtype.ext h)
  have hpos : 0 < M.massNorm y.2.1 := Comp.comp_massNorm_pos hV
  obtain ⟨G, L, hG, -, hL, hev⟩ := follows_persist l ∅ y.1 y.2.1 s Set.finite_empty hF
    (fun c _ => hy1 c) (by simp)
  -- the time as a function of the velocity
  have hd : DifferentiableAt ℝ (fun w : M.velSpace => t / M.massNorm w.1) y.2 := by
    have h1 : DifferentiableAt ℝ (fun w : M.velSpace => M.massInner w.1 w.1) y.2 := by
      have h2 : ∀ i, DifferentiableAt ℝ (fun w : M.velSpace => w.1 i) y.2 := fun i =>
        ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => EuclideanSpace ℝ (Fin ν)) i).comp
          M.velSpace.subtypeL).differentiableAt
      unfold massInner
      exact DifferentiableAt.fun_sum fun i _ => ((h2 i).inner ℝ (h2 i)).const_mul _
    have h3 : DifferentiableAt ℝ (fun w : M.velSpace => M.massNorm w.1) y.2 :=
      h1.sqrt (mInner_self_pos hV).ne'
    have h4 : DifferentiableAt ℝ (fun w : M.velSpace => (M.massNorm w.1)⁻¹) y.2 :=
      h3.inv hpos.ne'
    have h4 := h4.const_mul t
    simpa only [div_eq_mul_inv] using h4
  obtain ⟨ℓ, hℓ⟩ := hd
  set J : M.LState →L[ℝ] Conf ι ν × Conf ι ν :=
    (ContinuousLinearMap.id ℝ (Conf ι ν)).prodMap M.velSpace.subtypeL with hJ
  have hJa : ∀ x, J x = (x.1, x.2.1) := fun x => rfl
  obtain ⟨P, hP⟩ : ∃ P : (Conf ι ν × Conf ι ν) →L[ℝ] M.LState, ∀ x, P (J x) = x := by
    obtain ⟨P, hP⟩ := J.toLinearMap.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2
      fun x x' h => Prod.ext (Prod.ext_iff.1 h).1 (Subtype.ext (Prod.ext_iff.1 h).2))
    exact ⟨LinearMap.toContinuousLinearMap P, fun x => LinearMap.congr_fun hP x⟩
  set κ : M.LState → (Conf ι ν × Conf ι ν) × ℝ := fun z => (J z, t / M.massNorm z.2.1) with hκ
  have hκd : HasFDerivAt κ (J.prod (ℓ.comp (ContinuousLinearMap.snd ℝ _ _))) y :=
    J.hasFDerivAt.prodMk (hℓ.comp y hasFDerivAt_snd)
  have hκy : κ y = ((y.1, y.2.1), totalTime s l) := by rw [hT]; rfl
  have hnear : ∀ᶠ z in 𝓝 y, FloLands (t / M.massNorm z.2.1) z (P (G (κ z))) := by
    have h1 := hκd.continuousAt.eventually (by rw [hκy]; exact hev)
    filter_upwards [h1] with z hz
    obtain ⟨s', l', -, h3, h4, h5⟩ := hz (by simp)
    have h6 : (endState z.1 z.2.1 s' l').2 ∈ M.velSpace := flo_endState_mem l' _ _ _ z.2.2
    have h7 : P (G (κ z)) = ((endState z.1 z.2.1 s' l').1, ⟨_, h6⟩) := by
      rw [← h5]
      exact hP ((endState z.1 z.2.1 s' l').1, ⟨_, h6⟩)
    refine ⟨s', l', h3, h4, ?_⟩
    rw [h7]
  refine ⟨?_, ?_⟩
  · filter_upwards [hnear, Comp.comp_isOpen_interiorStates.mem_nhds ⟨hy1, hy2⟩] with z h1 h2
    exact ⟨h2, _, h1⟩
  rw [← hκy] at hG
  have hD : HasFDerivAt (floMap (M := M) t) _ y :=
    ((P.hasFDerivAt.comp y (hG.comp y hκd))).congr_of_eventuallyEq
      (hnear.mono fun z hz => hz.floMap_eq)
  refine ⟨_, hD, ?_⟩
  obtain ⟨B, hB, hdet⟩ := flo_unimod_tangentMap l _ _ _ hF
  set A : M.velSpace →ₗ[ℝ] Conf ι ν := ℓ.toLinearMap.smulRight y.2.1 with hA
  set Sh : M.LState →ₗ[ℝ] M.LState := (LinearMap.fst ℝ (Conf ι ν) M.velSpace +
    A ∘ₗ LinearMap.snd ℝ (Conf ι ν) M.velSpace).prod (LinearMap.snd ℝ (Conf ι ν) M.velSpace)
    with hSh
  have h1 : |LinearMap.det (B ∘ₗ Sh)| = 1 :=
    flo_det_comp hdet (flo_det_shear A fun x => rfl)
  rw [ContinuousLinearMap.det, ← h1]
  congr 2
  refine LinearMap.ext fun x => ?_
  change P (L (J x, ℓ x.2)) = B (x.1 + ℓ x.2 • y.2.1, x.2)
  rw [hL, ← hP (B _), hJa (B _), hB, hJa]
  have h2 : ((x.1 + ℓ x.2 • y.2.1, x.2.1) : Conf ι ν × Conf ι ν) =
      (x.1, x.2.1) + ℓ x.2 • (y.2.1, 0) := by
    refine Prod.ext rfl ?_
    simp
  change _ = P (tangentMap y.1 y.2.1 s l (x.1 + ℓ x.2 • y.2.1, x.2.1))
  refine congrArg P ?_
  rw [h2, map_add, map_smul, tangentMap_flow l _ _ _ hF]

/-- For a time `t > 0` such that almost no state has a collision at this time, the lifted flow with
unit speed is defined almost everywhere and projects to the flow. -/
theorem flo_ae_agree (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) {t : ℝ} (ht : 0 < t)
    (hgood : ∀ᵐ x ∂M.uliouville, (T t x).1 ∈ interior M.uconfSpace) :
    ∀ᵐ y ∂(Measure.addHaar : Measure M.LState), y ∈ M.interiorStates →
      y ∈ floDomain M t ∧ M.toPhase (floMap t y) = T t (M.toPhase y) := by
  filter_upwards [Comp.comp_ae_lift hν hN hT.trajectory, Comp.comp_ae_lift hν hN hgood]
    with y h1 h2 hy
  obtain ⟨h0, q, v, hreg, h3⟩ := h1 hy
  have h2 := h2 hy
  have hV : y.2.1 ≠ 0 := fun h => hy.2 (Subtype.ext h)
  have hpos : 0 < M.massNorm y.2.1 := Comp.comp_massNorm_pos hV
  set r := M.massNorm y.2.1 with hr
  have hq0 : M.uproj (q 0) = M.uproj y.1 := by rw [(h3 0).1, h0]; rfl
  have hv0 : v 0 = r⁻¹ • y.2.1 := by rw [(h3 0).2, h0]; rfl
  have hh : -q 0 + y.1 ∈ M.utranslations := QuotientAddGroup.eq.1 hq0
  set h := -q 0 + y.1 with hh'
  set q' : ℝ → Conf ι ν := fun w => q (r * w + 0) + h with hq'
  set v' : ℝ → Conf ι ν := fun w => r • v (r * w + 0) with hv'
  have hreg' : M.IsURegularTrajectoryOn (Icc 0 (t / r)) q' v' := (regularOn_iff _ _ _).2 fun u _ =>
    flo_regular_transform hpos hh ((regularOn_iff _ _ _).1 hreg _ trivial)
  have h4 : q' 0 = y.1 := by simp only [hq', mul_zero, add_zero, hh']; abel
  have h5 : v' 0 = y.2.1 := by
    simp only [hv', mul_zero, add_zero, hv0]
    exact smul_inv_smul₀ hpos.ne' _
  have h6 : r * (t / r) + 0 = t := by field_simp; ring
  have h7 : q' (t / r) = q t + h := by simp only [hq', h6]
  have h8 : v' (t / r) = r • v t := by simp only [hv', h6]
  have h9 : M.uproj (q' (t / r)) = (T t (M.toPhase y)).1 := by
    rw [h7, Comp.comp_uproj_add hh, (h3 t).1]
  have h10 : M.UStrict (q' (t / r)) := by rw [Comp.comp_strict_iff_mem, h9]; exact h2
  obtain ⟨s, l, -, hF, hT', hE, -⟩ := exists_follows_of_regular (div_pos ht hpos) hreg'
    ((ustrict_iff _).1 (by rw [h4]; exact hy.1)).2 ((ustrict_iff _).1 h10).2
  rw [h4, h5] at hF hE
  rw [h8] at hE
  have hland : FloLands (t / r) y (q' (t / r), r • (T t (M.toPhase y)).2) :=
    ⟨s, l, hF, hT', by rw [hE, (h3 t).2]; rfl⟩
  refine ⟨⟨hy, _, hland⟩, ?_⟩
  rw [hland.floMap_eq]
  refine Prod.ext h9 ?_
  have h11 := hland.massNorm_eq
  change (M.massNorm (r • (T t (M.toPhase y)).2).1)⁻¹ • r • (T t (M.toPhase y)).2 = _
  rw [h11, ← hr, inv_smul_smul₀ hpos.ne']

/-! ### Boxes of periods -/

variable (M) in
/-- The basis of the lattice vectors with `n` periods. -/
noncomputable def floBasis (n : ℕ) (hn : 0 < n) :
    Module.Basis (Σ _ : ι, Fin ν) ℝ (Conf ι ν) :=
  (Pi.basis fun _ : ι => (EuclideanSpace.basisFun (Fin ν) ℝ).toBasis).unitsSMul fun p =>
    Units.mk0 (n * M.period p.2)
      (mul_pos (Nat.cast_pos.2 hn) (Brid.period_pos M p.2)).ne'

variable (M) in
/-- The box with `n + 2 k` periods in every coordinate, `k` of them on the negative side. -/
@[expose] def floBox (n k : ℕ) : Set (Conf ι ν) :=
  {q | ∀ i s, -(k * M.period s) ≤ q i s ∧ q i s < (n + k) * M.period s}

theorem floBasis_domain (n : ℕ) (hn : 0 < n) :
    ZSpan.fundamentalDomain (floBasis M n hn) = floBox M n 0 := by
  ext q
  rw [ZSpan.mem_fundamentalDomain]
  have h1 : ∀ i s, (floBasis M n hn).repr q ⟨i, s⟩ = (n * M.period s)⁻¹ * q i s := by
    intro i s
    rw [floBasis, Module.Basis.repr_unitsSMul]
    simp [Pi.basis_repr, Units.smul_def]
  have h2 : ∀ s, 0 < n * M.period s := fun s =>
    mul_pos (Nat.cast_pos.2 hn) (Brid.period_pos M s)
  constructor
  · intro h i s
    have h3 := h ⟨i, s⟩
    rw [h1] at h3
    refine ⟨?_, ?_⟩
    · have := (mul_nonneg_iff_of_pos_left (inv_pos.2 (h2 s))).1 h3.1
      simpa using this
    · have := (inv_mul_lt_iff₀ (h2 s)).1 h3.2
      simpa using this
  · rintro h ⟨i, s⟩
    rw [h1]
    have h3 := h i s
    simp only [Nat.cast_zero, zero_mul, neg_zero, add_zero] at h3
    exact ⟨mul_nonneg (inv_pos.2 (h2 s)).le h3.1, (inv_mul_lt_iff₀ (h2 s)).2 (by simpa using h3.2)⟩

variable (M) in
/-- The corner of the box. -/
noncomputable def floCorner (k : ℕ) : Conf ι ν := fun _ => WithLp.toLp 2 fun s => -(k * M.period s)

theorem floBox_eq_vadd (n k : ℕ) : floBox M n k = floCorner M k +ᵥ floBox M (n + 2 * k) 0 := by
  ext q
  rw [mem_vadd_set_iff_neg_vadd_mem]
  refine forall₂_congr fun i s => ?_
  have h1 : (-floCorner M k +ᵥ q) i s = k * M.period s + q i s := by
    change -(-(k * M.period s)) + q i s = _
    rw [neg_neg]
  rw [h1]
  push_cast
  constructor <;> rintro ⟨h2, h3⟩ <;> constructor <;> linarith

theorem floBox_eq_smul (n : ℕ) (hn : 0 < n) : floBox M n 0 = (n : ℝ) • floBox M 1 0 := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.2 hn
  ext q
  rw [mem_smul_set_iff_inv_smul_mem₀ hn0.ne']
  refine forall₂_congr fun i s => ?_
  have h1 : ((n : ℝ)⁻¹ • q) i s = (n : ℝ)⁻¹ * q i s := rfl
  rw [h1]
  simp only [Nat.cast_zero, zero_mul, neg_zero, add_zero, Nat.cast_one, one_mul]
  rw [inv_mul_lt_iff₀ hn0]
  exact and_congr (mul_nonneg_iff_of_pos_left (inv_pos.2 hn0)).symm Iff.rfl

theorem floBox_measurable (n k : ℕ) : MeasurableSet (floBox M n k) := by
  have h : floBox M n k = ⋂ i, ⋂ s, {q : Conf ι ν | q i s ∈ Ico (-(k * M.period s))
      ((n + k) * M.period s)} := by
    ext q; simp [floBox]
  rw [h]
  exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun s =>
    (continuous_ball_coord i s).measurable measurableSet_Ico

theorem floBox_volume (n k : ℕ) (hn : 0 < n) :
    (Measure.addHaar : Measure (Conf ι ν)) (floBox M n k) =
      ENNReal.ofReal (((n : ℝ) + 2 * k) ^ Module.finrank ℝ (Conf ι ν)) *
        (Measure.addHaar : Measure (Conf ι ν)) (floBox M 1 0) := by
  rw [floBox_eq_vadd, measure_vadd, floBox_eq_smul _ (by omega), Measure.addHaar_smul]
  congr 2
  rw [abs_of_nonneg (by positivity)]
  push_cast
  ring

theorem floBox_one_volume : (Measure.addHaar : Measure (Conf ι ν)) (floBox M 1 0) ≠ 0 ∧
    (Measure.addHaar : Measure (Conf ι ν)) (floBox M 1 0) ≠ ⊤ := by
  rw [← floBasis_domain 1 one_pos]
  exact ⟨ZSpan.measure_fundamentalDomain_ne_zero _,
    (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne⟩

/-- The lattice of the box is contained in the group of the translations that are divided out. -/
theorem floBasis_span_le (n : ℕ) (hn : 0 < n) :
    ∀ x ∈ Submodule.span ℤ (range (floBasis M n hn)), x ∈ M.utranslations := by
  intro x hx
  have h : Submodule.span ℤ (range (floBasis M n hn)) ≤
      AddSubgroup.toIntSubmodule M.utranslations := by
    rw [Submodule.span_le]
    rintro _ ⟨⟨i, s⟩, rfl⟩
    have h1 : ∀ j s', floBasis M n hn ⟨i, s⟩ j s' =
        if j = i ∧ s' = s then n * M.period s else 0 := by
      intro j s'
      rw [floBasis, Module.Basis.unitsSMul_apply]
      by_cases hj : j = i
      · subst hj
        by_cases hs : s' = s
        · subst hs; simp [Units.smul_def, Pi.basis_apply]
        · simp [Units.smul_def, Pi.basis_apply, hs]
      · simp [Pi.basis_apply, hj]
    have h2 : ∀ j s', ∃ m : ℤ, floBasis M n hn ⟨i, s⟩ j s' = m * M.period s' := by
      intro j s'
      rw [h1]
      split_ifs with h3
      · exact ⟨n, by rw [h3.2]; simp⟩
      · exact ⟨0, by simp⟩
    refine ⟨fun s' hs' j => ?_, fun s' hs' => ⟨0, fun j => ?_⟩⟩
    · obtain ⟨m, hm⟩ := h2 j s'
      exact ⟨m, by rw [hm]; simp [period, hs']⟩
    · obtain ⟨m, hm⟩ := h2 j s'
      exact ⟨m, by rw [hm]; simp [period, hs']⟩
  exact h hx

/-- The volume in a box projects to a multiple of the Haar measure of the unfolded torus. -/
theorem floBox_map (n k : ℕ) (hn : 0 < n) :
    ((Measure.addHaar : Measure (Conf ι ν)).restrict (floBox M n k)).map M.uproj =
      ((Measure.addHaar : Measure (Conf ι ν)) (floBox M n k) /
        (Measure.addHaar : Measure M.UReduced) univ) • (Measure.addHaar : Measure M.UReduced) := by
  have hc := Brid.compactSpace_uReduced M
  have hmeas : Measurable M.uproj :=
    (QuotientAddGroup.continuous_mk (N := M.utranslations)).measurable
  have hm : 0 < n + 2 * k := by omega
  set m : Measure M.UReduced :=
    ((Measure.addHaar : Measure (Conf ι ν)).restrict (floBox M n k)).map M.uproj with hmdef
  have hdom : IsAddFundamentalDomain
      (Submodule.span ℤ (range (floBasis M (n + 2 * k) hm))).toAddSubgroup (floBox M n k)
      (Measure.addHaar : Measure (Conf ι ν)) := by
    rw [floBox_eq_vadd, ← floBasis_domain _ hm]
    exact (ZSpan.isAddFundamentalDomain' _ _).vadd_of_comm (floCorner M k)
  have hcount : Countable
      (Submodule.span ℤ (range (floBasis M (n + 2 * k) hm))).toAddSubgroup :=
    inferInstanceAs (Countable (Submodule.span ℤ (range (floBasis M (n + 2 * k) hm))))
  have hfin : (Measure.addHaar : Measure (Conf ι ν)) (floBox M n k) ≠ ⊤ := by
    rw [floBox_volume n k hn]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top floBox_one_volume.2
  have hinv : m.IsAddLeftInvariant := by
    refine ⟨fun x => ?_⟩
    obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine Measure.ext fun A hA => ?_
    have hA' : MeasurableSet (M.uproj ⁻¹' A) := hmeas hA
    have hcont : Continuous fun y : M.UReduced => (QuotientAddGroup.mk g : M.UReduced) + y :=
      (Homeomorph.addLeft (QuotientAddGroup.mk g : M.UReduced)).continuous
    have hadd := hcont.measurable
    rw [Measure.map_apply hadd hA, hmdef, Measure.map_apply hmeas (hadd hA),
      Measure.map_apply hmeas hA, Measure.restrict_apply (hmeas (hadd hA)),
      Measure.restrict_apply hA']
    have h1 : M.uproj ⁻¹' ((fun y : M.UReduced => (QuotientAddGroup.mk g : M.UReduced) + y) ⁻¹' A) ∩
        floBox M n k = (fun q => g + q) ⁻¹' (M.uproj ⁻¹' A ∩ (g +ᵥ floBox M n k)) := by
      ext q
      simp only [mem_inter_iff, mem_preimage]
      refine and_congr Iff.rfl ?_
      rw [mem_vadd_set_iff_neg_vadd_mem, vadd_eq_add, neg_add_cancel_left]
    rw [h1, measure_preimage_add]
    refine (hdom.vadd_of_comm g).measure_set_eq hdom hA' fun x => ?_
    ext q
    have h2 : M.uproj (x +ᵥ q) = M.uproj q := by
      change M.uproj (x.1 + q) = _
      rw [add_comm]
      exact Comp.comp_uproj_add (floBasis_span_le _ hm x.1 x.2)
    simp only [mem_preimage, h2]
  have hmfin : IsFiniteMeasure m := by
    refine ⟨?_⟩
    rw [hmdef, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
      Measure.restrict_apply_univ]
    exact hfin.lt_top
  have h1 := Measure.isAddLeftInvariant_eq_smul m (Measure.addHaar : Measure M.UReduced)
  set c := Measure.addHaarScalarFactor m (Measure.addHaar : Measure M.UReduced) with hcdef
  have h2 : (Measure.addHaar : Measure (Conf ι ν)) (floBox M n k) =
      c * (Measure.addHaar : Measure M.UReduced) univ := by
    have h3 : m univ = (Measure.addHaar : Measure (Conf ι ν)) (floBox M n k) := by
      rw [hmdef, Measure.map_apply hmeas MeasurableSet.univ, preimage_univ,
        Measure.restrict_apply_univ]
    rw [← h3, h1]
    rfl
  have h4 : (Measure.addHaar : Measure M.UReduced) univ ≠ 0 :=
    (isOpen_univ.measure_pos _ univ_nonempty).ne'
  have h5 : (Measure.addHaar : Measure M.UReduced) univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  rw [h2, ENNReal.mul_div_cancel_right h4 h5]
  exact h1

variable (M) in
/-- The volume of the lifted states as a product. -/
@[expose] noncomputable def floVol : Measure M.LState :=
  (Measure.addHaar : Measure (Conf ι ν)).prod (Measure.addHaar : Measure M.velSpace)

instance : (floVol M).IsAddHaarMeasure := by
  unfold floVol; infer_instance

variable (M) in
/-- The interior states with a position in the box and a velocity in the solid unit ball. -/
@[expose] def floCell (n k : ℕ) : Set M.LState :=
  (floBox M n k ∩ {q | M.UStrict q}) ×ˢ {v | 0 < M.kinetic v.1 ∧ M.kinetic v.1 ≤ 1 / 2}

theorem floCell_measurable (n k : ℕ) : MeasurableSet (floCell M n k) :=
  ((floBox_measurable n k).inter (Brid.isOpen_uStrict M).measurableSet).prod M.measurableSet_shell

variable (M) in
/-- The constant of proportionality of the volume and the Liouville measure. -/
noncomputable def floConst : ℝ≥0∞ :=
  (Measure.addHaar : Measure (Conf ι ν)) (floBox M 1 0) /
    (Measure.addHaar : Measure M.UReduced) univ

theorem floConst_ne : floConst M ≠ 0 ∧ floConst M ≠ ⊤ := by
  have hc := Brid.compactSpace_uReduced M
  have h4 : (Measure.addHaar : Measure M.UReduced) univ ≠ 0 :=
    (isOpen_univ.measure_pos _ univ_nonempty).ne'
  have h5 : (Measure.addHaar : Measure M.UReduced) univ ≠ ⊤ := isCompact_univ.measure_lt_top.ne
  exact ⟨ENNReal.div_ne_zero.2 ⟨floBox_one_volume.1, h5⟩,
    ENNReal.div_ne_top floBox_one_volume.2 h4⟩

/-- The volume in a cell projects to a multiple of the Liouville measure. -/
theorem floCell_volume (n k : ℕ) (hn : 0 < n) {A : Set M.UPhase} (hA : MeasurableSet A) :
    floVol M (M.toPhase ⁻¹' A ∩ floCell M n k) =
      ENNReal.ofReal (((n : ℝ) + 2 * k) ^ Module.finrank ℝ (Conf ι ν)) *
        (floConst M * M.uliouville₀ A) := by
  have hmeas : Measurable M.uproj :=
    (QuotientAddGroup.continuous_mk (N := M.utranslations)).measurable
  have hU := Brid.measurableSet_uconfSpace M
  have h1 : ((Measure.addHaar : Measure (Conf ι ν)).restrict
      (floBox M n k ∩ {q | M.UStrict q})).map M.uproj =
      (ENNReal.ofReal (((n : ℝ) + 2 * k) ^ Module.finrank ℝ (Conf ι ν)) * floConst M) •
        (Measure.addHaar : Measure M.UReduced).restrict M.uconfSpace := by
    have h2 : (floBox M n k ∩ {q | M.UStrict q} : Set (Conf ι ν)) =ᵐ[Measure.addHaar]
        (M.uproj ⁻¹' M.uconfSpace ∩ floBox M n k : Set (Conf ι ν)) := by
      filter_upwards [Brid.ae_uAdmissible_iff M] with q hq
      constructor
      · exact fun h => ⟨(uproj_mem_uconfSpace M).2 (hq.2 h.2), h.1⟩
      · exact fun h => ⟨h.2, hq.1 ((uproj_mem_uconfSpace M).1 h.1)⟩
    rw [Measure.restrict_congr_set h2, ← Measure.restrict_restrict (hmeas hU),
      ← Measure.restrict_map hmeas hU, floBox_map n k hn, Measure.restrict_smul,
      floBox_volume n k hn, mul_div_assoc]
    rfl
  have h2 : ((floVol M).restrict (floCell M n k)).map M.toPhase =
      (ENNReal.ofReal (((n : ℝ) + 2 * k) ^ Module.finrank ℝ (Conf ι ν)) * floConst M) •
        M.uliouville₀ := by
    have h3 : M.toPhase = Prod.map M.uproj M.toUnitSpeed := rfl
    rw [floVol, floCell, ← Measure.prod_restrict, h3,
      ← Measure.map_prod_map _ _ hmeas M.measurable_toUnitSpeed, h1, Measure.prod_smul_left]
    rfl
  have h3 := congrArg (fun μ : Measure M.UPhase => μ A) h2
  simp only [Measure.map_apply measurable_toPhase hA,
    Measure.restrict_apply (measurable_toPhase hA), smul_apply, smul_eq_mul] at h3
  rw [h3, mul_assoc]

/-! ### Comparison of the cells -/

theorem flo_uliouville₀_ne_top (A : Set M.UPhase) : M.uliouville₀ A ≠ ⊤ :=
  measure_ne_top_of_subset (subset_univ A) (Brid.uliouville₀_univ_ne_top M)

theorem FloLands.kinetic_eq {τ : ℝ} {y z : M.LState} (h : FloLands τ y z) :
    M.kinetic z.2.1 = M.kinetic y.2.1 := by
  have h1 : ∀ w : Conf ι ν, M.kinetic w = 1 / 2 * M.massNorm w ^ 2 := fun w => by
    rw [kinetic, massNorm, Real.sq_sqrt (mInner_self_nonneg _)]
  rw [h1, h1, h.massNorm_eq]

theorem flo_measurable {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (t : ℝ) :
    Measurable (T t) :=
  hT.measurable.comp (measurable_const.prodMk measurable_id)

/-- The flow with unit speed moves the cell of `n` periods into the cell with `k` more periods on
both sides, for every `n`. -/
theorem flo_exists_margin (M : Model ι ν) (t : ℝ) : ∃ k : ℕ, ∀ n : ℕ, ∀ y ∈ floCell M n 0,
    y ∈ floDomain M t → floMap t y ∈ floCell M n k := by
  obtain ⟨C, hC, hCx⟩ := stab_norm_sq_le M
  have hK : ∀ x : Conf ι ν, ‖x‖ ≤ √C * M.massNorm x := by
    intro x
    rw [massNorm, ← Real.sqrt_mul hC.le]
    exact Real.le_sqrt_of_sq_le (hCx x)
  refine ⟨Finset.univ.sup fun s => ⌈√C * t / M.period s⌉₊, fun n y hy hyd => ?_⟩
  set k := Finset.univ.sup fun s => ⌈√C * t / M.period s⌉₊ with hk
  have hkP : ∀ s, √C * t ≤ k * M.period s := by
    intro s
    rw [← div_le_iff₀ (Brid.period_pos M s)]
    refine (Nat.le_ceil _).trans (Nat.cast_le.2 ?_)
    exact Finset.le_sup (f := fun s => ⌈√C * t / M.period s⌉₊) (Finset.mem_univ s)
  have hland := floLands_floMap hyd
  have hkin := hland.kinetic_eq
  set z := floMap t y with hz
  have hpos : 0 < M.massNorm y.2.1 := Comp.comp_massNorm_pos fun h => hyd.1.2 (Subtype.ext h)
  obtain ⟨s', l, hF, hT', hE⟩ := hland
  have h1 := flo_endState_dist hK l _ _ _ hF
  have h2 := hF.stab_strict_end l
  rw [hE] at h1 h2
  have h3 : totalTime s' l * (√C * M.massNorm y.2.1) = √C * t := by
    rw [hT']; field_simp
  rw [h3] at h1
  obtain ⟨⟨hb, -⟩, hv⟩ := hy
  refine ⟨⟨fun i s => ?_, h2⟩, ?_⟩
  · have h4 : |z.1 i s - y.1 i s| ≤ k * M.period s := by
      refine le_trans ?_ (h1.trans (hkP s))
      have h5 : ‖(z.1 - y.1) i s‖ ≤ ‖(z.1 - y.1) i‖ := PiLp.norm_apply_le _ s
      exact h5.trans (norm_le_pi_norm (z.1 - y.1) i)
    have h5 := abs_le.1 h4
    have h6 := hb i s
    simp only [Nat.cast_zero, zero_mul, neg_zero, add_zero] at h6
    constructor
    · linarith [h5.1, h6.1]
    · rw [add_mul]; linarith [h5.2, h6.2]
  · change 0 < M.kinetic z.2.1 ∧ M.kinetic z.2.1 ≤ 1 / 2
    rw [hkin]
    exact hv

theorem floCell_subset (n k : ℕ) : floCell M n k ⊆ M.interiorStates := by
  rintro y ⟨⟨-, h1⟩, h2, -⟩
  refine ⟨h1, fun h => ?_⟩
  rw [h] at h2
  simp [kinetic, massInner] at h2

/-- The time-`t` map does not increase the measure of the preimages. -/
theorem flo_preimage_le (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) {t : ℝ} (ht : 0 < t)
    (hgood : ∀ᵐ x ∂M.uliouville, (T t x).1 ∈ interior M.uconfSpace) {A : Set M.UPhase}
    (hA : MeasurableSet A) : M.uliouville₀ (T t ⁻¹' A) ≤ M.uliouville₀ A := by
  have hTA : MeasurableSet (T t ⁻¹' A) := flo_measurable hT t hA
  obtain ⟨k, hk⟩ := flo_exists_margin M t
  have hae : ∀ᵐ y ∂floVol M, y ∈ M.interiorStates →
      y ∈ floDomain M t ∧ M.toPhase (floMap t y) = T t (M.toPhase y) :=
    (Measure.absolutelyContinuous_isAddHaarMeasure (floVol M) Measure.addHaar).ae_le
      (flo_ae_agree hν hN hT ht hgood)
  set N := toMeasurable (floVol M) {y | ¬ (y ∈ M.interiorStates →
      y ∈ floDomain M t ∧ M.toPhase (floMap t y) = T t (M.toPhase y))} with hNdef
  have hN0 : floVol M N = 0 := by rw [hNdef, measure_toMeasurable]; exact hae
  have hNm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hcell : ∀ n : ℕ, floVol M (M.toPhase ⁻¹' (T t ⁻¹' A) ∩ floCell M n 0) ≤
      floVol M (M.toPhase ⁻¹' A ∩ floCell M n k) := by
    intro n
    set E := (M.toPhase ⁻¹' (T t ⁻¹' A) ∩ floCell M n 0) \ N with hE
    have hEm : MeasurableSet E :=
      ((measurable_toPhase hTA).inter (floCell_measurable n 0)).diff hNm
    have hEd : ∀ y ∈ E, y ∈ floDomain M t ∧ M.toPhase (floMap t y) = T t (M.toPhase y) := by
      intro y hy
      by_contra hcon
      exact hy.2 (subset_toMeasurable _ _ fun h => hcon (h (floCell_subset n 0 hy.1.2)))
    have h1 : floVol M E = floVol M (M.toPhase ⁻¹' (T t ⁻¹' A) ∩ floCell M n 0) :=
      measure_sdiff_null hN0
    have h2 : floVol M (floMap t '' E) = floVol M E := by
      rw [← lintegral_abs_det_fderiv_eq_addHaar_image (floVol M) hEm
        (f' := fun y => fderiv ℝ (floMap t) y) (fun y hy => ?_)
        ((flo_injOn t).mono fun y hy => (hEd y hy).1)]
      · rw [← setLIntegral_one]
        refine setLIntegral_congr_fun hEm fun y hy => ?_
        obtain ⟨-, D, hD, hdet⟩ := flo_hasFDerivAt (hEd y hy).1
        simp only [hD.fderiv, hdet, ENNReal.ofReal_one]
      · obtain ⟨-, D, hD, -⟩ := flo_hasFDerivAt (hEd y hy).1
        exact hD.differentiableAt.hasFDerivAt.hasFDerivWithinAt
    rw [← h1, ← h2]
    refine measure_mono ?_
    rintro _ ⟨y, hy, rfl⟩
    refine ⟨?_, hk n y hy.1.2 (hEd y hy).1⟩
    rw [mem_preimage, (hEd y hy).2]
    exact hy.1.1
  obtain ⟨hc0, hcT⟩ := floConst_ne (M := M)
  have hfin : ∀ B : Set M.UPhase, floConst M * M.uliouville₀ B ≠ ⊤ := fun B =>
    ENNReal.mul_ne_top hcT (flo_uliouville₀_ne_top B)
  have h1 := flo_limit (a := (floConst M * M.uliouville₀ (T t ⁻¹' A)).toReal)
    (b := (floConst M * M.uliouville₀ A).toReal) (Module.finrank ℝ (Conf ι ν)) k fun n hn => by
      have h2 := hcell n
      rw [floCell_volume n 0 hn hTA, floCell_volume n k hn hA] at h2
      have h3 := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hfin A)) h2
      rw [ENNReal.toReal_ofReal_mul _ _ (by positivity),
        ENNReal.toReal_ofReal_mul _ _ (by positivity)] at h3
      simpa using h3
  have h2 := (ENNReal.toReal_le_toReal (hfin _) (hfin _)).1 h1
  exact (ENNReal.mul_le_mul_iff_right hc0 hcT).1 h2

/-- The time-`t` map preserves the measure when almost no state has a collision at the time `t`. -/
theorem flo_preserving_of_good (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) {t : ℝ} (ht : 0 < t)
    (hgood : ∀ᵐ x ∂M.uliouville, (T t x).1 ∈ interior M.uconfSpace) :
    MeasurePreserving (T t) M.uliouville M.uliouville := by
  have hm := flo_measurable hT t
  have hfin : IsFiniteMeasure M.uliouville₀ := ⟨(flo_uliouville₀_ne_top _).lt_top⟩
  have h1 : MeasurePreserving (T t) M.uliouville₀ M.uliouville₀ := by
    refine ⟨hm, Measure.eq_of_le_of_measure_univ_eq (Measure.le_iff.2 fun A hA => ?_) ?_⟩
    · rw [Measure.map_apply hm hA]
      exact flo_preimage_le hν hN hT ht hgood hA
    · rw [Measure.map_apply hm MeasurableSet.univ, preimage_univ]
  exact h1.smul_measure _

/-! ### All times -/

instance flo_sFinite : SFinite M.uliouville := by
  unfold uliouville uliouville₀; infer_instance

/-- For almost every time almost no state has a collision at this time. -/
theorem flo_ae_good {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) :
    ∀ᵐ t ∂(volume : Measure ℝ), ∀ᵐ x ∂M.uliouville, (T t x).1 ∈ interior M.uconfSpace := by
  have hmeas : MeasurableSet {p : M.UPhase × ℝ | (T p.2 p.1).1 ∈ interior M.uconfSpace} :=
    (measurable_fst.comp (hT.measurable.comp measurable_swap)) isOpen_interior.measurableSet
  refine (Measure.ae_ae_comm (p := fun (x : M.UPhase) (t : ℝ) =>
    (T t x).1 ∈ interior M.uconfSpace) hmeas).1 ?_
  filter_upwards [hT.trajectory] with x hx
  obtain ⟨-, q, v, hreg, h⟩ := hx
  filter_upwards [flo_ae_strict fun τ => (regularOn_iff _ _ _).1 hreg τ trivial] with t ht
  rw [← (h t).1]
  exact (Comp.comp_strict_iff_mem _).1 ht

/-- The group property, almost everywhere, after a time whose map preserves the measure. -/
theorem flo_ae_add {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) {a : ℝ}
    (ha : MeasurePreserving (T a) M.uliouville M.uliouville) (b : ℝ) :
    ∀ᵐ x ∂M.uliouville, T b (T a x) = T (a + b) x := by
  filter_upwards [hT.trajectory, ha.quasiMeasurePreserving.ae hT.trajectory] with x hx hx'
  obtain ⟨-, q, v, hreg, h⟩ := hx
  obtain ⟨h0', q', v', hreg', h'⟩ := hx'
  have h1 : M.uproj (q a) = M.uproj (q' 0) := by rw [(h a).1, (h' 0).1, h0']
  have hh : -q a + q' 0 ∈ M.utranslations := QuotientAddGroup.eq.1 h1
  have h2 := flo_unique (q := q') (v := v') (q' := fun w => q (1 * w + a) + (-q a + q' 0))
    (v' := fun w => (1 : ℝ) • v (1 * w + a)) (fun τ => (regularOn_iff _ _ _).1 hreg' τ trivial)
    (fun τ => flo_regular_transform one_pos hh ((regularOn_iff _ _ _).1 hreg _ trivial))
    (by simp) (by simp [(h' 0).2, h0', (h a).2]) b
  simp only [one_mul, one_smul, add_comm b a] at h2
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [← (h' b).1, h2.1, Comp.comp_uproj_add hh, (h (a + b)).1]
  · rw [← (h' b).2, h2.2, (h (a + b)).2]

/-- Liouville's theorem: the unfolded flow preserves the normalized Liouville measure. -/
theorem flow_measurePreserving (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (t : ℝ) :
    MeasurePreserving (T t) M.uliouville M.uliouville := by
  have h1 : ∀ᵐ a ∂(volume : Measure ℝ), 0 < a →
      MeasurePreserving (T a) M.uliouville M.uliouville := by
    filter_upwards [flo_ae_good hT] with a ha h0
    exact flo_preserving_of_good hν hN hT h0 ha
  have h2 : ∀ᵐ a ∂(volume : Measure ℝ), 0 < a + t →
      MeasurePreserving (T (a + t)) M.uliouville M.uliouville :=
    (measurePreserving_add_right volume t).quasiMeasurePreserving.ae h1
  obtain ⟨a, ha, h3, h4⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
    (μ := (volume : Measure ℝ)) (s := Ioi |t|) (by simp) (ae_restrict_of_ae (h1.and h2))
  have ha0 : 0 < a := (abs_nonneg t).trans_lt ha
  have hat : 0 < a + t := by linarith [neg_abs_le t, show |t| < a from ha]
  have h5 := h3 ha0
  have h6 := h4 hat
  have hm := flo_measurable hT t
  refine ⟨hm, Measure.ext fun A hA => ?_⟩
  rw [Measure.map_apply hm hA, ← h5.measure_preimage (hm hA).nullMeasurableSet,
    ← h6.measure_preimage hA.nullMeasurableSet]
  refine measure_congr ?_
  filter_upwards [flo_ae_add hT h5 t] with x hx
  exact iff_of_eq (congrArg (fun y => y ∈ A) hx)

end Liou

alias flow_measurePreserving := Liou.flow_measurePreserving

end Model

end HardBallsBox
