-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.OutgoingRegular
public import HardBallsBox.Proofs.SingularNull
public import HardBallsBox.Proofs.RankFamily

/-!
# The past of the states before a singularity

A state that runs into a singular hit, forward in time, is a zero of a function `g` whose derivative
has the form `ξ ↦ ⟨a, ξ₁⟩ + ⟨b, ξ₂⟩` with `a` and `b` orthogonal to the velocity and `⟨a, b⟩ > 0`. This
holds for all singular hits, simple or not.

The past of such a state is regular for the path length `r`, unless the reversed state runs into a
singular hit as well, or the path length `r` ends exactly at a hit. In the first case the state is
also a zero of a function whose derivative has a negative quadratic form, in the second case it is a
zero of the function `τ ‖V‖ - r`, where `τ` is the sum of the backward flight times up to the hit.
Along the flow this function has the derivative `‖V‖ ≠ 0`, while the derivative of `g` vanishes there.
So in both cases the two derivatives are linearly independent, and the states form a null set in the
dimension of the hypersurfaces.

If the past of the state lies on a hypersurface `φ = 0`, whose conormals have a negative quadratic
form, then the past state itself runs into the same singular hit. So it satisfies two equations with
independent derivatives. The states form the image of a null set under countably many differentiable
maps.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Cutn

open Outr Rfam

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {ν : ℕ} {M : Model ι ν}

/-! ### Words that end in a singular hit -/

theorem cutn_singularHit_congr {q q' V V' : Conf ι ν} (hq : SameRel M q q') (hV : SameRel M V V')
    (h : M.SingularHit q V) : M.SingularHit q' V' := by
  obtain ⟨⟨c, hc⟩, h2⟩ := h
  have hq' : SameRel M q' q := fun e => (hq e).symm
  refine ⟨⟨c, by rw [← hq.rel c]; exact hc⟩, fun ⟨c', h3, h4⟩ => h2 ⟨c', hq'.only h3, ?_⟩⟩
  rw [hq.rel c', hV c'.e]
  exact h4

/-- Whether a word ends in a singular hit depends only on relative positions and velocities. -/
theorem cutn_endsSingular_congr (l : List (M.Contact × ℝ)) : ∀ (q V q' V' : Conf ι ν) (s : ℝ),
    SameRel M q q' → SameRel M V V' → EndsSingular q V s l → EndsSingular q' V' s l := by
  induction l with
  | nil =>
    rintro q V q' V' s hq hV ⟨hs, h1, h2⟩
    exact ⟨hs, fun u hu => (hq.flight hV u).ustrict (h1 u hu),
      cutn_singularHit_congr (hq.flight hV s) hV h2⟩
  | cons a l ih =>
    rintro q V q' V' s hq hV ⟨hs, h1, h2, h3, h4⟩
    have hf := hq.flight hV s
    refine ⟨hs, fun u hu => (hq.flight hV u).ustrict (h1 u hu), hf.only h2, ?_,
      ih _ _ _ _ _ hf (hf.out hV a.1) h4⟩
    rw [← hf.rel a.1, ← hV a.1.e]
    exact h3

/-- A free flight before a word that ends in a singular hit. -/
theorem cutn_prolong {q V : Conf ι ν} {s s' : ℝ} (hs : 0 < s)
    (h : ∀ u ∈ Ioc 0 s, M.UStrict (q + u • V)) {l : List (M.Contact × ℝ)}
    (h' : EndsSingular (q + s • V) V s' l) : EndsSingular q V (s + s') l := by
  have key : q + s • V + s' • V = q + (s + s') • V := by module
  have hfree : (∀ u ∈ Ioo 0 s', M.UStrict (q + s • V + u • V)) →
      ∀ u ∈ Ioo 0 (s + s'), M.UStrict (q + u • V) := by
    intro h1 u hu
    rcases le_or_gt u s with h2 | h2
    · exact h u ⟨hu.1, h2⟩
    · have h3 := h1 (u - s) ⟨sub_pos.2 h2, by linarith [hu.2]⟩
      have h4 : q + s • V + (u - s) • V = q + u • V := by module
      rwa [h4] at h3
  cases l with
  | nil =>
    obtain ⟨h1, h2, h3⟩ := h'
    rw [key] at h3
    exact ⟨by linarith, hfree h2, h3⟩
  | cons a l =>
    obtain ⟨h1, h2, h3, h4, h5⟩ := h'
    rw [key] at h3 h4 h5
    exact ⟨by linarith, hfree h2, h3, h4, h5⟩

/-- A regular word before a word that ends in a singular hit. -/
theorem cutn_append (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)),
      EndsSingular (endState q V s l).1 (endState q V s l).2 s' l' →
      ∃ (s'' : ℝ) (l'' : List (M.Contact × ℝ)), EndsSingular q V s'' l'' := by
  induction l with
  | nil =>
    rintro q V s ⟨hs, h1⟩ s' l' h
    exact ⟨_, _, cutn_prolong hs h1 h⟩
  | cons a l ih =>
    rintro q V s ⟨hs, h1, h2, h3, h4⟩ s' l' h
    obtain ⟨s'', l'', h5⟩ := ih _ _ _ h4 s' l' h
    exact ⟨s, (a.1, s'') :: l'', hs, h1, h2, h3, h5⟩

/-- The change of the speed in a regular word. -/
theorem cutn_follows_scale {μ : ℝ} (hμ : 0 < μ) (l : List (M.Contact × ℝ)) :
    ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
      Follows q (μ • V) (s / μ) (l.map fun a => (a.1, a.2 / μ)) ∧
        totalTime (s / μ) (l.map fun a => (a.1, a.2 / μ)) = totalTime s l / μ := by
  have hfl : ∀ (V : Conf ι ν) (s : ℝ), (s / μ) • μ • V = s • V := fun V s => by
    rw [smul_smul, div_mul_cancel₀ _ hμ.ne']
  induction l with
  | nil =>
    rintro q V s ⟨h1, h2⟩
    refine ⟨⟨div_pos h1 hμ, fun u hu => ?_⟩, by simp [totalTime]⟩
    rw [smul_smul]
    exact h2 _ ⟨mul_pos hu.1 hμ, (le_div_iff₀ hμ).1 hu.2⟩
  | cons a l ih =>
    rintro q V s ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨h6, h7⟩ := ih _ _ _ h5
    have hout : a.1.out (q + s • V) (μ • V) = μ • a.1.out (q + s • V) V := map_smul _ _ _
    refine ⟨⟨div_pos h1 hμ, fun u hu => ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [smul_smul]
      exact h2 _ ⟨mul_pos hu.1 hμ, (lt_div_iff₀ hμ).1 hu.2⟩
    · change a.1.Only (q + (s / μ) • μ • V)
      rw [hfl]; exact h3
    · change inner ℝ (a.1.rel (q + (s / μ) • μ • V)) (a.1.e.relVel (μ • V)) < 0
      rw [hfl, map_smul, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hμ h4
    · change Follows (q + (s / μ) • μ • V) (a.1.out (q + (s / μ) • μ • V) (μ • V)) (a.2 / μ)
        (l.map fun a => (a.1, a.2 / μ))
      rw [hfl, hout]; exact h6
    · rw [List.map_cons, totalTime_cons, totalTime_cons, h7, add_div]

/-! ### The velocity without the common drift -/

variable (M) in
/-- The velocity without the common drift, as a linear map. -/
@[expose] noncomputable def cutnInt : Conf ι ν →ₗ[ℝ] Conf ι ν where
  toFun := M.internalFun
  map_add' V W := by
    funext i
    ext s
    by_cases hs : s ∈ M.box
    · simp [internalFun, hs]
    · simp only [internalFun, hs, ite_false, Pi.add_apply, PiLp.add_apply, mul_add,
        Finset.sum_add_distrib, add_div]
      ring
  map_smul' c V := by
    funext i
    ext s
    by_cases hs : s ∈ M.box
    · simp [internalFun, hs]
    · have h1 : ∑ j, M.mass j * (c * V j s) = c * ∑ j, M.mass j * V j s := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun j _ => by ring
      simp only [internalFun, hs, ite_false, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul,
        RingHom.id_apply, h1]
      ring

theorem cutnInt_apply (V : Conf ι ν) : cutnInt M V = M.internalFun V := rfl

theorem cutnInt_mem (V : Conf ι ν) : cutnInt M V ∈ M.velSpace := (M.internal V).2

/-- A velocity without a common drift does not change. -/
theorem cutnInt_of_mem {V : Conf ι ν} (hV : V ∈ M.velSpace) : cutnInt M V = V := by
  funext i
  ext s
  by_cases hs : s ∈ M.box
  · simp [cutnInt_apply, internalFun, hs]
  · have h1 : ∑ j, M.mass j * V j s = 0 := hV s hs
    simp [cutnInt_apply, internalFun, hs, h1]

/-- The common drift moves no relative position. -/
theorem cutn_sameRel (V : Conf ι ν) : SameRel M (cutnInt M V) V := by
  intro e
  ext s
  rw [relVel_apply, relVel_apply]
  by_cases hs : s ∈ M.box
  · simp [cutnInt_apply, internalFun, hs]
  · simp [cutnInt_apply, internalFun, hs, e.parity s hs]

theorem cutnInt_out (c : M.Contact) (q V : Conf ι ν) :
    cutnInt M (c.out q V) = c.out q (cutnInt M V) := by
  rw [c.out_eq, c.out_eq, map_sub, map_smul, cutn_sameRel V c.e,
    cutnInt_of_mem (normalSpace_le c.e (lift_mem c.e _))]

theorem cutn_speed_eq (x : Conf ι ν × Conf ι ν) : M.speed x = M.massNorm (cutnInt M x.2) := rfl

/-- The speed does not change along a regular word. -/
theorem cutn_speed_endState (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → M.speed (endState q V s l) = M.speed (q, V) := by
  induction l with
  | nil => intro q V s _; rfl
  | cons a l ih =>
    rintro q V s ⟨_, _, h1, _, h2⟩
    rw [endState, ih _ _ _ h2, cutn_speed_eq, cutn_speed_eq]
    simp only
    rw [cutnInt_out, massNorm, massNorm, mInner_out _ _ _ _ h1.1]

theorem cutn_speed_neg (q q' V : Conf ι ν) : M.speed (q, -V) = M.speed (q', V) := by
  rw [cutn_speed_eq, cutn_speed_eq]
  simp only [map_neg, massNorm]
  congr 1
  rw [← neg_one_smul ℝ, mInner_smul_left, mInner_smul_right]
  ring

/-- The speed is smooth at the states that are not at rest, and does not depend on the position. -/
theorem cutn_speed_smooth {x : Conf ι ν × Conf ι ν} (hx : 0 < M.speed x) :
    ContDiffAt ℝ 1 M.speed x ∧ ∀ p, fderiv ℝ M.speed x (p, 0) = 0 := by
  have hL : ContDiff ℝ 1 fun V : Conf ι ν => cutnInt M V :=
    (LinearMap.toContinuousLinearMap (cutnInt M)).contDiff
  have h1 : ContDiffAt ℝ 1 (fun V : Conf ι ν => M.massNorm (cutnInt M V)) x.2 := by
    refine ContDiffAt.sqrt (Badi.badi_contDiff_mInner hL hL).contDiffAt fun h => ?_
    rw [cutn_speed_eq, massNorm, h, Real.sqrt_zero] at hx
    exact lt_irrefl _ hx
  have h2 : ContDiffAt ℝ 1 M.speed x :=
    ContDiffAt.comp (g := fun V : Conf ι ν => M.massNorm (cutnInt M V)) (f := Prod.snd) x h1
      contDiffAt_snd
  refine ⟨h2, fun p => ?_⟩
  have h3 : HasFDerivAt M.speed ((fderiv ℝ (fun V : Conf ι ν => M.massNorm (cutnInt M V)) x.2).comp
      (ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν))) x :=
    HasFDerivAt.comp (g := fun V : Conf ι ν => M.massNorm (cutnInt M V)) (f := Prod.snd) x
      (h1.differentiableAt (by simp)).hasFDerivAt hasFDerivAt_snd
  rw [h3.fderiv]
  simp

/-! ### The time up to a hit -/

/-- The sum of the flight times up to the last of successive hits of the given contacts. -/
@[expose] noncomputable def cutnSum : List M.Contact → Conf ι ν × Conf ι ν → ℝ
  | [], _ => 0
  | c :: cs, x => c.hitTime x + cutnSum cs (c.hitState x)

/-- One more hit before the others. The derivative of the time along the flow is `-1`. -/
theorem cutnSum_cons {c : M.Contact} {q V : Conf ι ν} {s : ℝ}
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) {cs : List M.Contact}
    (hcs : ContDiffAt ℝ 1 (cutnSum cs) (q + s • V, c.out (q + s • V) V)) :
    cutnSum (c :: cs) (q, V) = s + cutnSum cs (q + s • V, c.out (q + s • V) V) ∧
      ContDiffAt ℝ 1 (cutnSum (c :: cs)) (q, V) ∧
      fderiv ℝ (cutnSum (c :: cs)) (q, V) (V, 0) = -1 := by
  have hH : c.hitState (q, V) = (q + s • V, c.out (q + s • V) V) := Phys.hitState_eq h h'
  have ht : c.hitTime (q, V) = s := c.hitTime_eq h h'
  obtain ⟨Lσ, LH, hLσ, hLH, hLH'⟩ := c.hasFDerivAt_hitState h h'
  obtain ⟨L, hL, hL'⟩ := c.hasFDerivAt_hitTime h h'
  have hcH : ContDiffAt ℝ 1 c.hitState (q, V) :=
    (Phys.contDiffAt_hitState c (z := (q, V)) (by rw [ht]; exact h)
      (by rw [ht]; exact h')).of_le (by simp)
  have hcT : ContDiffAt ℝ 1 c.hitTime (q, V) :=
    (Phys.contDiffAt_hitTime c (z := (q, V)) (by rw [ht]; exact h)
      (by rw [ht]; exact h')).of_le (by simp)
  rw [← hH] at hcs
  have h1 : Lσ (V, 0) = -1 := by
    rw [hLσ.unique hL, hL', smul_zero, add_zero, c.hitVar_apply, neg_mul,
      inv_mul_cancel₀ h'.ne]
  have h2 : LH (V, 0) = 0 := by
    have h3 : freeMap ι ν s (V, (0 : Conf ι ν)) = (V, 0) := by
      rw [freeMap_apply, smul_zero, add_zero]
    rw [hLH', h1, h3, Contact.tangent_apply, Phys.kick_flow _ _ _ h'.ne]
    have h4 : c.out (q + s • V) 0 = 0 := map_zero _
    rw [h4]
    simp
  refine ⟨?_, hcT.add (ContDiffAt.comp (g := cutnSum cs) (q, V) hcs hcH), ?_⟩
  · rw [cutnSum, hH, ht]
  · have h5 : HasFDerivAt (cutnSum (c :: cs))
        (Lσ + (fderiv ℝ (cutnSum cs) (c.hitState (q, V))).comp LH) (q, V) :=
      hLσ.add (HasFDerivAt.comp (g := cutnSum cs) (f := c.hitState) (q, V)
        (hcs.differentiableAt (by simp)).hasFDerivAt hLH)
    rw [h5.fderiv]
    change Lσ (V, 0) + fderiv ℝ (cutnSum cs) (c.hitState (q, V)) (LH (V, 0)) = -1
    rw [h1, h2, map_zero, add_zero]

/-- A regular word can be cut at any time, unless this is the time of a hit. -/
theorem cutn_cut (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    ∀ T : ℝ, 0 < T → T ≤ totalTime s l →
      (∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows q V s' l' ∧ totalTime s' l' = T) ∨
        ∃ cs : List M.Contact, cutnSum cs (q, V) = T ∧ ContDiffAt ℝ 1 (cutnSum cs) (q, V) ∧
          fderiv ℝ (cutnSum cs) (q, V) (V, 0) = -1 := by
  induction l with
  | nil =>
    rintro q V s ⟨hs, h1⟩ T hT hTs
    rw [stab_totalTime_nil] at hTs
    exact Or.inl ⟨T, [], ⟨hT, fun u hu => h1 u ⟨hu.1, hu.2.trans hTs⟩⟩, stab_totalTime_nil T⟩
  | cons a l ih =>
    rintro q V s ⟨hs, h1, h2, h3, h4⟩ T hT hTs
    rw [totalTime_cons] at hTs
    rcases lt_trichotomy T s with h5 | rfl | h5
    · exact Or.inl ⟨T, [], ⟨hT, fun u hu => h1 u ⟨hu.1, hu.2.trans_lt h5⟩⟩, stab_totalTime_nil T⟩
    · obtain ⟨h6, h7, h8⟩ := cutnSum_cons (cs := []) h2.1 h3
        (contDiffAt_const (c := (0 : ℝ)))
      refine Or.inr ⟨[a.1], ?_, h7, h8⟩
      rw [h6, cutnSum, add_zero]
    · rcases ih _ _ _ h4 (T - s) (sub_pos.2 h5) (by linarith) with ⟨s', l', h6, h7⟩ | ⟨cs, h6, h7, -⟩
      · refine Or.inl ⟨s, (a.1, s') :: l', ⟨hs, h1, h2, h3, h6⟩, ?_⟩
        rw [totalTime_cons, h7, add_sub_cancel]
      · obtain ⟨h8, h9, h10⟩ := cutnSum_cons h2.1 h3 h7
        refine Or.inr ⟨a.1 :: cs, ?_, h9, h10⟩
        rw [h8, h6, add_sub_cancel]

/-! ### Two equations with independent derivatives -/

/-- The common zeros of two functions with independent derivatives form a null set in the dimension of
the hypersurfaces. -/
theorem cutn_null_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {J : Type*} [Countable J] {f g : J → E → ℝ} {A : Set E}
    (hE : 1 ≤ Module.finrank ℝ E)
    (hA : ∀ x ∈ A, ∃ j, ContDiffAt ℝ 1 (f j) x ∧ ContDiffAt ℝ 1 (g j) x ∧ f j x = 0 ∧ g j x = 0 ∧
      ∀ c d : ℝ, (∀ ξ, c * fderiv ℝ (f j) x ξ + d * fderiv ℝ (g j) x ξ = 0) → c = 0 ∧ d = 0) :
    μH[(Module.finrank ℝ E : ℝ) - 1] A = 0 := by
  have hE' : (1 : ℝ) ≤ Module.finrank ℝ E := by exact_mod_cast hE
  refine outr_null_of_local (F := Fin 2 → ℝ) (f := fun j x i => (![f j, g j] : Fin 2 → E → ℝ) i x)
    (fun x hx => ?_) ?_ (by linarith)
  · obtain ⟨j, h1, h2, h3, h4, h5⟩ := hA x hx
    have h6 : ∀ i, ContDiffAt ℝ 1 ((![f j, g j] : Fin 2 → E → ℝ) i) x := by
      intro i
      fin_cases i
      · exact h1
      · exact h2
    refine ⟨j, contDiffAt_pi.2 h6, ?_, outr_surjective (fun i => (h6 i).differentiableAt (by simp))
      fun c hc => ?_⟩
    · funext i
      fin_cases i
      · exact h3
      · exact h4
    · obtain ⟨h7, h8⟩ := h5 (c 0) (c 1) fun ξ => by
        have h9 := hc ξ
        rw [Fin.sum_univ_two] at h9
        exact h9
      funext i
      fin_cases i
      · exact h7
      · exact h8
  · rw [Module.finrank_fin_fun]
    push_cast
    linarith

/-- Conormals with a positive and with a negative quadratic form are independent. -/
theorem cutn_independent {a b z w : Conf ι ν} (hab : 0 < M.massInner a b)
    (hzw : M.massInner z w < 0) {c d : ℝ}
    (h : ∀ ξ : Conf ι ν × Conf ι ν, c * (M.massInner a ξ.1 + M.massInner b ξ.2) +
      d * (M.massInner z ξ.1 + M.massInner w ξ.2) = 0) : c = 0 ∧ d = 0 := by
  have h1 := h (b, 0)
  have h2 := h (0, z)
  simp only [mInner_zero_right, add_zero, zero_add] at h1 h2
  rw [mInner_comm w z, mInner_comm b z] at h2
  have h3 : c ^ 2 * M.massInner a b = d ^ 2 * M.massInner z w := by
    linear_combination c * h1 - d * h2
  have h4 : 0 ≤ c ^ 2 * M.massInner a b := by positivity
  have h5 : d ^ 2 * M.massInner z w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg d) hzw.le
  constructor
  · have h6 : c ^ 2 * M.massInner a b = 0 := le_antisymm (h3 ▸ h5) h4
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_right hab.ne')
  · have h6 : d ^ 2 * M.massInner z w = 0 := le_antisymm h5 (h3 ▸ h4)
    exact pow_eq_zero_iff two_ne_zero |>.1 ((mul_eq_zero.1 h6).resolve_right hzw.ne)

theorem cutn_finrank (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    1 ≤ Module.finrank ℝ (Conf ι ν × Conf ι ν) := by
  have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
    rw [Module.finrank_pi_fintype]
    simp
  rw [Module.finrank_prod, h1]
  nlinarith

/-! ### Time reversal -/

variable (ι ν) in
/-- The reversal of the velocity. -/
@[expose] noncomputable def cutnFlip : Conf ι ν × Conf ι ν →L[ℝ] Conf ι ν × Conf ι ν :=
  (ContinuousLinearMap.id ℝ (Conf ι ν)).prodMap (-ContinuousLinearMap.id ℝ (Conf ι ν))

theorem cutnFlip_apply (x : Conf ι ν × Conf ι ν) : cutnFlip ι ν x = (x.1, -x.2) := rfl

/-- The derivative of a function of the reversed state. -/
theorem cutn_flip_deriv {g : Conf ι ν × Conf ι ν → ℝ} {x : Conf ι ν × Conf ι ν}
    (h : ContDiffAt ℝ 1 g (x.1, -x.2)) :
    ContDiffAt ℝ 1 (fun y => g (cutnFlip ι ν y)) x ∧
      ∀ ξ, fderiv ℝ (fun y => g (cutnFlip ι ν y)) x ξ = fderiv ℝ g (x.1, -x.2) (ξ.1, -ξ.2) := by
  rw [← cutnFlip_apply] at h ⊢
  refine ⟨ContDiffAt.comp (g := g) (f := cutnFlip ι ν) x h (cutnFlip ι ν).contDiff.contDiffAt,
    fun ξ => ?_⟩
  have h1 : HasFDerivAt (fun y => g (cutnFlip ι ν y))
      ((fderiv ℝ g (cutnFlip ι ν x)).comp (cutnFlip ι ν)) x :=
    HasFDerivAt.comp (g := g) (f := cutnFlip ι ν) x (h.differentiableAt (by simp)).hasFDerivAt
      (cutnFlip ι ν).hasFDerivAt
  rw [h1.fderiv]
  rfl

/-! ### The past of a state -/

/-- A state in the interior has a regular past of path length `r`, or the reversed state runs into a
singular hit, or the path length `r` ends exactly at a hit. -/
theorem cutn_trichotomy {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {b : Conf ι ν × Conf ι ν} (h0 : M.UStrict b.1) (hb : 0 < M.speed b) {r : ℝ} (hr : 0 < r) :
    (∃ y, M.UStrict y.1 ∧ M.AfterPath r y b) ∨
      (∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular b.1 (-b.2) s l) ∨
      ∃ cs : List M.Contact, cutnSum cs (b.1, -b.2) = r / M.speed b ∧
        ContDiffAt ℝ 1 (cutnSum cs) (b.1, -b.2) ∧
        fderiv ℝ (cutnSum cs) (b.1, -b.2) (-b.2, 0) = -1 := by
  obtain ⟨k, hk⟩ : ∃ k, k = M.speed b := ⟨_, rfl⟩
  rw [← hk] at hb ⊢
  -- the reversed state without the common drift, with speed one
  obtain ⟨W, hW⟩ : ∃ W, W = cutnInt M (-b.2) := ⟨_, rfl⟩
  have hWk : M.massNorm W = k := by
    rw [hW, hk, ← cutn_speed_neg b.1 b.1 b.2, cutn_speed_eq]
  have hW0 : W ≠ 0 := by
    intro h
    rw [h, massNorm, mInner_zero_left, Real.sqrt_zero] at hWk
    exact hb.ne hWk
  obtain ⟨U, hU⟩ : ∃ U, U = k⁻¹ • W := ⟨_, rfl⟩
  have hUE : M.kinetic U = 1 / 2 := by rw [hU, ← hWk]; exact Ssnu.ssnu_kinetic_unit hW0
  have hUZ : U ∈ M.velSpace := by
    rw [hU, hW]; exact M.velSpace.smul_mem _ (cutnInt_mem _)
  have hkU : k • U = W := by rw [hU, smul_smul, mul_inv_cancel₀ hb.ne', one_smul]
  have hrel : SameRel M (k • U) (-b.2) := by rw [hkU, hW]; exact cutn_sameRel _
  have hrefl : SameRel M b.1 b.1 := fun _ => rfl
  by_cases hsing : ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular b.1 U s l
  · obtain ⟨s, l, h1⟩ := hsing
    exact Or.inr (Or.inl ⟨_, _, cutn_endsSingular_congr _ _ _ _ _ _ hrefl hrel
      (Ssnu.ssnu_scale hb l _ _ _ h1).1⟩)
  push Not at hsing
  -- a word whose path length is at least `r`
  have hfree : ∃ δ > (0 : ℝ), ∀ u ∈ Ioc 0 δ, M.UStrict (b.1 + u • U) :=
    outr_free_of ∅ (fun c _ => h0 c) (by simp)
  obtain ⟨s, l, hF, hT⟩ : ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows b.1 U s l ∧
      r ≤ totalTime s l := by
    obtain ⟨m, hm⟩ := exists_nat_ge (r / ε₀)
    obtain ⟨s, l, hF, h1 | h1⟩ := outr_long_word r (m * N₀ + 1) b.1 U hfree hsing
    · exact ⟨s, l, hF, h1⟩
    · refine ⟨s, l, hF, le_trans ?_ (outr_word_time hcoll hF hUZ hUE (k := m) (by omega))⟩
      rwa [div_le_iff₀ hε₀] at hm
  obtain ⟨hF', hT'⟩ := cutn_follows_scale hb l _ _ _ hF
  have hF'' := (follows_congr _ _ _ _ _ _ hrefl hrel hF').1
  rcases cutn_cut _ _ _ _ hF'' (r / k) (div_pos hr hb) (by rw [hT']; gcongr) with
    ⟨s', l', h1, h2⟩ | h1
  · -- the regular past
    left
    obtain ⟨s₁, l₁, h3, h4, h5, -⟩ := follows_reverse l' b.1 (-b.2) s' h0 h1
    refine ⟨((endState b.1 (-b.2) s' l').1, -(endState b.1 (-b.2) s' l').2),
      Follows.stab_strict_end _ _ _ _ h1, s₁, l₁, h3, ?_, ?_⟩
    · rw [cutn_speed_neg _ (endState b.1 (-b.2) s' l').1,
        cutn_speed_endState _ _ _ _ h1, cutn_speed_neg _ b.1, h4, h2]
      change r / k * M.speed b = r
      rw [← hk, div_mul_cancel₀ _ hb.ne']
    · rw [h5, neg_neg]
  · exact Or.inr (Or.inr h1)

/-- The states before a singularity are zeros of functions with conormals of positive quadratic
form. -/
theorem cutn_singularSoon {b : Conf ι ν × Conf ι ν} {N : ℕ} {ℓ₀ ℓ₁ : ℝ}
    (h : M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁) :
    M.UStrict b.1 ∧ 0 < M.speed b ∧
      ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular b.1 b.2 s l := by
  obtain ⟨⟨h1, h2⟩, s, l, h3, -⟩ := h
  refine ⟨h1, Comp.comp_massNorm_pos fun h4 => h2 (Subtype.ext h4), s, l, ?_⟩
  exact cutn_endsSingular_congr _ _ _ _ _ _ (fun _ => rfl) (cutn_sameRel b.2) h3

/-- Almost every state that runs into a singularity soon has a regular past. -/
theorem backward_regular_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) (N : ℕ) {ℓ₀ ℓ₁ : ℝ}
    (hℓ : 0 < ℓ₀) {r : ℝ} (hr : 0 < r) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {b : Conf ι ν × Conf ι ν | M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
        ¬ ∃ y, M.UStrict y.1 ∧ M.AfterPath r y b} = 0 := by
  have hC := outr_countable_contact M
  refine cutn_null_two (J := (EndType M × List M.Contact) ×
      ((EndType M × List M.Contact) ⊕ List M.Contact))
    (f := fun j x => endFun j.1.1 (runHits j.1.2 x))
    (g := fun j => Sum.elim
      (fun k x => endFun k.1 (runHits k.2 (cutnFlip ι ν x)))
      (fun cs x => cutnSum cs (cutnFlip ι ν x) * M.speed x - r) j.2) (cutn_finrank hν hN) ?_
  rintro b ⟨hb, hn⟩
  obtain ⟨h0, hsp, s, l, hE⟩ := cutn_singularSoon hb
  obtain ⟨j, h1, h2, a, ha, a', haV, haV', haa, hd⟩ := outr_endsSingular l _ _ _ hE
  rcases cutn_trichotomy hε₀ hcoll h0 hsp hr with h3 | ⟨s', l', h3⟩ | ⟨cs, h3, h4, h5⟩
  · exact absurd h3 hn
  · -- the reversed state runs into a singular hit
    obtain ⟨j', k1, k2, z, hz, w, hzV, hwV, hzw, hd'⟩ := outr_endsSingular l' _ _ _ h3
    obtain ⟨k3, k4⟩ := cutn_flip_deriv k2
    refine ⟨((j, l.map Prod.fst), .inl (j', l'.map Prod.fst)), h2, k3, h1, k1, fun c d hcd => ?_⟩
    refine cutn_independent (M := M) (a := a) (b := a') (z := z) (w := -w) haa ?_ fun ξ => ?_
    · rw [← neg_one_smul ℝ, mInner_smul_right]
      linarith
    · have h6 := hcd ξ
      simp only [Sum.elim_inl] at h6
      rw [k4, hd', hd] at h6
      rw [← h6, ← neg_one_smul ℝ w, ← neg_one_smul ℝ ξ.2, mInner_smul_left, mInner_smul_right]
  · -- the path length ends at a hit
    obtain ⟨k3, k4⟩ := cutn_flip_deriv h4
    obtain ⟨k5, k6⟩ := cutn_speed_smooth hsp
    have k7 : HasFDerivAt (fun x => cutnSum cs (cutnFlip ι ν x) * M.speed x - r) _ b :=
      ((k3.differentiableAt (by simp)).hasFDerivAt.mul
        (k5.differentiableAt (by simp)).hasFDerivAt).sub_const r
    have k8 : fderiv ℝ (fun x => cutnSum cs (cutnFlip ι ν x) * M.speed x - r) b (b.2, 0) =
        M.speed b := by
      have k9 : fderiv ℝ (cutnSum cs) (b.1, -b.2) (b.2, 0) = 1 := by
        have : ((b.2, 0) : Conf ι ν × Conf ι ν) = -(-b.2, 0) := by simp
        rw [this, map_neg, h5, neg_neg]
      rw [k7.fderiv]
      change cutnSum cs (cutnFlip ι ν b) * fderiv ℝ M.speed b (b.2, 0) +
        M.speed b * fderiv ℝ (fun y => cutnSum cs (cutnFlip ι ν y)) b (b.2, 0) = _
      rw [k4, k6]
      simp only [neg_zero]
      rw [k9]
      ring
    refine ⟨((j, l.map Prod.fst), .inr cs), h2, (k3.mul k5).sub contDiffAt_const, h1, ?_,
      fun c d hcd => ?_⟩
    · change cutnSum cs (b.1, -b.2) * M.speed b - r = 0
      rw [h3, div_mul_cancel₀ _ hsp.ne', sub_self]
    · have h6 := hcd (b.2, 0)
      simp only [Sum.elim_inr] at h6 hcd
      rw [k8, hd] at h6
      simp only [mInner_zero_right, add_zero] at h6
      rw [show M.massInner a b.2 = 0 from haV, mul_zero, zero_add] at h6
      have hd0 : d = 0 := (mul_eq_zero.1 h6).resolve_right hsp.ne'
      have h7 := hcd (a', 0)
      rw [hd0, zero_mul, add_zero, hd] at h7
      simp only [mInner_zero_right, add_zero] at h7
      exact ⟨(mul_eq_zero.1 h7).resolve_right haa.ne', hd0⟩

/-- Almost no state that runs into a singularity soon has a past on a hypersurface whose conormals have a
negative quadratic form. -/
theorem backward_transversal_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (N : ℕ) {ℓ₀ ℓ₁ : ℝ} (hℓ : 0 < ℓ₀) {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W)
    (hWi : ∀ x ∈ W, M.UStrict x.1) {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : ContDiffOn ℝ 1 φ W)
    (hd : ∀ x ∈ W, φ x = 0 → ∃ z w : Conf ι ν, M.massInner z w < 0 ∧
      ∀ ξ, fderiv ℝ φ x ξ = M.massInner z ξ.1 + M.massInner w ξ.2) {r : ℝ} (hr : 0 < r) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {b : Conf ι ν × Conf ι ν | M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
        ∃ y ∈ W, φ y = 0 ∧ M.AfterPath r y b} = 0 := by
  have hC := outr_countable_contact M
  have hdim := cutn_finrank (ν := ν) hν hN
  have hdim' : (1 : ℝ) ≤ Module.finrank ℝ (Conf ι ν × Conf ι ν) := by exact_mod_cast hdim
  -- the states of the hypersurface that run into a singular hit
  have hnull : μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {y | y ∈ W ∧ φ y = 0 ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular y.1 y.2 s l} = 0 := by
    refine cutn_null_two (J := EndType M × List M.Contact)
      (f := fun j x => endFun j.1 (runHits j.2 x)) (g := fun _ => φ) hdim ?_
    rintro y ⟨hy, hy0, s, l, hE⟩
    obtain ⟨j, h1, h2, a, -, a', -, -, haa, hda⟩ := outr_endsSingular l _ _ _ hE
    obtain ⟨z, w, hzw, hdz⟩ := hd y hy hy0
    refine ⟨(j, l.map Prod.fst), h2, (hφ y hy).contDiffAt (hW.mem_nhds hy), h1, hy0,
      fun c d hcd => cutn_independent haa hzw fun ξ => ?_⟩
    have h3 := hcd ξ
    rw [hdz] at h3
    rw [← h3]
    congr 2
    exact (hda ξ).symm
  -- the states after the path length `r`
  have himg : ∀ cs : List M.Contact, μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      ((fun x => Sfam.run cs (r / M.speed x) x) '' {y | (y ∈ W ∧ φ y = 0 ∧
        ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular y.1 y.2 s l) ∧
          DifferentiableAt ℝ (fun x => Sfam.run cs (r / M.speed x) x) y}) = 0 := by
    intro cs
    refine Ssnu.ssnu_image_null ?_ (by linarith) (measure_mono_null ?_ hnull)
    · exact fun y hy => hy.2
    · exact fun y hy => hy.1
  refine measure_mono_null ?_ (measure_iUnion_null himg)
  rintro b ⟨hb, y, hy, hy0, s, l, hF, hT, hend⟩
  obtain ⟨-, hsp, s', l', hE⟩ := cutn_singularSoon hb
  have hspy : M.speed b = M.speed y := by rw [← hend]; exact cutn_speed_endState l _ _ _ hF
  rw [hspy] at hsp
  have hT' : r / M.speed y = totalTime s l := by rw [← hT, mul_div_cancel_right₀ _ hsp.ne']
  refine mem_iUnion.2 ⟨l.map Prod.fst, y, ⟨⟨hy, hy0, ?_⟩, ?_⟩, ?_⟩
  · rw [← hend] at hE
    exact cutn_append l _ _ _ hF _ _ hE
  · have h1 : DifferentiableAt ℝ (fun p : ℝ × (Conf ι ν × Conf ι ν) =>
        Sfam.run (l.map Prod.fst) p.1 p.2) (r / M.speed y, y) := by
      rw [hT']
      exact (Sfam.contDiffAt_run_joint l y.1 y.2 s hF).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun x : Conf ι ν × Conf ι ν => (r / M.speed x, x)) y :=
      ((contDiffAt_const.div (cutn_speed_smooth hsp).1 hsp.ne').differentiableAt (n := 1)
        (by simp)).prodMk differentiableAt_id
    exact DifferentiableAt.comp (g := fun p : ℝ × (Conf ι ν × Conf ι ν) =>
      Sfam.run (l.map Prod.fst) p.1 p.2) (f := fun x => (r / M.speed x, x)) y h1 h2
  · change Sfam.run (l.map Prod.fst) (r / M.speed y) y = b
    rw [hT', ← hend]
    exact Sfam.run_eq l y.1 y.2 s hF

end Cutn

alias backward_regular_null := Cutn.backward_regular_null
alias backward_transversal_null := Cutn.backward_transversal_null

end Model

end HardBallsBox
