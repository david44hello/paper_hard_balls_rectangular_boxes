-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.SlimBase
public import HardBallsBox.Proofs.FutureCover
public import HardBallsBox.Proofs.ExitUniform
public import HardBallsBox.Proofs.SingularSetSmall
public import HardBallsBox.Proofs.FocusingSlope
public import HardBallsBox.Proofs.SectionLift
public import HardBallsBox.Proofs.CutVolume
public import HardBallsBox.Proofs.SingularNull
public import HardBallsBox.Proofs.AvoidingNull
public import HardBallsBox.Proofs.SingularFamily
public import HardBallsBox.Proofs.RankFamily

/-!
# Leaves with a fixed final position near a state with a sufficient window

Let `Ψ_T` be the two-point coordinates for the horizon `T`. When every segment of the length `r` in a
direction `(p, -p)`, `‖p‖ ≤ 1`, has a lift under `Ψ_T` that starts at `y`, the end points of the lifts
form the graph of a smooth function `V` over the ball of radius `r` around the position of `y`. Its
derivative is `-A`, where `A` is the slope of the leaf. These slopes are bounded uniformly in `T` near
the given state, and so the graph stays near this state. Hence, when `y` has no leaf of the size `r`,
some lift ends too early, and the orbit of `y` comes near a singularity.

The volume of these states is `O(ε)`, and it is `o(ε)` near a closed set `F` when almost no state that
runs into a singularity soon has a past in `F`. The states of `F` with such a future run into a
singularity themselves, so they lie on countably many hypersurfaces with a positive quadratic form. If
`F` is null on these, then the later states form a null set as well, since the flow is differentiable
along regular words.

A state of an arbitrary speed `λ` is reduced to a state of speed `1` by the linear map
`(q, V) ↦ (q, V / λ)`, which carries the orbits to orbits with the times multiplied by `λ`.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Lvsm

open Rfam

/-! ### Null sets of Hausdorff measures -/

/-- The image of a null set under a map that is differentiable at each of its points is null for the
Hausdorff measure of the same dimension. -/
theorem lvsm_image_null {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [SecondCountableTopology E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [MeasurableSpace F] [BorelSpace F] {f : E → F} {A : Set E}
    (hf : ∀ x ∈ A, DifferentiableAt ℝ f x) {d : ℝ} (hd : 0 ≤ d) (hA : μH[d] A = 0) :
    μH[d] (f '' A) = 0 := by
  -- on the part with the constant `n` the map is locally Lipschitz
  let P : ℕ → Set E := fun n =>
    {x ∈ A | ∀ y, dist y x < 1 / ((n : ℝ) + 1) → dist (f y) (f x) ≤ n * dist y x}
  have hcov : f '' A ⊆ ⋃ n : ℕ, ⋃ k : ℕ,
      f '' (P n ∩ Metric.ball (TopologicalSpace.denseSeq E k) (1 / (2 * ((n : ℝ) + 1)))) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨C, hC⟩ := (hf x hx).isBigO_sub.bound
    obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 hC
    obtain ⟨n₁, hn₁⟩ := exists_nat_one_div_lt hρ
    obtain ⟨n₂, hn₂⟩ := exists_nat_ge C
    set n := max n₁ n₂
    have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((n₁ : ℝ) + 1) := by
      have : (n₁ : ℝ) ≤ n := by exact_mod_cast le_max_left _ _
      gcongr
    have h2 : C ≤ n := hn₂.trans (by exact_mod_cast le_max_right _ _)
    have hP : x ∈ P n := by
      refine ⟨hx, fun y hy => ?_⟩
      have h3 := hball (hy.trans (h1.trans_lt hn₁))
      rw [dist_eq_norm, dist_eq_norm]
      exact h3.trans (mul_le_mul_of_nonneg_right h2 (norm_nonneg _))
    obtain ⟨k, hk⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt x
      (show 0 < 1 / (2 * ((n : ℝ) + 1)) by positivity)
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨k, ⟨x, ⟨hP, hk⟩, rfl⟩⟩⟩
  refine measure_mono_null hcov (measure_iUnion_null fun n => measure_iUnion_null fun k => ?_)
  have hL : LipschitzOnWith (n : ℝ≥0) f
      (P n ∩ Metric.ball (TopologicalSpace.denseSeq E k) (1 / (2 * ((n : ℝ) + 1)))) := by
    refine LipschitzOnWith.of_dist_le_mul fun x hx y hy => ?_
    have h1 := Metric.mem_ball.1 hx.2
    have h2 := Metric.mem_ball.1 hy.2
    have h3 : 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) = 1 / ((n : ℝ) + 1) := by
      field_simp; norm_num
    have h4 : dist x y < 1 / ((n : ℝ) + 1) := by
      have := dist_triangle_right x y (TopologicalSpace.denseSeq E k)
      linarith
    simpa using hy.1.2 x h4
  have h0 : μH[d] (P n ∩ Metric.ball (TopologicalSpace.denseSeq E k) (1 / (2 * ((n : ℝ) + 1)))) = 0 :=
    measure_mono_null (inter_subset_left.trans (sep_subset _ _)) hA
  refine nonpos_iff_eq_zero.1 ((hL.hausdorffMeasure_image_le hd).trans ?_)
  rw [h0, mul_zero]

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Words that end in a singular hit -/

theorem lvsm_singularHit_congr {q q' V V' : Conf ι ν} (hq : SameRel M q q') (hV : SameRel M V V')
    (h : M.SingularHit q V) : M.SingularHit q' V' := by
  obtain ⟨⟨c, hc⟩, h2⟩ := h
  have hq' : SameRel M q' q := fun e => (hq e).symm
  refine ⟨⟨c, by rw [← hq.rel c]; exact hc⟩, fun ⟨c', h3, h4⟩ => h2 ⟨c', hq'.only h3, ?_⟩⟩
  rw [hq.rel c', hV c'.e]
  exact h4

/-- Whether a word ends in a singular hit depends only on relative positions and velocities. -/
theorem lvsm_endsSingular_congr (l : List (M.Contact × ℝ)) : ∀ (q V q' V' : Conf ι ν) (s : ℝ),
    SameRel M q q' → SameRel M V V' → EndsSingular q V s l → EndsSingular q' V' s l := by
  induction l with
  | nil =>
    rintro q V q' V' s hq hV ⟨hs, h1, h2⟩
    exact ⟨hs, fun u hu => (hq.flight hV u).ustrict (h1 u hu),
      lvsm_singularHit_congr (hq.flight hV s) hV h2⟩
  | cons a l ih =>
    rintro q V q' V' s hq hV ⟨hs, h1, h2, h3, h4⟩
    have hf := hq.flight hV s
    refine ⟨hs, fun u hu => (hq.flight hV u).ustrict (h1 u hu), hf.only h2, ?_,
      ih _ _ _ _ _ hf (hf.out hV a.1) h4⟩
    rw [← hf.rel a.1, ← hV a.1.e]
    exact h3

/-- A free flight before a word that ends in a singular hit. -/
theorem lvsm_prolong {q V : Conf ι ν} {s s' : ℝ} (hs : 0 < s)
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
theorem lvsm_append (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)),
      EndsSingular (endState q V s l).1 (endState q V s l).2 s' l' →
      ∃ (s'' : ℝ) (l'' : List (M.Contact × ℝ)), EndsSingular q V s'' l'' := by
  induction l with
  | nil =>
    rintro q V s ⟨hs, h1⟩ s' l' h
    exact ⟨_, _, lvsm_prolong hs h1 h⟩
  | cons a l ih =>
    rintro q V s ⟨hs, h1, h2, h3, h4⟩ s' l' h
    obtain ⟨s'', l'', h5⟩ := ih _ _ _ h4 s' l' h
    exact ⟨s, (a.1, s'') :: l'', hs, h1, h2, h3, h5⟩

/-- The change of the speed in a regular word. -/
theorem lvsm_follows_scale {μ : ℝ} (hμ : 0 < μ) (l : List (M.Contact × ℝ)) :
    ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
      Follows q (μ • V) (s / μ) (l.map fun a => (a.1, a.2 / μ)) ∧
        totalTime (s / μ) (l.map fun a => (a.1, a.2 / μ)) = totalTime s l / μ ∧
        (endState q (μ • V) (s / μ) (l.map fun a => (a.1, a.2 / μ))).1 = (endState q V s l).1 ∧
        wordOf q (μ • V) (s / μ) (l.map fun a => (a.1, a.2 / μ)) = wordOf q V s l := by
  have hfl : ∀ (V : Conf ι ν) (s : ℝ), (s / μ) • μ • V = s • V := fun V s => by
    rw [smul_smul, div_mul_cancel₀ _ hμ.ne']
  induction l with
  | nil =>
    rintro q V s ⟨h1, h2⟩
    refine ⟨⟨div_pos h1 hμ, fun u hu => ?_⟩, by simp [totalTime], ?_, rfl⟩
    · rw [smul_smul]
      exact h2 _ ⟨mul_pos hu.1 hμ, (le_div_iff₀ hμ).1 hu.2⟩
    · simp only [List.map_nil, endState, hfl]
  | cons a l ih =>
    rintro q V s ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨h6, h7, h8, h9⟩ := ih _ _ _ h5
    have hout : a.1.out (q + s • V) (μ • V) = μ • a.1.out (q + s • V) V := map_smul _ _ _
    refine ⟨⟨div_pos h1 hμ, fun u hu => ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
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
    · change (endState (q + (s / μ) • μ • V) (a.1.out (q + (s / μ) • μ • V) (μ • V)) (a.2 / μ)
        (l.map fun a => (a.1, a.2 / μ))).1 = _
      rw [hfl, hout]; exact h8
    · change (a.1.e, (2 * M.radius)⁻¹ • a.1.rel (q + (s / μ) • μ • V)) ::
        wordOf (q + (s / μ) • μ • V) (a.1.out (q + (s / μ) • μ • V) (μ • V)) (a.2 / μ)
          (l.map fun a => (a.1, a.2 / μ)) = _
      rw [hfl, hout, h9]; rfl

theorem lvsm_singularHit_smul {q V : Conf ι ν} {μ : ℝ} (hμ : 0 < μ) (h : M.SingularHit q V) :
    M.SingularHit q (μ • V) := by
  refine ⟨h.1, fun ⟨c, hc, hc'⟩ => h.2 ⟨c, hc, ?_⟩⟩
  rw [map_smul, real_inner_smul_right] at hc'
  exact neg_of_mul_neg_right hc' hμ.le

/-- The change of the speed in a word that ends in a singular hit. -/
theorem lvsm_ends_scale {μ : ℝ} (hμ : 0 < μ) (l : List (M.Contact × ℝ)) :
    ∀ (q V : Conf ι ν) (s : ℝ), EndsSingular q V s l →
      EndsSingular q (μ • V) (s / μ) (l.map fun a => (a.1, a.2 / μ)) := by
  have hfl : ∀ (V : Conf ι ν) (s : ℝ), (s / μ) • μ • V = s • V := fun V s => by
    rw [smul_smul, div_mul_cancel₀ _ hμ.ne']
  have hfree : ∀ (q V : Conf ι ν) (s : ℝ), (∀ u ∈ Ioo 0 s, M.UStrict (q + u • V)) →
      ∀ u ∈ Ioo 0 (s / μ), M.UStrict (q + u • μ • V) := by
    intro q V s h u hu
    rw [smul_smul]
    exact h _ ⟨mul_pos hu.1 hμ, (lt_div_iff₀ hμ).1 hu.2⟩
  induction l with
  | nil =>
    rintro q V s ⟨h1, h2, h3⟩
    refine ⟨div_pos h1 hμ, hfree q V s h2, ?_⟩
    rw [hfl]; exact lvsm_singularHit_smul hμ h3
  | cons a l ih =>
    rintro q V s ⟨h1, h2, h3, h4, h5⟩
    have h6 := ih _ _ _ h5
    have hout : a.1.out (q + s • V) (μ • V) = μ • a.1.out (q + s • V) V := map_smul _ _ _
    refine ⟨div_pos h1 hμ, hfree q V s h2, ?_, ?_, ?_⟩
    · change a.1.Only (q + (s / μ) • μ • V)
      rw [hfl]; exact h3
    · change inner ℝ (a.1.rel (q + (s / μ) • μ • V)) (a.1.e.relVel (μ • V)) < 0
      rw [hfl, map_smul, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hμ h4
    · change EndsSingular (q + (s / μ) • μ • V) (a.1.out (q + (s / μ) • μ • V) (μ • V)) (a.2 / μ)
        (l.map fun a => (a.1, a.2 / μ))
      rw [hfl, hout]; exact h6

/-! ### The velocity without the common drift -/

section Internal

variable [Nonempty ι]

variable (M) in
/-- The velocity without the common drift, as a linear map. -/
@[expose] noncomputable def lvsmInt : Conf ι ν →ₗ[ℝ] Conf ι ν where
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

theorem lvsmInt_apply (V : Conf ι ν) : lvsmInt M V = M.internalFun V := rfl

/-- A velocity without a common drift does not change. -/
theorem lvsmInt_of_mem {V : Conf ι ν} (hV : V ∈ M.velSpace) : lvsmInt M V = V := by
  funext i
  ext s
  by_cases hs : s ∈ M.box
  · simp [lvsmInt_apply, internalFun, hs]
  · have h1 : ∑ j, M.mass j * V j s = 0 := hV s hs
    simp [lvsmInt_apply, internalFun, hs, h1]

/-- The common drift moves no relative position. -/
theorem lvsm_sameRel (V : Conf ι ν) : SameRel M (lvsmInt M V) V := by
  intro e
  ext s
  rw [relVel_apply, relVel_apply]
  by_cases hs : s ∈ M.box
  · simp [lvsmInt_apply, internalFun, hs]
  · simp [lvsmInt_apply, internalFun, hs, e.parity s hs]

theorem lvsmInt_out (c : M.Contact) (q V : Conf ι ν) :
    lvsmInt M (c.out q V) = c.out q (lvsmInt M V) := by
  rw [c.out_eq, c.out_eq, map_sub, map_smul, lvsm_sameRel V c.e,
    lvsmInt_of_mem (normalSpace_le c.e (lift_mem c.e _))]

theorem lvsm_speed_eq (x : Conf ι ν × Conf ι ν) : M.speed x = M.massNorm (lvsmInt M x.2) := rfl

/-- The speed does not change along a regular word. -/
theorem lvsm_speed_endState (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → M.speed (endState q V s l) = M.speed (q, V) := by
  induction l with
  | nil => intro q V s _; rfl
  | cons a l ih =>
    rintro q V s ⟨_, _, h1, _, h2⟩
    rw [endState, ih _ _ _ h2, lvsm_speed_eq, lvsm_speed_eq]
    simp only
    rw [lvsmInt_out, massNorm, massNorm, mInner_out _ _ _ _ h1.1]

/-- The speed is smooth at the states that are not at rest. -/
theorem lvsm_speed_smooth {x : Conf ι ν × Conf ι ν} (hx : 0 < M.speed x) :
    ContDiffAt ℝ 1 M.speed x := by
  have hL : ContDiff ℝ 1 fun V : Conf ι ν => lvsmInt M V :=
    (LinearMap.toContinuousLinearMap (lvsmInt M)).contDiff
  have hq : ContDiff ℝ 1 fun V : Conf ι ν => M.massInner (lvsmInt M V) (lvsmInt M V) := by
    unfold massInner
    exact ContDiff.sum fun i _ => contDiff_const.mul
      ((contDiff_pi.1 hL i).inner ℝ (contDiff_pi.1 hL i))
  have h1 : ContDiffAt ℝ 1 (fun V : Conf ι ν => M.massNorm (lvsmInt M V)) x.2 := by
    refine ContDiffAt.sqrt hq.contDiffAt fun h => ?_
    rw [lvsm_speed_eq, massNorm, h, Real.sqrt_zero] at hx
    exact lt_irrefl _ hx
  exact ContDiffAt.comp (g := fun V : Conf ι ν => M.massNorm (lvsmInt M V)) (f := Prod.snd) x h1
    contDiffAt_snd

theorem lvsm_speed_smul {μ : ℝ} (hμ : 0 < μ) (x : Conf ι ν × Conf ι ν) :
    M.speed (x.1, μ • x.2) = μ * M.speed x := by
  rw [lvsm_speed_eq, lvsm_speed_eq]
  simp only
  rw [map_smul, Tran.massNorm_smul hμ]

/-- A state that has, up to the common drift, a singularity soon runs into a singularity. -/
theorem lvsm_singularSoon {b : Conf ι ν × Conf ι ν} {N : ℕ} {ℓ₀ ℓ₁ : ℝ}
    (h : M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁) :
    0 < M.speed b ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular b.1 b.2 s l := by
  obtain ⟨⟨h1, h2⟩, s, l, h3, -⟩ := h
  refine ⟨Tran.massNorm_pos fun h4 => h2 (Subtype.ext h4), s, l, ?_⟩
  exact lvsm_endsSingular_congr _ _ _ _ _ _ (fun _ => rfl) (lvsm_sameRel b.2) h3

/-- The states after a given path length, for the states of a null set, form a null set. -/
theorem lvsm_null_after {d : ℝ} (hd : 0 ≤ d) (r : ℝ) {Z : Set (Conf ι ν × Conf ι ν)}
    (hZ : μH[d] Z = 0) :
    μH[d] {b : Conf ι ν × Conf ι ν | 0 < M.speed b ∧ ∃ y ∈ Z, M.AfterPath r y b} = 0 := by
  have hC : Countable M.Contact := Sfam.countable_contact
  have himg : ∀ cs : List M.Contact, μH[d]
      ((fun x => Sfam.run cs (r / M.speed x) x) '' {y | y ∈ Z ∧
          DifferentiableAt ℝ (fun x => Sfam.run cs (r / M.speed x) x) y}) = 0 := by
    intro cs
    refine lvsm_image_null ?_ hd (measure_mono_null ?_ hZ)
    · exact fun y hy => hy.2
    · exact fun y hy => hy.1
  refine measure_mono_null ?_ (measure_iUnion_null himg)
  rintro b ⟨hsp, y, hy, s, l, hF, hT, hend⟩
  have hspy : M.speed b = M.speed y := by rw [← hend]; exact lvsm_speed_endState l _ _ _ hF
  rw [hspy] at hsp
  have hT' : r / M.speed y = totalTime s l := by rw [← hT, mul_div_cancel_right₀ _ hsp.ne']
  refine mem_iUnion.2 ⟨l.map Prod.fst, y, ⟨hy, ?_⟩, ?_⟩
  · have h1 : DifferentiableAt ℝ (fun p : ℝ × (Conf ι ν × Conf ι ν) =>
        Sfam.run (l.map Prod.fst) p.1 p.2) (r / M.speed y, y) := by
      rw [hT']
      exact (Sfam.contDiffAt_run_joint l y.1 y.2 s hF).differentiableAt (by simp)
    have h2 : DifferentiableAt ℝ (fun x : Conf ι ν × Conf ι ν => (r / M.speed x, x)) y :=
      ((contDiffAt_const.div (lvsm_speed_smooth hsp) hsp.ne').differentiableAt (n := 1)
        (by simp)).prodMk differentiableAt_id
    exact DifferentiableAt.comp (g := fun p : ℝ × (Conf ι ν × Conf ι ν) =>
      Sfam.run (l.map Prod.fst) p.1 p.2) (f := fun x => (r / M.speed x, x)) y h1 h2
  · change Sfam.run (l.map Prod.fst) (r / M.speed y) y = b
    rw [hT', ← hend]
    exact Sfam.run_eq l y.1 y.2 s hF

/-- A sufficient window does not depend on the speed. -/
theorem lvsm_hasWindow_scale {μ : ℝ} (hμ : 0 < μ) {x : Conf ι ν × Conf ι ν} (h : M.HasWindow x) :
    M.HasWindow (x.1, μ • x.2) := by
  have hneu : ∀ (w : M.Word) (V : Conf ι ν), Word.neutral w (μ • V) = Word.neutral w V := by
    intro w
    induction w with
    | nil => intro V; rfl
    | cons a w ih =>
      intro V
      rw [Word.neutral, Word.neutral, map_smul, map_smul, ih,
        Submodule.span_singleton_smul_eq (IsUnit.mk0 μ hμ.ne')]
  obtain ⟨s, l, hF, hn⟩ := h
  obtain ⟨h1, -, -, h2⟩ := lvsm_follows_scale hμ l _ _ _ hF
  refine ⟨_, _, h1, ?_⟩
  simp only
  rw [h2, hneu, hn, ← lvsmInt_apply, ← lvsmInt_apply, map_smul,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 μ hμ.ne')]

/-- A state with a sufficient window moves relative to the common drift. -/
theorem lvsm_speed_pos (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {x : Conf ι ν × Conf ι ν}
    (h : M.HasWindow x) : 0 < M.speed x := by
  by_contra hcon
  have h0 : lvsmInt M x.2 = 0 := by
    by_contra hne
    exact hcon (Tran.massNorm_pos hne)
  have hrel : ∀ e : M.Symbol, e.relVel x.2 = 0 := fun e => by
    rw [← lvsm_sameRel x.2 e, h0, map_zero]
  obtain ⟨s, l, hF, hn⟩ := h
  cases l with
  | nil =>
    rw [← lvsmInt_apply, h0, Submodule.span_zero_singleton] at hn
    obtain ⟨i, j, hij⟩ := Fintype.exists_pair_of_one_lt_card (by omega : 1 < Fintype.card ι)
    let e : M.Symbol := ⟨i, j, fun _ => 1, hij, fun _ _ => rfl⟩
    have h1 : e.gen ⟨0, hν⟩ ∈ Word.neutral (wordOf x.1 x.2 s ([] : List (M.Contact × ℝ))) x.2 :=
      gen_mem_velSpace e _
    rw [hn] at h1
    exact gen_ne_zero e _ ((Submodule.mem_bot ℝ).1 h1)
  | cons a l =>
    have h1 := hF.2.2.2.1
    rw [hrel, inner_zero_right] at h1
    exact lt_irrefl _ h1

end Internal

/-! ### Two-point coordinates and the speed -/

theorem lvsm_twoPoint_eq {x : Conf ι ν × Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows x.1 x.2 s l) :
    twoPoint M (totalTime s l) x = (x.1, (endState x.1 x.2 s l).1 - x.1) := by
  have hex : ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' ∧
    totalTime s' l' = totalTime s l := ⟨s, l, hF, rfl⟩
  unfold twoPoint
  rw [dite_eq_left hex]
  have key : ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' ∧
      totalTime s' l' = totalTime s l → s' = s ∧ l' = l := fun s' l' h =>
    h.1.stab_unique _ _ _ _ _ _ hF h.2
  have hval : ∀ (s' : ℝ) (h : ∃ l' : List (M.Contact × ℝ), Follows x.1 x.2 s' l' ∧
      totalTime s' l' = totalTime s l), (x.1, (endState x.1 x.2 s' h.choose).1 - x.1) =
        (x.1, (endState x.1 x.2 s l).1 - x.1) := by
    intro s' h
    obtain ⟨h1, h2⟩ := key _ _ h.choose_spec
    rw [h2, h1]
  exact hval _ hex.choose_spec

/-- The change of the speed in the two-point coordinates. -/
theorem lvsm_regularTo_scale {μ : ℝ} (hμ : 0 < μ) {T : ℝ} {x : Conf ι ν × Conf ι ν}
    (hx : x ∈ M.regularTo T) : (x.1, μ • x.2) ∈ M.regularTo (T / μ) ∧
      twoPoint M (T / μ) (x.1, μ • x.2) = twoPoint M T x := by
  obtain ⟨h0, s, l, hF, rfl⟩ := hx
  obtain ⟨h1, h2, h3, -⟩ := lvsm_follows_scale hμ l _ _ _ hF
  refine ⟨⟨h0, _, _, h1, h2⟩, ?_⟩
  rw [lvsm_twoPoint_eq hF, ← h2, lvsm_twoPoint_eq (x := (x.1, μ • x.2)) h1]
  simp only
  rw [h3]

/-- The change of the speed in a leaf. -/
theorem lvsm_goodLeaf_scale {μ : ℝ} (hμ : 0 < μ) {c C₀ T₀ : ℝ} {y : Conf ι ν × Conf ι ν} {r : ℝ}
    (h : M.GoodLeaf c C₀ T₀ (y.1, μ • y.2) r) :
    M.GoodLeaf (μ⁻¹ * c) (μ⁻¹ * C₀) (max 1 (μ * T₀)) y r := by
  have hμi : 0 < μ⁻¹ := inv_pos.2 hμ
  intro T hT hy
  have hT0 : 0 < T := lt_of_lt_of_le one_pos ((le_max_left _ _).trans hT)
  obtain ⟨hy1, hy2⟩ := lvsm_regularTo_scale hμ hy
  obtain ⟨V, hV, hV0, hVu⟩ := h (T / μ) ((le_div_iff₀ hμ).2 (by
    rw [mul_comm]; exact (le_max_right _ _).trans hT)) hy1
  refine ⟨fun u => μ⁻¹ • V u, hV.const_smul _, ?_, fun u hu => ?_⟩
  · simp only
    rw [show V y.1 = μ • y.2 from hV0, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  obtain ⟨h1, h2, A, h3, h4, h5, h6⟩ := hVu u hu
  obtain ⟨h7, h8⟩ := lvsm_regularTo_scale hμi h1
  have hTT : T / μ / μ⁻¹ = T := by field_simp
  rw [hTT] at h7 h8
  refine ⟨h7, ?_, μ⁻¹ • A, fun w => ?_, fun u' w => ?_, fun u' hu' => ?_, fun u' hu' => ?_⟩
  · rw [h8, h2, hy2]
  · have hd : DifferentiableAt ℝ V u :=
      (hV.contDiffAt (Metric.isOpen_ball.mem_nhds hu)).differentiableAt (by simp)
    rw [fderiv_fun_const_smul hd]
    change μ⁻¹ • fderiv ℝ V u w = -(μ⁻¹ • A w)
    rw [h3, smul_neg]
  · rw [LinearMap.smul_apply, LinearMap.smul_apply, mInner_smul_left, mInner_smul_right, h4]
  · have h9 : M.flatSpace (μ⁻¹ • V u) = M.flatSpace (V u) := by
      rw [flatSpace, flatSpace, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hμi.ne')]
    rw [h9] at hu'
    rw [LinearMap.smul_apply, h5 u' hu', smul_smul]
    congr 1
    field_simp
  · have h9 : M.flatSpace (μ⁻¹ • V u) = M.flatSpace (V u) := by
      rw [flatSpace, flatSpace, Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hμi.ne')]
    rw [h9] at hu'
    obtain ⟨h10, h11⟩ := h6 u' hu'
    rw [LinearMap.smul_apply, mInner_smul_left, mul_assoc, mul_assoc]
    exact ⟨mul_le_mul_of_nonneg_left h10 hμi.le, mul_le_mul_of_nonneg_left h11 hμi.le⟩

/-! ### The bound of the slopes -/

/-- The operators with the properties of the slopes are uniformly bounded. -/
theorem lvsm_slope_bound (M : Model ι ν) (C₀ : ℝ) : ∃ L : ℝ, 0 ≤ L ∧
    ∀ (E : Submodule ℝ (Conf ι ν)) (A : Conf ι ν →ₗ[ℝ] Conf ι ν) (α c : ℝ), 0 < α → α ≤ 1 → 0 < c →
      M.SlopeLike E A α c C₀ → ∀ w, ‖A w‖ ≤ L * ‖w‖ := by
  obtain ⟨C, hC, hCx⟩ := stab_norm_sq_le M
  set C₁ : ℝ := max C₀ 1 with hC₁
  have hC₁1 : 1 ≤ C₁ := le_max_right _ _
  set m : ℝ := ∑ i, M.mass i with hm
  have hm0 : 0 ≤ m := Finset.sum_nonneg fun i _ => (M.mass_pos i).le
  have hup : ∀ x : Conf ι ν, M.massInner x x ≤ m * ‖x‖ ^ 2 := by
    intro x
    rw [massInner, hm, Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (M.mass_pos i).le
    rw [real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_le_pi_norm x i) 2
  have hK : 0 ≤ C * (C₁ ^ 2 * m) := by positivity
  refine ⟨C * (C₁ ^ 2 * m) + 1, by linarith, ?_⟩
  rintro E A α c hα hα1 hc ⟨hsym, hflat, hpos⟩ w
  obtain ⟨b, hb, hbo⟩ := M.exists_decomp E w
  set u : Conf ι ν := w - b with hu
  have hwu : w = b + u := by rw [hu]; abel
  have hAu : ∀ x ∈ E, M.massInner (A u) x = 0 := by
    intro x hx
    rw [hsym, hflat x hx, mInner_smul_right, hbo x hx, mul_zero]
  -- the square of the norm of `A u`
  have hsq : M.massInner (A u) (A u) ≤ C₁ ^ 2 * M.massInner u u := by
    set k : Conf ι ν := C₁ • u - A u with hk
    have hko : ∀ x ∈ E, M.massInner k x = 0 := by
      intro x hx
      rw [hk, mInner_sub_left, mInner_smul_left, hbo x hx, hAu x hx, mul_zero, sub_zero]
    have h1 := (hpos k hko).1
    have h2 := (hpos u hbo).2
    have h3 := (hpos (A u) hAu).2
    have h4 := mul_nonneg hc.le (mInner_self_nonneg (M := M) k)
    have h5 : M.massInner (A k) k = C₁ ^ 2 * M.massInner (A u) u -
        2 * C₁ * M.massInner (A u) (A u) + M.massInner (A (A u)) (A u) := by
      rw [hk, map_sub, map_smul, mInner_sub_left, mInner_sub_right, mInner_sub_right,
        mInner_smul_left, mInner_smul_left, mInner_smul_right, mInner_smul_right, hsym (A u) u]
      ring
    have h6 := mInner_self_nonneg (M := M) u
    have h7 := mInner_self_nonneg (M := M) (A u)
    have h8 : C₀ ≤ C₁ := le_max_left _ _
    have h9 : C₁ ^ 2 * M.massInner (A u) u ≤ C₁ ^ 2 * (C₁ * M.massInner u u) :=
      mul_le_mul_of_nonneg_left (h2.trans (mul_le_mul_of_nonneg_right h8 h6)) (by positivity)
    have h10 : M.massInner (A (A u)) (A u) ≤ C₁ * M.massInner (A u) (A u) :=
      h3.trans (mul_le_mul_of_nonneg_right h8 h7)
    have h11 : C₁ * M.massInner (A u) (A u) ≤ C₁ * (C₁ ^ 2 * M.massInner u u) := by nlinarith
    exact le_of_mul_le_mul_left h11 (by linarith)
  have hbu : M.massInner b u = 0 := by rw [mInner_comm]; exact hbo b hb
  have hAw : M.massInner (A w) (A w) ≤ C₁ ^ 2 * M.massInner w w := by
    have h1 : A w = α • b + A u := by rw [hwu, map_add, hflat b hb]
    have h2 : M.massInner (A w) (A w) = α ^ 2 * M.massInner b b + M.massInner (A u) (A u) := by
      rw [h1, mInner_add_left, mInner_add_right, mInner_add_right, mInner_smul_left,
        mInner_smul_left, mInner_smul_right, mInner_smul_right, hAu b hb, mInner_comm b (A u),
        hAu b hb]
      ring
    have h3 : M.massInner w w = M.massInner b b + M.massInner u u := by
      conv_lhs => rw [hwu]
      rw [mInner_add_left, mInner_add_right, mInner_add_right, hbu, mInner_comm u b, hbu]
      ring
    have h4 : α ^ 2 ≤ C₁ ^ 2 := pow_le_pow_left₀ hα.le (hα1.trans hC₁1) 2
    have h5 := mul_le_mul_of_nonneg_right h4 (mInner_self_nonneg (M := M) b)
    rw [h2, h3, mul_add]
    linarith
  have h1 : ‖A w‖ ^ 2 ≤ C * (C₁ ^ 2 * m) * ‖w‖ ^ 2 := by
    calc ‖A w‖ ^ 2 ≤ C * M.massInner (A w) (A w) := hCx _
      _ ≤ C * (C₁ ^ 2 * (m * ‖w‖ ^ 2)) := mul_le_mul_of_nonneg_left
          (hAw.trans (mul_le_mul_of_nonneg_left (hup w) (by positivity))) hC.le
      _ = _ := by ring
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).1 ?_
  rw [mul_pow]
  refine h1.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  nlinarith

/-! ### The leaf of a state -/

/-- When all segments in the directions `(p, -p)`, `‖p‖ ≤ 1`, have lifts of the length `r` that start at
`y`, the end points form a leaf of the size `r`, as long as the slopes are bounded near `y`. -/
theorem lvsm_leaf [Nonempty ι] {x₀ : Conf ι ν × Conf ι ν} {ρ L c C₀ T : ℝ} (hT : 0 < T)
    (hL : 0 ≤ L) (hslope : ∀ x ∈ Metric.ball x₀ ρ, x ∈ M.regularTo T →
      ∃ A : Conf ι ν →ₗ[ℝ] Conf ι ν,
        (∀ w u, fderiv ℝ (twoPoint M T) x (w, u) = (w, -w) ↔ u = -A w) ∧
        M.SlopeLike (M.flatSpace x.2) A T⁻¹ c C₀ ∧ ∀ w, ‖A w‖ ≤ L * ‖w‖)
    {y : Conf ι ν × Conf ι ν} (hy : y ∈ Metric.ball x₀ (ρ / 2)) (hyT : y ∈ M.regularTo T) {r : ℝ}
    (hr : 0 < r) (hrρ : (L + 1) * r < ρ / 2) (hlift : ∀ p : Conf ι ν, ‖p‖ ≤ 1 →
      ∃ z, LiftsTo (twoPoint M T) (M.regularTo T) (p, -p) y z r) :
    ∃ V : Conf ι ν → Conf ι ν, ContDiffOn ℝ 2 V (Metric.ball y.1 r) ∧
      V y.1 = y.2 ∧ ∀ u ∈ Metric.ball y.1 r, (u, V u) ∈ M.regularTo T ∧
        twoPoint M T (u, V u) = (u, y.1 + (twoPoint M T y).2 - u) ∧
        ∃ A : Conf ι ν →ₗ[ℝ] Conf ι ν, (∀ w, fderiv ℝ V u w = -A w) ∧
          M.SlopeLike (M.flatSpace (V u)) A T⁻¹ c C₀ := by
  obtain ⟨hopen, hsm, hjac, -⟩ := twoPoint_props (M := M) hT
  have hΨ1 : ∀ x : Conf ι ν × Conf ι ν, (twoPoint M T x).1 = x.1 := fun x => rfl
  set D : Set (Conf ι ν) := Metric.ball y.1 r with hD
  have hDo : IsOpen D := Metric.isOpen_ball
  have hinv : ∀ x ∈ M.regularTo T, (fderiv ℝ (twoPoint M T) x).IsInvertible := by
    intro x hx
    obtain ⟨h1, h2⟩ := hjac x hx
    have h3 : (fderiv ℝ (twoPoint M T) x).det ≠ 0 := by
      intro h; rw [h, abs_zero] at h2; exact h1.ne h2
    exact ⟨_, ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ h3⟩
  set ℓ : Conf ι ν → Conf ι ν × Conf ι ν := fun u => (u, y.1 + (twoPoint M T y).2 - u) with hℓ
  have hℓs : ContDiff ℝ 2 ℓ := contDiff_id.prodMk (contDiff_const.sub contDiff_id)
  have h0 : twoPoint M T y = ℓ y.1 := Prod.ext (hΨ1 y) (by simp [hℓ])
  obtain ⟨σ, hσ, hσ0, hσu, -⟩ := exists_section_of_lifts (n := 2) one_le_two hopen hsm hinv hℓs hDo
    (Metric.mem_ball_self hr) ((convex_ball y.1 r).starConvex (Metric.mem_ball_self hr)) hyT h0 (by
      intro u hu
      have hp : ‖r⁻¹ • (u - y.1)‖ ≤ 1 := by
        rw [norm_smul, norm_inv, Real.norm_of_nonneg hr.le, ← div_eq_inv_mul, div_le_one hr]
        exact (mem_ball_iff_norm.1 hu).le
      obtain ⟨z, c, hc, hc0, -, hcs⟩ := hlift _ hp
      have hmaps : MapsTo (fun s : ℝ => r * s) (Icc 0 1) (Icc 0 r) := fun s hs =>
        ⟨mul_nonneg hr.le hs.1, by simpa using mul_le_mul_of_nonneg_left hs.2 hr.le⟩
      refine ⟨fun s => c (r * s), hc.comp (by fun_prop) hmaps, by simpa using hc0, fun s hs => ?_⟩
      obtain ⟨h1, h2⟩ := hcs _ (hmaps hs)
      refine ⟨h1, h2.trans ?_⟩
      have h3 : (r * s) • r⁻¹ • (u - y.1) = s • (u - y.1) := by
        rw [smul_smul]; congr 1; field_simp
      rw [h0, hℓ, Prod.smul_mk, Prod.mk_add_mk, smul_neg, h3]
      refine Prod.ext rfl ?_
      simp only
      abel)
  have hσ1 : ∀ u ∈ D, (σ u).1 = u := fun u hu => by
    rw [← hΨ1 (σ u), (hσu u hu).2]
  set V : Conf ι ν → Conf ι ν := fun u => (σ u).2 with hV
  have hσV : ∀ u ∈ D, σ u = (u, V u) := fun u hu => Prod.ext (hσ1 u hu) rfl
  have hV0 : V y.1 = y.2 := by rw [hV]; simp only [hσ0]
  have hVs : ContDiffOn ℝ 2 V D := hσ.snd
  have hVd : ∀ u ∈ D, HasFDerivAt V (fderiv ℝ V u) u := fun u hu =>
    ((hVs.contDiffAt (hDo.mem_nhds hu)).differentiableAt (by simp)).hasFDerivAt
  -- the derivative of the section
  have hder : ∀ u ∈ D, (u, V u) ∈ Metric.ball x₀ ρ → ∃ A : Conf ι ν →ₗ[ℝ] Conf ι ν,
      (∀ w, fderiv ℝ V u w = -A w) ∧ M.SlopeLike (M.flatSpace (V u)) A T⁻¹ c C₀ ∧
        ∀ w, ‖A w‖ ≤ L * ‖w‖ := by
    intro u hu hball
    have hreg : (u, V u) ∈ M.regularTo T := by rw [← hσV u hu]; exact (hσu u hu).1
    obtain ⟨A, hA, hA2, hA3⟩ := hslope _ hball hreg
    refine ⟨A, fun w => (hA w _).1 ?_, hA2, hA3⟩
    have h1 : HasFDerivAt (fun u => (u, V u))
        ((ContinuousLinearMap.id ℝ (Conf ι ν)).prod (fderiv ℝ V u)) u :=
      (hasFDerivAt_id u).prodMk (hVd u hu)
    have h2 : HasFDerivAt (twoPoint M T) (fderiv ℝ (twoPoint M T) (u, V u)) (u, V u) :=
      ((hsm.contDiffAt (hopen.mem_nhds hreg)).differentiableAt (by simp)).hasFDerivAt
    have h3 := HasFDerivAt.comp (g := twoPoint M T) (f := fun u => (u, V u)) u h2 h1
    have h4 : HasFDerivAt ℓ ((ContinuousLinearMap.id ℝ (Conf ι ν)).prod
        (-ContinuousLinearMap.id ℝ (Conf ι ν))) u :=
      (hasFDerivAt_id u).prodMk ((hasFDerivAt_id u).const_sub _)
    have h5 : (twoPoint M T ∘ fun u => (u, V u)) =ᶠ[𝓝 u] ℓ := by
      filter_upwards [hDo.mem_nhds hu] with u' hu'
      change twoPoint M T (u', V u') = ℓ u'
      rw [← hσV u' hu']; exact (hσu u' hu').2
    exact congrArg (fun G : Conf ι ν →L[ℝ] Conf ι ν × Conf ι ν => G w)
      (h3.unique (h4.congr_of_eventuallyEq h5))
  -- the graph stays near `x₀`
  have hnear : ∀ u ∈ D, ‖V u - y.2‖ ≤ (L + 1) * r → (u, V u) ∈ Metric.ball x₀ ρ := by
    intro u hu h
    have h1 : dist (u, V u) y < ρ / 2 := by
      refine lt_of_le_of_lt (max_le ?_ ?_) hrρ
      · exact (Metric.mem_ball.1 hu).le.trans (by nlinarith)
      · rw [dist_eq_norm]; exact h
    have h2 := dist_triangle (u, V u) y x₀
    have h3 := Metric.mem_ball.1 hy
    exact Metric.mem_ball.2 (by linarith)
  have hstay : ∀ u ∈ D, (u, V u) ∈ Metric.ball x₀ ρ := by
    intro u hu
    have hγ : ∀ s ∈ Icc (0 : ℝ) 1, y.1 + s • (u - y.1) ∈ D := fun s hs =>
      (convex_ball y.1 r).add_smul_sub_mem (Metric.mem_ball_self hr) hu hs
    have hγd : ∀ s : ℝ, HasDerivAt (fun s : ℝ => y.1 + s • (u - y.1)) (u - y.1) s := fun s => by
      simpa using ((hasDerivAt_id s).smul_const (u - y.1)).const_add y.1
    have hfd : ∀ s ∈ Icc (0 : ℝ) 1, HasDerivAt (fun s : ℝ => V (y.1 + s • (u - y.1)) - y.2)
        (fderiv ℝ V (y.1 + s • (u - y.1)) (u - y.1)) s := by
      intro s hs
      have h1 : HasDerivAt (fun s : ℝ => V (y.1 + s • (u - y.1))) _ s :=
        HasFDerivAt.comp_hasDerivAt (l := V) (f := fun s : ℝ => y.1 + s • (u - y.1)) s
          (hVd _ (hγ s hs)) (hγd s)
      exact h1.sub_const y.2
    have hur : ‖u - y.1‖ < r := mem_ball_iff_norm.1 hu
    have hLr : 0 ≤ (L + 1) * r := by positivity
    have key := image_norm_le_of_norm_deriv_right_lt_deriv_boundary (a := (0 : ℝ)) (b := 1)
      (f := fun s : ℝ => V (y.1 + s • (u - y.1)) - y.2)
      (f' := fun s => fderiv ℝ V (y.1 + s • (u - y.1)) (u - y.1))
      (B := fun s => (L + 1) * r * s) (B' := fun _ => (L + 1) * r)
      (fun s hs => (hfd s hs).continuousAt.continuousWithinAt)
      (fun s hs => (hfd s ⟨hs.1, hs.2.le⟩).hasDerivWithinAt)
      (by simp [hV0]) (fun s => by simpa using (hasDerivAt_id s).const_mul ((L + 1) * r))
      (fun s hs h => by
        have hs' : s ∈ Icc (0 : ℝ) 1 := ⟨hs.1, hs.2.le⟩
        obtain ⟨A, h1, -, h2⟩ := hder _ (hγ s hs') (hnear _ (hγ s hs') (by
          rw [h]; simpa using mul_le_mul_of_nonneg_left hs'.2 hLr))
        rw [h1, norm_neg]
        calc ‖A (u - y.1)‖ ≤ L * ‖u - y.1‖ := h2 _
          _ ≤ L * r := mul_le_mul_of_nonneg_left hur.le hL
          _ < (L + 1) * r := by linarith)
    have h1 := key (right_mem_Icc.2 zero_le_one)
    refine hnear u hu ?_
    simpa using h1
  refine ⟨V, hVs, hV0, fun u hu => ⟨?_, ?_, ?_⟩⟩
  · rw [← hσV u hu]; exact (hσu u hu).1
  · rw [← hσV u hu]; exact (hσu u hu).2
  · obtain ⟨A, h1, h2, -⟩ := hder u hu (hstay u hu)
    exact ⟨A, h1, h2⟩

/-- Near a state of speed `1` with a sufficient window the orbit of every state without a leaf of the
size `r` comes near a singularity. -/
theorem lvsm_unit [Nonempty ι] (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {N₀ : ℕ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) {x₀ : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x₀.1) (hE : M.speed x₀ = 1) (hw : M.HasWindow x₀) :
    ∃ c > (0 : ℝ), ∃ C₀ T₀ : ℝ, ∃ U : Set M.UPhase, IsOpen U ∧ M.toPhase (M.restState x₀) ∈ U ∧
      ∃ θ ∈ Ioo (0 : ℝ) 1, ∃ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ N : ℕ, ∃ ℓ₀ > (0 : ℝ), ∃ ℓ₁ : ℝ,
        ∃ ρ > (0 : ℝ), ∀ y ∈ Metric.ball x₀ ρ, ∀ r ∈ Ioo 0 ρ, ¬ M.GoodLeaf c C₀ T₀ y r →
          NearSingular U h θ C N ℓ₀ ℓ₁ r y := by
  obtain ⟨U, hU, hxU, θ, hθ, h, hh, C, hC, N, ℓ₀, hℓ₀, ℓ₁, ρ₁, hρ₁, hexit⟩ :=
    exit_near_singular_uniform hν hN hε₀ hcoll hx hE hw
  obtain ⟨ρ₂, hρ₂, c, hc, C₀, T₀, hT₀, hslope⟩ :=
    focusing_slope (one_le_two.trans hν) hN hx hw
  obtain ⟨L, hL, hLb⟩ := lvsm_slope_bound M C₀
  have hρ₃ : 0 < ρ₂ / 2 / (L + 1) := by positivity
  refine ⟨c, hc, C₀, T₀, U, hU, hxU, θ, hθ, h, hh, C, hC, N, ℓ₀, hℓ₀, ℓ₁,
    min ρ₁ (min (ρ₂ / 2) (ρ₂ / 2 / (L + 1))), lt_min hρ₁ (lt_min (by positivity) hρ₃), ?_⟩
  intro y hy r hr hbad
  by_contra hns
  refine hbad fun T hT hyT => ?_
  have hT1 : 1 ≤ T := le_trans hT₀ hT
  have hT0 : 0 < T := by linarith
  have hrρ : (L + 1) * r < ρ₂ / 2 := by
    have := hr.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))
    rw [lt_div_iff₀ (by linarith)] at this
    linarith
  refine lvsm_leaf hT0 hL (fun x hxb hxT => ?_)
    (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _)) hy) hyT hr.1 hrρ
    (fun p hp => ?_)
  · obtain ⟨A, h1, h2⟩ := hslope T hT x hxb hxT
    exact ⟨A, h1, h2, hLb _ A T⁻¹ c (inv_pos.2 hT0) (inv_le_one_of_one_le₀ hT1) hc h2⟩
  · by_contra hno
    exact hns (hexit T hT1 y (Metric.ball_subset_ball (min_le_left _ _) hy) hyT p hp r
      ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩ hno)

/-! ### The main statement -/

variable (ι ν) in
/-- The multiplication of the velocity by a nonzero number, as a linear equivalence. -/
theorem lvsm_exists_scaling {μ : ℝ} (hμ : μ ≠ 0) :
    ∃ S : (Conf ι ν × Conf ι ν) ≃L[ℝ] (Conf ι ν × Conf ι ν), ∀ x, S x = (x.1, μ • x.2) :=
  ⟨(ContinuousLinearEquiv.refl ℝ (Conf ι ν)).prodCongr
    (ContinuousLinearEquiv.smulLeft (Units.mk0 μ hμ)), fun _ => rfl⟩

/-- Near a state with a sufficient window there are leaves of the size `K ε` through all states outside a
set of volume `O(ε)`, and of volume `o(ε)` near the closed sets that are null on countably many
hypersurfaces with a positive quadratic form. -/
theorem leaves_small (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs)
    (hs : M.Settled) {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1) (hw : M.HasWindow x₀) :
    ∃ c > (0 : ℝ), ∃ C₀ : ℝ, ∃ T₀ ≥ (1 : ℝ), ∃ H : ℕ → Set (Conf ι ν × Conf ι ν),
      (∀ i, M.IsPosHypersurface (H i)) ∧ ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Ioc 0 ρ₀, ∀ K > (0 : ℝ),
        SmallNear (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (Metric.ball x₀ ρ)
          (fun ε => {y | ¬ M.GoodLeaf c C₀ T₀ y (K * ε)}) H := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨N₀, ε₀, hε₀, hcoll⟩ := hs.collision
  have hdim : (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
    have h1 : 0 < Module.finrank ℝ (Conf ι ν × Conf ι ν) := by
      have h2 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
        rw [Module.finrank_pi_fintype]; simp
      rw [Module.finrank_prod, h2]
      have : 0 < Fintype.card ι * ν := Nat.mul_pos (by omega) (by omega)
      omega
    have h3 : (1 : ℝ) ≤ Module.finrank ℝ (Conf ι ν × Conf ι ν) := by exact_mod_cast h1
    linarith
  -- the normalization of the speed
  have hsp : 0 < M.speed x₀ := lvsm_speed_pos (one_le_two.trans hν) hN hw
  set μ : ℝ := (M.speed x₀)⁻¹ with hμdef
  have hμ : 0 < μ := inv_pos.2 hsp
  have hμi : 0 < μ⁻¹ := inv_pos.2 hμ
  obtain ⟨S, hS⟩ := lvsm_exists_scaling ι ν hμ.ne'
  have hx₁ : M.UStrict (S x₀).1 := by rw [hS]; exact hx
  have hE₁ : M.speed (S x₀) = 1 := by
    rw [hS, lvsm_speed_smul hμ, hμdef, inv_mul_cancel₀ hsp.ne']
  have hw₁ : M.HasWindow (S x₀) := by rw [hS]; exact lvsm_hasWindow_scale hμ hw
  obtain ⟨c, hc, C₀, T₀, U, hU, hxU, θ, hθ, h, hh, C, hC, N, ℓ₀, hℓ₀, ℓ₁, ρ₁, hρ₁, hunit⟩ :=
    lvsm_unit hν hN hε₀ hcoll hx₁ hE₁ hw₁
  obtain ⟨ρ₂, hρ₂, hsmall⟩ :=
    singular_set_small hν hN hin hs hx₁ hE₁ hU hxU hθ hh N (ℓ₁ := ℓ₁) hℓ₀
  obtain ⟨H, hH, hcov⟩ := futureSingular_cover M
  set ρ₃ : ℝ := min ρ₁ ρ₂ with hρ₃def
  have hρ₃ : 0 < ρ₃ := lt_min hρ₁ hρ₂
  -- a ball that is carried to the ball around the normalized state
  have hnear : ∀ᶠ y in 𝓝 x₀, S y ∈ Metric.ball (S x₀) ρ₃ ∧ M.UStrict y.1 :=
    (S.continuous.continuousAt.eventually (Metric.ball_mem_nhds _ hρ₃)).and
      (continuous_fst.continuousAt.eventually ((Brid.isOpen_uStrict M).mem_nhds hx))
  obtain ⟨ρ₄, hρ₄, hball⟩ := Metric.eventually_nhds_iff_ball.1 hnear
  refine ⟨μ⁻¹ * c, mul_pos hμi hc, μ⁻¹ * C₀, max 1 (μ * T₀), le_max_left _ _, H, hH, ρ₄ / 2,
    half_pos hρ₄, fun ρ hρ K hK => ?_⟩
  have hρρ : ρ < ρ₄ := by linarith [hρ.2]
  have hcb : ∀ y ∈ Metric.closedBall x₀ ρ, S y ∈ Metric.ball (S x₀) ρ₃ ∧ M.UStrict y.1 :=
    fun y hy => hball y (Metric.closedBall_subset_ball hρρ hy)
  obtain ⟨⟨K₀, hK₀⟩, hF₀⟩ := hsmall ρ₃ ⟨hρ₃, min_le_right _ _⟩ (C * K) (mul_pos hC hK)
  -- the states without a leaf come near a singularity
  have hbad : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ y ∈ Metric.ball x₀ ρ,
      ¬ M.GoodLeaf (μ⁻¹ * c) (μ⁻¹ * C₀) (max 1 (μ * T₀)) y (K * ε) →
        NearSingular U h θ (C * K) N ℓ₀ ℓ₁ ε (S y) := by
    have h1 : ∀ᶠ ε : ℝ in 𝓝[>] 0, ε ∈ Ioo 0 (ρ₁ / K) := Ioo_mem_nhdsGT (div_pos hρ₁ hK)
    filter_upwards [h1] with ε hε y hy hno
    have h2 : K * ε ∈ Ioo 0 ρ₁ := ⟨mul_pos hK hε.1, by
      have := (lt_div_iff₀ hK).1 hε.2
      linarith⟩
    obtain ⟨k, hk, z, hz, b, hb, hd⟩ := hunit (S y)
      (Metric.ball_subset_ball (min_le_left _ _) (hcb y (Metric.ball_subset_closedBall hy)).1) _ h2
      fun hgood => hno (lvsm_goodLeaf_scale hμ (by rw [← hS]; exact hgood))
    exact ⟨k, hk, z, hz, b, hb, by rw [mul_assoc C K ε]; exact hd⟩
  -- the change of the volume
  set d : ℝ := |LinearMap.det (S.symm : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν))| with hd
  have hd0 : 0 ≤ d := abs_nonneg _
  have hvol : ∀ A : Set (Conf ι ν × Conf ι ν), ∀ t : ℝ,
      (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) A ≤ ENNReal.ofReal t →
      (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (S ⁻¹' A) ≤ ENNReal.ofReal (d * t) := by
    intro A t hA
    rw [Measure.addHaar_preimage_continuousLinearEquiv, ENNReal.ofReal_mul hd0]
    gcongr
  refine ⟨⟨d * K₀, ?_⟩, fun F hFc hFa hFn δ hδ => ?_⟩
  · filter_upwards [hK₀, hbad] with ε h1 h2
    rw [mul_assoc]
    refine (measure_mono ?_).trans (hvol _ _ h1)
    rintro y ⟨hy, hy'⟩
    exact ⟨(hcb y (Metric.ball_subset_closedBall hy)).1, h2 y hy hy'⟩
  · -- the closed sets near the normalized state
    set F' : ℕ → Set (Conf ι ν × Conf ι ν) := fun j => S '' (F j ∩ Metric.closedBall x₀ ρ) with hF'
    have hFc' : ∀ j, IsClosed (F' j) := fun j =>
      S.toHomeomorph.isClosedMap _ ((hFc j).inter Metric.isClosed_closedBall)
    have hFa' : Antitone F' := fun i j hij => image_mono (inter_subset_inter_left _ (hFa hij))
    rw [closure_ball x₀ hρ.1.ne'] at hFn
    have hZ : μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
        (S '' ⋃ i, {y ∈ H i ∩ Metric.closedBall x₀ ρ | ∀ j, y ∈ F j}) = 0 :=
      lvsm_image_null (fun x _ => S.differentiableAt) hdim (measure_iUnion_null hFn)
    obtain ⟨j, hj⟩ := hF₀ F' hFc' hFa' (fun k hk => by
      refine measure_mono_null ?_ (lvsm_null_after (M := M) hdim (k * h) hZ)
      rintro b ⟨hb, y, -, hyF, hyb⟩
      obtain ⟨hbs, s', l', hE⟩ := lvsm_singularSoon hb
      refine ⟨hbs, y, ⟨S.symm y, ?_, S.apply_symm_apply y⟩, hyb⟩
      have hyF' : ∀ j, S.symm y ∈ F j ∩ Metric.closedBall x₀ ρ := by
        intro j
        obtain ⟨z, hz, rfl⟩ := hyF j
        rw [S.symm_apply_apply]; exact hz
      obtain ⟨s, l, hF, -, hend⟩ := hyb
      rw [← hend] at hE
      obtain ⟨s'', l'', hE'⟩ := lvsm_append l _ _ _ hF _ _ hE
      have hy1 : S.symm y = (y.1, μ⁻¹ • y.2) := by
        rw [S.symm_apply_eq, hS]
        exact Prod.ext rfl (by simp only; rw [smul_smul, mul_inv_cancel₀ hμ.ne', one_smul])
      obtain ⟨i, hi⟩ := hcov (S.symm y) (hcb _ (hyF' 0).2).2
        ⟨_, _, by rw [hy1]; exact lvsm_ends_scale hμi l'' _ _ _ hE'⟩
      exact mem_iUnion.2 ⟨i, ⟨hi, (hyF' 0).2⟩, fun j => (hyF' j).1⟩) (δ / (d + 1)) (by positivity)
    refine ⟨j, ?_⟩
    filter_upwards [hj, hbad, self_mem_nhdsWithin] with ε h1 h2 hε
    have hε0 : 0 < ε := hε
    have h3 : d * (δ / (d + 1) * ε) ≤ δ * ε := by
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ hε0.le
      rw [mul_div_assoc', div_le_iff₀ (by linarith)]
      nlinarith
    refine le_trans ?_ (ENNReal.ofReal_le_ofReal h3)
    refine (measure_mono ?_).trans (hvol _ _ h1)
    rintro y ⟨⟨hy, hyF⟩, hy'⟩
    have hyc := Metric.ball_subset_closedBall hy
    exact ⟨(hcb y hyc).1, mem_image_of_mem S ⟨hyF, hyc⟩, h2 y hy hy'⟩

end Lvsm

alias leaves_small := Lvsm.leaves_small

end Model

end HardBallsBox
