-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.LeafDefs
public import HardBallsBox.Proofs.NormalCurve
public import HardBallsBox.Proofs.TwoPoint

/-!
# A closed set with trivial slices does not separate

Let two disjoint open sets cover a product box outside a closed null set `S` with trivial slices. The
velocities of the states in these two open sets form two disjoint open sets. Their closures cover the
velocities of the box, so the closures meet, and at a common velocity all states of the box lie in `S`.
A normal of this common part is a flat vector: otherwise some state near the common part, on the side
of one of the two open sets, arrives along the word with the final velocity unchanged, and the trivial
slices at the end of the word show that near the common part only one of the open sets is present. So
the common part contains the curves of the rotations that are orthogonal to the flat vectors, and
this contradicts the assumption that these rotations lead out of `S`.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology Metric
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Trivial slices and null sets in terms of open sets -/

/-- Two disjoint open sets that cover a product box outside `S` do not both meet the slice of one
velocity. -/
theorem nsep_slice {S : Set (Conf ι ν × Conf ι ν)} {x₀ : Conf ι ν × Conf ι ν} {ρ : ℝ}
    (h : SlicesTrivial S x₀ ρ) {Q B : Set (Conf ι ν)} (hQ : IsOpen Q) (hQc : Convex ℝ Q)
    (hB : IsOpen B) (hQB : Q ×ˢ B ⊆ ball x₀ ρ) {A A' : Set (Conf ι ν × Conf ι ν)} (hA : IsOpen A)
    (hA' : IsOpen A') (hd : Disjoint A A') (hc : (Q ×ˢ B) \ S ⊆ A ∪ A') {q q' v : Conf ι ν}
    (hq : q ∈ Q) (hq' : q' ∈ Q) (hv : v ∈ B) (h1 : (q, v) ∈ A) (h2 : (q', v) ∈ A') : False := by
  have hl : ∀ p : Conf ι ν, Continuous fun u : Conf ι ν => (p, u) := fun p => by fun_prop
  have hr : ∀ u : Conf ι ν, Continuous fun p : Conf ι ν => (p, u) := fun u => by fun_prop
  have hN : IsOpen (B ∩ ((fun u => (q, u)) ⁻¹' A ∩ (fun u => (q', u)) ⁻¹' A')) :=
    hB.inter ((hA.preimage (hl q)).inter (hA'.preimage (hl q')))
  obtain ⟨u, ⟨huB, hu1, hu2⟩, hu⟩ := (Measure.dense_of_ae
    (h Q B hQ hQc hB hQB A A' hA hA' hd hc)).inter_open_nonempty _ hN ⟨v, hv, h1, h2⟩
  rcases hu huB with h3 | h3
  · obtain ⟨p, ⟨hpQ, hp⟩, hp'⟩ := (Measure.dense_of_ae h3).inter_open_nonempty
      (Q ∩ (fun p => (p, u)) ⁻¹' A') (hQ.inter (hA'.preimage (hr u))) ⟨q', hq', hu2⟩
    exact disjoint_left.1 hd (hp' hpQ) hp
  · obtain ⟨p, ⟨hpQ, hp⟩, hp'⟩ := (Measure.dense_of_ae h3).inter_open_nonempty
      (Q ∩ (fun p => (p, u)) ⁻¹' A) (hQ.inter (hA.preimage (hr u))) ⟨q, hq, hu1⟩
    exact disjoint_left.1 hd hp (hp' hpQ)

/-- A nonempty open set of states is not contained in a set that is null near these states. -/
theorem nsep_exists_notMem {S O D : Set (Conf ι ν × Conf ι ν)}
    (hnull : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (D ∩ S) = 0) (hO : IsOpen O)
    (hOD : O ⊆ D) (hne : O.Nonempty) : ∃ p ∈ O, p ∉ S := by
  obtain ⟨p, hp, hp'⟩ := (Measure.dense_of_ae
    (measure_eq_zero_iff_ae_notMem.1 hnull)).inter_open_nonempty O hO hne
  exact ⟨p, hp, fun h => hp' ⟨hOD hp, h⟩⟩

/-! ### Mass balls -/

/-- The mass norm controls the norm of a configuration. -/
theorem nsep_norm (M : Model ι ν) : ∃ C > 0, ∀ x : Conf ι ν, ‖x‖ ≤ C * M.massNorm x := by
  refine ⟨‖M.massIso.symm.toContinuousLinearMap‖ + 1, by positivity, fun x => ?_⟩
  have h := M.massIso.symm.toContinuousLinearMap.le_opNorm (M.massIso x)
  rw [← Rate.rate_massNorm_eq] at h
  have h' : M.massIso.symm.toContinuousLinearMap (M.massIso x) = x :=
    M.massIso.symm_apply_apply x
  rw [h'] at h
  nlinarith [Rate.rate_massNorm_nonneg (M := M) x]

theorem nsep_convex_massBall (c : Conf ι ν) (r : ℝ) : Convex ℝ {u | M.massNorm (u - c) < r} := by
  intro x hx y hy a b ha hb hab
  rw [mem_ofPred_eq] at hx hy ⊢
  have h1 : a • x + b • y - c = a • (x - c) + b • (y - c) := by
    have : c = (a + b) • c := by rw [hab, one_smul]
    nth_rewrite 1 [this]
    module
  rw [h1]
  refine (Rate.rate_massNorm_add_le _ _).trans_lt ?_
  rw [Rate.rate_massNorm_smul, Rate.rate_massNorm_smul, abs_of_nonneg ha, abs_of_nonneg hb]
  rcases ha.eq_or_lt with h | h
  · have : b = 1 := by linarith
    subst h; subst this; simpa using hy
  · calc a * M.massNorm (x - c) + b * M.massNorm (y - c) < a * r + b * r :=
        add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left hx h) (mul_le_mul_of_nonneg_left hy.le hb)
      _ = r := by rw [← add_mul, hab, one_mul]

theorem nsep_isOpen_massBall (c : Conf ι ν) (r : ℝ) : IsOpen {u | M.massNorm (u - c) < r} :=
  isOpen_lt (Rate.rate_continuous_massNorm.comp (continuous_id.sub continuous_const))
    continuous_const

/-- A curve that starts at `V` with a velocity whose product with `w` is positive enters the mass ball
around `V + w` whose sphere contains `V`. -/
theorem nsep_eventually_mem {c : ℝ → Conf ι ν} {V w d : Conf ι ν} (hc : HasDerivAt c d 0)
    (h0 : c 0 = V) (hpos : 0 < M.massInner w d) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), M.massNorm (c t - (V + w)) < M.massNorm w := by
  have hT : Tendsto (fun t => t⁻¹ • (c t - V)) (𝓝[>] 0) (𝓝 d) := by
    have h := hc.tendsto_slope_zero_right
    simpa only [zero_add, h0] using h
  have hcont : Continuous fun a : ℝ × Conf ι ν =>
      2 * M.massInner w a.2 - a.1 * M.massInner a.2 a.2 := by
    unfold massInner
    fun_prop
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have hF := (hcont.tendsto ((0 : ℝ), d)).comp (ht.prodMk_nhds hT)
  have hlim : 0 < 2 * M.massInner w ((0 : ℝ), d).2 -
      ((0 : ℝ), d).1 * M.massInner ((0 : ℝ), d).2 ((0 : ℝ), d).2 := by
    simpa using hpos
  filter_upwards [hF.eventually (lt_mem_nhds hlim), self_mem_nhdsWithin] with t h1 h2
  have h3 : (0 : ℝ) < t := h2
  simp only [Function.comp] at h1
  obtain ⟨e, he⟩ : ∃ e, e = t⁻¹ • (c t - V) := ⟨_, rfl⟩
  rw [← he] at h1
  have h4 : c t - (V + w) = t • e - w := by
    rw [he, smul_smul, mul_inv_cancel₀ h3.ne', one_smul]
    abel
  rw [h4]
  refine Real.sqrt_lt_sqrt (mInner_self_nonneg _) ?_
  simp only [mInner_sub_left, mInner_sub_right, mInner_smul_left, mInner_smul_right]
  rw [mInner_comm e w]
  nlinarith [mul_pos h3 h1]

/-! ### Directions with a fixed final velocity -/

/-- The common drift is orthogonal to the velocities with zero total momentum. -/
theorem nsep_inner_internal (w : Conf ι ν) {p : Conf ι ν} (hp : p ∈ M.velSpace) :
    M.massInner (M.internalFun w) p = M.massInner w p := by
  have h : ∀ i, inner ℝ (M.internalFun w i) (p i) = inner ℝ (w i) (p i) -
      ∑ s, (if s ∈ M.box then 0 else (∑ j, M.mass j * w j s) / ∑ j, M.mass j) * p i s := by
    intro i
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, internalFun,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun s _ => by ring
  simp only [massInner, h, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
  rw [Finset.sum_comm, sub_eq_self]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s ∈ M.box
  · simp [hs]
  · have h1 := hp s hs
    simp only [hs, ite_false]
    calc ∑ i, M.mass i * ((∑ j, M.mass j * w j s) / (∑ j, M.mass j) * p i s)
        = (∑ j, M.mass j * w j s) / (∑ j, M.mass j) * ∑ i, M.mass i * p i s := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [h1, mul_zero]

/-- When `w` is not neutral along a word, some variation of the initial state leaves the final velocity
unchanged and has a velocity part whose product with `w` is positive. -/
theorem nsep_exists_dir [Nonempty ι] {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) {w : Conf ι ν}
    (hw : M.internalFun w ∉ Word.neutral (wordOf q V s l) V) :
    ∃ ξ : Conf ι ν × Conf ι ν, (tangentMap q V s l ξ).2 = 0 ∧ 0 < M.massInner w ξ.2 := by
  obtain ⟨B, hB1, -, hB3, -⟩ := exists_flatSlope hF
  by_contra hcon
  push Not at hcon
  refine hw ?_
  have hw' : M.internalFun w ∈ M.velSpace := (M.internal w).2
  have h0 : ∀ p ∈ M.velSpace, M.massInner w (B p) = 0 := by
    intro p hp
    have a1 := hcon (p, -B p) (hB1 p hp).2
    have a2 := hcon (-p, -B (-p)) (hB1 (-p) (neg_mem hp)).2
    have a3 : M.massInner w (-B p) = -M.massInner w (B p) := by
      rw [← neg_one_smul ℝ, mInner_smul_right]; ring
    simp only [map_neg, neg_neg] at a2
    simp only [a3] at a1
    linarith
  have h1 : B (M.internalFun w) = 0 := by
    have hm := (hB1 _ hw').1
    rw [← mInner_self_eq_zero (M := M), hB3 _ hw' _ hm, nsep_inner_internal w (hB1 _ hm).1]
    exact h0 _ hm
  have h2 := (hB1 _ hw').2
  rw [h1, neg_zero] at h2
  exact neutral_of_tangentMap l q V s hF _ hw' h2

/-! ### Only one of the open sets is present near a state with a normal that is not neutral -/

/-- The state after a word is a differentiable function near the initial state, and all states near the
initial one follow the word. -/
theorem nsep_endFun [Nonempty ι] {z : Conf ι ν × Conf ι ν} (hz : M.UStrict z.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows z.1 z.2 s l) :
    HasStrictFDerivAt (fun y => Twop.endFun (l.map Prod.fst) (y, totalTime s l))
        (LinearMap.toContinuousLinearMap (tangentMap z.1 z.2 s l)) z ∧
      Twop.endFun (l.map Prod.fst) (z, totalTime s l) = endState z.1 z.2 s l ∧
      ∀ᶠ y in 𝓝 z, AlongWord (l.map Prod.fst) (totalTime s l) y
        (Twop.endFun (l.map Prod.fst) (y, totalTime s l)) := by
  obtain ⟨F, hd, -, hev⟩ := follows_persist_strict hF hz
  have hd' : HasFDerivAt (fun y => Twop.endFun (l.map Prod.fst) (y, totalTime s l))
      (LinearMap.toContinuousLinearMap (tangentMap z.1 z.2 s l)) z := by
    refine hd.congr_of_eventuallyEq ?_
    filter_upwards [hev] with y ⟨_, s', l', hl, hF', hT, hE⟩
    rw [← hE, ← Twop.endFun_eq l' _ _ _ hF', hl, hT]
  have hcd : ContDiffAt ℝ 2 (fun y => Twop.endFun (l.map Prod.fst) (y, totalTime s l)) z :=
    ContDiffAt.comp z (g := Twop.endFun (l.map Prod.fst))
      (Twop.contDiffAt_endFun l z.1 z.2 s hF (totalTime s l)) (contDiffAt_id.prodMk contDiffAt_const)
  refine ⟨hcd.hasStrictFDerivAt hd' (by norm_num), Twop.endFun_eq l _ _ _ hF, ?_⟩
  filter_upwards [hev] with y ⟨_, s', l', hl, hF', hT, _⟩
  exact ⟨s', l', hF', hl, hT, by rw [← Twop.endFun_eq l' _ _ _ hF', hl, hT]⟩

/-- Let the open sets `A` and `A'` cover the states near `z` outside `S`, let the slices be trivial near
the state that is reached from `z` along a word, and let `A'` be disjoint from the states whose
velocity lies in a mass ball that touches the velocity of `z`. When the radius vector of this
ball is not neutral, `A'` is disjoint from a neighbourhood of `z`. -/
theorem nsep_local [Nonempty ι] {S S' D G A A' : Set (Conf ι ν × Conf ι ν)}
    {x₁ z : Conf ι ν × Conf ι ν} {ρ : ℝ}
    (hnull : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (D ∩ S) = 0)
    (h₁ : SlicesTrivial S' x₁ ρ) (hz : M.UStrict z.1) {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows z.1 z.2 s l) (hend : endState z.1 z.2 s l ∈ ball x₁ ρ)
    (hS : ∀ x ∈ D, ∀ y, AlongWord (l.map Prod.fst) (totalTime s l) x y → (y ∈ S' ↔ x ∈ S))
    (hG : IsOpen G) (hzG : z ∈ G) (hGD : G ⊆ D) (hA : IsOpen A) (hA' : IsOpen A')
    (hd : Disjoint A A') (hc : G \ S ⊆ A ∪ A') {w : Conf ι ν}
    (hw : M.internalFun w ∉ Word.neutral (wordOf z.1 z.2 s l) z.2)
    (hball : ∀ p ∈ G, M.massNorm (p.2 - (z.2 + w)) < M.massNorm w → p ∉ A') :
    ∃ N ∈ 𝓝 z, ∀ p ∈ N, p ∉ A' := by
  obtain ⟨ξ, hξ, hpos⟩ := nsep_exists_dir hF hw
  obtain ⟨hstr, hval, hev⟩ := nsep_endFun hz hF
  set Φ : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν :=
    fun y => Twop.endFun (l.map Prod.fst) (y, totalTime s l) with hΦ
  obtain ⟨f', hf'⟩ : ∃ f' : (Conf ι ν × Conf ι ν) ≃L[ℝ] (Conf ι ν × Conf ι ν),
      (f' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) =
        LinearMap.toContinuousLinearMap (tangentMap z.1 z.2 s l) :=
    ⟨(LinearEquiv.ofInjectiveEndo _ (tangentMap_injective hF)).toContinuousLinearEquiv, by
      ext <;> rfl⟩
  rw [← hf'] at hstr
  have hfξ : (f' ξ).2 = 0 := by
    have : f' ξ = tangentMap z.1 z.2 s l ξ := by
      change (f' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) ξ = _
      rw [hf']; rfl
    rw [this, hξ]
  set e := hstr.toOpenPartialHomeomorph Φ with he
  have hecoe : ∀ y, e y = Φ y := fun _ => rfl
  have hzs : z ∈ e.source := hstr.mem_toOpenPartialHomeomorph_source
  -- a neighbourhood of `z` on which the map is injective and follows the word
  obtain ⟨U, hU, hUo, hzU⟩ := _root_.mem_nhds_iff.1
    (Filter.inter_mem hev (Filter.inter_mem (hG.mem_nhds hzG) (e.open_source.mem_nhds hzs)))
  have hUs : U ⊆ e.source := fun y hy => (hU hy).2.2
  have hUG : U ⊆ G := fun y hy => (hU hy).2.1
  have himg : ∀ O : Set (Conf ι ν × Conf ι ν), IsOpen O → IsOpen (e '' (U ∩ O)) := fun O hO =>
    e.isOpen_image_of_subset_source (hUo.inter hO) (inter_subset_left.trans hUs)
  have hT : e '' U ∩ ball x₁ ρ ∈ 𝓝 (e z) := by
    refine Filter.inter_mem ?_ (isOpen_ball.mem_nhds (by rw [hecoe, hΦ]; simpa only [hval] using hend))
    exact (e.isOpen_image_of_subset_source hUo hUs).mem_nhds (mem_image_of_mem _ hzU)
  obtain ⟨r, hr, hrT⟩ := Metric.mem_nhds_iff.1 hT
  have hbox : ball (e z).1 r ×ˢ ball (e z).2 r = ball (e z) r := ball_prod_same _ _ _
  -- a state near `z` with the same final velocity and with its velocity in the mass ball
  have hinv : HasDerivAt (fun t : ℝ => e.symm (e z + t • f' ξ)) ξ 0 := by
    have h1 : HasDerivAt (fun t : ℝ => e z + t • f' ξ) (f' ξ) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (f' ξ)).const_add (e z)
    have h2 : HasFDerivAt e.symm
        (f'.symm : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) (e z + (0 : ℝ) • f' ξ) := by
      rw [zero_smul, add_zero]
      exact hstr.to_localInverse.hasFDerivAt
    have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
    have h4 : (f'.symm : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) (f' ξ) = ξ :=
      f'.symm_apply_apply ξ
    rw [h4] at h3
    exact h3
  have hinv2 : HasDerivAt (fun t : ℝ => (e.symm (e z + t • f' ξ)).2) ξ.2 0 :=
    (ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hinv
  have hev1 := nsep_eventually_mem hinv2
    (by rw [zero_smul, add_zero, e.left_inv hzs] : _ = z.2) hpos
  have hev2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), e z + t • f' ξ ∈ ball (e z) r := by
    have hct : ContinuousAt (fun t : ℝ => e z + t • f' ξ) 0 := by fun_prop
    refine nhdsWithin_le_nhds (hct.eventually_mem ?_)
    rw [zero_smul, add_zero]
    exact ball_mem_nhds _ hr
  obtain ⟨t, ht1, ht2⟩ := (hev1.and hev2).exists
  obtain ⟨u₀, hu₀, hu₀e⟩ := (hrT ht2).1
  rw [← hu₀e, e.left_inv (hUs hu₀)] at ht1
  have h02 : (e u₀).2 = (e z).2 := by rw [hu₀e, Prod.snd_add, Prod.smul_snd, hfξ, smul_zero, add_zero]
  set P : Set (Conf ι ν × Conf ι ν) := {p | M.massNorm (p.2 - (z.2 + w)) < M.massNorm w} with hP
  have hPo : IsOpen P := (nsep_isOpen_massBall (M := M) (z.2 + w) (M.massNorm w)).preimage
    continuous_snd
  have hu₀b : e u₀ ∈ ball (e z) r := by rw [hu₀e]; exact ht2
  rw [← hbox] at hu₀b
  -- the velocities at the end for which the slice meets the image of the mass ball
  have hl : ∀ p : Conf ι ν, Continuous fun u : Conf ι ν => (p, u) := fun p => by fun_prop
  set W : Set (Conf ι ν) := ball (e z).2 r ∩ (fun u => ((e u₀).1, u)) ⁻¹' (e '' (U ∩ P)) with hW
  have hWo : IsOpen W := isOpen_ball.inter ((himg P hPo).preimage (hl _))
  have hzW : (e z).2 ∈ W := by
    refine ⟨mem_ball_self hr, ?_⟩
    rw [mem_preimage, ← h02]
    exact mem_image_of_mem _ ⟨hu₀, ht1⟩
  have hN : (e : _ → _) ⁻¹' (ball (e z).1 r ×ˢ W) ∈ 𝓝 z :=
    (e.continuousAt hzs).preimage_mem_nhds
      ((isOpen_ball.prod hWo).mem_nhds ⟨mem_ball_self hr, hzW⟩)
  refine ⟨U ∩ e ⁻¹' (ball (e z).1 r ×ˢ W), Filter.inter_mem (hUo.mem_nhds hzU) hN, ?_⟩
  rintro p ⟨hpU, hpQ, hpW⟩ hpA
  -- a velocity for which both slices are not empty
  set O₁ : Set (Conf ι ν × Conf ι ν) := e '' (U ∩ P) ∩
    (ball (e z).1 r ×ˢ (W ∩ (fun u => ((e p).1, u)) ⁻¹' (e '' (U ∩ A')))) with hO₁
  have hO₁o : IsOpen O₁ := (himg P hPo).inter
    (isOpen_ball.prod (hWo.inter ((himg A' hA').preimage (hl _))))
  have hO₂o : IsOpen (U ∩ (e.source ∩ e ⁻¹' O₁)) := hUo.inter (e.isOpen_inter_preimage hO₁o)
  have hO₂n : (U ∩ (e.source ∩ e ⁻¹' O₁)).Nonempty := by
    obtain ⟨a, ha, hae⟩ := hpW.2
    have hmem : ((e u₀).1, (e p).2) ∈ O₁ :=
      ⟨hpW.2, hu₀b.1, hpW, mem_image_of_mem _ ⟨hpU, hpA⟩⟩
    refine ⟨a, ha.1, hUs ha.1, ?_⟩
    rw [mem_preimage, hae]
    exact hmem
  obtain ⟨u, ⟨huU, -, huO⟩, huS⟩ := nsep_exists_notMem hnull hO₂o
    (inter_subset_left.trans (hUG.trans hGD)) hO₂n
  have huP : u ∈ P := by
    obtain ⟨a, ha, hae⟩ := huO.1
    rw [← e.injOn (hUs ha.1) (hUs huU) hae]
    exact ha.2
  have huA : u ∈ A := (hc ⟨hUG huU, huS⟩).resolve_right (hball u (hUG huU) huP)
  refine nsep_slice h₁ (Q := ball (e z).1 r) (B := ball (e z).2 r) isOpen_ball (convex_ball _ _)
    isOpen_ball (by rw [hbox]; exact hrT.trans inter_subset_right) (himg A hA) (himg A' hA') ?_ ?_
    huO.2.1 hpQ huO.2.2.1.1 (mem_image_of_mem _ ⟨huU, huA⟩) huO.2.2.2
  · rw [disjoint_left]
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    rw [e.injOn (hUs hb.1) (hUs ha.1) hab] at hb
    exact disjoint_left.1 hd ha.2 hb.2
  · rintro y ⟨hy, hyS⟩
    rw [hbox] at hy
    obtain ⟨a, ha, rfl⟩ := (hrT hy).1
    have haS : a ∉ S := fun h => hyS ((hS a (hGD (hUG ha)) _ (hU ha).1).2 h)
    rcases hc ⟨hUG ha, haS⟩ with h | h
    · exact Or.inl (mem_image_of_mem _ ⟨ha, h⟩)
    · exact Or.inr (mem_image_of_mem _ ⟨ha, h⟩)

/-! ### Two open sets in a product box -/

/-- Let `A` and `A'` be open sets that cover a product box outside `S` and whose velocities are different.
A velocity in the closure of the velocities of `A'` has no state with a neighbourhood that is
disjoint from `A'`. -/
theorem nsep_near {S D A A' : Set (Conf ι ν × Conf ι ν)}
    (hnull : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (D ∩ S) = 0) {Q B : Set (Conf ι ν)}
    (hQ : IsOpen Q) (hB : IsOpen B) (hQB : Q ×ˢ B ⊆ D) (hA' : IsOpen A')
    (hc : (Q ×ˢ B) \ S ⊆ A ∪ A') (hdis : ∀ v ∈ Prod.snd '' A, v ∉ Prod.snd '' A') {q V : Conf ι ν}
    (hq : q ∈ Q) (hV : V ∈ B) (hVc : V ∈ closure (Prod.snd '' A')) {N : Set (Conf ι ν × Conf ι ν)}
    (hN : N ∈ 𝓝 (q, V)) (hNA : ∀ p ∈ N, p ∉ A') : False := by
  have hl : Continuous fun u : Conf ι ν => (q, u) := by fun_prop
  have hO : IsOpen (interior N ∩ Q ×ˢ B) := isOpen_interior.inter (hQ.prod hB)
  obtain ⟨v, hv, hv'⟩ := mem_closure_iff.1 hVc _ (hO.preimage hl)
    ⟨mem_interior_iff_mem_nhds.2 hN, hq, hV⟩
  have hW : IsOpen (Prod.snd '' A' : Set (Conf ι ν)) := isOpenMap_snd _ hA'
  obtain ⟨p, ⟨hp, hpv⟩, hpS⟩ := nsep_exists_notMem hnull (hO.inter (hW.preimage continuous_snd))
    (inter_subset_left.trans (inter_subset_right.trans hQB)) ⟨(q, v), hv, hv'⟩
  rcases hc ⟨hp.2, hpS⟩ with h | h
  · exact hdis _ (mem_image_of_mem _ h) hpv
  · exact hNA p (interior_subset hp.1) h

/-- A product box near `x₀` is not the union of two disjoint nonempty open sets and of a part of `S`. -/
theorem nsep_core [Nonempty ι] {S S' D : Set (Conf ι ν × Conf ι ν)}
    {F : Conf ι ν → Submodule ℝ (Conf ι ν)} {x₀ x₁ : Conf ι ν × Conf ι ν} {ρ : ℝ}
    (hD : D = ball x₀ ρ)
    (hnull : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (D ∩ S) = 0)
    (h₀ : SlicesTrivial S x₀ ρ) (h₁ : SlicesTrivial S' x₁ ρ) {cs : List M.Contact} {t₁ : ℝ}
    (hS : ∀ x ∈ D, ∀ y, AlongWord cs t₁ x y → (y ∈ S' ↔ x ∈ S))
    (hflat : ∀ x ∈ D, ∀ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l →
      l.map Prod.fst = cs → totalTime s l = t₁ →
        ∀ w, M.internalFun w ∈ Word.neutral (wordOf x.1 x.2 s l) x.2 → w ∈ F x.2)
    (hesc : M.RotationEscapes S F x₀ ρ) {Q B : Set (Conf ι ν)} (hQ : IsOpen Q) (hQc : Convex ℝ Q)
    (hB : IsOpen B) (hBc : Convex ℝ B) (hQB : Q ×ˢ B ⊆ D) {q₀ : Conf ι ν} (hq₀ : q₀ ∈ Q)
    (hword : ∀ z ∈ Q ×ˢ B, M.UStrict z.1 ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)),
      l.map Prod.fst = cs ∧ Follows z.1 z.2 s l ∧ totalTime s l = t₁ ∧
        endState z.1 z.2 s l ∈ ball x₁ ρ)
    {A A' : Set (Conf ι ν × Conf ι ν)} (hA : IsOpen A) (hA' : IsOpen A') (hAB : A ⊆ Q ×ˢ B)
    (hAB' : A' ⊆ Q ×ˢ B) (hd : Disjoint A A') (hc : (Q ×ˢ B) \ S ⊆ A ∪ A') (hAn : A.Nonempty)
    (hAn' : A'.Nonempty) : False := by
  have hdis : ∀ v ∈ Prod.snd '' A, v ∉ Prod.snd '' A' := by
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hab⟩
    refine nsep_slice h₀ hQ hQc hB (hD ▸ hQB) hA hA' hd hc (hAB ha).1 (hAB' hb).1 (hAB ha).2 ha ?_
    rw [← hab]
    exact hb
  set W : Set (Conf ι ν) := Prod.snd '' A with hW
  set W' : Set (Conf ι ν) := Prod.snd '' A' with hW'
  have hWd : Disjoint W W' := disjoint_left.2 hdis
  have hWo : IsOpen W := isOpenMap_snd _ hA
  have hWo' : IsOpen W' := isOpenMap_snd _ hA'
  have hcl : ∀ v ∈ W, v ∉ closure W' := disjoint_left.1 (hWd.closure_right hWo)
  have hcl' : ∀ v ∈ W', v ∉ closure W := disjoint_left.1 (hWd.symm.closure_right hWo')
  have hWB : W ⊆ B := by rintro _ ⟨a, ha, rfl⟩; exact (hAB ha).2
  have hWB' : W' ⊆ B := by rintro _ ⟨a, ha, rfl⟩; exact (hAB' ha).2
  -- the two closures cover the velocities of the box
  have hcov : ∀ v ∈ B, v ∉ closure W → v ∈ closure W' := by
    intro v hv h1
    by_contra h2
    obtain ⟨p, ⟨hpQ, ⟨hpB, hp1⟩, hp2⟩, hpS⟩ := nsep_exists_notMem hnull
      (hQ.prod ((hB.inter isClosed_closure.isOpen_compl).inter isClosed_closure.isOpen_compl))
      (fun p hp => hQB ⟨hp.1, hp.2.1.1⟩) ⟨(q₀, v), hq₀, ⟨hv, h1⟩, h2⟩
    rcases hc ⟨⟨hpQ, hpB⟩, hpS⟩ with h | h
    · exact hp1 (subset_closure (mem_image_of_mem _ h))
    · exact hp2 (subset_closure (mem_image_of_mem _ h))
  set J : Set (Conf ι ν) := B ∩ (closure W ∩ closure W') with hJ
  have hBJ : B \ J ⊆ B ∩ (closure W')ᶜ ∪ B ∩ (closure W)ᶜ := by
    rintro v ⟨hv, hvJ⟩
    by_cases h : v ∈ closure W'
    · exact Or.inr ⟨hv, fun h' => hvJ ⟨hv, h', h⟩⟩
    · exact Or.inl ⟨hv, h⟩
  have hdB : Disjoint (B ∩ (closure W')ᶜ) (B ∩ (closure W)ᶜ) :=
    disjoint_left.2 fun v h1 h2 => h1.2 (hcov v h1.1 h2.2)
  have ho1 : IsOpen (B ∩ (closure W')ᶜ) := hB.inter isClosed_closure.isOpen_compl
  have ho2 : IsOpen (B ∩ (closure W)ᶜ) := hB.inter isClosed_closure.isOpen_compl
  have hJo : IsOpen (B \ J) := by
    have : B \ J = B ∩ (closure W ∩ closure W')ᶜ := by
      ext v; constructor
      · exact fun h => ⟨h.1, fun h' => h.2 ⟨h.1, h'⟩⟩
      · exact fun h => ⟨h.1, fun h' => h.2 h'.2⟩
    rw [this]
    exact hB.inter (isClosed_closure.inter isClosed_closure).isOpen_compl
  -- all states of the box with a velocity in the common part lie in `S`
  have hJS : ∀ v ∈ J, ∀ q ∈ Q, (q, v) ∈ S := by
    intro v hv q hq
    by_contra h
    rcases hc ⟨⟨hq, hv.1⟩, h⟩ with h' | h'
    · exact hcl v ⟨_, h', rfl⟩ hv.2.2
    · exact hcl' v ⟨_, h', rfl⟩ hv.2.1
  have hJn : J.Nonempty := by
    by_contra hne
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, sdiff_empty] at hBJ
    rcases hBc.isPreconnected.subset_or_subset ho1 ho2 hdB hBJ with h | h
    · obtain ⟨a, ha⟩ := hAn'
      exact (h (hWB' ⟨a, ha, rfl⟩)).2 (subset_closure ⟨a, ha, rfl⟩)
    · obtain ⟨a, ha⟩ := hAn
      exact (h (hWB ⟨a, ha, rfl⟩)).2 (subset_closure ⟨a, ha, rfl⟩)
  -- the normals of the common part are flat
  have hJF : ∀ V ∈ J, ∀ w, {u | M.massNorm (u - (V + w)) < M.massNorm w} ⊆ B \ J → w ∈ F V := by
    intro V hV w hw
    have hz : (q₀, V) ∈ Q ×ˢ B := ⟨hq₀, hV.1⟩
    obtain ⟨hstr, s, l, hl, hF, hT, hE⟩ := hword _ hz
    refine hflat (q₀, V) (hQB hz) s l hF hl hT w ?_
    by_contra hn
    subst hl hT
    rcases (nsep_convex_massBall (M := M) (V + w) (M.massNorm w)).isPreconnected.subset_or_subset
      ho1 ho2 hdB (hw.trans hBJ) with h | h
    · obtain ⟨N, hN, hNA⟩ := nsep_local hnull h₁ hstr hF hE hS (hQ.prod hB) hz hQB hA hA' hd hc hn
        fun p _ hp hpA => (h hp).2 (subset_closure ⟨p, hpA, rfl⟩)
      exact nsep_near hnull hQ hB hQB hA' hc hdis hq₀ hV.1 hV.2.2 hN hNA
    · rw [union_comm] at hc
      obtain ⟨N, hN, hNA⟩ := nsep_local hnull h₁ hstr hF hE hS (hQ.prod hB) hz hQB hA' hA hd.symm hc
        hn fun p _ hp hpA => (h hp).2 (subset_closure ⟨p, hpA, rfl⟩)
      exact nsep_near hnull hQ hB hQB hA hc (fun v h1 h2 => hdis v h2 h1) hq₀ hV.1 hV.2.1 hN hNA
  -- a rotation that starts in the common part stays there
  obtain ⟨V₀, hV₀⟩ := hJn
  obtain ⟨r, hr, hrB⟩ := Metric.isOpen_iff.1 hB V₀ hV₀.1
  obtain ⟨r', hr', hrQ⟩ := Metric.isOpen_iff.1 hQ q₀ hq₀
  obtain ⟨C, hC, hCn⟩ := nsep_norm M
  have hsmall : ∀ᶠ x : Conf ι ν in 𝓝 0, M.massNorm x < r / (2 * C) := by
    refine Rate.rate_continuous_massNorm.continuousAt.eventually_lt_const ?_
    change M.massNorm (0 : Conf ι ν) < r / (2 * C)
    rw [Rate.rate_massNorm_zero]
    positivity
  obtain ⟨δ, hδ, hδs⟩ := Metric.eventually_nhds_iff.1 hsmall
  obtain ⟨q', R, γ, hq', hR, hγ0, hγ, hγn, hγS⟩ := hesc (q₀, V₀) (hD ▸ hQB ⟨hq₀, hV₀.1⟩)
    (min (min δ (r / 2)) r') (by positivity)
  have hq'Q : q' ∈ Q := hrQ (by
    rw [mem_ball, dist_eq_norm]; exact hq'.trans_le (min_le_right _ _))
  refine hγS (hJS _ ?_ q' hq'Q)
  refine curve_mem_of_normal hB inter_subset_left hJo hR.1
    (fun V hV w hw => hR.2 V w (hJF V hV w hw)) zero_le_one hγ (by rw [hγ0]; exact hV₀) ?_ 1
    (right_mem_Icc.2 zero_le_one)
  intro t ht u hu
  rw [mem_ofPred_eq, hγ0] at hu
  have h1 : ‖γ t - V₀‖ < min δ (r / 2) := (hγn t ht).trans_le (min_le_left _ _)
  have h2 : M.massNorm (γ t - V₀) < r / (2 * C) :=
    hδs (by rw [dist_zero_right]; exact h1.trans_le (min_le_left _ _))
  have h3 : ‖u - γ t‖ < r / 2 := by
    calc ‖u - γ t‖ ≤ C * M.massNorm (u - γ t) := hCn _
      _ < C * (r / (2 * C)) := mul_lt_mul_of_pos_left (lt_of_le_of_lt hu h2) hC
      _ = r / 2 := by field_simp
  refine hrB ?_
  rw [mem_ball, dist_eq_norm]
  calc ‖u - V₀‖ = ‖(u - γ t) + (γ t - V₀)‖ := by rw [sub_add_sub_cancel]
    _ ≤ ‖u - γ t‖ + ‖γ t - V₀‖ := norm_add_le _ _
    _ < r / 2 + r / 2 := add_lt_add h3 (h1.trans_le (min_le_right _ _))
    _ = r := by ring

/-- A closed null set `S` near `x₀` does not separate small neighbourhoods of its points, when the slices
are trivial near `x₀` and also near the state `x₁` reached along a word whose neutral vectors are
flat, and when rotations that are orthogonal to the flat spaces lead out of `S`. -/
theorem nonseparating_of_slices {S S' : Set (Conf ι ν × Conf ι ν)}
    {F : Conf ι ν → Submodule ℝ (Conf ι ν)} {x₀ x₁ : Conf ι ν × Conf ι ν} {ρ : ℝ} (hρ : 0 < ρ)
    (hstrict : ∀ x ∈ Metric.ball x₀ ρ, M.UStrict x.1) (hopen : IsOpen (Metric.ball x₀ ρ \ S))
    (hnull : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (Metric.ball x₀ ρ ∩ S) = 0)
    (h₀ : SlicesTrivial S x₀ ρ) (h₁ : SlicesTrivial S' x₁ ρ) {cs : List M.Contact} {t₁ : ℝ}
    (hx : AlongWord cs t₁ x₀ x₁)
    (hS : ∀ x ∈ Metric.ball x₀ ρ, ∀ y, AlongWord cs t₁ x y → (y ∈ S' ↔ x ∈ S))
    (hflat : ∀ x ∈ Metric.ball x₀ ρ, ∀ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l →
      l.map Prod.fst = cs → totalTime s l = t₁ →
        ∀ w, M.internalFun w ∈ Word.neutral (wordOf x.1 x.2 s l) x.2 → w ∈ F x.2)
    (hesc : M.RotationEscapes S F x₀ ρ) :
    ∃ ρ' > (0 : ℝ), ∀ x ∈ Metric.ball x₀ ρ', ∀ O ∈ 𝓝 x, ∃ G ⊆ O, IsOpen G ∧ x ∈ G ∧
      IsPreconnected (G \ S) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨1, one_pos, fun x _ O hO => ⟨interior O, interior_subset, isOpen_interior,
      mem_interior_iff_mem_nhds.2 hO, Set.subsingleton_of_subsingleton.isPreconnected⟩⟩
  obtain ⟨s, l, hF, hl, hT, hE⟩ := hx
  obtain ⟨Ψ, hΨd, hΨ, hev⟩ := follows_persist_strict hF (hstrict x₀ (mem_ball_self hρ))
  have hev1 : ∀ᶠ y in 𝓝 x₀, Ψ y ∈ ball x₁ ρ := by
    refine hΨd.continuousAt.eventually_mem ?_
    have : Ψ x₀ = x₁ := hΨ.trans hE
    rw [this]
    exact ball_mem_nhds _ hρ
  obtain ⟨ρ', hρ', hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hev.and (hev1.and (ball_mem_nhds x₀ hρ)))
  refine ⟨ρ', hρ', fun x hx O hO => ?_⟩
  obtain ⟨r, hr, hrO⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hO (isOpen_ball.mem_nhds hx))
  have hsub : ball x r ⊆ ball x₀ ρ := fun y hy => (hball y (hrO hy).2).2.2
  refine ⟨ball x r, fun y hy => (hrO hy).1, isOpen_ball, mem_ball_self hr, ?_⟩
  have hbox : ball x.1 r ×ˢ ball x.2 r = ball x r := ball_prod_same _ _ _
  have hGo : IsOpen (ball x r \ S) := by
    have : ball x r \ S = ball x r ∩ (ball x₀ ρ \ S) := by
      ext y
      exact ⟨fun h => ⟨h.1, hsub h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩
    rw [this]
    exact isOpen_ball.inter hopen
  intro u v hu hv huv hGu hGv
  by_contra hne
  refine nsep_core rfl hnull h₀ h₁ hS hflat hesc (Q := ball x.1 r) (B := ball x.2 r) isOpen_ball
    (convex_ball _ _) isOpen_ball (convex_ball _ _) (by rw [hbox]; exact hsub) (mem_ball_self hr)
    (fun z hz => ?_) (hGo.inter hu) (hGo.inter hv) ?_ ?_ ?_ ?_ hGu hGv
  · rw [hbox] at hz
    obtain ⟨⟨h1, s', l', hl', hF', hT', hE'⟩, h2, -⟩ := hball z (hrO hz).2
    exact ⟨h1, s', l', hl'.trans hl, hF', hT'.trans hT, by rw [hE']; exact h2⟩
  · rw [hbox]; exact fun y hy => hy.1.1
  · rw [hbox]; exact fun y hy => hy.1.1
  · exact disjoint_left.2 fun y h1 h2 => hne ⟨y, h1.1, h1.2, h2.2⟩
  · rw [hbox]
    intro y hy
    rcases huv hy with h | h
    · exact Or.inl ⟨hy, h⟩
    · exact Or.inr ⟨hy, h⟩

end Model

end HardBallsBox
