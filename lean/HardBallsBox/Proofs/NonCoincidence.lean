-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.VirtualSpace
public import HardBallsBox.Proofs.VirtualKernel
public import HardBallsBox.Proofs.PhysicalChart
public import HardBallsBox.Proofs.SingularChart
public import HardBallsBox.Proofs.EndpointLift
public import HardBallsBox.Proofs.ExactPrefix
public import HardBallsBox.Proofs.RetainedPrefix
public import HardBallsBox.Proofs.ImpulseEnd
public import HardBallsBox.Proofs.Mass
public import HardBallsBox.Proofs.Neutral

/-!
# The non-coincidence proposition

A state on a past singular flow-out whose neutral dimension is minimal over a connected chart
exists in every open part of the flow-out. The first form, for arbitrary speeds, combines the
singular chart, the first exceptional prefix, the retained prefix and the final contradiction. The
second form, for states of energy `1/2` in `𝒵`, follows by a cone construction: rescaling the
velocity and adding a common translation along the periodic axes changes neither the contacts nor
the neutral spaces.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology Module
open scoped BigOperators

namespace Model

namespace Final

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {n : ℕ}

/-! ### Arbitrary speeds -/

variable (cs : Fin n → M.Contact) in
/-- Proposition 6.10 for arbitrary speeds: on a connected chart of a regular word every open part of
a past singular flow-out contains a state whose neutral dimension is the minimum over the chart. -/
theorem exists_generic_singular_state {U : Set (Conf ι ν × Conf ι ν)} (hU : IsOpen U)
    (hUc : IsPreconnected U) (hf : ∀ x ∈ U, FollowsWord cs x) {a : Set M.Contact}
    {x₀ : Conf ι ν × Conf ι ν} (hx₀ : x₀ ∈ U) (hs : M.PastSingularAt a x₀)
    {O : Set (Conf ι ν × Conf ι ν)} (hO : O ∈ 𝓝 x₀) :
    ∃ x ∈ O, x ∈ U ∧ M.PastSingularAt a x ∧ ∀ y ∈ U, neutralDim cs x ≤ neutralDim cs y := by
  classical
  by_contra hcon
  push Not at hcon
  -- a state of minimal neutral dimension
  obtain ⟨y₀, hy₀, hmin⟩ : ∃ y₀ ∈ U, ∀ y ∈ U, neutralDim cs y₀ ≤ neutralDim cs y := by
    have hne : (neutralDim cs '' U).Nonempty := ⟨_, x₀, hx₀, rfl⟩
    obtain ⟨y₀, hy₀, h1⟩ := Nat.sInf_mem hne
    exact ⟨y₀, hy₀, fun y hy => h1 ▸ Nat.sInf_le ⟨y, hy, rfl⟩⟩
  obtain ⟨W, φ, c, hW, hxW, hφ, h0, hchart⟩ := exists_singular_chart M hs
  have hW₁ : IsOpen (W ∩ U ∩ interior O) := (hW.inter hU).inter isOpen_interior
  have hx₁ : x₀ ∈ W ∩ U ∩ interior O := ⟨⟨hxW, hx₀⟩, mem_interior_iff_mem_nhds.2 hO⟩
  have hdφ : ∀ x ∈ W ∩ U ∩ interior O, φ x = 0 → fderiv ℝ φ x ≠ 0 := by
    intro x hx hx0 hd
    obtain ⟨_, σ, _, α, _, hα, hfd, _⟩ := hchart x hx.1.1 hx0
    have h1 : (0 : ℝ) = M.massInner α (α - σ • (0 : Conf ι ν)) := by
      rw [← hfd (α, 0), hd]; rfl
    rw [smul_zero, sub_zero] at h1
    exact (mInner_self_pos (M := M) hα).ne h1
  obtain ⟨m, hm, x₁, hx₁W, hx₁0, hd, d, hexact⟩ := exists_exact_prefix cs hU hUc hf hW₁
    (fun x hx => hx.1.2) (hφ.mono fun x hx => hx.1.1) hdφ hx₁ h0 hy₀ (by
      intro x hx hx0
      obtain ⟨y, hy, hlt⟩ := hcon x (interior_subset hx.2) hx.1.2 (hchart x hx.1.1 hx0).1
      exact (hmin y hy).trans_lt hlt)
  have hcon₁ : ∀ᶠ x in 𝓝 x₁, φ x = 0 → ∃ (σ : ℝ) (α : Conf ι ν), α ≠ 0 ∧
      ∀ ξ, fderiv ℝ φ x ξ = M.massInner α (ξ.1 - σ • ξ.2) := by
    filter_upwards [hW₁.mem_nhds hx₁W] with x hx hx0
    obtain ⟨_, σ, _, α, _, hα, hfd, _⟩ := hchart x hx.1.1 hx0
    exact ⟨σ, α, hα, hfd⟩
  obtain ⟨h, hh, hhm, ω₀, hret⟩ := exists_retained_prefix cs (hf x₁ hx₁W.1.2) hm
    (hφ x₁ hx₁W.1.1) hx₁0 hcon₁ hd hexact
  obtain ⟨x₂, ⟨hx₂W, hx₂d⟩, hx₂0, htest, hrank⟩ :=
    hret _ (inter_mem (hW₁.mem_nhds hx₁W) (eventually_eventually_nhds.2 hd))
  have hx₂d' : ∀ᶠ x in 𝓝 x₂, ∀ k ≤ m,
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) k) =
        finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₁) k) := hx₂d
  refine retained_prefix_false cs (hf x₂ hx₂W.1.2) hh hhm hm (hφ x₂ hx₂W.1.1) hx₂0 c ?_ ?_
    htest hrank
  · filter_upwards [hW.mem_nhds hx₂W.1.1] with x hx hx0
    exact (hchart x hx hx0).2
  · filter_upwards [hx₂d'] with x hx k hk
    rw [hx k hk, hx₂d'.self_of_nhds k hk]

/-! ### Rescaling and common translations -/

/-- The vectors with zero relative projection for every symbol. -/
@[expose] def NoncNull (M : Model ι ν) (k : Conf ι ν) : Prop := ∀ e : M.Symbol, e.relVel k = 0

theorem noncNull_add {k k' : Conf ι ν} (h : NoncNull M k) (h' : NoncNull M k') :
    NoncNull M (k + k') := fun e => by rw [map_add, h e, h' e, add_zero]

theorem noncNull_smul (c : ℝ) {k : Conf ι ν} (h : NoncNull M k) : NoncNull M (c • k) :=
  fun e => by rw [map_smul, h e, smul_zero]

theorem nonc_rel_add (c : M.Contact) (q : Conf ι ν) {k : Conf ι ν} (h : NoncNull M k) :
    c.rel (q + k) = c.rel q := by
  unfold Contact.rel; rw [map_add, h c.e, add_zero]

theorem nonc_ustrict_add (q : Conf ι ν) {k : Conf ι ν} (h : NoncNull M k) :
    M.UStrict (q + k) ↔ M.UStrict q := by
  unfold UStrict; simp only [nonc_rel_add _ q h]

theorem nonc_only_add (c : M.Contact) (q : Conf ι ν) {k : Conf ι ν} (h : NoncNull M k) :
    c.Only (q + k) ↔ c.Only q := by
  unfold Contact.Only; simp only [nonc_rel_add _ q h]

theorem nonc_relVel (e : M.Symbol) (μ : ℝ) (V : Conf ι ν) {k : Conf ι ν} (h : NoncNull M k) :
    e.relVel (μ • V + k) = μ • e.relVel V := by
  rw [map_add, map_smul, h e, add_zero]

theorem nonc_refl (e : M.Symbol) (ω : EuclideanSpace ℝ (Fin ν)) (μ : ℝ) (V : Conf ι ν)
    {k : Conf ι ν} (h : NoncNull M k) : e.refl ω (μ • V + k) = μ • e.refl ω V + k := by
  have h1 : e.refl ω k = k := by rw [refl_apply, h e]; simp
  rw [map_add, map_smul, h1]

theorem nonc_flight (q V k k' : Conf ι ν) {μ : ℝ} (hμ : μ ≠ 0) (s : ℝ) :
    q + k' + (s / μ) • (μ • V + k) = q + s • V + (k' + (s / μ) • k) := by
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hμ]; abel

/-- The list of contacts with the flight times divided by `μ`. -/
@[expose] noncomputable def noncScale (μ : ℝ) (l : List (M.Contact × ℝ)) : List (M.Contact × ℝ) :=
  l.map fun a => (a.1, a.2 / μ)

theorem noncScale_fst (μ : ℝ) (l : List (M.Contact × ℝ)) :
    (noncScale μ l).map Prod.fst = l.map Prod.fst := by
  simp [noncScale, Function.comp_def]

/-- Rescaling the velocity by `μ` divides the times by `μ`; common translations of the positions and
of the velocities are not seen by the contacts. -/
theorem nonc_follows {μ : ℝ} (hμ : 0 < μ) (l : List (M.Contact × ℝ)) :
    ∀ (q V : Conf ι ν) (s : ℝ) (k k' : Conf ι ν), NoncNull M k → NoncNull M k' →
      Follows q V s l →
      Follows (q + k') (μ • V + k) (s / μ) (noncScale μ l) ∧
        wordOf (q + k') (μ • V + k) (s / μ) (noncScale μ l) = wordOf q V s l := by
  induction l with
  | nil =>
    intro q V s k k' hk hk' hF
    obtain ⟨h1, h2⟩ := hF
    refine ⟨⟨div_pos h1 hμ, fun u hu => ?_⟩, rfl⟩
    have h3 := h2 (u * μ) ⟨mul_pos hu.1 hμ, (le_div_iff₀ hμ).1 hu.2⟩
    have h4 := nonc_flight q V k k' hμ.ne' (u * μ)
    rw [mul_div_cancel_right₀ _ hμ.ne'] at h4
    rw [h4]
    exact (nonc_ustrict_add _ (noncNull_add hk' (noncNull_smul _ hk))).2 h3
  | cons a l ih =>
    intro q V s k k' hk hk' hF
    obtain ⟨h1, h2, h3, h4, h5⟩ := hF
    have hk₂ : NoncNull M (k' + (s / μ) • k) := noncNull_add hk' (noncNull_smul _ hk)
    have hpos := nonc_flight q V k k' hμ.ne' s
    have hrel : a.1.rel (q + k' + (s / μ) • (μ • V + k)) = a.1.rel (q + s • V) := by
      rw [hpos, nonc_rel_add _ _ hk₂]
    have hout : a.1.out (q + k' + (s / μ) • (μ • V + k)) (μ • V + k) =
        μ • a.1.out (q + s • V) V + k := by
      unfold Contact.out
      rw [hrel, nonc_refl _ _ _ _ hk]
    have ih' := ih (q + s • V) (a.1.out (q + s • V) V) a.2 k (k' + (s / μ) • k) hk hk₂ h5
    refine ⟨⟨div_pos h1 hμ, fun u hu => ?_, ?_, ?_, ?_⟩, ?_⟩
    · have h6 := h2 (u * μ) ⟨mul_pos hu.1 hμ, (lt_div_iff₀ hμ).1 hu.2⟩
      have h7 := nonc_flight q V k k' hμ.ne' (u * μ)
      rw [mul_div_cancel_right₀ _ hμ.ne'] at h7
      rw [h7]
      exact (nonc_ustrict_add _ (noncNull_add hk' (noncNull_smul _ hk))).2 h6
    · change a.1.Only (q + k' + (s / μ) • (μ • V + k))
      rw [hpos]
      exact (nonc_only_add _ _ hk₂).2 h3
    · change inner ℝ (a.1.rel (q + k' + (s / μ) • (μ • V + k))) (a.1.e.relVel (μ • V + k)) < 0
      rw [hrel, nonc_relVel _ _ _ hk, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg hμ h4
    · change Follows (q + k' + (s / μ) • (μ • V + k))
        (a.1.out (q + k' + (s / μ) • (μ • V + k)) (μ • V + k)) (a.2 / μ) (noncScale μ l)
      rw [hout, hpos]
      exact ih'.1
    · change (a.1.e, (2 * M.radius)⁻¹ • a.1.rel (q + k' + (s / μ) • (μ • V + k))) ::
        wordOf (q + k' + (s / μ) • (μ • V + k))
          (a.1.out (q + k' + (s / μ) • (μ • V + k)) (μ • V + k)) (a.2 / μ) (noncScale μ l) =
        (a.1.e, (2 * M.radius)⁻¹ • a.1.rel (q + s • V)) ::
          wordOf (q + s • V) (a.1.out (q + s • V) V) a.2 l
      rw [hout, hrel, hpos, ih'.2]

/-- The neutral space of a word does not change when the velocity is rescaled and a common
translation is added. -/
theorem nonc_neutral {μ : ℝ} (hμ : μ ≠ 0) {k : Conf ι ν} (hk : NoncNull M k) (w : M.Word) :
    ∀ V : Conf ι ν, Word.neutral w (μ • V + k) = Word.neutral w V := by
  induction w with
  | nil => intro V; rfl
  | cons a w ih =>
    intro V
    change M.velSpace ⊓ (Submodule.span ℝ {a.1.relVel (μ • V + k)}).comap a.1.relVel ⊓
      (Word.neutral w (a.1.refl a.2 (μ • V + k))).comap (a.1.refl a.2) =
      M.velSpace ⊓ (Submodule.span ℝ {a.1.relVel V}).comap a.1.relVel ⊓
      (Word.neutral w (a.1.refl a.2 V)).comap (a.1.refl a.2)
    rw [nonc_relVel _ _ _ hk, nonc_refl _ _ _ _ hk, ih,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 μ hμ)]

theorem nonc_followsWord (cs : Fin n → M.Contact) {q V k : Conf ι ν} {μ : ℝ} (hμ : 0 < μ)
    (hk : NoncNull M k) (h : FollowsWord cs (q, V)) : FollowsWord cs (q, μ • V + k) := by
  obtain ⟨h1, s, l, hF, hl⟩ := h
  have h2 := (nonc_follows hμ l q V s k 0 hk (fun e => map_zero _) hF).1
  rw [add_zero] at h2
  exact ⟨h1, s / μ, noncScale μ l, h2, (noncScale_fst μ l).trans hl⟩

theorem nonc_neutralDim (cs : Fin n → M.Contact) {q V k : Conf ι ν} {μ : ℝ} (hμ : 0 < μ)
    (hk : NoncNull M k) (h : FollowsWord cs (q, V)) :
    neutralDim cs (q, μ • V + k) = neutralDim cs (q, V) := by
  have h' := nonc_followsWord cs hμ hk h
  obtain ⟨h1, s, l, hF, hl⟩ := id h
  have h2 := nonc_follows hμ l q V s k 0 hk (fun e => map_zero _) hF
  rw [add_zero] at h2
  unfold neutralDim
  rw [vneutral_pmap cs h hF hl, vneutral_pmap cs h' h2.1 ((noncScale_fst μ l).trans hl)]
  change finrank ℝ (Word.neutral (wordOf q (μ • V + k) (s / μ) (noncScale μ l)) (μ • V + k)) = _
  rw [h2.2, nonc_neutral hμ.ne' hk]

theorem nonc_back (q V k : Conf ι ν) {μ : ℝ} (hμ : μ ≠ 0) (s : ℝ) :
    q - (s / μ) • (μ • V + k) = q - s • V + (-(s / μ)) • k := by
  rw [smul_add, smul_smul, div_mul_cancel₀ _ hμ, neg_smul]; abel

theorem nonc_pastSingularAt {a : Set M.Contact} {q V k : Conf ι ν} {μ : ℝ} (hμ : 0 < μ)
    (hk : NoncNull M k) (h : M.PastSingularAt a (q, V)) : M.PastSingularAt a (q, μ • V + k) := by
  obtain ⟨σ, hσ, h1, h2, ha⟩ := h
  refine ⟨σ / μ, div_pos hσ hμ, fun u hu => ?_, ?_, fun c => ?_⟩
  · have h3 := h1 (u * μ) ⟨mul_nonneg hu.1 hμ.le, (lt_div_iff₀ hμ).1 hu.2⟩
    have h4 := nonc_back q V k hμ.ne' (u * μ)
    rw [mul_div_cancel_right₀ _ hμ.ne'] at h4
    change M.UStrict (q - u • (μ • V + k))
    rw [h4]
    exact (nonc_ustrict_add _ (noncNull_smul _ hk)).2 h3
  · change M.SimpleSingular (q - (σ / μ) • (μ • V + k)) (μ • V + k)
    change M.SimpleSingular (q - σ • V) V at h2
    rw [nonc_back q V k hμ.ne' σ]
    unfold SimpleSingular at h2 ⊢
    simp only [nonc_only_add _ _ (noncNull_smul (-(σ / μ)) hk),
      nonc_rel_add _ _ (noncNull_smul (-(σ / μ)) hk), nonc_relVel _ _ _ hk, real_inner_smul_right,
      mul_pos_iff_of_pos_left hμ, mul_eq_zero, hμ.ne', false_or, ne_eq, smul_eq_zero]
    exact h2
  · change ‖c.rel (q - (σ / μ) • (μ • V + k))‖ = 2 * M.radius ↔ c ∈ a
    rw [nonc_back q V k hμ.ne' σ, nonc_rel_add _ _ (noncNull_smul (-(σ / μ)) hk)]
    exact ha c

/-- Every past singular state lies on the flow-out of the contacts that are active at its
singularity. -/
theorem nonc_exists_at {x : Conf ι ν × Conf ι ν} (h : M.PastSingular x) :
    ∃ a, M.PastSingularAt a x := by
  obtain ⟨σ, hσ, h1, h2⟩ := h
  exact ⟨{c | ‖c.rel (x.1 - σ • x.2)‖ = 2 * M.radius}, σ, hσ, h1, h2, fun c => Iff.rfl⟩

theorem nonc_pastSingular {q V k : Conf ι ν} {μ : ℝ} (hμ : 0 < μ) (hk : NoncNull M k)
    (h : M.PastSingular (q, V)) : M.PastSingular (q, μ • V + k) := by
  obtain ⟨a, ha⟩ := nonc_exists_at h
  obtain ⟨σ, hσ, h1, h2, -⟩ := nonc_pastSingularAt hμ hk ha
  exact ⟨σ, hσ, h1, h2⟩

/-! ### The projection onto `𝒵` along the common translations -/

variable (M) in
/-- The common translation along the periodic axes with the total momentum of `V`. -/
@[expose] noncomputable def noncShift (V : Conf ι ν) : Conf ι ν := fun _ =>
  WithLp.toLp 2 fun s => if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j

theorem noncShift_apply (V : Conf ι ν) (i : ι) (s : Fin ν) :
    noncShift M V i s = if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j := rfl

theorem noncNull_shift (V : Conf ι ν) : NoncNull M (noncShift M V) := by
  intro e
  ext s
  rw [relVel_apply, noncShift_apply, noncShift_apply]
  by_cases hs : s ∈ M.box
  · simp [hs]
  · simp [hs, e.parity s hs]

theorem noncShift_eq_zero {V : Conf ι ν} (h : V ∈ M.velSpace) : noncShift M V = 0 := by
  funext i
  ext s
  rw [noncShift_apply]
  by_cases hs : s ∈ M.box
  · simp [hs]
  · rw [ite_eq_right hs, show ∑ j, M.mass j * V j s = 0 from h s hs, zero_div]; rfl

theorem noncShift_add_smul (c : ℝ) (V w : Conf ι ν) :
    noncShift M (c • V + w) = c • noncShift M V + noncShift M w := by
  funext i
  ext s
  simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, noncShift_apply,
    smul_eq_mul]
  by_cases hs : s ∈ M.box
  · simp [hs]
  · simp only [ite_eq_right hs]
    have : ∑ j, M.mass j * (c * V j s + w j s) =
        c * ∑ j, M.mass j * V j s + ∑ j, M.mass j * w j s := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [this]; ring

theorem nonc_sub_shift_mem (V : Conf ι ν) : V - noncShift M V ∈ M.velSpace := by
  intro s hs
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  have hm : 0 < ∑ j, M.mass j :=
    Finset.sum_pos (fun j _ => M.mass_pos j) Finset.univ_nonempty
  simp only [Pi.sub_apply, PiLp.sub_apply, noncShift_apply, ite_eq_right hs, mul_sub,
    Finset.sum_sub_distrib, ← Finset.sum_mul]
  field_simp
  simp

theorem noncShift_shift (V : Conf ι ν) : noncShift M (noncShift M V) = noncShift M V := by
  have h1 := noncShift_eq_zero (nonc_sub_shift_mem (M := M) V)
  have h2 := noncShift_add_smul (M := M) (-1) (noncShift M V) V
  rw [show (-1 : ℝ) • noncShift M V + V = V - noncShift M V by module, h1] at h2
  have h3 : noncShift M V - noncShift M (noncShift M V) = 0 := by rw [h2]; module
  exact (sub_eq_zero.1 h3).symm

theorem continuous_noncShift : Continuous (noncShift M : Conf ι ν → Conf ι ν) := by
  refine continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
  by_cases hs : s ∈ M.box
  · simp only [ite_eq_left hs]; exact continuous_const
  · simp only [ite_eq_right hs]; fun_prop

theorem continuous_nonc_massNorm : Continuous (M.massNorm : Conf ι ν → ℝ) := by
  unfold massNorm massInner; fun_prop

theorem nonc_massNorm_pos {V : Conf ι ν} (h : V ≠ 0) : 0 < M.massNorm V :=
  Real.sqrt_pos.2 (mInner_self_pos h)

theorem nonc_massNorm_smul {c : ℝ} (hc : 0 ≤ c) (V : Conf ι ν) :
    M.massNorm (c • V) = c * M.massNorm V := by
  unfold massNorm
  rw [mInner_smul_left, mInner_smul_right, ← mul_assoc, Real.sqrt_mul (mul_self_nonneg c),
    Real.sqrt_mul_self hc]

theorem nonc_massNorm_of_kinetic {V : Conf ι ν} (h : M.kinetic V = 1 / 2) : M.massNorm V = 1 := by
  have : M.massInner V V = 1 := by unfold kinetic at h; linarith
  rw [massNorm, this, Real.sqrt_one]

theorem nonc_kinetic_unit {V : Conf ι ν} (h : V ≠ 0) :
    M.kinetic ((M.massNorm V)⁻¹ • V) = 1 / 2 := by
  have h1 := mInner_self_pos (M := M) h
  have h2 : M.massNorm V * M.massNorm V = M.massInner V V := Real.mul_self_sqrt h1.le
  have h3 := (nonc_massNorm_pos (M := M) h).ne'
  unfold kinetic
  rw [mInner_smul_left, mInner_smul_right, ← h2]
  field_simp

variable (M) in
/-- The projection to energy `1/2` in `𝒵`: the common translation is removed and the velocity is
rescaled. -/
@[expose] noncomputable def noncUnit (x : Conf ι ν × Conf ι ν) : Conf ι ν × Conf ι ν :=
  (x.1, (M.massNorm (x.2 - noncShift M x.2))⁻¹ • (x.2 - noncShift M x.2))

variable (M) in
/-- The cone over the energy surface part of a set of states. -/
@[expose] noncomputable def noncCone (S : Set (Conf ι ν × Conf ι ν)) : Set (Conf ι ν × Conf ι ν) :=
  {x | x.2 - noncShift M x.2 ≠ 0} ∩ noncUnit M ⁻¹' S

theorem isOpen_noncCone {S : Set (Conf ι ν × Conf ι ν)} (hS : IsOpen S) :
    IsOpen (noncCone M S) := by
  have h1 : Continuous fun x : Conf ι ν × Conf ι ν => x.2 - noncShift M x.2 :=
    continuous_snd.sub (continuous_noncShift.comp continuous_snd)
  refine ContinuousOn.isOpen_inter_preimage ?_ (isOpen_ne_fun h1 continuous_const) hS
  have h2 : ContinuousOn (fun x : Conf ι ν × Conf ι ν => (M.massNorm (x.2 - noncShift M x.2))⁻¹)
      {x | x.2 - noncShift M x.2 ≠ 0} :=
    ((continuous_nonc_massNorm.comp h1).continuousOn).inv₀ fun x hx => (nonc_massNorm_pos hx).ne'
  exact continuous_fst.continuousOn.prodMk (h2.smul h1.continuousOn)

/-- The projected state has energy `1/2` and lies in `𝒵`. -/
theorem noncUnit_mem {x : Conf ι ν × Conf ι ν} (h : x.2 - noncShift M x.2 ≠ 0) :
    (noncUnit M x).2 ∈ M.velSpace ∧ M.kinetic (noncUnit M x).2 = 1 / 2 :=
  ⟨M.velSpace.smul_mem _ (nonc_sub_shift_mem x.2), nonc_kinetic_unit h⟩

/-- The projection of `(q, c V + κ w)` for a state `(q, V)` of energy `1/2` in `𝒵`. -/
theorem noncUnit_smul_add {q V : Conf ι ν} (hV : V ∈ M.velSpace) (hK : M.kinetic V = 1 / 2)
    {c : ℝ} (hc : 0 < c) (w : Conf ι ν) :
    c • V + noncShift M w - noncShift M (c • V + noncShift M w) ≠ 0 ∧
      noncUnit M (q, c • V + noncShift M w) = (q, V) := by
  have h1 : c • V + noncShift M w - noncShift M (c • V + noncShift M w) = c • V := by
    rw [noncShift_add_smul, noncShift_eq_zero hV, noncShift_shift]; module
  have h2 : M.massNorm (c • V) = c := by
    rw [nonc_massNorm_smul hc.le, nonc_massNorm_of_kinetic hK, mul_one]
  refine ⟨fun h => ?_, ?_⟩
  · rw [h1] at h
    rw [h] at h2
    simp only [massNorm, mInner_zero_left, Real.sqrt_zero] at h2
    exact hc.ne h2
  · unfold noncUnit
    simp only [h1, h2]
    rw [smul_smul, inv_mul_cancel₀ hc.ne', one_smul]

theorem noncUnit_self {x : Conf ι ν × Conf ι ν} (hV : x.2 ∈ M.velSpace)
    (hK : M.kinetic x.2 = 1 / 2) : x.2 - noncShift M x.2 ≠ 0 ∧ noncUnit M x = x := by
  have h := noncUnit_smul_add (q := x.1) hV hK one_pos 0
  rw [noncShift_eq_zero M.velSpace.zero_mem, add_zero, one_smul] at h
  exact h

/-- A state is recovered from its projection by a rescaling and a common translation. -/
theorem noncUnit_recover {x : Conf ι ν × Conf ι ν} (h : x.2 - noncShift M x.2 ≠ 0) :
    x = ((noncUnit M x).1,
      M.massNorm (x.2 - noncShift M x.2) • (noncUnit M x).2 + noncShift M x.2) := by
  refine Prod.ext rfl ?_
  change x.2 = M.massNorm (x.2 - noncShift M x.2) •
    ((M.massNorm (x.2 - noncShift M x.2))⁻¹ • (x.2 - noncShift M x.2)) + noncShift M x.2
  rw [smul_smul, mul_inv_cancel₀ (nonc_massNorm_pos h).ne', one_smul, sub_add_cancel]

theorem isPreconnected_noncCone {S : Set (Conf ι ν × Conf ι ν)}
    (hS : IsPreconnected (S ∩ {x | x.2 ∈ M.velSpace ∧ M.kinetic x.2 = 1 / 2})) :
    IsPreconnected (noncCone M S) := by
  have h1 := ((hS.prod (isPreconnected_Ioi (a := (0 : ℝ)))).prod
    (isPreconnected_univ (α := Conf ι ν))).image
    (fun p => (p.1.1.1, p.1.2 • p.1.1.2 + noncShift M p.2)) (by
      have := continuous_noncShift (M := M)
      fun_prop)
  convert h1 using 1
  ext x
  constructor
  · rintro ⟨hx, hxS⟩
    exact ⟨((noncUnit M x, M.massNorm (x.2 - noncShift M x.2)), x.2),
      ⟨⟨⟨hxS, noncUnit_mem hx⟩, nonc_massNorm_pos hx⟩, mem_univ _⟩, (noncUnit_recover hx).symm⟩
  · rintro ⟨⟨⟨y, c⟩, w⟩, ⟨⟨⟨hyS, hyV, hyK⟩, hc⟩, _⟩, rfl⟩
    have h2 := noncUnit_smul_add (q := y.1) hyV hyK hc w
    refine ⟨h2.1, ?_⟩
    change noncUnit M (y.1, c • y.2 + noncShift M w) ∈ S
    rw [h2.2]
    exact hyS

/-! ### Energy `1/2` -/

variable (cs : Fin n → M.Contact) in
/-- **Proposition 6.10** (non-coincidence). On a connected chart `U` of states of energy `1/2` in
`𝒵` that follow a fixed word, starting in the very first free flight after a simple past
singularity, no nonempty open part of a single past singular flow-out, given by the set `a` of the
contacts at the singularity, is contained in the set where the neutral dimension of the word exceeds
its minimum on the chart. -/
theorem noncoincidence {U : Set (Conf ι ν × Conf ι ν)} (hU : IsOpen U)
    (hUc : IsPreconnected (U ∩ {x | x.2 ∈ M.velSpace ∧ M.kinetic x.2 = 1 / 2}))
    (hf : ∀ x ∈ U, x.2 ∈ M.velSpace → M.kinetic x.2 = 1 / 2 → FollowsWord cs x)
    {G : Set (Conf ι ν × Conf ι ν)} (hG : IsOpen G) (hGU : G ⊆ U)
    {a : Set M.Contact}
    (hne : ∃ x ∈ G, x.2 ∈ M.velSpace ∧ M.kinetic x.2 = 1 / 2 ∧ M.PastSingularAt a x) :
    ¬ ∀ x ∈ G, x.2 ∈ M.velSpace → M.kinetic x.2 = 1 / 2 → M.PastSingularAt a x →
      ∃ y ∈ U, y.2 ∈ M.velSpace ∧ M.kinetic y.2 = 1 / 2 ∧ neutralDim cs y < neutralDim cs x := by
  intro hall
  obtain ⟨x₀, hx₀G, hx₀V, hx₀K, hx₀S⟩ := hne
  have hself : ∀ {S : Set (Conf ι ν × Conf ι ν)} {x : Conf ι ν × Conf ι ν}, x ∈ S →
      x.2 ∈ M.velSpace → M.kinetic x.2 = 1 / 2 → x ∈ noncCone M S := by
    intro S x hx hV hK
    have h := noncUnit_self hV hK
    exact ⟨h.1, by rw [mem_preimage, h.2]; exact hx⟩
  have hunit : ∀ x ∈ noncCone M U, FollowsWord cs (noncUnit M x) := fun x hx =>
    hf _ hx.2 (noncUnit_mem hx.1).1 (noncUnit_mem hx.1).2
  have hfollow : ∀ x ∈ noncCone M U, FollowsWord cs x := by
    intro x hx
    rw [noncUnit_recover hx.1]
    exact nonc_followsWord cs (nonc_massNorm_pos hx.1) (noncNull_shift x.2) (hunit x hx)
  obtain ⟨x, hxG, hxU, hxS, hmin⟩ := exists_generic_singular_state cs (isOpen_noncCone hU)
    (isPreconnected_noncCone hUc) hfollow (hself (hGU hx₀G) hx₀V hx₀K) hx₀S
    ((isOpen_noncCone hG).mem_nhds (hself hx₀G hx₀V hx₀K))
  have hdim : neutralDim cs x = neutralDim cs (noncUnit M x) := by
    conv_lhs => rw [noncUnit_recover hxU.1]
    exact nonc_neutralDim cs (nonc_massNorm_pos hxU.1) (noncNull_shift x.2) (hunit x hxU)
  have hsing : M.PastSingularAt a (noncUnit M x) := by
    have h1 := nonc_pastSingularAt (q := x.1) (V := x.2)
      (inv_pos.2 (nonc_massNorm_pos (M := M) hxU.1))
      (noncNull_smul (-(M.massNorm (x.2 - noncShift M x.2))⁻¹) (noncNull_shift x.2)) hxS
    have h2 : noncUnit M x = (x.1, (M.massNorm (x.2 - noncShift M x.2))⁻¹ • x.2 +
        (-(M.massNorm (x.2 - noncShift M x.2))⁻¹) • noncShift M x.2) := by
      unfold noncUnit
      rw [smul_sub, neg_smul, sub_eq_add_neg]
    rw [h2]
    exact h1
  obtain ⟨y, hyU, hyV, hyK, hlt⟩ := hall _ hxG.2 (noncUnit_mem hxU.1).1 (noncUnit_mem hxU.1).2 hsing
  have h3 := hmin y (hself hyU hyV hyK)
  omega

end Final

alias exists_generic_singular_state := Final.exists_generic_singular_state
alias noncoincidence := Final.noncoincidence

end Model

end HardBallsBox
