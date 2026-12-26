-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Top
public import HardBallsBox.SlimDefs
public import HardBallsBox.Proofs.OutgoingRegular
public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Stable

/-!
# The states that run into a singularity lie on countably many hypersurfaces

For each list of contacts and each type of a singular hit at its end the states are zeros of an
explicit analytic function, whose conormal has a positive quadratic form. The condition on the
quadratic form is open, so that the zeros in a suitable open set form an analytic hypersurface.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The conormal of a linear functional -/

variable (M) in
/-- The vector that represents a linear functional in the mass inner product. -/
noncomputable def fcovRep (L : Conf ι ν →L[ℝ] ℝ) : Conf ι ν := fun i =>
  (M.mass i)⁻¹ • WithLp.toLp 2 fun s => L (Pi.single i (EuclideanSpace.single s (1 : ℝ)))

theorem fcovRep_apply (L : Conf ι ν →L[ℝ] ℝ) (p : Conf ι ν) :
    M.massInner (fcovRep M L) p = L p := by
  have h1 : p = ∑ i, ∑ s, p i s • (Pi.single i (EuclideanSpace.single s (1 : ℝ)) : Conf ι ν) := by
    funext k
    ext t
    simp only [Finset.sum_apply, Pi.smul_apply, WithLp.ofLp_sum, WithLp.ofLp_smul, smul_eq_mul]
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single t]
      · simp
      · intro s _ hs; simp [Ne.symm hs]
      · simp
    · intro i _ hi
      refine Finset.sum_eq_zero fun s _ => ?_
      rw [Pi.single_eq_of_ne (Ne.symm hi)]
      simp
    · simp
  conv_rhs => rw [h1]
  rw [map_sum]
  unfold massInner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  rw [show fcovRep M L i = (M.mass i)⁻¹ • WithLp.toLp 2 fun s =>
      L (Pi.single i (EuclideanSpace.single s (1 : ℝ))) from rfl, real_inner_smul_left, ← mul_assoc,
    mul_inv_cancel₀ (M.mass_pos i).ne', one_mul, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun s _ => by simp [mul_comm]

theorem fcovRep_continuous : Continuous (fcovRep M) := by
  refine continuous_pi fun i => ?_
  have h1 : Continuous fun L : Conf ι ν →L[ℝ] ℝ => fun s : Fin ν =>
      L (Pi.single i (EuclideanSpace.single s (1 : ℝ))) := continuous_pi fun s =>
    (ContinuousLinearMap.apply ℝ ℝ
      (Pi.single i (EuclideanSpace.single s (1 : ℝ)) : Conf ι ν)).continuous
  have h2 : Continuous fun L : Conf ι ν →L[ℝ] ℝ => (WithLp.toLp 2 fun s : Fin ν =>
      L (Pi.single i (EuclideanSpace.single s (1 : ℝ))) : EuclideanSpace ℝ (Fin ν)) :=
    (PiLp.continuous_toLp 2 fun _ : Fin ν => ℝ).comp h1
  exact h2.const_smul ((M.mass i)⁻¹)

variable (M) in
/-- The quadratic form of the conormal of a linear functional on the states. -/
noncomputable def fcovForm (L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ) : ℝ :=
  M.massInner (fcovRep M (L.comp (ContinuousLinearMap.inl ℝ _ _)))
    (fcovRep M (L.comp (ContinuousLinearMap.inr ℝ _ _)))

theorem fcovForm_continuous : Continuous (fcovForm M) := by
  have h1 : ∀ T : Conf ι ν →L[ℝ] Conf ι ν × Conf ι ν,
      Continuous fun L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ => fcovRep M (L.comp T) := fun T =>
    (fcovRep_continuous (M := M)).comp (continuous_id.clm_comp continuous_const)
  exact continuous_iff_continuousAt.2 fun L =>
    stab_tendsto_mInner ((h1 _).tendsto L) ((h1 _).tendsto L)

theorem fcov_split (L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ) (ξ : Conf ι ν × Conf ι ν) :
    L ξ = M.massInner (fcovRep M (L.comp (ContinuousLinearMap.inl ℝ _ _))) ξ.1 +
      M.massInner (fcovRep M (L.comp (ContinuousLinearMap.inr ℝ _ _))) ξ.2 := by
  rw [fcovRep_apply, fcovRep_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
    ← map_add]
  simp

theorem fcovForm_eq {L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ} {a b : Conf ι ν}
    (h : ∀ ξ, L ξ = M.massInner a ξ.1 + M.massInner b ξ.2) : fcovForm M L = M.massInner a b := by
  have huniq : ∀ x y : Conf ι ν, (∀ p, M.massInner x p = M.massInner y p) → x = y := by
    intro x y hxy
    refine sub_eq_zero.1 (mInner_self_eq_zero (M := M).1 ?_)
    rw [mInner_sub_left, hxy, sub_self]
  have h1 : fcovRep M (L.comp (ContinuousLinearMap.inl ℝ _ _)) = a := huniq _ _ fun p => by
    rw [fcovRep_apply, ContinuousLinearMap.comp_apply, h]; simp
  have h2 : fcovRep M (L.comp (ContinuousLinearMap.inr ℝ _ _)) = b := huniq _ _ fun p => by
    rw [fcovRep_apply, ContinuousLinearMap.comp_apply, h]; simp
  rw [fcovForm, h1, h2]

/-! ### The hypersurface of a function -/

/-- The interior states at which the function is analytic with a conormal of positive form. -/
def fcovDom (M : Model ι ν) (φ : Conf ι ν × Conf ι ν → ℝ) : Set (Conf ι ν × Conf ι ν) :=
  {x | M.UStrict x.1 ∧ AnalyticAt ℝ φ x ∧ 0 < fcovForm M (fderiv ℝ φ x)}

theorem fcov_isPos (φ : Conf ι ν × Conf ι ν → ℝ) :
    M.IsPosHypersurface {x ∈ fcovDom M φ | φ x = 0} := by
  refine ⟨fcovDom M φ, φ, ?_, fun x hx => hx.1, fun x hx => hx.2.1, fun x hx _ => ?_, rfl⟩
  · refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    filter_upwards [continuousAt_fst.eventually ((Brid.isOpen_uStrict M).mem_nhds hx.1),
      hx.2.1.eventually_analyticAt, ((fcovForm_continuous (M := M)).continuousAt.comp
        hx.2.1.fderiv.continuousAt).eventually (lt_mem_nhds hx.2.2)] with y h1 h2 h3
    exact ⟨h1, h2, h3⟩
  · exact ⟨_, _, hx.2.2, fcov_split _⟩

/-! ### Analyticity of the functions of a singular hit -/

theorem fcov_hitTime {c : M.Contact} {q V : Conf ι ν} {s : ℝ}
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) : AnalyticAt ℝ c.hitTime (q, V) := by
  have ht : c.hitTime (q, V) = s := c.hitTime_eq h h'
  exact (Phys.contDiffAt_hitTime c (z := (q, V)) (by rw [ht]; exact h)
    (by rw [ht]; exact h')).analyticAt

theorem fcov_hitState {c : M.Contact} {q V : Conf ι ν} {s : ℝ}
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) : AnalyticAt ℝ c.hitState (q, V) := by
  have ht : c.hitTime (q, V) = s := c.hitTime_eq h h'
  exact (Phys.contDiffAt_hitState c (z := (q, V)) (by rw [ht]; exact h)
    (by rw [ht]; exact h')).analyticAt

open Outr in
theorem fcov_singularHit {q V : Conf ι ν} {s : ℝ} (hs : 0 < s)
    (hfree : ∀ u ∈ Ioo 0 s, M.UStrict (q + u • V)) (hsing : M.SingularHit (q + s • V) V) :
    ∃ j : EndType M, PosConormal M (endFun j) (q, V) ∧ AnalyticAt ℝ (endFun j) (q, V) := by
  obtain ⟨⟨c, hc⟩, hnot⟩ := hsing
  by_cases htan : ∃ c : M.Contact, ‖c.rel (q + s • V)‖ = 2 * M.radius ∧
      inner ℝ (c.rel (q + s • V)) (c.e.relVel V) = 0
  · obtain ⟨c, h1, h2⟩ := htan
    exact ⟨_, outr_tangency hs h1 h2 (outr_incoming hs hfree h1).1,
      (c.contDiff_singPoly (N := ω)).contDiffAt.analyticAt⟩
  have hinc : ∀ c : M.Contact, ‖c.rel (q + s • V)‖ = 2 * M.radius →
      inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0 := fun c h1 =>
    lt_of_le_of_ne (outr_incoming hs hfree h1).2 fun h2 => htan ⟨c, h1, h2⟩
  obtain ⟨c', hne, hc'⟩ : ∃ c' : M.Contact, c' ≠ c ∧ ‖c'.rel (q + s • V)‖ = 2 * M.radius := by
    by_contra h1
    push Not at h1
    exact hnot ⟨c, ⟨hc, fun c' h2 => lt_of_le_of_ne (outr_le_rel hs hfree c') (h1 c' h2).symm⟩,
      hinc c hc⟩
  by_cases hli : LinearIndependent ℝ
      ![c.e.lift (c.rel (q + s • V)), c'.e.lift (c'.rel (q + s • V))]
  · exact ⟨_, outr_double hs hc (hinc c hc) hc' (hinc c' hc') hli,
      (fcov_hitTime hc (hinc c hc)).sub (fcov_hitTime hc' (hinc c' hc'))⟩
  · obtain ⟨t, ht⟩ := outr_dependent hne.symm hc (hinc c hc) hc' (hinc c' hc') hli
    refine ⟨_, outr_corner hs hc (hinc c hc) ht, ?_⟩
    have h1 := (fcov_hitTime hc (hinc c hc)).contDiffAt (n := ω)
    have e1 : ContDiffAt ℝ ω (fun x : Conf ι ν × Conf ι ν => x.1 + c.hitTime x • x.2) (q, V) :=
      contDiffAt_fst.add (h1.smul contDiffAt_snd)
    exact ((EuclideanSpace.proj (𝕜 := ℝ) t).contDiff.contDiffAt.comp (q, V)
      (((relL c.e).contDiff.contDiffAt.comp (q, V) e1).sub contDiffAt_const)).analyticAt

open Outr in
theorem fcov_endsSingular (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    EndsSingular q V s l →
    ∃ j : EndType M, PosConormal M (fun x => endFun j (runHits (l.map Prod.fst) x)) (q, V) ∧
      AnalyticAt ℝ (fun x => endFun j (runHits (l.map Prod.fst) x)) (q, V) := by
  induction l with
  | nil => intro q V s h; exact fcov_singularHit h.1 h.2.1 h.2.2
  | cons a l ih =>
    intro q V s h
    obtain ⟨h1, -, h3, h4, h5⟩ := h
    obtain ⟨j, hj, ha⟩ := ih _ _ _ h5
    refine ⟨j, hj.comp_hitState h1 h3.1 h4, ?_⟩
    rw [← Phys.hitState_eq h3.1 h4] at ha
    exact AnalyticAt.comp (g := fun x => endFun j (runHits (l.map Prod.fst) x))
      (f := a.1.hitState) ha (fcov_hitState h3.1 h4)

/-- The interior states that run into a singularity after a regular word lie on countably many analytic
hypersurfaces with a positive quadratic form. -/
theorem futureSingular_cover (M : Model ι ν) :
    ∃ K : ℕ → Set (Conf ι ν × Conf ι ν), (∀ i, M.IsPosHypersurface (K i)) ∧
      ∀ y : Conf ι ν × Conf ι ν, M.UStrict y.1 →
        (∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular y.1 y.2 s l) → ∃ i, y ∈ K i := by
  have : Countable M.Contact := Brid.countable_contact M
  let φ : Option (Outr.EndType M × List M.Contact) → Conf ι ν × Conf ι ν → ℝ := fun a x =>
    match a with
    | none => 0
    | some p => Outr.endFun p.1 (Outr.runHits p.2 x)
  obtain ⟨e, he⟩ := exists_surjective_nat (Option (Outr.EndType M × List M.Contact))
  refine ⟨fun i => {x ∈ fcovDom M (φ (e i)) | φ (e i) x = 0}, fun i => fcov_isPos _, ?_⟩
  rintro ⟨q, V⟩ hy ⟨s, l, hl⟩
  obtain ⟨j, ⟨h0, -, a, -, b, -, -, hab, hd⟩, ha⟩ := fcov_endsSingular l q V s hl
  obtain ⟨i, hi⟩ := he (some (j, l.map Prod.fst))
  refine ⟨i, ?_⟩
  change (q, V) ∈ {x ∈ fcovDom M (φ (e i)) | φ (e i) x = 0}
  rw [hi]
  exact ⟨⟨hy, ha, by rw [fcovForm_eq hd]; exact hab⟩, h0⟩

end Model

end HardBallsBox
