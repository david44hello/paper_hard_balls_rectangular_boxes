-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.FlowDerivative

/-!
# Persistence of regular words

A state that follows a word has a neighbourhood of states that follow the same word, and the state
after a fixed time has the tangent map of the word as its derivative.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem redMass_pos (e : M.Symbol) : 0 < e.redMass := by
  unfold Symbol.redMass
  have := M.mass_pos e.i
  have := M.mass_pos e.j
  positivity

/-- The relative projection of a generator. -/
theorem relVel_lift (e : M.Symbol) (z : EuclideanSpace ℝ (Fin ν)) : e.relVel (e.lift z) = z := by
  have hi := M.mass_pos e.i
  have hj := M.mass_pos e.j
  have hne := e.ne
  have h1 : ∀ s t, e.gen s e.i t = if t = s then (M.mass e.i)⁻¹ else 0 := by
    intro s t
    simp [Symbol.gen, Pi.single_eq_of_ne hne, PiLp.single_apply]
  have h2 : ∀ s t, e.gen s e.j t =
      if t = s then -(((e.ε s : ℤ) : ℝ) * (M.mass e.j)⁻¹) else 0 := by
    intro s t
    have h3 : e.gen s e.j =
        -((((e.ε s : ℤ) : ℝ) * (M.mass e.j)⁻¹) • EuclideanSpace.single s (1 : ℝ)) := by
      simp [Symbol.gen, Pi.single_eq_of_ne hne.symm]
    rw [h3]
    by_cases h : t = s <;> simp [PiLp.single_apply, h]
  ext t
  change e.lift z e.i t - ((e.ε t : ℤ) : ℝ) * e.lift z e.j t = z t
  have h3 : ∀ a, e.lift z a t = e.redMass * ∑ s, z s * e.gen s a t := by
    intro a
    change (e.redMass • ∑ s, z s • e.gen s) a t = _
    simp only [Pi.smul_apply, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  rw [h3, h3]
  simp only [h1, h2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h4 : ((e.ε t : ℤ) : ℝ) * ((e.ε t : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (e.ε t) with h | h <;> simp [h]
  unfold Symbol.redMass
  field_simp
  linear_combination (M.mass e.i * z t) * h4

/-- The normal component of the relative velocity changes its sign at a collision. -/
theorem Contact.inner_rel_out (c : M.Contact) (q V : Conf ι ν) (h : ‖c.rel q‖ = 2 * M.radius) :
    inner ℝ (c.rel q) (c.e.relVel (c.out q V)) = -inner ℝ (c.rel q) (c.e.relVel V) := by
  have hr := M.radius_pos
  rw [c.out_eq, map_sub, map_smul, relVel_lift, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, h]
  field_simp
  ring

/-- Contacts that are avoided along a compact flight are avoided along nearby flights. -/
theorem eventually_flight (E : Set M.Contact) {q₀ V₀ : Conf ι ν} {s₀ : ℝ} (hs : 0 < s₀)
    (h : ∀ u ∈ Icc 0 s₀, ∀ c : M.Contact, c ∉ E → 2 * M.radius < ‖c.rel (q₀ + u • V₀)‖) :
    ∀ᶠ x : (Conf ι ν × Conf ι ν) × ℝ in 𝓝 ((q₀, V₀), s₀), ∀ u ∈ Icc 0 x.2,
      ∀ c : M.Contact, c ∉ E → 2 * M.radius < ‖c.rel (x.1.1 + u • x.1.2)‖ := by
  have h1 : ∀ᶠ x : (Conf ι ν × Conf ι ν) × ℝ in 𝓝 ((q₀, V₀), s₀), ∀ θ ∈ Icc (0 : ℝ) 1,
      x.1.1 + (θ * x.2) • x.1.2 ∈ {q : Conf ι ν | ∀ c : M.Contact, c ∉ E →
        2 * M.radius < ‖c.rel q‖} := by
    refine isCompact_Icc.eventually_forall_of_forall_eventually fun θ hθ => ?_
    have hc : Continuous fun z : ((Conf ι ν × Conf ι ν) × ℝ) × ℝ =>
        z.1.1.1 + (z.2 * z.1.2) • z.1.1.2 := by fun_prop
    refine hc.continuousAt.eventually ((isOpen_avoid E).mem_nhds ?_)
    exact h (θ * s₀) ⟨mul_nonneg hθ.1 hs.le, by nlinarith [hθ.2]⟩
  have h2 : ∀ᶠ x : (Conf ι ν × Conf ι ν) × ℝ in 𝓝 ((q₀, V₀), s₀), 0 < x.2 :=
    continuous_snd.continuousAt.eventually (lt_mem_nhds hs)
  filter_upwards [h1, h2] with x hx hx2 u hu
  have h3 := hx (u / x.2) ⟨div_nonneg hu.1 hx2.le, (div_le_one hx2).2 hu.2⟩
  rwa [div_mul_cancel₀ _ hx2.ne'] at h3

/-- After an outgoing contact the distance has grown. -/
theorem lt_norm_of_outgoing {y U : EuclideanSpace ℝ (Fin ν)} {D u : ℝ} (hD : 0 ≤ D) (hy : ‖y‖ = D)
    (h : 0 < inner ℝ y U) (hu : 0 < u) : D < ‖y + u • U‖ := by
  rw [← sq_lt_sq₀ hD (norm_nonneg _), norm_add_smul_sq, hy]
  have : 0 < 2 * u * inner ℝ y U := by positivity
  have : 0 ≤ u ^ 2 * ‖U‖ ^ 2 := by positivity
  linarith

/-- The derivative of the state just after the hit, extrapolated from the hit time. -/
theorem Contact.hasFDerivAt_hitState (c : M.Contact) {q V : Conf ι ν} {s : ℝ}
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) :
    ∃ (Lσ : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ)
      (LH : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)),
      HasFDerivAt c.hitTime Lσ (q, V) ∧
      HasFDerivAt (fun z : Conf ι ν × Conf ι ν =>
        (z.1 + c.hitTime z • z.2, c.out (z.1 + c.hitTime z • z.2) z.2)) LH (q, V) ∧
      ∀ ξ, LH ξ = c.tangent (q + s • V) V (freeMap ι ν s ξ) +
        Lσ ξ • (c.out (q + s • V) V, 0) := by
  obtain ⟨Lσ, hσ, hLσ⟩ := c.hasFDerivAt_hitTime h h'
  have ht : c.hitTime (q, V) = s := c.hitTime_eq h h'
  have h1 : HasFDerivAt (fun z : Conf ι ν × Conf ι ν => z.1 + c.hitTime z • z.2)
      (ContinuousLinearMap.fst ℝ (Conf ι ν) (Conf ι ν) +
        (s • ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν) + Lσ.smulRight V)) (q, V) := by
    have h2 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (q, V))).add
      (hσ.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := (q, V))))
    rw [ht] at h2
    exact h2
  set D₁ := ContinuousLinearMap.fst ℝ (Conf ι ν) (Conf ι ν) +
        (s • ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν) + Lσ.smulRight V) with hD₁
  have hy : HasFDerivAt (fun z : Conf ι ν × Conf ι ν => c.rel (z.1 + c.hitTime z • z.2))
      ((relL c.e).comp D₁) (q, V) :=
    ((relL c.e).hasFDerivAt.comp (q, V) h1).sub_const (M.shiftVec c.n)
  have hU : HasFDerivAt (fun z : Conf ι ν × Conf ι ν => c.e.relVel z.2)
      ((relL c.e).comp (ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν))) (q, V) :=
    (relL c.e).hasFDerivAt.comp (q, V) hasFDerivAt_snd
  have hin := (hy.inner ℝ hU).const_mul (2 / (2 * M.radius) ^ 2)
  have hl : HasFDerivAt (fun z : Conf ι ν × Conf ι ν => c.e.lift (c.rel (z.1 + c.hitTime z • z.2)))
      ((liftL c.e).comp ((relL c.e).comp D₁)) (q, V) :=
    (liftL c.e).hasFDerivAt.comp (q, V) hy
  have h2 := (hasFDerivAt_snd (𝕜 := ℝ) (p := (q, V))).sub (hin.smul hl)
  have h3 : HasFDerivAt (fun z : Conf ι ν × Conf ι ν => c.out (z.1 + c.hitTime z • z.2) z.2) _
      (q, V) := h2.congr_of_eventuallyEq (Eventually.of_forall fun z => by
        simp only [Contact.out_eq, Pi.sub_apply, Pi.smul_apply']
        )
  refine ⟨Lσ, _, hσ, h1.prodMk h3, ?_⟩
  rintro ⟨p, w⟩
  set P := p + s • w with hP
  have e1 : Lσ (p, w) = c.hitVar (q + s • V) V P := hLσ p w
  have e2 : freeMap ι ν s (p, w) = (P, w) := by simp [freeMap, hP]
  have e3 : D₁ (p, w) = P + Lσ (p, w) • V := by simp [hD₁, hP, add_assoc]
  have e4 : relL c.e (D₁ (p, w)) = c.contactVar (q + s • V) V P := by
    rw [e3, map_add, map_smul, relL_apply, relL_apply, Contact.contactVar_apply, e1]
  have e5 : inner ℝ (c.rel (q + s • V)) (c.e.relVel P) +
      Lσ (p, w) * inner ℝ (c.rel (q + s • V)) (c.e.relVel V) = 0 := by
    rw [e1, Contact.hitVar_apply]
    have := h'.ne
    field_simp
    ring
  rw [e2, Contact.tangent_apply]
  refine Prod.ext ?_ ?_
  · change D₁ (p, w) = c.out (q + s • V) P + Lσ (p, w) • c.out (q + s • V) V
    rw [e3, c.out_eq, c.out_eq]
    have : (2 / (2 * M.radius) ^ 2 * inner ℝ (c.rel (q + s • V)) (c.e.relVel P)) =
        -(Lσ (p, w) * (2 / (2 * M.radius) ^ 2 *
          inner ℝ (c.rel (q + s • V)) (c.e.relVel V))) := by
      linear_combination (2 / (2 * M.radius) ^ 2) * e5
    rw [this]
    module
  · simp only [Prod.snd_add, Prod.smul_snd, smul_zero, add_zero, ht]
    change w - ((2 / (2 * M.radius) ^ 2 * inner ℝ (c.rel (q + s • V)) (c.e.relVel V)) •
        c.e.lift (relL c.e (D₁ (p, w))) +
      (2 / (2 * M.radius) ^ 2 * (inner ℝ (c.rel (q + s • V)) (c.e.relVel w) +
        inner ℝ (relL c.e (D₁ (p, w))) (c.e.relVel V))) • c.e.lift (c.rel (q + s • V))) = _
    rw [e4, c.out_eq, Contact.kick_apply,
      real_inner_comm (c.e.relVel V) (c.contactVar (q + s • V) V P)]
    module

/-- **Persistence and differentiability of a regular word.** -/
theorem follows_persist (l : List (M.Contact × ℝ)) : ∀ (E : Set M.Contact) (q₀ V₀ : Conf ι ν)
    (s₀ : ℝ), E.Finite → Follows q₀ V₀ s₀ l →
    (∀ c : M.Contact, c ∉ E → 2 * M.radius < ‖c.rel q₀‖) →
    (∀ c ∈ E, ‖c.rel q₀‖ = 2 * M.radius ∧ 0 < inner ℝ (c.rel q₀) (c.e.relVel V₀)) →
    ∃ (G : (Conf ι ν × Conf ι ν) × ℝ → Conf ι ν × Conf ι ν)
      (L : ((Conf ι ν × Conf ι ν) × ℝ) →L[ℝ] (Conf ι ν × Conf ι ν)),
      HasFDerivAt G L ((q₀, V₀), totalTime s₀ l) ∧
      G ((q₀, V₀), totalTime s₀ l) = endState q₀ V₀ s₀ l ∧
      (∀ ξ δ, L (ξ, δ) = tangentMap q₀ V₀ s₀ l ξ + δ • ((endState q₀ V₀ s₀ l).2, 0)) ∧
      ∀ᶠ x : (Conf ι ν × Conf ι ν) × ℝ in 𝓝 ((q₀, V₀), totalTime s₀ l),
        (∀ c ∈ E, ‖c.rel x.1.1‖ = 2 * M.radius) → ∃ s l', l'.map Prod.fst = l.map Prod.fst ∧
          Follows x.1.1 x.1.2 s l' ∧ totalTime s l' = x.2 ∧ endState x.1.1 x.1.2 s l' = G x := by
  have hD : (0 : ℝ) ≤ 2 * M.radius := by have := M.radius_pos; positivity
  -- outgoing contacts stay outgoing
  have hout : ∀ (E : Set M.Contact) (q₀ V₀ : Conf ι ν) (T : ℝ), E.Finite →
      (∀ c ∈ E, ‖c.rel q₀‖ = 2 * M.radius ∧ 0 < inner ℝ (c.rel q₀) (c.e.relVel V₀)) →
      ∀ᶠ x : (Conf ι ν × Conf ι ν) × ℝ in 𝓝 ((q₀, V₀), T),
        ∀ c ∈ E, 0 < inner ℝ (c.rel x.1.1) (c.e.relVel x.1.2) := by
    intro E q₀ V₀ T hE h
    rw [Filter.eventually_all_finite hE]
    intro c hc
    have hcont : Continuous fun x : (Conf ι ν × Conf ι ν) × ℝ =>
        inner ℝ (c.rel x.1.1) (c.e.relVel x.1.2) :=
      (c.continuous_rel.comp (by fun_prop)).inner ((relL c.e).continuous.comp (by fun_prop))
    exact hcont.continuousAt.eventually (lt_mem_nhds (h c hc).2)
  induction l with
  | nil =>
    intro E q₀ V₀ s₀ hE hF h0 h1
    obtain ⟨hs, hfree⟩ := hF
    have hT : totalTime s₀ ([] : List (M.Contact × ℝ)) = s₀ := by simp [totalTime]
    rw [hT]
    have hd : HasFDerivAt (fun x : (Conf ι ν × Conf ι ν) × ℝ => (x.1.1 + x.2 • x.1.2, x.1.2)) _
        ((q₀, V₀), s₀) :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (q₀, V₀))).comp ((q₀, V₀), s₀) hasFDerivAt_fst |>.add
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := ((q₀, V₀), s₀))).smul
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := (q₀, V₀))).comp ((q₀, V₀), s₀) hasFDerivAt_fst))).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := (q₀, V₀))).comp ((q₀, V₀), s₀) hasFDerivAt_fst)
    refine ⟨fun x => (x.1.1 + x.2 • x.1.2, x.1.2), _, hd, rfl, ?_, ?_⟩
    · rintro ⟨p, w⟩ δ
      refine Prod.ext ?_ ?_
      · simp [tangentMap, freeMap, endState, add_assoc]
      · simp [tangentMap, freeMap, endState]
    · have e1 := eventually_flight (M := M) E (q₀ := q₀) (V₀ := V₀) hs (by
        intro u hu c hc
        rcases hu.1.eq_or_lt with rfl | hu0
        · simpa using h0 c hc
        · exact hfree u ⟨hu0, hu.2⟩ c)
      have e2 : ∀ᶠ x : (Conf ι ν × Conf ι ν) × ℝ in 𝓝 ((q₀, V₀), s₀), 0 < x.2 :=
        continuous_snd.continuousAt.eventually (lt_mem_nhds hs)
      filter_upwards [e1, e2, hout E q₀ V₀ s₀ hE h1] with x hx1 hx2 hx3 hstart
      refine ⟨x.2, [], rfl, ⟨hx2, fun u hu c => ?_⟩, by simp [totalTime], rfl⟩
      by_cases hc : c ∈ E
      · rw [c.rel_add_smul]
        exact lt_norm_of_outgoing hD (hstart c hc) (hx3 c hc) hu.1
      · exact hx1 u ⟨hu.1.le, hu.2⟩ c hc
  | cons a l ih =>
    intro E q₀ V₀ s₀ hE hF h0 h1
    obtain ⟨c₁, s₁⟩ := a
    obtain ⟨hs, hfree, honly, hinc, htail⟩ := hF
    simp only at honly hinc htail
    set q₁ := q₀ + s₀ • V₀ with hq₁
    set V₁ := c₁.out q₁ V₀ with hV₁
    obtain ⟨Lσ, LH, hσ, hH, hLH⟩ := c₁.hasFDerivAt_hitState honly.1 hinc
    have ht : c₁.hitTime (q₀, V₀) = s₀ := c₁.hitTime_eq honly.1 hinc
    obtain ⟨G', L', hG', hG'0, hL', hev'⟩ := ih {c₁} q₁ V₁ s₁ (Set.finite_singleton _) htail
      (fun c hc => honly.2 c hc) (by
        rintro c rfl
        exact ⟨honly.1, by rw [hV₁, c.inner_rel_out _ _ honly.1]; linarith⟩)
    set H : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν := fun z =>
      (z.1 + c₁.hitTime z • z.2, c₁.out (z.1 + c₁.hitTime z • z.2) z.2) with hHdef
    have hH0 : H (q₀, V₀) = (q₁, V₁) := by simp only [hHdef, ht, hV₁, hq₁]
    have hT : totalTime s₀ ((c₁, s₁) :: l) = s₀ + totalTime s₁ l := by simp [totalTime]
    set LK : ((Conf ι ν × Conf ι ν) × ℝ) →L[ℝ] ((Conf ι ν × Conf ι ν) × ℝ) :=
      (LH.comp (ContinuousLinearMap.fst ℝ (Conf ι ν × Conf ι ν) ℝ)).prod
        (ContinuousLinearMap.snd ℝ (Conf ι ν × Conf ι ν) ℝ -
          Lσ.comp (ContinuousLinearMap.fst ℝ (Conf ι ν × Conf ι ν) ℝ)) with hLK
    have hK : HasFDerivAt (fun x : (Conf ι ν × Conf ι ν) × ℝ => (H x.1, x.2 - c₁.hitTime x.1))
        LK ((q₀, V₀), totalTime s₀ ((c₁, s₁) :: l)) :=
      (hH.comp ((q₀, V₀), totalTime s₀ ((c₁, s₁) :: l)) hasFDerivAt_fst).prodMk
        (hasFDerivAt_snd.sub (HasFDerivAt.comp (g := c₁.hitTime) (f := Prod.fst)
          ((q₀, V₀), totalTime s₀ ((c₁, s₁) :: l)) hσ hasFDerivAt_fst))
    have hK0 : (fun x : (Conf ι ν × Conf ι ν) × ℝ => (H x.1, x.2 - c₁.hitTime x.1))
        ((q₀, V₀), totalTime s₀ ((c₁, s₁) :: l)) = ((q₁, V₁), totalTime s₁ l) := by
      simp only [hH0, ht, hT, add_sub_cancel_left]
    refine ⟨fun x => G' (H x.1, x.2 - c₁.hitTime x.1), L'.comp LK, ?_, ?_, ?_, ?_⟩
    · have h2 := hG'
      rw [← hK0] at h2
      exact HasFDerivAt.comp _ h2 hK
    · have := congrArg G' hK0
      simp only at this
      change G' (H (q₀, V₀), totalTime s₀ ((c₁, s₁) :: l) - c₁.hitTime (q₀, V₀)) = _
      rw [this, hG'0]; rfl
    · intro ξ δ
      change L' (LH ξ, δ - Lσ ξ) = _
      rw [hL', hLH, map_add, map_smul, tangentMap_flow l q₁ V₁ s₁ htail]
      change _ = tangentMap q₁ V₁ s₁ l (c₁.tangent q₁ V₀ (freeMap ι ν s₀ ξ)) +
        δ • ((endState q₁ V₁ s₁ l).2, 0)
      module
    · have hcK : ContinuousAt (fun x : (Conf ι ν × Conf ι ν) × ℝ => (H x.1, x.2 - c₁.hitTime x.1))
          ((q₀, V₀), totalTime s₀ ((c₁, s₁) :: l)) := hK.continuousAt
      have e1 : ∀ᶠ x : (Conf ι ν × Conf ι ν) × ℝ in 𝓝 ((q₀, V₀), totalTime s₀ ((c₁, s₁) :: l)),
          _ := hcK.eventually (by rw [hK0]; exact hev')
      have hcσ : ContinuousAt (fun x : (Conf ι ν × Conf ι ν) × ℝ => (x.1, c₁.hitTime x.1))
          ((q₀, V₀), totalTime s₀ ((c₁, s₁) :: l)) :=
        continuousAt_fst.prodMk (ContinuousAt.comp
          (f := fun x : (Conf ι ν × Conf ι ν) × ℝ => x.1) (g := c₁.hitTime)
          (x := ((q₀, V₀), totalTime s₀ ((c₁, s₁) :: l))) hσ.continuousAt continuousAt_fst)
      have e2 := hcσ.eventually (p := fun x : (Conf ι ν × Conf ι ν) × ℝ => ∀ u ∈ Icc 0 x.2,
          ∀ c : M.Contact, c ∉ E ∪ {c₁} → 2 * M.radius < ‖c.rel (x.1.1 + u • x.1.2)‖) (by
        simp only [ht]
        refine eventually_flight (M := M) (E ∪ {c₁}) hs ?_
        intro u hu c hc
        simp only [Set.mem_union, Set.mem_singleton_iff, not_or] at hc
        rcases hu.1.eq_or_lt with rfl | hu0
        · simpa using h0 c hc.1
        rcases hu.2.eq_or_lt with rfl | hu1
        · exact honly.2 c hc.2
        · exact hfree u ⟨hu0, hu1⟩ c)
      have e3 := hcσ.eventually (p := fun x : (Conf ι ν × Conf ι ν) × ℝ => 0 < x.2) (by
        simp only [ht]; exact continuous_snd.continuousAt.eventually (lt_mem_nhds hs))
      have hU : c₁.e.relVel V₀ ≠ 0 := by
        intro h; rw [h, inner_zero_right] at hinc; exact lt_irrefl _ hinc
      have hcU : Continuous fun x : (Conf ι ν × Conf ι ν) × ℝ => c₁.e.relVel x.1.2 :=
        (relL c₁.e).continuous.comp (by fun_prop)
      have hcR : Continuous fun x : (Conf ι ν × Conf ι ν) × ℝ => c₁.rel x.1.1 :=
        c₁.continuous_rel.comp (by fun_prop)
      have e4 : ∀ᶠ x : (Conf ι ν × Conf ι ν) × ℝ in 𝓝 ((q₀, V₀), totalTime s₀ ((c₁, s₁) :: l)),
          c₁.e.relVel x.1.2 ≠ 0 := hcU.continuousAt.eventually_ne hU
      have hcd : Continuous fun x : (Conf ι ν × Conf ι ν) × ℝ =>
          inner ℝ (c₁.rel x.1.1) (c₁.e.relVel x.1.2) ^ 2 -
            ‖c₁.e.relVel x.1.2‖ ^ 2 * (‖c₁.rel x.1.1‖ ^ 2 - (2 * M.radius) ^ 2) :=
        ((hcR.inner hcU).pow 2).sub ((hcU.norm.pow 2).mul ((hcR.norm.pow 2).sub continuous_const))
      have e5 : ∀ᶠ x : (Conf ι ν × Conf ι ν) × ℝ in 𝓝 ((q₀, V₀), totalTime s₀ ((c₁, s₁) :: l)),
          0 < inner ℝ (c₁.rel x.1.1) (c₁.e.relVel x.1.2) ^ 2 -
            ‖c₁.e.relVel x.1.2‖ ^ 2 * (‖c₁.rel x.1.1‖ ^ 2 - (2 * M.radius) ^ 2) := by
        refine hcd.continuousAt.eventually (lt_mem_nhds ?_)
        simp only
        rw [c₁.disc_eq honly.1]
        have := hinc.ne
        positivity
      filter_upwards [e1, e2, e3, e4, e5, hout E q₀ V₀ _ hE h1] with x x1 x2 x3 x4 x5 x6 hstart
      obtain ⟨hs1, hs2⟩ := c₁.hitTime_spec x4 x5
      obtain ⟨s', l', hl', hF', hT', hE'⟩ := x1 (by rintro c rfl; exact hs1)
      refine ⟨c₁.hitTime x.1, (c₁, s') :: l', by simp [hl'], ⟨x3, ?_, ⟨hs1, ?_⟩, hs2, hF'⟩, ?_, hE'⟩
      · intro u hu c
        by_cases hc : c ∈ E
        · rw [c.rel_add_smul]
          exact lt_norm_of_outgoing hD (hstart c hc) (x6 c hc) hu.1
        by_cases hc1 : c = c₁
        · subst hc1
          have h6 : c.rel (x.1.1 + u • x.1.2) =
              c.rel (x.1.1 + c.hitTime x.1 • x.1.2) + (c.hitTime x.1 - u) • (-c.e.relVel x.1.2) := by
            rw [c.rel_add_smul, c.rel_add_smul]; module
          rw [h6]
          exact lt_norm_of_outgoing hD hs1 (by rw [inner_neg_right]; linarith)
            (sub_pos.2 hu.2)
        · exact x2 u ⟨hu.1.le, hu.2.le⟩ c (by simp [hc, hc1])
      · intro c hc1
        by_cases hc : c ∈ E
        · rw [c.rel_add_smul]
          exact lt_norm_of_outgoing hD (hstart c hc) (x6 c hc) x3
        · exact x2 _ ⟨x3.le, le_rfl⟩ c (by simp [hc, hc1])
      · have h7 : totalTime (c₁.hitTime x.1) ((c₁, s') :: l') =
            c₁.hitTime x.1 + totalTime s' l' := by simp [totalTime]
        rw [h7, hT']; ring

/-- The version for a start in the interior and a fixed terminal time. -/
theorem follows_persist_strict {l : List (M.Contact × ℝ)} {q₀ V₀ : Conf ι ν} {s₀ : ℝ}
    (hF : Follows q₀ V₀ s₀ l) (h0 : M.UStrict q₀) :
    ∃ F : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν,
      HasFDerivAt F (LinearMap.toContinuousLinearMap (tangentMap q₀ V₀ s₀ l)) (q₀, V₀) ∧
      F (q₀, V₀) = endState q₀ V₀ s₀ l ∧
      ∀ᶠ z : Conf ι ν × Conf ι ν in 𝓝 (q₀, V₀), M.UStrict z.1 ∧ ∃ s l',
        l'.map Prod.fst = l.map Prod.fst ∧ Follows z.1 z.2 s l' ∧
        totalTime s l' = totalTime s₀ l ∧ endState z.1 z.2 s l' = F z := by
  obtain ⟨G, L, hG, hG0, hL, hev⟩ := follows_persist l ∅ q₀ V₀ s₀ Set.finite_empty hF
    (fun c _ => h0 c) (by simp)
  have hj : HasFDerivAt (fun z : Conf ι ν × Conf ι ν => (z, totalTime s₀ l))
      ((ContinuousLinearMap.id ℝ _).prod 0) (q₀, V₀) :=
    (hasFDerivAt_id _).prodMk (hasFDerivAt_const _ _)
  refine ⟨fun z => G (z, totalTime s₀ l), ?_, hG0, ?_⟩
  · refine (HasFDerivAt.comp (q₀, V₀) hG hj).congr_fderiv ?_
    refine ContinuousLinearMap.ext fun ξ => ?_
    change L (ξ, 0) = tangentMap q₀ V₀ s₀ l ξ
    rw [hL]; simp
  · have h1 := hj.continuousAt.eventually hev
    have h2 : ∀ᶠ z : Conf ι ν × Conf ι ν in 𝓝 (q₀, V₀), z.1 ∈ {q : Conf ι ν | ∀ c : M.Contact,
        c ∉ (∅ : Set M.Contact) → 2 * M.radius < ‖c.rel q‖} :=
      continuous_fst.continuousAt.eventually ((isOpen_avoid ∅).mem_nhds fun c _ => h0 c)
    filter_upwards [h1, h2] with z hz hz'
    exact ⟨fun c => hz' c (Set.notMem_empty c), hz (by simp)⟩

end Model

end HardBallsBox
