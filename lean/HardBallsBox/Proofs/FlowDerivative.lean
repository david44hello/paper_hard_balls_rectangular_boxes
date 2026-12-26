-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.Words

/-!
# Persistence and differentiability of regular words

Nearby states follow the same contacts, and the state after a fixed time is differentiable with
the tangent map of the word as its derivative.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem Contact.ext' {c c' : M.Contact} (h : c.e = c'.e) (h' : c.n = c'.n) : c = c' := by
  cases c; cases c'; simp_all

theorem period_pos (s : Fin ν) : 0 < M.period s := by
  unfold period width
  split_ifs with h
  · have := M.box_len s h; linarith
  · exact M.len_pos s

theorem Contact.rel_add_smul (c : M.Contact) (q V : Conf ι ν) (u : ℝ) :
    c.rel (q + u • V) = c.rel q + u • c.e.relVel V := by
  simp only [Contact.rel, map_add, map_smul]; abel

/-- The relation map as a continuous linear map. -/
@[expose] noncomputable def relL (e : M.Symbol) : Conf ι ν →L[ℝ] EuclideanSpace ℝ (Fin ν) :=
  LinearMap.toContinuousLinearMap e.relVel

/-- The lift as a continuous linear map. -/
@[expose] noncomputable def liftL (e : M.Symbol) : EuclideanSpace ℝ (Fin ν) →L[ℝ] Conf ι ν :=
  LinearMap.toContinuousLinearMap e.lift

omit [LinearOrder ι] in
theorem relL_apply (e : M.Symbol) (w : Conf ι ν) : relL e w = e.relVel w := rfl

theorem liftL_apply (e : M.Symbol) (w : EuclideanSpace ℝ (Fin ν)) : liftL e w = e.lift w := rfl

theorem Contact.continuous_rel (c : M.Contact) : Continuous c.rel :=
  (relL c.e).continuous.sub continuous_const

/-- The configurations that avoid all contacts outside a given set, strictly, form an open set. -/
theorem isOpen_avoid (E : Set M.Contact) :
    IsOpen {q : Conf ι ν | ∀ c : M.Contact, c ∉ E → 2 * M.radius < ‖c.rel q‖} := by
  classical
  rw [isOpen_iff_mem_nhds]
  intro q hq
  -- finitely many contacts matter near `q`
  set B : ℝ := 2 * ‖q‖ + 2 + 2 * M.radius with hB
  set K : Set M.Contact := {c | ∀ s, |(c.n s : ℝ)| * M.period s ≤ B} with hK
  have hKfin : K.Finite := by
    have hfin : (Set.univ.pi fun s : Fin ν =>
        Set.Icc (-⌈B / M.period s⌉) ⌈B / M.period s⌉).Finite :=
      Set.Finite.pi fun s => Set.finite_Icc _ _
    have h1 : (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ.pi fun s : Fin ν =>
        Set.Icc (-⌈B / M.period s⌉) ⌈B / M.period s⌉))) :
          Set (ι × ι × (Fin ν → ℤˣ) × (Fin ν → ℤ))).Finite :=
      Set.finite_univ.prod (Set.finite_univ.prod (Set.finite_univ.prod hfin))
    refine Set.Finite.of_finite_image (f := fun c : M.Contact => (c.e.i, c.e.j, c.e.ε, c.n))
      (h1.subset ?_) ?_
    · rintro _ ⟨c, hc, rfl⟩
      refine ⟨trivial, trivial, trivial, fun s _ => ?_⟩
      have h3 : |(c.n s : ℝ)| ≤ B / M.period s := (le_div_iff₀ (period_pos s)).2 (hc s)
      have h4 := abs_le.1 (h3.trans (Int.le_ceil _))
      exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
    · rintro ⟨⟨i, j, ε, _, _⟩, n, _⟩ _ ⟨⟨i', j', ε', _, _⟩, n', _⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
  have h3 : ∀ᶠ p : Conf ι ν in 𝓝 q, ∀ c ∈ K, c ∉ E → 2 * M.radius < ‖c.rel p‖ := by
    rw [Filter.eventually_all_finite hKfin]
    intro c _
    by_cases hc : c ∈ E
    · exact Filter.Eventually.of_forall fun p h => (h hc).elim
    · filter_upwards [c.continuous_rel.norm.continuousAt.eventually (lt_mem_nhds (hq c hc))]
        with p hp _ using hp
  have h4 : ∀ᶠ p : Conf ι ν in 𝓝 q, ‖p‖ < ‖q‖ + 1 :=
    continuous_norm.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
  filter_upwards [h3, h4] with p hp hp' c hc
  by_cases hcK : c ∈ K
  · exact hp c hcK hc
  · simp only [hK, Set.mem_ofPred_eq, not_forall, not_le] at hcK
    obtain ⟨s, hs⟩ := hcK
    refine lt_of_lt_of_le ?_ (PiLp.norm_apply_le (c.rel p) s)
    have h5 : ∀ i, |p i s| ≤ ‖p‖ := fun i =>
      (PiLp.norm_apply_le (p i) s).trans (norm_le_pi_norm p i)
    have h6 : |((c.e.ε s : ℤ) : ℝ)| = 1 := by
      rcases Int.units_eq_one_or (c.e.ε s) with h | h <;> simp [h]
    have h7 : c.rel p s = p c.e.i s - ((c.e.ε s : ℤ) : ℝ) * p c.e.j s - c.n s * M.period s := rfl
    have h8 : |(c.n s : ℝ) * M.period s| ≤ |c.rel p s| + |p c.e.i s| + |p c.e.j s| := by
      have h9 : (c.n s : ℝ) * M.period s =
          -c.rel p s + p c.e.i s + -(((c.e.ε s : ℤ) : ℝ) * p c.e.j s) := by rw [h7]; ring
      rw [h9]
      refine (abs_add_three _ _ _).trans ?_
      rw [abs_neg, abs_neg, abs_mul, h6, one_mul]
    rw [abs_mul, abs_of_pos (period_pos s)] at h8
    have h10 := h5 c.e.i
    have h11 := h5 c.e.j
    rw [Real.norm_eq_abs]
    linarith

/-! ### Algebra of one collision -/

theorem Contact.out_eq (c : M.Contact) (q V : Conf ι ν) :
    c.out q V = V - (2 / (2 * M.radius) ^ 2 * inner ℝ (c.rel q) (c.e.relVel V)) •
      c.e.lift (c.rel q) := by
  simp only [Contact.out, Symbol.refl, rho, LinearMap.add_apply, LinearMap.id_apply,
    LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.coe_mk, AddHom.coe_mk,
    real_inner_smul_left, sub_sub_cancel_left, map_neg, map_smul, smul_smul]
  rw [← sub_eq_add_neg]
  congr 2
  have := M.radius_pos
  field_simp

theorem Contact.tangent_apply (c : M.Contact) (q V p w : Conf ι ν) :
    c.tangent q V (p, w) = (c.out q p, c.out q w + c.kick q V p) := rfl

theorem Contact.hitVar_apply (c : M.Contact) (q V p : Conf ι ν) :
    c.hitVar q V p = -(inner ℝ (c.rel q) (c.e.relVel V))⁻¹ *
      inner ℝ (c.rel q) (c.e.relVel p) := rfl

theorem Contact.contactVar_apply (c : M.Contact) (q V p : Conf ι ν) :
    c.contactVar q V p = c.e.relVel p + c.hitVar q V p • c.e.relVel V := rfl

theorem Contact.kick_apply (c : M.Contact) (q V p : Conf ι ν) :
    c.kick q V p = (-(2 / (2 * M.radius) ^ 2)) •
      (inner ℝ (c.e.relVel V) (c.contactVar q V p) • c.e.lift (c.rel q) +
        inner ℝ (c.rel q) (c.e.relVel V) • c.e.lift (c.contactVar q V p)) := rfl

theorem Contact.hitVar_self (c : M.Contact) (q V : Conf ι ν)
    (h : inner ℝ (c.rel q) (c.e.relVel V) ≠ 0) : c.hitVar q V V = -1 := by
  rw [Contact.hitVar_apply]; field_simp

/-- The flow direction is transported to the flow direction by a collision. -/
theorem Contact.tangent_flow (c : M.Contact) (q V : Conf ι ν)
    (h : inner ℝ (c.rel q) (c.e.relVel V) ≠ 0) : c.tangent q V (V, 0) = (c.out q V, 0) := by
  have h1 : c.contactVar q V V = 0 := by
    rw [Contact.contactVar_apply, c.hitVar_self q V h]; simp
  rw [Contact.tangent_apply, Contact.kick_apply, h1]
  simp [Contact.out]

/-- The flow direction is transported to the flow direction along a segment. -/
theorem tangentMap_flow (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → tangentMap q V s l (V, 0) = ((endState q V s l).2, 0) := by
  induction l with
  | nil => intro q V s _; simp [tangentMap, freeMap, endState]
  | cons a l ih =>
    intro q V s h
    obtain ⟨_, _, _, h4, h5⟩ := h
    have h6 : freeMap ι ν s (V, 0) = (V, 0) := by simp [freeMap]
    simp only [tangentMap, LinearMap.comp_apply, endState]
    rw [h6, a.1.tangent_flow _ _ h4.ne, ih _ _ _ h5]

/-! ### The hit time -/

section HitTime

variable (c : M.Contact)

theorem Contact.hitTime_def (z : Conf ι ν × Conf ι ν) : c.hitTime z =
    (-inner ℝ (c.rel z.1) (c.e.relVel z.2) -
      √(inner ℝ (c.rel z.1) (c.e.relVel z.2) ^ 2 -
        ‖c.e.relVel z.2‖ ^ 2 * (‖c.rel z.1‖ ^ 2 - (2 * M.radius) ^ 2))) / ‖c.e.relVel z.2‖ ^ 2 := by
  unfold Contact.hitTime; rfl

variable {c}

theorem norm_add_smul_sq (y U : EuclideanSpace ℝ (Fin ν)) (u : ℝ) :
    ‖y + u • U‖ ^ 2 = ‖y‖ ^ 2 + 2 * u * inner ℝ y U + u ^ 2 * ‖U‖ ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]; ring

/-- The discriminant at a transverse hit. -/
theorem Contact.disc_eq {q V : Conf ι ν} {s : ℝ} (h : ‖c.rel (q + s • V)‖ = 2 * M.radius) :
    inner ℝ (c.rel q) (c.e.relVel V) ^ 2 -
      ‖c.e.relVel V‖ ^ 2 * (‖c.rel q‖ ^ 2 - (2 * M.radius) ^ 2) =
      inner ℝ (c.rel (q + s • V)) (c.e.relVel V) ^ 2 := by
  rw [← h, c.rel_add_smul, norm_add_smul_sq, inner_add_left, real_inner_smul_left,
    real_inner_self_eq_norm_sq]
  ring

theorem Contact.hitTime_eq {q V : Conf ι ν} {s : ℝ} (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) : c.hitTime (q, V) = s := by
  have hU : ‖c.e.relVel V‖ ^ 2 ≠ 0 := by
    intro h0
    have : c.e.relVel V = 0 := by simpa using h0
    rw [this, inner_zero_right] at h'
    exact lt_irrefl _ h'
  unfold hitTime
  rw [c.disc_eq h, Real.sqrt_sq_eq_abs, abs_of_neg h', div_eq_iff hU, c.rel_add_smul,
    inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]
  ring

/-- When the discriminant is positive, the root is a transverse hit. -/
theorem Contact.hitTime_spec {q V : Conf ι ν} (hU : c.e.relVel V ≠ 0)
    (hd : 0 < inner ℝ (c.rel q) (c.e.relVel V) ^ 2 -
      ‖c.e.relVel V‖ ^ 2 * (‖c.rel q‖ ^ 2 - (2 * M.radius) ^ 2)) :
    ‖c.rel (q + c.hitTime (q, V) • V)‖ = 2 * M.radius ∧
      inner ℝ (c.rel (q + c.hitTime (q, V) • V)) (c.e.relVel V) < 0 := by
  have hU' : ‖c.e.relVel V‖ ^ 2 ≠ 0 := by positivity
  set d := inner ℝ (c.rel q) (c.e.relVel V) ^ 2 -
      ‖c.e.relVel V‖ ^ 2 * (‖c.rel q‖ ^ 2 - (2 * M.radius) ^ 2) with hdd
  have h1 : c.hitTime (q, V) * ‖c.e.relVel V‖ ^ 2 = -inner ℝ (c.rel q) (c.e.relVel V) - √d := by
    unfold hitTime; rw [div_mul_cancel₀ _ hU']
  have h2 := Real.sq_sqrt hd.le
  constructor
  · have hr := M.radius_pos
    rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), c.rel_add_smul, norm_add_smul_sq]
    have h3 : ‖c.e.relVel V‖ ^ 2 * (‖c.rel q‖ ^ 2 + 2 * c.hitTime (q, V) *
        inner ℝ (c.rel q) (c.e.relVel V) + c.hitTime (q, V) ^ 2 * ‖c.e.relVel V‖ ^ 2) =
        ‖c.e.relVel V‖ ^ 2 * (2 * M.radius) ^ 2 := by
      have h4 : (c.hitTime (q, V) * ‖c.e.relVel V‖ ^ 2 + inner ℝ (c.rel q) (c.e.relVel V)) ^ 2 = d := by
        rw [h1]
        calc _ = √d ^ 2 := by ring
          _ = d := h2
      rw [hdd] at h4
      linear_combination h4
    exact mul_left_cancel₀ hU' h3
  · rw [c.rel_add_smul, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq, h1]
    have := Real.sqrt_pos.2 hd
    linarith

theorem Contact.differentiableAt_hitTime {z : Conf ι ν × Conf ι ν} (hU : c.e.relVel z.2 ≠ 0)
    (hd : 0 < inner ℝ (c.rel z.1) (c.e.relVel z.2) ^ 2 -
      ‖c.e.relVel z.2‖ ^ 2 * (‖c.rel z.1‖ ^ 2 - (2 * M.radius) ^ 2)) :
    DifferentiableAt ℝ c.hitTime z := by
  have h1 : DifferentiableAt ℝ (fun z : Conf ι ν × Conf ι ν => c.rel z.1) z :=
    ((relL c.e).differentiableAt.comp z differentiableAt_fst).sub_const _
  have h2 : DifferentiableAt ℝ (fun z : Conf ι ν × Conf ι ν => c.e.relVel z.2) z :=
    (relL c.e).differentiableAt.comp z differentiableAt_snd
  have h3 := h1.inner ℝ h2
  have h4 := h2.norm_sq ℝ
  have h5 := h1.norm_sq ℝ
  have h6 : DifferentiableAt ℝ (fun z : Conf ι ν × Conf ι ν => (‖c.e.relVel z.2‖ ^ 2)⁻¹) z :=
    (differentiableAt_inv (by positivity)).comp z h4
  have h7 := (h3.neg.sub (((h3.pow 2).sub (h4.mul (h5.sub_const _))).sqrt hd.ne')).mul h6
  exact h7.congr_of_eventuallyEq (Eventually.of_forall fun z => by
    simp [hitTime, div_eq_mul_inv])

/-- The derivative of the hit time. -/
theorem Contact.hasFDerivAt_hitTime {q V : Conf ι ν} {s : ℝ}
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) :
    ∃ L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ, HasFDerivAt c.hitTime L (q, V) ∧
      ∀ p w, L (p, w) = c.hitVar (q + s • V) V (p + s • w) := by
  have hU : c.e.relVel V ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at h'; exact lt_irrefl _ h'
  have hd : 0 < inner ℝ (c.rel q) (c.e.relVel V) ^ 2 -
      ‖c.e.relVel V‖ ^ 2 * (‖c.rel q‖ ^ 2 - (2 * M.radius) ^ 2) := by
    rw [c.disc_eq h]; have := h'.ne; positivity
  have hdiff : DifferentiableAt ℝ c.hitTime (q, V) := c.differentiableAt_hitTime hU hd
  refine ⟨fderiv ℝ c.hitTime (q, V), hdiff.hasFDerivAt, fun p w => ?_⟩
  -- differentiate the identity for the squared distance along a line
  have ht : c.hitTime (q, V) = s := c.hitTime_eq h h'
  set L := fderiv ℝ c.hitTime (q, V)
  have hline : HasDerivAt (fun x : ℝ => ((q, V) : Conf ι ν × Conf ι ν) + x • (p, w)) (p, w) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ((p, w) : Conf ι ν × Conf ι ν)).const_add (q, V)
  have hσ : HasDerivAt (fun x : ℝ => c.hitTime ((q, V) + x • (p, w))) (L (p, w)) 0 := by
    have h1 : HasFDerivAt c.hitTime L (((q, V) : Conf ι ν × Conf ι ν) + (0 : ℝ) • (p, w)) := by
      simpa using hdiff.hasFDerivAt
    exact h1.comp_hasDerivAt (0 : ℝ) hline
  have hσ0 : c.hitTime ((q, V) + (0 : ℝ) • (p, w)) = s := by simpa using ht
  have hy : HasDerivAt (fun x : ℝ => c.rel ((q + x • p) +
      c.hitTime ((q, V) + x • (p, w)) • (V + x • w)))
      (c.e.relVel (p + s • w) + L (p, w) • c.e.relVel V) 0 := by
    have h1 : HasDerivAt (fun x : ℝ => q + x • p) p 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add q
    have h2 : HasDerivAt (fun x : ℝ => V + x • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add V
    have h3 := h1.add (hσ.smul h2)
    have h4 := ((relL c.e).hasFDerivAt.comp_hasDerivAt (0 : ℝ) h3).sub_const (M.shiftVec c.n)
    refine HasDerivAt.congr_deriv h4 ?_
    rw [hσ0]
    simp only [relL_apply, map_add, map_smul, zero_smul, add_zero]
    abel
  have hsq := hy.norm_sq
  have hev : (fun x : ℝ => ‖c.rel ((q + x • p) + c.hitTime ((q, V) + x • (p, w)) • (V + x • w))‖ ^ 2)
      =ᶠ[𝓝 0] fun _ => (2 * M.radius) ^ 2 := by
    have hc1 : Continuous fun x : ℝ => c.e.relVel (V + x • w) :=
      (relL c.e).continuous.comp (by fun_prop)
    have hc2 : Continuous fun x : ℝ => c.rel (q + x • p) := c.continuous_rel.comp (by fun_prop)
    have e1 : ∀ᶠ x : ℝ in 𝓝 0, c.e.relVel (V + x • w) ≠ 0 :=
      hc1.continuousAt.eventually_ne (by rw [zero_smul, add_zero]; exact hU)
    have hc3 : Continuous fun x : ℝ => inner ℝ (c.rel (q + x • p)) (c.e.relVel (V + x • w)) ^ 2 -
        ‖c.e.relVel (V + x • w)‖ ^ 2 * (‖c.rel (q + x • p)‖ ^ 2 - (2 * M.radius) ^ 2) := by
      fun_prop
    have e2 : ∀ᶠ x : ℝ in 𝓝 0, 0 < inner ℝ (c.rel (q + x • p)) (c.e.relVel (V + x • w)) ^ 2 -
        ‖c.e.relVel (V + x • w)‖ ^ 2 * (‖c.rel (q + x • p)‖ ^ 2 - (2 * M.radius) ^ 2) :=
      hc3.continuousAt.eventually (lt_mem_nhds (by simp only [zero_smul, add_zero]; exact hd))
    filter_upwards [e1, e2] with x h1 h2
    have := (c.hitTime_spec h1 h2).1
    simp only [Prod.mk_add_mk, Prod.smul_mk]
    rw [this]
  have h0 := (hsq.congr_of_eventuallyEq hev.symm).unique (hasDerivAt_const (0 : ℝ) _)
  rw [hσ0] at h0
  simp only [zero_smul, add_zero, inner_add_right, real_inner_smul_right] at h0
  rw [Contact.hitVar_apply]
  have h5 := h'.ne
  field_simp
  linarith

end HitTime

end Model

end HardBallsBox
