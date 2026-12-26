-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.TubeMeasure
public import HardBallsBox.Proofs.CollisionBound
public import HardBallsBox.Proofs.PhysicalChart
public import HardBallsBox.Proofs.SingularChart

/-!
# Almost every simple outgoing singular state has a regular forward orbit

A simple outgoing singular state flies freely for a short time. By the uniform collision bound its
collisions do not accumulate, so that its forward orbit is regular unless it follows a finite list
of contacts and then runs into a singular hit. For each of the countably many lists the singular
hit is expressed by a function `g` of the initial state, whose derivative has the form
`ξ ↦ ⟨a, ξ₁⟩ + ⟨b, ξ₂⟩` with `a` and `b` orthogonal to the velocity and `⟨a, b⟩ > 0`: this holds
just before the singular hit and is preserved, backward in time, by free flights and collisions.
Such a derivative is linearly independent of the derivatives of the two equations of the section
and of the energy. Hence the exceptional states have codimension four in the space of lifted states.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Outr

/-! ### Null sets -/

section Null

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A function that is continuously differentiable at a point agrees near this point with a function
that is continuously differentiable everywhere. -/
theorem outr_exists_contDiff {f : E → F} {x : E} (hf : ContDiffAt ℝ 1 f x) :
    ∃ g : E → F, ContDiff ℝ 1 g ∧ g =ᶠ[𝓝 x] f := by
  obtain ⟨u, hu, hfu⟩ := hf.contDiffOn (m := 1) le_rfl (by simp)
  obtain ⟨r, hr, hru⟩ := Metric.mem_nhds_iff.1 (by simpa using hu : u ∈ 𝓝 x)
  let φ : ContDiffBump x := ⟨r / 4, r / 2, by positivity, by linarith⟩
  refine ⟨fun y => φ y • f y, ?_, ?_⟩
  · refine contDiff_of_contDiffOn_union_of_isOpen (s := Metric.ball x r)
      (t := (Metric.closedBall x (r / 2))ᶜ) ?_ ?_ ?_ Metric.isOpen_ball
      Metric.isClosed_closedBall.isOpen_compl
    · exact φ.contDiff.contDiffOn.smul (hfu.mono hru)
    · refine (contDiffOn_const (c := (0 : F))).congr fun y hy => ?_
      have h1 : φ y = 0 := φ.zero_of_le_dist (by
        simp only [mem_compl_iff, Metric.mem_closedBall, not_le] at hy
        exact hy.le)
      simp [h1]
    · refine eq_univ_iff_forall.2 fun y => ?_
      rcases lt_or_ge (dist y x) r with h | h
      · exact Or.inl h
      · refine Or.inr ?_
        simp only [mem_compl_iff, Metric.mem_closedBall, not_le]
        linarith
  · filter_upwards [φ.eventuallyEq_one] with y hy
    simp [hy]

/-- The common zeros of functions from a countable list, at which the function is a submersion onto
a space of dimension `k`, form a null set in every dimension above `dim E - k`. The functions need
to be continuously differentiable only near these zeros. -/
theorem outr_null_of_local [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ F] {J : Type*}
    [Countable J] {f : J → E → F} {A : Set E}
    (hA : ∀ x ∈ A, ∃ j, ContDiffAt ℝ 1 (f j) x ∧ f j x = 0 ∧
      Function.Surjective (fderiv ℝ (f j) x)) {d : ℝ}
    (hd : (Module.finrank ℝ E : ℝ) - Module.finrank ℝ F < d) (hd0 : 0 ≤ d) : μH[d] A = 0 := by
  have h1 : ∀ j, μH[d] {x | ContDiffAt ℝ 1 (f j) x ∧ f j x = 0 ∧
      Function.Surjective (fderiv ℝ (f j) x)} = 0 := by
    intro j
    refine measure_null_of_locally_null _ fun x hx => ?_
    obtain ⟨g, hg, hgf⟩ := outr_exists_contDiff hx.1
    refine ⟨{y | g =ᶠ[𝓝 y] f j} ∩ {x | ContDiffAt ℝ 1 (f j) x ∧ f j x = 0 ∧
      Function.Surjective (fderiv ℝ (f j) x)},
      inter_mem (mem_nhdsWithin_of_mem_nhds hgf.eventually_nhds) self_mem_nhdsWithin, ?_⟩
    refine hausdorff_null_of_submersions (J := Unit) (f := fun _ => g) (fun _ => hg)
      (fun y hy => ⟨(), ?_, ?_⟩) hd hd0
    · rw [(show g =ᶠ[𝓝 y] f j from hy.1).eq_of_nhds]; exact hy.2.2.1
    · rw [(show g =ᶠ[𝓝 y] f j from hy.1).fderiv_eq]; exact hy.2.2.2
  refine measure_mono_null (fun x hx => ?_) (measure_iUnion_null h1)
  obtain ⟨j, hj⟩ := hA x hx
  exact mem_iUnion.2 ⟨j, hj⟩

/-- Functions with linearly independent derivatives form a submersion. -/
theorem outr_surjective {n : ℕ} {f : Fin n → E → ℝ} {x : E} (hf : ∀ i, DifferentiableAt ℝ (f i) x)
    (h : ∀ c : Fin n → ℝ, (∀ ξ, ∑ i, c i * fderiv ℝ (f i) x ξ = 0) → c = 0) :
    Function.Surjective (fderiv ℝ (fun y i => f i y) x) := by
  have h1 : fderiv ℝ (fun y i => f i y) x = ContinuousLinearMap.pi fun i => fderiv ℝ (f i) x :=
    (hasFDerivAt_pi.2 fun i => (hf i).hasFDerivAt).fderiv
  rw [h1]
  by_contra hcon
  have h2 : LinearMap.range (ContinuousLinearMap.pi fun i => fderiv ℝ (f i) x).toLinearMap < ⊤ := by
    rw [lt_top_iff_ne_top]
    exact fun h3 => hcon (LinearMap.range_eq_top.1 h3)
  obtain ⟨φ, hφ, hle⟩ := Submodule.exists_le_ker_of_lt_top _ h2
  have h3 := h (fun i => φ (Pi.single i 1)) (by
    intro ξ
    have h4 : φ (fun i => fderiv ℝ (f i) x ξ) = 0 :=
      hle (LinearMap.mem_range.2 ⟨ξ, rfl⟩)
    rw [← h4, LinearMap.pi_apply_eq_sum_univ φ]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul, mul_comm]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm])
  refine hφ (LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_)
  simpa using congrFun h3 i

end Null

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Contacts at the end of a free flight -/

/-- No contact is violated at the end of a free flight. -/
theorem outr_le_rel {q V : Conf ι ν} {s : ℝ} (hs : 0 < s)
    (h : ∀ u ∈ Ioo 0 s, M.UStrict (q + u • V)) (c : M.Contact) :
    2 * M.radius ≤ ‖c.rel (q + s • V)‖ := by
  have h1 : IsClosed {u : ℝ | 2 * M.radius ≤ ‖c.rel (q + u • V)‖} :=
    isClosed_le continuous_const (c.continuous_rel.comp (by fun_prop)).norm
  have h2 : closure (Ioo 0 s) ⊆ {u : ℝ | 2 * M.radius ≤ ‖c.rel (q + u • V)‖} :=
    closure_minimal (fun u hu => (h u hu c).le) h1
  rw [closure_Ioo hs.ne] at h2
  exact h2 ⟨hs.le, le_rfl⟩

/-- When the contacts of a set `E` are active and not incoming, and no other contact is active, the
state flies freely for a short time. -/
theorem outr_free_of (E : Set M.Contact) {q V : Conf ι ν}
    (h1 : ∀ c : M.Contact, c ∉ E → 2 * M.radius < ‖c.rel q‖)
    (h2 : ∀ c ∈ E, ‖c.rel q‖ = 2 * M.radius ∧ 0 ≤ inner ℝ (c.rel q) (c.e.relVel V) ∧
      c.e.relVel V ≠ 0) : ∃ δ > (0 : ℝ), ∀ u ∈ Ioc 0 δ, M.UStrict (q + u • V) := by
  have hc : Continuous fun u : ℝ => q + u • V := by fun_prop
  have h3 : ∀ᶠ u : ℝ in 𝓝 0, q + u • V ∈ {q : Conf ι ν | ∀ c : M.Contact, c ∉ E →
      2 * M.radius < ‖c.rel q‖} :=
    hc.continuousAt.eventually ((isOpen_avoid E).mem_nhds (by simpa using h1))
  obtain ⟨ε, hε, h4⟩ := Metric.eventually_nhds_iff.1 h3
  refine ⟨ε / 2, by positivity, fun u hu c => ?_⟩
  by_cases hcE : c ∈ E
  · obtain ⟨k1, k2, k3⟩ := h2 c hcE
    rw [c.rel_add_smul]
    exact sing_lt_before (by linarith [M.radius_pos]) k1 k2 k3 hu.1
  · exact h4 (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; linarith [hu.2]) c hcE

theorem outr_countable_contact (M : Model ι ν) : Countable M.Contact := by
  have h : Function.Injective fun c : M.Contact => (c.e.i, c.e.j, c.e.ε, c.n) := by
    rintro ⟨⟨i, j, ε, h1, h2⟩, n, h3⟩ ⟨⟨i', j', ε', h1', h2'⟩, n', h3'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  exact h.countable

/-! ### Conormals with a positive quadratic form -/

variable (M) in
/-- The function `g` vanishes at the state `z`, is continuously differentiable there, and its
derivative is `ξ ↦ ⟨a, ξ₁⟩ + ⟨b, ξ₂⟩` with `a` and `b` orthogonal to the velocity and
`⟨a, b⟩ > 0`. -/
@[expose] def PosConormal (g : Conf ι ν × Conf ι ν → ℝ) (z : Conf ι ν × Conf ι ν) : Prop :=
  g z = 0 ∧ ContDiffAt ℝ 1 g z ∧ ∃ a ∈ M.velSpace, ∃ b : Conf ι ν, M.massInner a z.2 = 0 ∧
    M.massInner b z.2 = 0 ∧ 0 < M.massInner a b ∧
    ∀ ξ, fderiv ℝ g z ξ = M.massInner a ξ.1 + M.massInner b ξ.2

/-- Just before a singular hit the conormal is `(a, s a)`. -/
theorem PosConormal.of_flight {g : Conf ι ν × Conf ι ν → ℝ} {z : Conf ι ν × Conf ι ν}
    {a : Conf ι ν} {s : ℝ} (hs : 0 < s) (h0 : g z = 0) (hc : ContDiffAt ℝ 1 g z)
    (ha : a ∈ M.velSpace) (ha0 : a ≠ 0) (haV : M.massInner a z.2 = 0)
    (hd : ∀ ξ, fderiv ℝ g z ξ = M.massInner a (ξ.1 + s • ξ.2)) : PosConormal M g z := by
  refine ⟨h0, hc, a, ha, s • a, haV, ?_, ?_, fun ξ => ?_⟩
  · rw [mInner_smul_left, haV, mul_zero]
  · rw [mInner_smul_right]; exact mul_pos hs (mInner_self_pos ha0)
  · rw [hd, mInner_add_right, mInner_smul_right, mInner_smul_left]

/-- The transport of a conormal backward through a free flight and a collision. -/
theorem outr_pullback (c : M.Contact) (q V : Conf ι ν) {s : ℝ} (hs : 0 < s)
    (h : ‖c.rel q‖ = 2 * M.radius) (h' : inner ℝ (c.rel q) (c.e.relVel V) < 0) {a b : Conf ι ν}
    (ha : a ∈ M.velSpace) (haV : M.massInner a (c.out q V) = 0)
    (hbV : M.massInner b (c.out q V) = 0) (hab : 0 < M.massInner a b) :
    ∃ a' ∈ M.velSpace, ∃ b' : Conf ι ν, M.massInner a' V = 0 ∧ M.massInner b' V = 0 ∧
      0 < M.massInner a' b' ∧ ∀ ξ : Conf ι ν × Conf ι ν,
        M.massInner a (c.tangent q V (freeMap ι ν s ξ)).1 +
          M.massInner b (c.tangent q V (freeMap ι ν s ξ)).2 =
        M.massInner a' ξ.1 + M.massInner b' ξ.2 := by
  obtain ⟨b', hb'⟩ : ∃ x, x = c.out q b := ⟨_, rfl⟩
  obtain ⟨a', ha'⟩ : ∃ x, x = c.out q (a + c.theta q V b) := ⟨_, rfl⟩
  have e1 : c.out q b' = b := by rw [hb', out_out c q b h]
  have e2 : c.out q a' = a + c.theta q V b := by rw [ha', out_out c q _ h]
  obtain ⟨k1, k2, k3, k4⟩ := conormal_collision c q V a' b' h h'
  rw [e1, e2, add_sub_cancel_right] at k1 k2
  have ho : ∀ x, M.massInner (c.out q x) V = M.massInner x (c.out q V) := by
    intro x
    rw [← mInner_out c q x (c.out q V) h, out_out c q V h]
  have ha'V : M.massInner a' V = 0 := by
    rw [ha', ho, mInner_add_left, k3, theta_apply, out_out c q V h, Phys.kick_flow _ _ _ h'.ne,
      mInner_zero_right, add_zero, haV]
  have hb'V : M.massInner b' V = 0 := by rw [hb', ho, hbV]
  have hQ : 0 < M.massInner a' b' := by
    have h1 := k4 b
    simp only [quadQ] at k2
    linarith
  obtain ⟨f1, -⟩ := conormal_free (M := M) s a' (b' + s • a')
  rw [add_sub_cancel_right] at f1
  refine ⟨a', ?_, b' + s • a', ha'V, ?_, ?_, fun ξ => ?_⟩
  · rw [ha', theta_apply]
    exact out_mem c q (M.velSpace.add_mem ha (kick_mem c q V (c.out q b)))
  · rw [mInner_add_left, mInner_smul_left, ha'V, hb'V]; ring
  · rw [mInner_add_right, mInner_smul_right]
    have := mul_nonneg hs.le (mInner_self_nonneg (M := M) a')
    linarith
  · have h1 := f1 ξ
    have h2 := k1 (freeMap ι ν s ξ)
    unfold pair at h1 h2
    exact h2.trans h1

/-- A conormal with a positive quadratic form is carried backward through a regular hit. -/
theorem PosConormal.comp_hitState {c : M.Contact} {q V : Conf ι ν} {s : ℝ} (hs : 0 < s)
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) {g : Conf ι ν × Conf ι ν → ℝ}
    (hg : PosConormal M g (q + s • V, c.out (q + s • V) V)) :
    PosConormal M (fun x => g (c.hitState x)) (q, V) := by
  obtain ⟨h0, hc, a, ha, b, haV, hbV, hab, hd⟩ := hg
  have hH : c.hitState (q, V) = (q + s • V, c.out (q + s • V) V) := Phys.hitState_eq h h'
  have ht : c.hitTime (q, V) = s := c.hitTime_eq h h'
  obtain ⟨Lσ, LH, -, hLH, hLH'⟩ := c.hasFDerivAt_hitState h h'
  have hcH : ContDiffAt ℝ 1 c.hitState (q, V) :=
    (Phys.contDiffAt_hitState c (z := (q, V)) (by rw [ht]; exact h)
      (by rw [ht]; exact h')).of_le (by simp)
  obtain ⟨a', ha', b', ha'V, hb'V, hab', hp⟩ :=
    outr_pullback c (q + s • V) V hs h h' ha haV hbV hab
  rw [← hH] at h0 hc hd
  refine ⟨h0, hc.comp (q, V) hcH, a', ha', b', ha'V, hb'V, hab', fun ξ => ?_⟩
  have hgd : HasFDerivAt g (fderiv ℝ g (c.hitState (q, V))) (c.hitState (q, V)) :=
    (hc.differentiableAt (by simp)).hasFDerivAt
  have hcomp : HasFDerivAt (fun x => g (c.hitState x))
      ((fderiv ℝ g (c.hitState (q, V))).comp LH) (q, V) := hgd.comp (q, V) hLH
  rw [hcomp.fderiv, ← hp ξ, ContinuousLinearMap.comp_apply, hLH', map_add, map_smul, hd, hd]
  simp only [mInner_zero_right, add_zero, smul_eq_mul]
  rw [show M.massInner a (c.out (q + s • V) V) = 0 from haV, mul_zero, add_zero]

/-! ### The functions that express a singular hit -/

variable (M) in
/-- The types of singular hits: a tangency, two contacts at the same time, one contact with a
vanishing coordinate of the relative position. -/
abbrev EndType : Type _ := M.Contact ⊕ (M.Contact × M.Contact) ⊕ (M.Contact × Fin ν)

/-- The function that vanishes at the states that run into a singular hit of the given type. -/
@[expose] noncomputable def endFun : EndType M → Conf ι ν × Conf ι ν → ℝ
  | .inl c, x => c.singPoly x
  | .inr (.inl p), x => p.1.hitTime x - p.2.hitTime x
  | .inr (.inr p), x => p.1.rel (x.1 + p.1.hitTime x • x.2) p.2

/-- The state after the hits of the contacts of a list. -/
@[expose] noncomputable def runHits : List M.Contact → Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν
  | [], x => x
  | c :: l, x => runHits l (c.hitState x)

theorem outr_mInner_lift_left (e : M.Symbol) (z : EuclideanSpace ℝ (Fin ν)) (w : Conf ι ν) :
    M.massInner (e.lift z) w = e.redMass * inner ℝ z (e.relVel w) := by
  rw [mInner_comm, mInner_lift, real_inner_comm]

theorem outr_lift_ne {c : M.Contact} {q : Conf ι ν} (h : ‖c.rel q‖ = 2 * M.radius) :
    c.e.lift (c.rel q) ≠ 0 := by
  intro h1
  have h2 := relVel_lift c.e (c.rel q)
  rw [h1, map_zero] at h2
  rw [← h2, norm_zero] at h
  linarith [M.radius_pos]

/-- The derivative of the hit time in terms of the lift of the relative position. -/
theorem outr_hitVar (c : M.Contact) (q V p : Conf ι ν)
    (h : inner ℝ (c.rel q) (c.e.relVel V) ≠ 0) :
    c.hitVar q V p =
      M.massInner (-(M.massInner (c.e.lift (c.rel q)) V)⁻¹ • c.e.lift (c.rel q)) p := by
  have hμ := (redMass_pos c.e).ne'
  rw [mInner_smul_left, outr_mInner_lift_left, outr_mInner_lift_left, Contact.hitVar_apply]
  field_simp

/-- A tangency. -/
theorem outr_tangency {c : M.Contact} {q V : Conf ι ν} {s : ℝ} (hs : 0 < s)
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) = 0) (hU : c.e.relVel V ≠ 0) :
    PosConormal M (endFun (.inl c)) (q, V) := by
  have ht : c.singTime (q, V) = -s := c.singTime_eq hU (by
    simp only [neg_smul, sub_neg_eq_add]; exact h')
  have h0 : c.singPoly (q, V) = 0 := by
    rw [c.singPoly_eq_zero_iff hU, ht]
    simp only [neg_smul, sub_neg_eq_add]; exact h
  have hμ := redMass_pos c.e
  have hU' : 0 < ‖c.e.relVel V‖ := norm_pos_iff.2 hU
  refine PosConormal.of_flight (a := (2 * ‖c.e.relVel V‖ ^ 2 * c.e.redMass⁻¹) •
    c.e.lift (c.rel (q + s • V))) hs h0 c.contDiff_singPoly.contDiffAt
    (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)))
    (smul_ne_zero (by positivity) (outr_lift_ne h)) ?_ fun ξ => ?_
  · rw [mInner_smul_left, outr_mInner_lift_left, h']; ring
  · change fderiv ℝ c.singPoly (q, V) ξ = _
    rw [c.fderiv_singPoly hU h0, ht, mInner_smul_left, outr_mInner_lift_left]
    simp only [neg_smul, sub_neg_eq_add]
    field_simp

/-- The hit time and its derivative at a state that has a transverse hit after the time `s`. -/
theorem outr_hitTime {c : M.Contact} {q V : Conf ι ν} {s : ℝ}
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) :
    c.hitTime (q, V) = s ∧ ContDiffAt ℝ 1 c.hitTime (q, V) ∧
      ∀ ξ, fderiv ℝ c.hitTime (q, V) ξ = c.hitVar (q + s • V) V (ξ.1 + s • ξ.2) := by
  have ht : c.hitTime (q, V) = s := c.hitTime_eq h h'
  obtain ⟨L, hL, hL'⟩ := c.hasFDerivAt_hitTime h h'
  refine ⟨ht, (Phys.contDiffAt_hitTime c (z := (q, V)) (by rw [ht]; exact h)
    (by rw [ht]; exact h')).of_le (by simp), fun ξ => ?_⟩
  rw [hL.fderiv]
  exact hL' ξ.1 ξ.2

/-- Two transverse hits at the same time, with independent normals. -/
theorem outr_double {c c' : M.Contact} {q V : Conf ι ν} {s : ℝ} (hs : 0 < s)
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0)
    (k : ‖c'.rel (q + s • V)‖ = 2 * M.radius)
    (k' : inner ℝ (c'.rel (q + s • V)) (c'.e.relVel V) < 0)
    (hli : LinearIndependent ℝ ![c.e.lift (c.rel (q + s • V)), c'.e.lift (c'.rel (q + s • V))]) :
    PosConormal M (endFun (.inr (.inl (c, c')))) (q, V) := by
  obtain ⟨t1, t2, t3⟩ := outr_hitTime h h'
  obtain ⟨u1, u2, u3⟩ := outr_hitTime k k'
  have m1 : M.massInner (c.e.lift (c.rel (q + s • V))) V ≠ 0 := by
    rw [outr_mInner_lift_left]; exact mul_ne_zero (redMass_pos _).ne' h'.ne
  have m2 : M.massInner (c'.e.lift (c'.rel (q + s • V))) V ≠ 0 := by
    rw [outr_mInner_lift_left]; exact mul_ne_zero (redMass_pos _).ne' k'.ne
  obtain ⟨x, hx⟩ : ∃ x, x = -(M.massInner (c.e.lift (c.rel (q + s • V))) V)⁻¹ := ⟨_, rfl⟩
  obtain ⟨y, hy⟩ : ∃ y, y = -(M.massInner (c'.e.lift (c'.rel (q + s • V))) V)⁻¹ := ⟨_, rfl⟩
  have hx0 : x ≠ 0 := by rw [hx]; exact neg_ne_zero.2 (inv_ne_zero m1)
  refine PosConormal.of_flight (a := x • c.e.lift (c.rel (q + s • V)) +
      (-y) • c'.e.lift (c'.rel (q + s • V))) hs ?_ (t2.sub u2)
    (M.velSpace.add_mem (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)))
      (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)))) ?_ ?_ fun ξ => ?_
  · change c.hitTime (q, V) - c'.hitTime (q, V) = 0
    rw [t1, u1, sub_self]
  · exact fun h1 => hx0 ((LinearIndependent.pair_iff.1 hli) _ _ h1).1
  · change M.massInner _ V = 0
    rw [mInner_add_left, mInner_smul_left, mInner_smul_left, hx, hy, neg_neg, neg_mul,
      inv_mul_cancel₀ m1, inv_mul_cancel₀ m2]; ring
  · have h1 : fderiv ℝ (endFun (M := M) (.inr (.inl (c, c')))) (q, V) =
        fderiv ℝ c.hitTime (q, V) - fderiv ℝ c'.hitTime (q, V) :=
      ((t2.differentiableAt (by simp)).hasFDerivAt.sub
        (u2.differentiableAt (by simp)).hasFDerivAt).fderiv
    rw [h1]
    change fderiv ℝ c.hitTime (q, V) ξ - fderiv ℝ c'.hitTime (q, V) ξ = _
    rw [t3, u3, outr_hitVar _ _ _ _ h'.ne,
      outr_hitVar _ _ _ _ k'.ne, mInner_add_left, ← hx, ← hy]
    simp only [mInner_smul_left]
    ring

/-- A transverse hit at which a coordinate of the relative position vanishes. -/
theorem outr_corner {c : M.Contact} {q V : Conf ι ν} {s : ℝ} (hs : 0 < s)
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) {t : Fin ν}
    (h0 : c.rel (q + s • V) t = 0) : PosConormal M (endFun (.inr (.inr (c, t)))) (q, V) := by
  obtain ⟨t1, t2, t3⟩ := outr_hitTime h h'
  have hμ := redMass_pos c.e
  have m1 : M.massInner (c.e.lift (c.rel (q + s • V))) V ≠ 0 := by
    rw [outr_mInner_lift_left]; exact mul_ne_zero hμ.ne' h'.ne
  have m2 : ∀ p, M.massInner (c.e.lift (EuclideanSpace.single t (1 : ℝ))) p =
      c.e.redMass * c.e.relVel p t := by
    intro p
    rw [outr_mInner_lift_left, EuclideanSpace.inner_single_left]; simp
  have hf := (t2.differentiableAt (by simp)).hasFDerivAt
  have d1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := (q, V))).add
    (hf.smul (hasFDerivAt_snd (𝕜 := ℝ) (p := (q, V))))
  have d2 := ((relL c.e).hasFDerivAt.comp (q, V) d1).sub_const (M.shiftVec c.n)
  have d3 : HasFDerivAt (endFun (M := M) (.inr (.inr (c, t)))) _ (q, V) :=
    (EuclideanSpace.proj (𝕜 := ℝ) t).hasFDerivAt.comp (q, V) d2
  obtain ⟨x, hx⟩ : ∃ x, x = -(M.massInner (c.e.lift (c.rel (q + s • V))) V)⁻¹ := ⟨_, rfl⟩
  refine PosConormal.of_flight (a := (c.e.redMass)⁻¹ • c.e.lift (EuclideanSpace.single t (1 : ℝ)) +
      (c.e.relVel V t * x) • c.e.lift (c.rel (q + s • V))) hs ?_ ?_
    (M.velSpace.add_mem (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)))
      (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)))) ?_ ?_ fun ξ => ?_
  · change c.rel (q + c.hitTime (q, V) • V) t = 0
    rw [t1, h0]
  · have e1 : ContDiffAt ℝ 1 (fun x : Conf ι ν × Conf ι ν => x.1 + c.hitTime x • x.2) (q, V) :=
      contDiffAt_fst.add (t2.smul contDiffAt_snd)
    exact (EuclideanSpace.proj (𝕜 := ℝ) t).contDiff.contDiffAt.comp (q, V)
      (((relL c.e).contDiff.contDiffAt.comp (q, V) e1).sub contDiffAt_const)
  · intro h1
    have h2 := congrArg (fun w => c.e.relVel w t) h1
    simp only [map_add, map_smul, relVel_lift, PiLp.add_apply, PiLp.smul_apply, h0, map_zero] at h2
    simp [hμ.ne'] at h2
  · change M.massInner _ V = 0
    rw [mInner_add_left, mInner_smul_left, mInner_smul_left, m2, hx]
    field_simp
    ring
  · rw [d3.fderiv]
    have e2 : ∀ p, M.massInner ((c.e.redMass)⁻¹ • c.e.lift (EuclideanSpace.single t (1 : ℝ)) +
        (c.e.relVel V t * x) • c.e.lift (c.rel (q + s • V))) p =
        c.e.relVel p t + c.e.relVel V t * c.hitVar (q + s • V) V p := by
      intro p
      rw [mInner_add_left, mInner_smul_left, mInner_smul_left, m2, outr_hitVar _ _ _ _ h'.ne, ← hx,
        mInner_smul_left]
      field_simp
    rw [e2, ← t3]
    change c.e.relVel (ξ.1 + (c.hitTime (q, V) • ξ.2 + fderiv ℝ c.hitTime (q, V) ξ • V)) t = _
    rw [t1, ← add_assoc, map_add, map_smul, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring

/-- The relative projection of a coordinate vector. -/
theorem outr_test (e : M.Symbol) (y : EuclideanSpace ℝ (Fin ν)) (i : ι) (t : Fin ν) :
    inner ℝ y (e.relVel (Pi.single i (EuclideanSpace.single t (1 : ℝ)))) =
      (if i = e.i then y t else 0) - (if i = e.j then ((e.ε t : ℤ) : ℝ) * y t else 0) := by
  have h1 : ∀ k : ι, (Pi.single i (EuclideanSpace.single t (1 : ℝ)) : Conf ι ν) k =
      (if i = k then (1 : ℝ) else 0) • EuclideanSpace.single t (1 : ℝ) := by
    intro k
    by_cases h2 : i = k
    · subst h2; simp
    · rw [Pi.single_eq_of_ne (Ne.symm h2), ite_eq_right h2, zero_smul]
  have h3 : e.relVel (Pi.single i (EuclideanSpace.single t (1 : ℝ))) =
      ((if i = e.i then (1 : ℝ) else 0) - ((e.ε t : ℤ) : ℝ) * (if i = e.j then (1 : ℝ) else 0)) •
        EuclideanSpace.single t (1 : ℝ) := by
    ext r
    rw [relVel_apply, h1, h1]
    simp only [PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
    by_cases hr : r = t
    · subst hr; simp
    · simp [hr]
  rw [h3, real_inner_smul_right, EuclideanSpace.inner_single_right]
  split_ifs <;> simp [sub_mul]

theorem outr_symbol_ext {e e' : M.Symbol} (h1 : e.i = e'.i) (h2 : e.j = e'.j) (h3 : e.ε = e'.ε) :
    e = e' := by
  cases e; cases e'; simp_all

/-- Two different contacts that are hit at the same time with dependent normals have a relative
position with a vanishing coordinate. -/
theorem outr_dependent {c c' : M.Contact} (hne : c ≠ c') {q V : Conf ι ν}
    (h : ‖c.rel q‖ = 2 * M.radius) (h' : inner ℝ (c.rel q) (c.e.relVel V) < 0)
    (k : ‖c'.rel q‖ = 2 * M.radius) (k' : inner ℝ (c'.rel q) (c'.e.relVel V) < 0)
    (hli : ¬ LinearIndependent ℝ ![c.e.lift (c.rel q), c'.e.lift (c'.rel q)]) :
    ∃ t, c.rel q t = 0 := by
  by_contra hcon
  push Not at hcon
  rw [LinearIndependent.pair_iff' (outr_lift_ne h)] at hli
  push Not at hli
  obtain ⟨x, hx⟩ := hli
  have hx0 : x ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hx
    exact outr_lift_ne k hx.symm
  have hμ := redMass_pos c.e
  have hμ' := redMass_pos c'.e
  have key : ∀ w, x * (c.e.redMass * inner ℝ (c.rel q) (c.e.relVel w)) =
      c'.e.redMass * inner ℝ (c'.rel q) (c'.e.relVel w) := by
    intro w
    rw [← outr_mInner_lift_left, ← outr_mInner_lift_left, ← hx, mInner_smul_left]
  have hne0 : ∃ t : Fin ν, True := by
    by_contra h1
    push Not at h1
    have h2 : c.rel q = 0 := by ext t; exact (h1 t).elim
    rw [h2, norm_zero] at h
    linarith [M.radius_pos]
  obtain ⟨t₀, -⟩ := hne0
  have hij := c.lt.ne
  have hij' := c'.lt.ne
  have hs := sign_ne c.e
  have hi : c.e.i = c'.e.i ∨ c.e.i = c'.e.j := by
    by_contra h1
    push Not at h1
    have h2 := key (Pi.single c.e.i (EuclideanSpace.single t₀ 1))
    rw [outr_test, outr_test, ite_eq_left rfl, ite_eq_right hij, ite_eq_right h1.1,
      ite_eq_right h1.2] at h2
    simp [hx0, hμ.ne', hcon t₀] at h2
  have hj : c.e.j = c'.e.i ∨ c.e.j = c'.e.j := by
    by_contra h1
    push Not at h1
    have h2 := key (Pi.single c.e.j (EuclideanSpace.single t₀ 1))
    rw [outr_test, outr_test, ite_eq_left rfl, ite_eq_right hij.symm, ite_eq_right h1.1,
      ite_eq_right h1.2] at h2
    simp [hx0, hμ.ne', hcon t₀, hs t₀] at h2
  have hlt := c.lt
  have hlt' := c'.lt
  obtain ⟨hi1, hj1⟩ : c.e.i = c'.e.i ∧ c.e.j = c'.e.j := by
    rcases hi with h1 | h1 <;> rcases hj with h2 | h2
    · exact absurd (h1.trans h2.symm) hij
    · exact ⟨h1, h2⟩
    · rw [h1, h2] at hlt; exact absurd hlt hlt'.asymm
    · exact absurd (h1.trans h2.symm) hij
  have hred : c'.e.redMass = c.e.redMass := by unfold Symbol.redMass; rw [hi1, hj1]
  have hy : ∀ t, c'.rel q t = x * c.rel q t := by
    intro t
    have h2 := key (Pi.single c.e.i (EuclideanSpace.single t 1))
    rw [outr_test, outr_test, ite_eq_left rfl, ite_eq_right hij, ite_eq_left hi1,
      ite_eq_right (by rw [hi1]; exact hij'),
      hred] at h2
    have h3 : c.e.redMass * (c'.rel q t - x * c.rel q t) = 0 := by linear_combination -h2
    exact sub_eq_zero.1 ((mul_eq_zero.1 h3).resolve_left hμ.ne')
  have hε : c.e.ε = c'.e.ε := by
    funext t
    have h2 := key (Pi.single c.e.j (EuclideanSpace.single t 1))
    rw [outr_test, outr_test, ite_eq_left rfl, ite_eq_right hij.symm, ite_eq_left hj1,
      ite_eq_right (by rw [hj1]; exact hij'.symm), hred, hy t] at h2
    have h3 : (c.e.redMass * x * c.rel q t) * (((c'.e.ε t : ℤ) : ℝ) - ((c.e.ε t : ℤ) : ℝ)) = 0 := by
      linear_combination h2
    have h4 := (mul_eq_zero.1 h3).resolve_left (mul_ne_zero (mul_ne_zero hμ.ne' hx0) (hcon t))
    exact (Units.ext (by exact_mod_cast sub_eq_zero.1 h4)).symm
  have he : c.e = c'.e := outr_symbol_ext hi1 hj1 hε
  have hyv : c'.rel q = x • c.rel q := by ext t; simpa using hy t
  have hxpos : 0 < x := by
    rw [← he, hyv, real_inner_smul_left] at k'
    by_contra h1
    push Not at h1
    nlinarith [mul_nonneg_of_nonpos_of_nonpos h1 h'.le]
  have hx1 : x = 1 := by
    rw [hyv, norm_smul, h, Real.norm_eq_abs, abs_of_pos hxpos] at k
    have h1 : (x - 1) * (2 * M.radius) = 0 := by linear_combination k
    have := (mul_eq_zero.1 h1).resolve_right (by linarith [M.radius_pos])
    linarith
  rw [hx1, one_smul] at hyv
  refine hne (Contact.ext' he ?_)
  have h1 : M.shiftVec c'.n = M.shiftVec c.n := by
    have h2 : c'.e.relVel q - M.shiftVec c'.n = c.e.relVel q - M.shiftVec c.n := hyv
    rw [← he] at h2
    exact sub_right_injective h2
  funext t
  have h2 : (c'.n t : ℝ) * M.period t = c.n t * M.period t := congrArg (fun w => w t) h1
  exact_mod_cast (mul_right_cancel₀ (period_pos (M := M) t).ne' h2).symm

/-- A contact that becomes active at the end of a free flight is not outgoing. -/
theorem outr_incoming {q V : Conf ι ν} {s : ℝ} (hs : 0 < s)
    (hfree : ∀ u ∈ Ioo 0 s, M.UStrict (q + u • V)) {c : M.Contact}
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius) :
    c.e.relVel V ≠ 0 ∧ inner ℝ (c.rel (q + s • V)) (c.e.relVel V) ≤ 0 := by
  have hr := M.radius_pos
  have h1 : ∀ τ ∈ Ioo 0 s, 2 * τ * inner ℝ (c.rel (q + s • V)) (c.e.relVel V) <
      τ ^ 2 * ‖c.e.relVel V‖ ^ 2 := by
    intro τ hτ
    have h2 := hfree (s - τ) ⟨by linarith [hτ.2], by linarith [hτ.1]⟩ c
    have h3 : c.rel (q + (s - τ) • V) = c.rel (q + s • V) + (-τ) • c.e.relVel V := by
      rw [← c.rel_add_smul]; congr 1; module
    have h4 : (2 * M.radius) ^ 2 < ‖c.rel (q + (s - τ) • V)‖ ^ 2 := by gcongr
    rw [h3, norm_add_smul_sq, h] at h4
    linarith
  constructor
  · intro h2
    have h3 := h1 (s / 2) ⟨by linarith, by linarith⟩
    rw [h2, inner_zero_right, norm_zero] at h3
    simp at h3
  · by_contra h2
    push Not at h2
    set p := inner ℝ (c.rel (q + s • V)) (c.e.relVel V) with hp
    have hU : 0 < ‖c.e.relVel V‖ ^ 2 := by
      have : c.e.relVel V ≠ 0 := by
        intro h3; rw [hp, h3, inner_zero_right] at h2; exact lt_irrefl _ h2
      positivity
    have h4 : 0 < min (s / 2) (p / ‖c.e.relVel V‖ ^ 2) := by positivity
    have h5 := h1 _ ⟨h4, (min_le_left _ _).trans_lt (by linarith)⟩
    have h6 := (le_div_iff₀ hU).1 (min_le_right (s / 2) (p / ‖c.e.relVel V‖ ^ 2))
    nlinarith

/-- A singular hit at the end of a free flight is expressed by one of the functions `endFun`. -/
theorem outr_singularHit {q V : Conf ι ν} {s : ℝ} (hs : 0 < s)
    (hfree : ∀ u ∈ Ioo 0 s, M.UStrict (q + u • V)) (hsing : M.SingularHit (q + s • V) V) :
    ∃ j : EndType M, PosConormal M (endFun j) (q, V) := by
  obtain ⟨⟨c, hc⟩, hnot⟩ := hsing
  by_cases htan : ∃ c : M.Contact, ‖c.rel (q + s • V)‖ = 2 * M.radius ∧
      inner ℝ (c.rel (q + s • V)) (c.e.relVel V) = 0
  · obtain ⟨c, h1, h2⟩ := htan
    exact ⟨_, outr_tangency hs h1 h2 (outr_incoming hs hfree h1).1⟩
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
  · exact ⟨_, outr_double hs hc (hinc c hc) hc' (hinc c' hc') hli⟩
  · obtain ⟨t, ht⟩ := outr_dependent hne.symm hc (hinc c hc) hc' (hinc c' hc') hli
    exact ⟨_, outr_corner hs hc (hinc c hc) ht⟩

/-- A state that runs into a singular hit is a zero of a function with a conormal of positive
quadratic form. -/
theorem outr_endsSingular (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    EndsSingular q V s l →
    ∃ j : EndType M, PosConormal M (fun x => endFun j (runHits (l.map Prod.fst) x)) (q, V) := by
  induction l with
  | nil => intro q V s h; exact outr_singularHit h.1 h.2.1 h.2.2
  | cons a l ih =>
    intro q V s h
    obtain ⟨h1, -, h3, h4, h5⟩ := h
    obtain ⟨j, hj⟩ := ih _ _ _ h5
    exact ⟨j, hj.comp_hitState h1 h3.1 h4⟩

/-! ### The equations of the section -/

variable (M) in
/-- The types of simple singular states: a tangency or a double contact. -/
abbrev StartType : Type _ := M.Contact ⊕ (M.Contact × M.Contact)

/-- The first equation of the section. -/
@[expose] noncomputable def startFun₁ : StartType M → Conf ι ν × Conf ι ν → ℝ
  | .inl c, x => ‖c.rel x.1‖ ^ 2 - (2 * M.radius) ^ 2
  | .inr p, x => ‖p.1.rel x.1‖ ^ 2 - (2 * M.radius) ^ 2

/-- The second equation of the section. -/
@[expose] noncomputable def startFun₂ : StartType M → Conf ι ν × Conf ι ν → ℝ
  | .inl c, x => inner ℝ (c.rel x.1) (c.e.relVel x.2)
  | .inr p, x => ‖p.2.rel x.1‖ ^ 2 - (2 * M.radius) ^ 2

/-- The four equations: the section, the energy and the singular hit. -/
@[expose] noncomputable def testFun (j : StartType M × List M.Contact × EndType M) (i : Fin 4)
    (x : Conf ι ν × Conf ι ν) : ℝ :=
  ![startFun₁ j.1 x, startFun₂ j.1 x, M.massInner x.2 x.2 - 1,
    endFun j.2.2 (runHits j.2.1 x)] i

/-- The inclusion of the lifted states. -/
@[expose] noncomputable def inclL (M : Model ι ν) : M.LState →L[ℝ] Conf ι ν × Conf ι ν :=
  (ContinuousLinearMap.id ℝ (Conf ι ν)).prodMap M.velSpace.subtypeL

theorem inclL_apply (x : M.LState) : inclL M x = (x.1, x.2.1) := rfl

/-- Four functions of a state form a submersion of the lifted states, when no nontrivial combination
of their derivatives vanishes on the lifted states. -/
theorem outr_core {x : M.LState} {f : Fin 4 → Conf ι ν × Conf ι ν → ℝ}
    (hf : ∀ i, ContDiffAt ℝ 1 (f i) (x.1, x.2.1))
    (h : ∀ c : Fin 4 → ℝ, (∀ p : Conf ι ν, ∀ u ∈ M.velSpace,
      c 0 * fderiv ℝ (f 0) (x.1, x.2.1) (p, u) + c 1 * fderiv ℝ (f 1) (x.1, x.2.1) (p, u) +
        c 2 * fderiv ℝ (f 2) (x.1, x.2.1) (p, u) + c 3 * fderiv ℝ (f 3) (x.1, x.2.1) (p, u) = 0) →
      c 0 = 0 ∧ c 1 = 0 ∧ c 2 = 0 ∧ c 3 = 0) :
    ContDiffAt ℝ 1 (fun y i => f i (inclL M y)) x ∧
      Function.Surjective (fderiv ℝ (fun y i => f i (inclL M y)) x) := by
  have h1 : ∀ i, ContDiffAt ℝ 1 (fun y => f i (inclL M y)) x := fun i =>
    ContDiffAt.comp x (g := f i) (f := inclL M) (hf i) (inclL M).contDiff.contDiffAt
  have h2 : ∀ i (ξ : M.LState), fderiv ℝ (fun y => f i (inclL M y)) x ξ =
      fderiv ℝ (f i) (x.1, x.2.1) (ξ.1, ξ.2.1) := by
    intro i ξ
    have h3 : HasFDerivAt (f i) (fderiv ℝ (f i) (x.1, x.2.1)) (inclL M x) :=
      ((hf i).differentiableAt (by simp)).hasFDerivAt
    have h4 : HasFDerivAt (fun y => f i (inclL M y))
        ((fderiv ℝ (f i) (x.1, x.2.1)).comp (inclL M)) x := h3.comp x (inclL M).hasFDerivAt
    rw [h4.fderiv]
    rfl
  refine ⟨contDiffAt_pi.2 h1, outr_surjective (fun i => (h1 i).differentiableAt (by simp))
    fun c hc => ?_⟩
  obtain ⟨c0, c1, c2, c3⟩ := h c (fun p u hu => by
    have h3 := hc (p, ⟨u, hu⟩)
    rw [Fin.sum_univ_four, h2, h2, h2, h2] at h3
    exact h3)
  funext i
  fin_cases i
  · exact c0
  · exact c1
  · exact c2
  · exact c3

/-- The derivative of the squared distance of a contact. -/
theorem outr_dist (c : M.Contact) (z : Conf ι ν × Conf ι ν) :
    ContDiffAt ℝ 1 (fun x : Conf ι ν × Conf ι ν => ‖c.rel x.1‖ ^ 2 - (2 * M.radius) ^ 2) z ∧
      ∀ ξ, fderiv ℝ (fun x : Conf ι ν × Conf ι ν => ‖c.rel x.1‖ ^ 2 - (2 * M.radius) ^ 2) z ξ =
        2 * inner ℝ (c.rel z.1) (c.e.relVel ξ.1) := by
  refine ⟨((c.sing_contDiff_rel.norm_sq ℝ).sub contDiff_const).contDiffAt, fun ξ => ?_⟩
  have h1 : HasFDerivAt (fun x : Conf ι ν × Conf ι ν => c.rel x.1)
      ((relL c.e).comp (ContinuousLinearMap.fst ℝ (Conf ι ν) (Conf ι ν))) z :=
    ((relL c.e).hasFDerivAt.comp z hasFDerivAt_fst).sub_const (M.shiftVec c.n)
  rw [(h1.norm_sq.sub_const ((2 * M.radius) ^ 2)).fderiv]
  simp [relL_apply]

/-- The derivative of the radial velocity of a contact. -/
theorem outr_radial (c : M.Contact) (z : Conf ι ν × Conf ι ν) :
    ContDiffAt ℝ 1 (fun x : Conf ι ν × Conf ι ν => inner ℝ (c.rel x.1) (c.e.relVel x.2)) z ∧
      ∀ ξ, fderiv ℝ (fun x : Conf ι ν × Conf ι ν => inner ℝ (c.rel x.1) (c.e.relVel x.2)) z ξ =
        inner ℝ (c.rel z.1) (c.e.relVel ξ.2) + inner ℝ (c.e.relVel ξ.1) (c.e.relVel z.2) := by
  refine ⟨(c.sing_contDiff_rel.inner ℝ c.sing_contDiff_relVel).contDiffAt, fun ξ => ?_⟩
  have h1 : HasFDerivAt (fun x : Conf ι ν × Conf ι ν => c.rel x.1)
      ((relL c.e).comp (ContinuousLinearMap.fst ℝ (Conf ι ν) (Conf ι ν))) z :=
    ((relL c.e).hasFDerivAt.comp z hasFDerivAt_fst).sub_const (M.shiftVec c.n)
  have h2 : HasFDerivAt (fun x : Conf ι ν × Conf ι ν => c.e.relVel x.2)
      ((relL c.e).comp (ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν))) z :=
    (relL c.e).hasFDerivAt.comp z hasFDerivAt_snd
  rw [(h1.inner ℝ h2).fderiv]
  simp [relL_apply]

/-- The derivative of the energy. -/
theorem outr_energy (z : Conf ι ν × Conf ι ν) :
    ContDiffAt ℝ 1 (fun x : Conf ι ν × Conf ι ν => M.massInner x.2 x.2 - 1) z ∧
      ∀ ξ, fderiv ℝ (fun x : Conf ι ν × Conf ι ν => M.massInner x.2 x.2 - 1) z ξ =
        2 * M.massInner z.2 ξ.2 := by
  have h1 : ∀ i, HasFDerivAt (fun x : Conf ι ν × Conf ι ν => x.2 i)
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => EuclideanSpace ℝ (Fin ν)) i).comp
        (ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν))) z := fun i =>
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => EuclideanSpace ℝ (Fin ν)) i).comp
        (ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν))).hasFDerivAt
  refine ⟨?_, fun ξ => ?_⟩
  · unfold massInner
    refine ContDiffAt.sub (ContDiffAt.sum fun i _ => contDiffAt_const.mul ?_) contDiffAt_const
    have h2 : ContDiffAt ℝ 1 (fun x : Conf ι ν × Conf ι ν => x.2 i) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => EuclideanSpace ℝ (Fin ν)) i).comp
        (ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν))).contDiff.contDiffAt
    exact h2.inner ℝ h2
  · have h2 : HasFDerivAt (fun x : Conf ι ν × Conf ι ν => M.massInner x.2 x.2 - 1) _ z :=
      (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ =>
        ((h1 i).inner ℝ (h1 i)).const_mul (M.mass i)).sub_const 1
    rw [h2.fderiv]
    simp only [massInner, sum_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    change M.mass i * (inner ℝ (z.2 i) (ξ.2 i) + inner ℝ (ξ.2 i) (z.2 i)) = _
    rw [real_inner_comm (z.2 i) (ξ.2 i)]
    ring

/-- At a state of the section that runs into a singular hit the four equations hold and form a
submersion of the lifted states. -/
theorem outr_submersion {x : M.LState} (hx : (x.1, x.2.1) ∈ M.outgoingSection) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hE : EndsSingular x.1 x.2.1 s l) :
    ∃ j : StartType M × List M.Contact × EndType M,
      ContDiffAt ℝ 1 (fun (y : M.LState) i => testFun j i (inclL M y)) x ∧
      (fun i => testFun j i (inclL M x)) = 0 ∧
      Function.Surjective (fderiv ℝ (fun (y : M.LState) i => testFun j i (inclL M y)) x) := by
  obtain ⟨j, hj0, hjc, a, ha, b, haV, hbV, hab, hjd⟩ := outr_endsSingular l x.1 x.2.1 s hE
  obtain ⟨hV, hK, hS⟩ := hx
  simp only at hV hK hS haV hbV
  have hE1 : M.massInner x.2.1 x.2.1 = 1 := by unfold kinetic at hK; linarith
  obtain ⟨e1, e2⟩ := outr_energy (M := M) (x.1, x.2.1)
  have hab' : M.massInner b a ≠ 0 := by rw [mInner_comm]; exact hab.ne'
  rcases hS with ⟨c, honly, htan, hU⟩ | ⟨c₁, c₂, -, hn₁, hn₂, -, hli, -, -⟩
  · -- a tangency
    obtain ⟨d1, d2⟩ := outr_dist c (x.1, x.2.1)
    obtain ⟨r1, r2⟩ := outr_radial c (x.1, x.2.1)
    refine ⟨(.inl c, l.map Prod.fst, j), ?_⟩
    have h1 := outr_core (x := x) (f := testFun (.inl c, l.map Prod.fst, j)) (fun i => by
        fin_cases i
        · exact d1
        · exact r1
        · exact e1
        · exact hjc) (fun k hk => by
      have hk' : ∀ p : Conf ι ν, ∀ u ∈ M.velSpace,
          k 0 * (2 * inner ℝ (c.rel x.1) (c.e.relVel p)) +
          k 1 * (inner ℝ (c.rel x.1) (c.e.relVel u) + inner ℝ (c.e.relVel p) (c.e.relVel x.2.1)) +
          k 2 * (2 * M.massInner x.2.1 u) + k 3 * (M.massInner a p + M.massInner b u) = 0 := by
        intro p u hu
        have h2 := hk p u hu
        rw [← d2 (p, u), ← r2 (p, u), ← e2 (p, u), ← hjd (p, u)]
        exact h2
      have k2 : k 2 = 0 := by
        have h2 := hk' 0 x.2.1 hV
        simp only [map_zero, inner_zero_right, inner_zero_left, mInner_zero_right, htan, hE1,
          hbV] at h2
        linarith
      have k1 : k 1 = 0 := by
        have h2 := hk' x.2.1 0 M.velSpace.zero_mem
        simp only [map_zero, inner_zero_right, mInner_zero_right, htan, haV] at h2
        have h3 : k 1 * inner ℝ (c.e.relVel x.2.1) (c.e.relVel x.2.1) = 0 := by linarith
        exact (mul_eq_zero.1 h3).resolve_right (inner_self_ne_zero.2 hU)
      have k3 : k 3 = 0 := by
        have h2 := hk' 0 a ha
        simp only [map_zero, inner_zero_right, inner_zero_left, mInner_zero_right, k1, k2] at h2
        have h3 : k 3 * M.massInner b a = 0 := by linarith
        exact (mul_eq_zero.1 h3).resolve_right hab'
      have k0 : k 0 = 0 := by
        have h2 := hk' (c.e.lift (c.rel x.1)) 0 M.velSpace.zero_mem
        rw [relVel_lift, k1, k2, k3, real_inner_self_eq_norm_sq, honly.1] at h2
        have h3 : k 0 * (2 * (2 * M.radius) ^ 2) = 0 := by linarith
        have hr := M.radius_pos
        exact (mul_eq_zero.1 h3).resolve_right (by positivity)
      exact ⟨k0, k1, k2, k3⟩)
    refine ⟨h1.1, ?_, h1.2⟩
    funext i
    fin_cases i
    · change ‖c.rel x.1‖ ^ 2 - (2 * M.radius) ^ 2 = 0
      rw [honly.1, sub_self]
    · exact htan
    · change M.massInner x.2.1 x.2.1 - 1 = 0
      rw [hE1, sub_self]
    · exact hj0
  · -- a double contact
    obtain ⟨d1, d2⟩ := outr_dist c₁ (x.1, x.2.1)
    obtain ⟨r1, r2⟩ := outr_dist c₂ (x.1, x.2.1)
    refine ⟨(.inr (c₁, c₂), l.map Prod.fst, j), ?_⟩
    have h1 := outr_core (x := x) (f := testFun (.inr (c₁, c₂), l.map Prod.fst, j)) (fun i => by
        fin_cases i
        · exact d1
        · exact r1
        · exact e1
        · exact hjc) (fun k hk => by
      have hk' : ∀ p : Conf ι ν, ∀ u ∈ M.velSpace,
          k 0 * (2 * inner ℝ (c₁.rel x.1) (c₁.e.relVel p)) +
          k 1 * (2 * inner ℝ (c₂.rel x.1) (c₂.e.relVel p)) +
          k 2 * (2 * M.massInner x.2.1 u) + k 3 * (M.massInner a p + M.massInner b u) = 0 := by
        intro p u hu
        have h2 := hk p u hu
        rw [← d2 (p, u), ← r2 (p, u), ← e2 (p, u), ← hjd (p, u)]
        exact h2
      have k2 : k 2 = 0 := by
        have h2 := hk' 0 x.2.1 hV
        simp only [map_zero, inner_zero_right, mInner_zero_right, hE1, hbV] at h2
        linarith
      have k3 : k 3 = 0 := by
        have h2 := hk' 0 a ha
        simp only [map_zero, inner_zero_right, mInner_zero_right, k2] at h2
        have h3 : k 3 * M.massInner b a = 0 := by linarith
        exact (mul_eq_zero.1 h3).resolve_right hab'
      have hμ₁ := (redMass_pos c₁.e).ne'
      have hμ₂ := (redMass_pos c₂.e).ne'
      have h4 : (k 0 * c₁.e.redMass⁻¹) • c₁.e.lift (c₁.rel x.1) +
          (k 1 * c₂.e.redMass⁻¹) • c₂.e.lift (c₂.rel x.1) = 0 := by
        obtain ⟨w, hw⟩ : ∃ w, w = (k 0 * c₁.e.redMass⁻¹) • c₁.e.lift (c₁.rel x.1) +
          (k 1 * c₂.e.redMass⁻¹) • c₂.e.lift (c₂.rel x.1) := ⟨_, rfl⟩
        rw [← hw]
        refine mInner_self_eq_zero (M := M).1 ?_
        have h2 := hk' w 0 M.velSpace.zero_mem
        rw [k2, k3] at h2
        nth_rewrite 1 [hw]
        rw [mInner_add_left, mInner_smul_left, mInner_smul_left, outr_mInner_lift_left,
          outr_mInner_lift_left]
        field_simp
        linarith
      obtain ⟨h5, h6⟩ := (LinearIndependent.pair_iff.1 hli) _ _ h4
      exact ⟨(mul_eq_zero.1 h5).resolve_right (inv_ne_zero hμ₁),
        (mul_eq_zero.1 h6).resolve_right (inv_ne_zero hμ₂), k2, k3⟩)
    refine ⟨h1.1, ?_, h1.2⟩
    funext i
    fin_cases i
    · change ‖c₁.rel x.1‖ ^ 2 - (2 * M.radius) ^ 2 = 0
      rw [hn₁, sub_self]
    · change ‖c₂.rel x.1‖ ^ 2 - (2 * M.radius) ^ 2 = 0
      rw [hn₂, sub_self]
    · change M.massInner x.2.1 x.2.1 - 1 = 0
      rw [hE1, sub_self]
    · exact hj0

/-! ### The forward orbit -/

/-- A simple outgoing singular state flies freely for a short time. -/
theorem outr_free_start {q V : Conf ι ν} (h : M.SimpleSingular q V) :
    ∃ δ > (0 : ℝ), ∀ u ∈ Ioc 0 δ, M.UStrict (q + u • V) := by
  have hne : ∀ {c : M.Contact}, 0 < inner ℝ (c.rel q) (c.e.relVel V) → c.e.relVel V ≠ 0 := by
    intro c h1 h2
    rw [h2, inner_zero_right] at h1
    exact lt_irrefl _ h1
  rcases h with ⟨c, honly, htan, hU⟩ | ⟨c₁, c₂, -, hn₁, hn₂, hoth, -, ho₁, ho₂⟩
  · refine outr_free_of {c} (fun c' hc' => honly.2 c' hc') ?_
    rintro c' rfl
    exact ⟨honly.1, htan.ge, hU⟩
  · refine outr_free_of {c₁, c₂} (fun c' hc' => ?_) ?_
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at hc'
      exact hoth c' hc'.1 hc'.2
    · rintro c' (rfl | rfl)
      · exact ⟨hn₁, ho₁.le, hne ho₁⟩
      · exact ⟨hn₂, ho₂.le, hne ho₂⟩

/-- The first event after a free start. -/
theorem outr_first_event {q V : Conf ι ν} {δ : ℝ} (hδ : 0 < δ)
    (h : ∀ u ∈ Ioc 0 δ, M.UStrict (q + u • V)) :
    (∀ u > (0 : ℝ), M.UStrict (q + u • V)) ∨
      ∃ s > (0 : ℝ), (∀ u ∈ Ioo 0 s, M.UStrict (q + u • V)) ∧
        ∃ c : M.Contact, ‖c.rel (q + s • V)‖ = 2 * M.radius := by
  by_cases hall : ∀ u > (0 : ℝ), M.UStrict (q + u • V)
  · exact Or.inl hall
  refine Or.inr ?_
  push Not at hall
  have hopen : IsOpen {q : Conf ι ν | M.UStrict q} := by
    have h1 := isOpen_avoid (M := M) ∅
    simpa [UStrict] using h1
  have hc : Continuous fun u : ℝ => q + u • V := by fun_prop
  have hS : IsClosed {u : ℝ | δ ≤ u ∧ ¬ M.UStrict (q + u • V)} :=
    (isClosed_le continuous_const continuous_id).inter (hopen.preimage hc).isClosed_compl
  have hge : ∀ u > (0 : ℝ), ¬ M.UStrict (q + u • V) → δ ≤ u := fun u hu h1 => by
    by_contra h2
    exact h1 (h u ⟨hu, (not_le.1 h2).le⟩)
  obtain ⟨u₀, hu₀, hu₀'⟩ := hall
  have hbdd : BddBelow {u : ℝ | δ ≤ u ∧ ¬ M.UStrict (q + u • V)} := ⟨δ, fun u hu => hu.1⟩
  obtain ⟨h1, h2⟩ := hS.csInf_mem ⟨u₀, hge u₀ hu₀ hu₀', hu₀'⟩ hbdd
  set s := sInf {u : ℝ | δ ≤ u ∧ ¬ M.UStrict (q + u • V)} with hs
  have hs0 : 0 < s := hδ.trans_le h1
  have hfree : ∀ u ∈ Ioo 0 s, M.UStrict (q + u • V) := by
    intro u hu
    by_contra h3
    exact absurd (csInf_le hbdd ⟨hge u hu.1 h3, h3⟩) (not_le.2 hu.2)
  refine ⟨s, hs0, hfree, ?_⟩
  unfold UStrict at h2
  push Not at h2
  obtain ⟨c, hc⟩ := h2
  exact ⟨c, le_antisymm hc (outr_le_rel hs0 hfree c)⟩

/-- A state with a free start that does not run into a singular hit follows words of any length, or
a word of any given total time. -/
theorem outr_long_word (T : ℝ) (n : ℕ) : ∀ q V : Conf ι ν,
    (∃ δ > (0 : ℝ), ∀ u ∈ Ioc 0 δ, M.UStrict (q + u • V)) →
    (∀ (s : ℝ) (l : List (M.Contact × ℝ)), ¬ EndsSingular q V s l) →
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows q V s l ∧
      (T ≤ totalTime s l ∨ l.length = n) := by
  induction n with
  | zero =>
    rintro q V ⟨δ, hδ, h⟩ -
    exact ⟨δ, [], ⟨hδ, h⟩, Or.inr rfl⟩
  | succ n ih =>
    rintro q V ⟨δ, hδ, h⟩ hns
    rcases outr_first_event hδ h with h1 | ⟨s, hs, hfree, hact⟩
    · refine ⟨max T 1, [], ⟨by positivity, fun u hu => h1 u hu.1⟩, Or.inl ?_⟩
      rw [stab_totalTime_nil]
      exact le_max_left _ _
    have hreg : ∃ c : M.Contact, c.Only (q + s • V) ∧
        inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0 := by
      by_contra h2
      exact hns s [] ⟨hs, hfree, hact, h2⟩
    obtain ⟨c, honly, hinc⟩ := hreg
    have hout : 0 < inner ℝ (c.rel (q + s • V)) (c.e.relVel (c.out (q + s • V) V)) := by
      rw [c.inner_rel_out _ _ honly.1]; linarith
    obtain ⟨s', l', hF, h3⟩ := ih (q + s • V) (c.out (q + s • V) V)
      (outr_free_of {c} (fun c' hc' => honly.2 c' hc') (by
        rintro c' rfl
        refine ⟨honly.1, hout.le, fun h4 => ?_⟩
        rw [h4, inner_zero_right] at hout
        exact lt_irrefl _ hout))
      (fun s' l' h4 => hns s ((c, s') :: l') ⟨hs, hfree, honly, hinc, h4⟩)
    refine ⟨s, (c, s') :: l', ⟨hs, hfree, honly, hinc, hF⟩, ?_⟩
    rcases h3 with h3 | h3
    · left; rw [totalTime_cons]; linarith
    · right; simp [h3]

/-- Words with many hits take a long time. -/
theorem outr_word_time {N₀ : ℕ} {ε₀ : ℝ} (hcoll : M.CollisionBound N₀ ε₀) {q V : Conf ι ν}
    {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l) (hV : V ∈ M.velSpace)
    (hE : M.kinetic V = 1 / 2) {k : ℕ} (hk : k * N₀ < l.length) : k * ε₀ ≤ totalTime s l := by
  obtain ⟨q', v', hfree, hreg, ⟨S, hS1, hS2, hS3⟩, -⟩ := Coll.exists_glued_hits l q V s hF
  have hs := hF.pos
  have hT := hF.totalTime_pos
  -- the hit times in their order
  obtain ⟨τ, hτ⟩ : ∃ τ : ℕ → ℝ, ∀ (n : ℕ) (h : n < l.length), τ n = S.orderEmbOfFin hS1 ⟨n, h⟩ :=
    ⟨fun n => if h : n < l.length then S.orderEmbOfFin hS1 ⟨n, h⟩ else 0, fun n h => dite_eq_left h⟩
  have hτS : ∀ n < l.length, τ n ∈ S := fun n h => by
    rw [hτ n h]; exact S.orderEmbOfFin_mem hS1 _
  have hτle : ∀ m n, m ≤ n → n < l.length → τ m ≤ τ n := fun m n h1 h2 => by
    rw [hτ n h2, hτ m (h1.trans_lt h2)]
    exact (S.orderEmbOfFin hS1).monotone (Fin.mk_le_mk.2 h1)
  have hτlt : ∀ m n, m < n → n < l.length → τ m < τ n := fun m n h1 h2 => by
    rw [hτ n h2, hτ m (h1.trans h2)]
    exact (S.orderEmbOfFin hS1).strictMono (Fin.mk_lt_mk.2 h1)
  have hτgap : ∀ n, n + 1 < l.length → ∀ t ∈ Ioo (τ n) (τ (n + 1)), t ∉ S := by
    intro n hn t ht htS
    obtain ⟨⟨i, hi⟩, rfl⟩ : t ∈ Set.range (S.orderEmbOfFin hS1) := by
      rw [S.range_orderEmbOfFin hS1]; exact htS
    rw [← hτ i hi] at ht
    have h1 : n < i := by
      by_contra h2
      exact absurd (hτle i n (not_lt.1 h2) (by omega)) (not_le.2 ht.1)
    exact absurd (hτle (n + 1) i h1 hi) (not_le.2 ht.2)
  have hmem : ∀ t ∈ S, t ∈ Ioc 0 (totalTime s l) := fun t ht =>
    ⟨hs.trans_le (hS2 t ht).1, (hS2 t ht).2.le⟩
  have hreg' : M.IsURegularTrajectoryOn (Icc (s / 2) (totalTime s l)) q' v' :=
    (regularOn_iff _ _ _).2 fun t ht => hreg t ⟨by linarith [ht.1], ht.2⟩
  have hhit : ∀ t ∈ Icc (s / 2) (totalTime s l), (M.IsHit q' t ↔ t ∈ S) := by
    intro t ht
    rw [hS3 t ⟨by linarith [ht.1], ht.2⟩, ustrict_iff]
    have hadm := (hreg' t ht).1
    unfold IsHit
    constructor
    · rintro ⟨e, n, h1⟩ h2
      exact h2.2 e n h1
    · intro h1
      by_contra h2
      push Not at h2
      exact h1 ⟨hadm, h2⟩
  have hv : v' (s / 2) = V := (hfree (s / 2) (by linarith)).1
  have claim : ∀ k : ℕ, k * N₀ < l.length → k * ε₀ ≤ τ (k * N₀) := by
    intro k
    induction k with
    | zero =>
      intro h1
      have h2 := (hmem _ (hτS _ h1)).1
      simpa using h2.le
    | succ k ih =>
      intro h1
      have h2 : k * N₀ + N₀ < l.length := by rwa [Nat.succ_mul] at h1
      have h3 := ih (by omega)
      have h4 : ∀ i < N₀, τ (k * N₀ + i) ∈ Icc (s / 2) (totalTime s l) := fun i hi => by
        have h5 := hS2 _ (hτS (k * N₀ + i) (by omega))
        exact ⟨by linarith [h5.1], h5.2.le⟩
      obtain ⟨i, hi, h5⟩ := hcoll q' v' (s / 2) (totalTime s l) hreg' (by rw [hv]; exact hV)
        (by rw [hv]; exact hE) (fun i => τ (k * N₀ + i))
        (fun i hi => ⟨h4 i hi, (hhit _ (h4 i hi)).2 (hτS _ (by omega))⟩)
        (fun i hi => ⟨hτlt _ _ (by omega) (by omega), fun t ht h6 => by
          have h7 := h4 i (by omega)
          have h8 := h4 (i + 1) hi
          exact hτgap (k * N₀ + i) (by omega) t ht
            ((hhit t ⟨h7.1.trans ht.1.le, ht.2.le.trans h8.2⟩).1 h6)⟩)
      have h6 := hτle (k * N₀) (k * N₀ + i) (by omega) (by omega)
      have h7 := hτle (k * N₀ + (i + 1)) ((k + 1) * N₀) (by rw [Nat.succ_mul]; omega) h1
      push_cast
      linarith
  exact (claim k hk).trans (hmem _ (hτS _ hk)).2

/-- A state that follows words of arbitrarily long total time has a regular forward orbit. -/
theorem outr_glue {q V : Conf ι ν} (h0 : ∃ δ > (0 : ℝ), ∀ u ∈ Ioc 0 δ, M.UStrict (q + u • V))
    (h : ∀ T : ℝ, ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows q V s l ∧ T ≤ totalTime s l) :
    ∃ Q W, M.IsForwardOrbit Q W (q, V) := by
  obtain ⟨δ₀, hδ₀, hfree₀⟩ := h0
  -- a common free start
  obtain ⟨δ, hδ, hδ1, hfree⟩ : ∃ δ > (0 : ℝ), δ ≤ 1 ∧ ∀ u ∈ Ioc 0 δ, M.UStrict (q + u • V) :=
    ⟨min δ₀ 1, by positivity, min_le_right _ _, fun u hu =>
      hfree₀ u ⟨hu.1, hu.2.trans (min_le_left _ _)⟩⟩
  -- the pieces
  have hpiece : ∀ n : ℕ, ∃ (T : ℝ) (Q W : ℝ → Conf ι ν), (n : ℝ) + 1 ≤ T ∧
      (∀ u < δ, W u = V ∧ Q u = q + u • V) ∧ ∀ t ∈ Ioc 0 T, M.RegularAt Q W t := by
    intro n
    obtain ⟨s, l, hF, hT⟩ := h ((n : ℝ) + 1)
    obtain ⟨Q, W, h1, h2, -⟩ := exists_glued l q V s hF
    have hs : δ ≤ s := by
      cases l with
      | nil =>
        rw [stab_totalTime_nil] at hT
        have : (0 : ℝ) ≤ n := n.cast_nonneg
        linarith
      | cons a l =>
        by_contra h3
        exact stab_not_strict hF.2.2.1 (hfree s ⟨hF.1, (not_le.1 h3).le⟩)
    exact ⟨_, Q, W, hT, fun u hu => h1 u (hu.trans_le hs), h2⟩
  choose T Q W hT hstart hreg using hpiece
  have hTpos : ∀ n, 1 ≤ T n := fun n => by
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    linarith [hT n]
  -- two pieces agree up to the shorter time
  have hagree : ∀ m n t, t ≤ T m → t ≤ T n → Q m t = Q n t ∧ W m t = W n t := by
    intro m n t h1 h2
    rcases lt_or_ge t δ with h3 | h3
    · rw [(hstart m t h3).1, (hstart m t h3).2, (hstart n t h3).1, (hstart n t h3).2]
      exact ⟨rfl, rfl⟩
    have hon : ∀ k, t ≤ T k → ∀ τ ∈ Icc 0 (t - δ / 2),
        M.RegularAt (shift (Q k) (δ / 2)) (shift (W k) (δ / 2)) τ := by
      intro k hk
      rw [← regularOn_iff]
      exact Coll.regularOn_shift (a := δ / 2) (b := t) ((regularOn_iff _ _ _).2 fun τ hτ =>
        hreg k τ ⟨by linarith [hτ.1], hτ.2.trans hk⟩) le_rfl le_rfl
    have h4 := stab_regular_unique (hon m h1) (hon n h2)
      (by rw [stab_shift_zero, stab_shift_zero, (hstart m _ (by linarith)).2,
        (hstart n _ (by linarith)).2])
      (by rw [stab_shift_zero, stab_shift_zero, (hstart m _ (by linarith)).1,
        (hstart n _ (by linarith)).1]) (t - δ / 2) ⟨by linarith, le_rfl⟩
    simpa only [shift, add_sub_cancel] using h4
  have hfloor : ∀ t : ℝ, t ≤ T ⌊t⌋₊ := fun t =>
    (Nat.lt_floor_add_one t).le.trans (hT _)
  have hall : ∀ n t, t ≤ T n → Q ⌊t⌋₊ t = Q n t ∧ W ⌊t⌋₊ t = W n t := fun n t ht =>
    hagree _ _ t (hfloor t) ht
  refine ⟨fun t => Q ⌊t⌋₊ t, fun t => W ⌊t⌋₊ t, ?_, ⟨δ, hδ, fun u hu => ?_⟩, ?_⟩
  · simp only
    rw [(hstart _ 0 hδ).1, (hstart _ 0 hδ).2, zero_smul, add_zero]
  · simp only
    rw [(hstart _ u hu.2).1, (hstart _ u hu.2).2, (hstart _ 0 hδ).1, (hstart _ 0 hδ).2, zero_smul,
      add_zero]
    exact ⟨rfl, rfl⟩
  · rw [regularOn_iff]
    intro t ht
    have h1 : t < T ⌊t⌋₊ := (Nat.lt_floor_add_one t).trans_le (hT _)
    obtain ⟨vm, ε, hε, h2, h3, h4⟩ := hreg ⌊t⌋₊ t ⟨ht, h1.le⟩
    refine ⟨vm, min ε (T ⌊t⌋₊ - t), lt_min hε (by linarith), fun u hu => ?_, fun u hu => ?_, h4⟩
    · have h5 := hall ⌊t⌋₊ u (by linarith [hu.2])
      simp only
      rw [h5.1, h5.2]
      exact h2 u ⟨by linarith [hu.1, min_le_left ε (T ⌊t⌋₊ - t)], hu.2⟩
    · have h5 := hall ⌊t⌋₊ u (by linarith [hu.2, min_le_right ε (T ⌊t⌋₊ - t)])
      simp only
      rw [h5.1, h5.2]
      exact h3 u ⟨hu.1, by linarith [hu.2, min_le_left ε (T ⌊t⌋₊ - t)]⟩

/-- A state of the outgoing section without a regular forward orbit runs into a singular hit. -/
theorem outr_dichotomy {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {x : Conf ι ν × Conf ι ν} (hx : x ∈ M.outgoingSection)
    (hn : ¬ ∃ q v, M.IsForwardOrbit q v x) :
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular x.1 x.2 s l := by
  by_contra hcon
  push Not at hcon
  have hfree := outr_free_start hx.2.2
  refine hn (outr_glue hfree fun T => ?_)
  obtain ⟨k, hk⟩ := exists_nat_ge (T / ε₀)
  obtain ⟨s, l, hF, h1 | h1⟩ := outr_long_word T (k * N₀ + 1) x.1 x.2 hfree hcon
  · exact ⟨s, l, hF, h1⟩
  · refine ⟨s, l, hF, le_trans ?_ (outr_word_time hcoll hF hx.1 hx.2.1 (k := k) (by omega))⟩
    rwa [div_le_iff₀ hε₀] at hk

/-! ### The theorem -/

/-- Almost every simple outgoing singular state has a regular forward orbit. -/
theorem outgoing_regular_ae (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) :
    M.SectionNull {x ∈ M.outgoingSection | ¬ ∃ q v, M.IsForwardOrbit q v x} := by
  have hC := outr_countable_contact M
  have hdim : 4 ≤ Module.finrank ℝ (Conf ι ν) := by
    have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
      rw [Module.finrank_pi_fintype]
      simp
    rw [h1]
    nlinarith
  have hdim' : (4 : ℝ) ≤ Module.finrank ℝ (Conf ι ν) := by exact_mod_cast hdim
  have hd0 : (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3 := by
    have : (0 : ℝ) ≤ Module.finrank ℝ M.velSpace := Nat.cast_nonneg _
    linarith
  have hnull : μH[(Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3]
      {x : M.LState | (x.1, x.2.1) ∈ M.outgoingSection ∧
        ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular x.1 x.2.1 s l} = 0 := by
    refine outr_null_of_local (F := Fin 4 → ℝ)
      (f := fun (j : StartType M × List M.Contact × EndType M) (y : M.LState) i =>
        testFun j i (inclL M y)) ?_ ?_ hd0
    · rintro x ⟨hx, s, l, hE⟩
      exact outr_submersion hx hE
    · rw [Module.finrank_prod, Module.finrank_fin_fun]
      push_cast
      linarith
  have hlip : LipschitzWith 1 (inclL M) := LipschitzWith.of_dist_le_mul fun x y => by
    rw [NNReal.coe_one, one_mul]
    exact le_rfl
  have himg := hlip.hausdorffMeasure_image_le hd0 {x : M.LState | (x.1, x.2.1) ∈ M.outgoingSection ∧
        ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular x.1 x.2.1 s l}
  rw [hnull, mul_zero] at himg
  refine measure_mono_null ?_ (le_antisymm himg bot_le)
  rintro x ⟨hx, hn⟩
  obtain ⟨s, l, hE⟩ := outr_dichotomy hε₀ hcoll hx hn
  exact ⟨(x.1, ⟨x.2, hx.1⟩), ⟨hx, s, l, hE⟩, rfl⟩

end Outr

alias outgoing_regular_ae := Outr.outgoing_regular_ae

end Model

end HardBallsBox
