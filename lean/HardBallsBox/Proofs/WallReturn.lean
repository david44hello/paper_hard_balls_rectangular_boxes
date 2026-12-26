-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.WallBase
public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Components
public import HardBallsBox.Proofs.PhysicalChart
public import HardBallsBox.Proofs.Folding
public import HardBallsBox.Proofs.Liouville

/-!
# Local ergodicity along regular segments and the return to a wall

The end state of a word for a fixed total time is an analytic local diffeomorphism of the lifted
states. For an invariant set `E` almost every state near a given one belongs to the lift of `E` at the
same time as its end state, because the end state is reached by the flow after a time that is
proportional to the speed. Hence null sets, single ergodic components and walls are carried along the
word in both directions, and in the domain of a wall the states that are not locally ergodic are
exactly the points of the wall.

When the quadratic form of the conormals `(z, w)` of a wall is negative, `‖w‖²` grows along the orbit at
least linearly in time. If the orbit comes back to the wall, the transported wall and the translated
old wall have the same points near the state of the return, so that their conormals are proportional.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal ContDiff

namespace Model

namespace Letr

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Lifted trajectories and the flow -/

/-- The relative projection of a translation of the unfolded torus is a lattice vector. -/
theorem letr_relVel_translation {h : Conf ι ν} (hh : h ∈ M.utranslations) (e : M.Symbol) :
    ∃ k : Fin ν → ℤ, e.relVel h = M.shiftVec k := by
  have key : ∀ s, ∃ k : ℤ, e.relVel h s = k * M.period s := by
    intro s
    by_cases hs : s ∈ M.box
    · obtain ⟨a, ha⟩ := hh.1 s hs e.i
      obtain ⟨b, hb⟩ := hh.1 s hs e.j
      refine ⟨a - (e.ε s : ℤ) * b, ?_⟩
      rw [relVel_apply, ha, hb, period, ite_eq_left hs]
      push_cast; ring
    · obtain ⟨d, hd⟩ := hh.2 s hs
      obtain ⟨a, ha⟩ := hd e.i
      obtain ⟨b, hb⟩ := hd e.j
      refine ⟨a - b, ?_⟩
      rw [relVel_apply, ha, hb, period, ite_eq_right hs, e.parity s hs]
      push_cast; ring
  choose k hk using key
  exact ⟨k, by ext s; exact hk s⟩

/-- A translation of the unfolded torus permutes the contacts. -/
theorem letr_contact_perm {h : Conf ι ν} (hh : h ∈ M.utranslations) :
    ∃ f : M.Contact ≃ M.Contact, ∀ c q, (f c).e = c.e ∧ c.rel (q + h) = (f c).rel q := by
  choose k hk using letr_relVel_translation (M := M) hh
  refine ⟨⟨fun c => ⟨c.e, c.n - k c.e, c.lt⟩, fun c => ⟨c.e, c.n + k c.e, c.lt⟩, fun c => ?_,
    fun c => ?_⟩, fun c q => ⟨rfl, ?_⟩⟩
  · exact Contact.ext' rfl (by simp)
  · exact Contact.ext' rfl (by simp)
  · change c.e.relVel (q + h) - M.shiftVec c.n = c.e.relVel q - M.shiftVec (c.n - k c.e)
    rw [map_add, hk]
    ext s
    simp [shiftVec]
    ring

theorem letr_ustrict_translation {h : Conf ι ν} (hh : h ∈ M.utranslations) {q : Conf ι ν}
    (hq : M.UStrict q) : M.UStrict (q + h) := by
  obtain ⟨f, hf⟩ := letr_contact_perm (M := M) hh
  intro c
  rw [(hf c q).2]
  exact hq _

theorem letr_out_smul (c : M.Contact) (q V : Conf ι ν) (x : ℝ) : c.out q (x • V) = x • c.out q V :=
  map_smul _ _ _

/-- A translation of a regular trajectory is regular. -/
theorem letr_regularAt_translation {h : Conf ι ν} (hh : h ∈ M.utranslations) {q v : ℝ → Conf ι ν}
    {t : ℝ} (H : M.RegularAt q v t) : M.RegularAt (fun u => q u + h) v t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := H
  refine ⟨vm, ε, hε, fun u hu => ⟨(h1 u hu).1, ?_⟩, fun u hu => ⟨(h2 u hu).1, ?_⟩, ?_⟩
  · simp only [(h1 u hu).2]; abel
  · simp only [(h2 u hu).2]; abel
  rcases h3 with ⟨h3, h4⟩ | ⟨c, h3, h4, h5⟩
  · exact Or.inl ⟨h3, letr_ustrict_translation hh h4⟩
  obtain ⟨f, hf⟩ := letr_contact_perm (M := M) hh
  have hr : (f.symm c).rel (q t + h) = c.rel (q t) := by
    rw [(hf _ _).2, Equiv.apply_symm_apply]
  have he : (f.symm c).e = c.e := by
    have := (hf (f.symm c) 0).1
    rwa [Equiv.apply_symm_apply, eq_comm] at this
  refine Or.inr ⟨f.symm c, ⟨by rw [hr]; exact h3.1, fun c' hc' => ?_⟩, ?_, ?_⟩
  · rw [(hf c' _).2]
    exact h3.2 _ fun h0 => hc' (by rw [← h0, Equiv.symm_apply_apply])
  · rw [hr, he]; exact h4
  · rw [Contact.out, hr, he]; exact h5

/-- A positive affine change of time of a regular trajectory is regular. -/
theorem letr_regularAt_affine {q v : ℝ → Conf ι ν} {x a t : ℝ} (hx : 0 < x)
    (H : M.RegularAt q v (x * t + a)) :
    M.RegularAt (fun u => q (x * u + a)) (fun u => x • v (x * u + a)) t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := H
  have hx' : x * (ε / x) = ε := by field_simp
  refine ⟨x • vm, ε / x, by positivity, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · have hu' : x * u + a ∈ Ioo (x * t + a - ε) (x * t + a) := by
      have g1 := mul_lt_mul_of_pos_left hu.1 hx
      have g2 := mul_lt_mul_of_pos_left hu.2 hx
      constructor <;> nlinarith
    obtain ⟨g1, g2⟩ := h1 _ hu'
    refine ⟨by simp only [g1], ?_⟩
    simp only [g2]; module
  · have hu' : x * u + a ∈ Ico (x * t + a) (x * t + a + ε) := by
      have g1 := mul_le_mul_of_nonneg_left hu.1 hx.le
      have g2 := mul_lt_mul_of_pos_left hu.2 hx
      constructor <;> nlinarith
    obtain ⟨g1, g2⟩ := h2 _ hu'
    refine ⟨by simp only [g1], ?_⟩
    simp only [g2]; module
  · rcases h3 with ⟨h3, h4⟩ | ⟨c, h3, h4, h5⟩
    · exact Or.inl ⟨by simp only [h3], h4⟩
    · refine Or.inr ⟨c, h3, ?_, ?_⟩
      · rw [map_smul, real_inner_smul_right]
        exact mul_neg_of_pos_of_neg hx h4
      · simp only [h5, letr_out_smul]

/-- The states of the unfolded phase space with a regular trajectory that the flow follows. -/
@[expose] def LetrGood (T : ℝ → M.UPhase → M.UPhase) (y : M.UPhase) : Prop :=
  T 0 y = y ∧ ∃ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn univ q v ∧
    ∀ t, M.uproj (q t) = (T t y).1 ∧ v t = (T t y).2.1

/-- The lifted trajectory of a state, with its own speed. -/
theorem letr_exists_lifted {T : ℝ → M.UPhase → M.UPhase} {x : M.LState} (hx : x.2 ≠ 0)
    (hg : LetrGood T (M.toPhase x)) : ∃ q v : ℝ → Conf ι ν, (∀ t, M.RegularAt q v t) ∧
      q 0 = x.1 ∧ v 0 = x.2.1 ∧ ∀ t, M.uproj (q t) = (T (M.massNorm x.2.1 * t) (M.toPhase x)).1 ∧
        v t = M.massNorm x.2.1 • (T (M.massNorm x.2.1 * t) (M.toPhase x)).2.1 := by
  obtain ⟨h0, q, v, hreg, ht⟩ := hg
  have hreg' := fun t => (regularOn_iff _ _ _).1 hreg t (mem_univ t)
  have hV : 0 < M.massNorm x.2.1 := Comp.comp_massNorm_pos fun h => hx (Subtype.ext h)
  have h1 : M.uproj (q 0) = M.uproj x.1 := by rw [(ht 0).1, h0]; rfl
  have h2 : -q 0 + x.1 ∈ M.utranslations := QuotientAddGroup.eq.1 h1
  have h3 : v 0 = (M.massNorm x.2.1)⁻¹ • x.2.1 := by rw [(ht 0).2, h0]; rfl
  refine ⟨fun u => q (M.massNorm x.2.1 * u + 0) + (-q 0 + x.1),
    fun u => M.massNorm x.2.1 • v (M.massNorm x.2.1 * u + 0), fun t => ?_, ?_, ?_,
    fun t => ⟨?_, ?_⟩⟩
  · exact letr_regularAt_translation h2 (letr_regularAt_affine hV (hreg' _))
  · simp
  · simp [h3, smul_smul, hV.ne']
  · simp only [add_zero, ← (ht _).1]
    exact (QuotientAddGroup.eq.2 (by simpa using h2)).symm
  · simp only [add_zero, (ht _).2]

/-- The end of a word keeps the mass norm of the velocity. -/
theorem letr_endState_massInner (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → M.massInner (endState q V s l).2 (endState q V s l).2 = M.massInner V V := by
  induction l with
  | nil => intro q V s _; rfl
  | cons a l ih =>
    rintro q V s ⟨-, -, h1, -, h2⟩
    rw [endState, ih _ _ _ h2, mInner_out _ _ _ _ h1.1]

/-- A lifted state that follows a word is carried by the flow to the end of the word. -/
theorem letr_flow_follows {T : ℝ → M.UPhase → M.UPhase} {x x' : M.LState} (hx : x ∈ M.interiorStates)
    (hg : LetrGood T (M.toPhase x)) {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2.1 s l)
    (hx' : endState x.1 x.2.1 s l = (x'.1, x'.2.1)) :
    T (M.massNorm x.2.1 * totalTime s l) (M.toPhase x) = M.toPhase x' := by
  obtain ⟨q, v, hreg, h0, h1, h2⟩ := letr_exists_lifted hx.2 hg
  have hV : 0 < M.massNorm x.2.1 := Comp.comp_massNorm_pos fun h => hx.2 (Subtype.ext h)
  have h3 : endState (q 0) (v 0) s l = (q (totalTime s l), v (totalTime s l)) :=
    Follows.stab_endState_eq ((regularOn_iff _ _ _).2 fun t _ => hreg t) (by rw [h0]; exact hx.1)
      (by rw [h0, h1]; exact hF)
  rw [h0, h1, hx'] at h3
  have h4 : M.massNorm x'.2.1 = M.massNorm x.2.1 := by
    have := letr_endState_massInner l _ _ _ hF
    rw [hx'] at this
    exact congrArg Real.sqrt this
  have h5 : x'.1 = q (totalTime s l) := congrArg Prod.fst h3
  have h6 : x'.2.1 = v (totalTime s l) := congrArg Prod.snd h3
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [← (h2 _).1, ← h5]; rfl
  · change _ = (M.massNorm x'.2.1)⁻¹ • x'.2.1
    rw [h4, h6, (h2 _).2, smul_smul, inv_mul_cancel₀ hV.ne', one_smul]

/-- For an invariant set, almost all states that follow a word of a fixed total time and their end
states belong to the set at the same time. -/
theorem letr_ae_follows {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {E : Set M.UPhase} (hE : IsInvariant T E) {τ : ℝ} (hτ : τ ≠ 0) :
    ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), x ∈ M.interiorStates → ∀ (x' : M.LState) (s : ℝ)
      (l : List (M.Contact × ℝ)), Follows x.1 x.2.1 s l → totalTime s l = τ →
      endState x.1 x.2.1 s l = (x'.1, x'.2.1) → (M.toPhase x' ∈ E ↔ M.toPhase x ∈ E) := by
  have hg : ∀ᵐ y ∂M.uliouville, LetrGood T y := hT.trajectory
  filter_upwards [Comp.comp_variable_time hT hν hN hE hτ, Comp.comp_ae_lift hν hN hg]
    with x h1 h2 hx x' s l hF hs hx'
  rw [← letr_flow_follows hx (h2 hx) hF hx', hs, mul_comm]
  exact h1 hx

/-! ### The end state as an analytic function of the initial state -/

/-- The state at the time `t` after the hits of the contacts of a list. -/
@[expose] noncomputable def letrEndMap :
    List M.Contact → (Conf ι ν × Conf ι ν) × ℝ → Conf ι ν × Conf ι ν
  | [], p => (p.1.1 + p.2 • p.1.2, p.1.2)
  | c :: cs, p => letrEndMap cs (c.hitState p.1, p.2 - c.hitTime p.1)

/-- Along a word the end state is the value of this function, which is analytic there. -/
theorem letr_endMap_follows (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    letrEndMap (l.map Prod.fst) ((q, V), totalTime s l) = endState q V s l ∧
      ContDiffAt ℝ ω (letrEndMap (l.map Prod.fst)) ((q, V), totalTime s l) := by
  induction l with
  | nil =>
    intro q V s _
    refine ⟨by simp [letrEndMap, endState, totalTime], ?_⟩
    have h1 : ContDiff ℝ ω fun p : (Conf ι ν × Conf ι ν) × ℝ => (p.1.1 + p.2 • p.1.2, p.1.2) := by
      fun_prop
    exact h1.contDiffAt
  | cons a l ih =>
    rintro q V s ⟨-, -, h1, h2, h3⟩
    obtain ⟨g1, g2⟩ := ih _ _ _ h3
    have h4 := Phys.hitState_eq h1.1 h2
    have h5 : a.1.hitTime (q, V) = s := a.1.hitTime_eq h1.1 h2
    have h6 : (a.1.hitState (q, V), totalTime s (a :: l) - a.1.hitTime (q, V)) =
        ((q + s • V, a.1.out (q + s • V) V), totalTime a.2 l) := by
      rw [h4, h5, totalTime_cons, add_sub_cancel_left]
    refine ⟨?_, ?_⟩
    · change letrEndMap (l.map Prod.fst) (a.1.hitState (q, V), totalTime s (a :: l) -
        a.1.hitTime (q, V)) = _
      rw [h6, g1]; rfl
    · have h7 : ContDiffAt ℝ ω a.1.hitTime (q, V) :=
        Phys.contDiffAt_hitTime a.1 (by rw [h5]; exact h1.1) (by rw [h5]; exact h2)
      have h8 : ContDiffAt ℝ ω a.1.hitState (q, V) :=
        Phys.contDiffAt_hitState a.1 (by rw [h5]; exact h1.1) (by rw [h5]; exact h2)
      have h9 : ContDiffAt ℝ ω (fun p : (Conf ι ν × Conf ι ν) × ℝ =>
          (a.1.hitState p.1, p.2 - a.1.hitTime p.1)) ((q, V), totalTime s (a :: l)) := by
        have e1 : ContDiffAt ℝ ω (fun p : (Conf ι ν × Conf ι ν) × ℝ => a.1.hitState p.1)
            ((q, V), totalTime s (a :: l)) :=
          ContDiffAt.comp (g := a.1.hitState) _ h8 contDiffAt_fst
        have e2 : ContDiffAt ℝ ω (fun p : (Conf ι ν × Conf ι ν) × ℝ => a.1.hitTime p.1)
            ((q, V), totalTime s (a :: l)) :=
          ContDiffAt.comp (g := a.1.hitTime) _ h7 contDiffAt_fst
        exact e1.prodMk (contDiffAt_snd.sub e2)
      refine ContDiffAt.comp (g := letrEndMap (l.map Prod.fst)) _ ?_ h9
      rw [h6]; exact g2

theorem letr_endMap_mem (cs : List M.Contact) : ∀ p : (Conf ι ν × Conf ι ν) × ℝ, p.1.2 ∈ M.velSpace →
    (letrEndMap cs p).2 ∈ M.velSpace := by
  induction cs with
  | nil => intro p hp; exact hp
  | cons c cs ih => intro p hp; exact ih _ (out_mem c _ hp)

/-- The derivative of the end state for a fixed total time is the tangent map. -/
theorem letr_hasFDerivAt_endMap {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) (h0 : M.UStrict q) :
    HasFDerivAt (fun z : Conf ι ν × Conf ι ν => letrEndMap (l.map Prod.fst) (z, totalTime s l))
      (LinearMap.toContinuousLinearMap (tangentMap q V s l)) (q, V) := by
  obtain ⟨F, h1, -, h2⟩ := follows_persist_strict hF h0
  refine h1.congr_of_eventuallyEq ?_
  filter_upwards [h2] with z hz
  obtain ⟨-, s', l', h3, h4, h5, h6⟩ := hz
  rw [← h6, ← h5, ← h3]
  exact (letr_endMap_follows l' z.1 z.2 s' h4).1

/-- Nearby states follow the same contacts over the same total time. -/
theorem letr_eventually_follows {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) (h0 : M.UStrict q) :
    ∀ᶠ z : Conf ι ν × Conf ι ν in 𝓝 (q, V), M.UStrict z.1 ∧ ∃ s' l',
      l'.map Prod.fst = l.map Prod.fst ∧ Follows z.1 z.2 s' l' ∧
      totalTime s' l' = totalTime s l := by
  obtain ⟨F, -, -, h2⟩ := follows_persist_strict hF h0
  filter_upwards [h2] with z hz
  obtain ⟨g, s', l', h3, h4, h5, -⟩ := hz
  exact ⟨g, s', l', h3, h4, h5⟩

theorem letr_ustrict_isOpen : IsOpen {q : Conf ι ν | M.UStrict q} := by
  have h := isOpen_avoid (M := M) ∅
  simpa [UStrict] using h

/-- The last flight can be changed a little. -/
theorem letr_eventually_longer (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    ∀ᶠ t : ℝ in 𝓝 0, ∃ s' l', l'.map Prod.fst = l.map Prod.fst ∧ Follows q V s' l' ∧
      totalTime s' l' = totalTime s l + t ∧
      endState q V s' l' = ((endState q V s l).1 + t • (endState q V s l).2, (endState q V s l).2) ∧
      (l ≠ [] → s' = s) := by
  induction l with
  | nil =>
    rintro q V s ⟨hs, h1⟩
    have hc : Continuous fun t : ℝ => q + (s + t) • V := by fun_prop
    have h2 : ∀ᶠ t : ℝ in 𝓝 0, M.UStrict (q + (s + t) • V) :=
      hc.continuousAt.eventually (letr_ustrict_isOpen.mem_nhds (by simpa using h1 s ⟨hs, le_rfl⟩))
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hε hs)] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff, abs_lt, abs_lt] at ht
    refine ⟨s + t, [], rfl, ⟨by linarith [ht.2.1], fun u hu => ?_⟩, by simp [totalTime], ?_,
      fun h => absurd rfl h⟩
    · rcases le_or_gt u s with h | h
      · exact h1 u ⟨hu.1, h⟩
      · have := h3 (y := u - s) (by
          rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [hu.2, ht.1.2])
        simpa using this
    · simp only [endState]
      refine Prod.ext ?_ rfl
      simp only; module
  | cons a l ih =>
    rintro q V s ⟨hs, h1, h2, h3, h4⟩
    filter_upwards [ih _ _ _ h4] with t ht
    obtain ⟨s', l', g1, g2, g3, g4, -⟩ := ht
    refine ⟨s, (a.1, s') :: l', by simp [g1], ⟨hs, h1, h2, h3, g2⟩, ?_, g4, fun _ => rfl⟩
    rw [totalTime_cons, totalTime_cons, g3]; ring

/-- The start can be moved a little along the first flight, by an amount that does not depend on the
word. -/
theorem letr_exists_moved {q : Conf ι ν} (V : Conf ι ν) (h0 : M.UStrict q) : ∃ ε > 0, ∀ t : ℝ, |t| < ε →
    ∀ (s : ℝ) (l : List (M.Contact × ℝ)), Follows q V s l → t < s →
      Follows (q + t • V) V (s - t) l ∧ endState (q + t • V) V (s - t) l = endState q V s l := by
  have hc : Continuous fun t : ℝ => q + t • V := by fun_prop
  have h2 : ∀ᶠ t : ℝ in 𝓝 0, M.UStrict (q + t • V) :=
    hc.continuousAt.eventually (letr_ustrict_isOpen.mem_nhds (by simpa using h0))
  obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h2
  refine ⟨ε, hε, fun t ht s l hF hts => ?_⟩
  rw [abs_lt] at ht
  have e1 : q + t • V + (s - t) • V = q + s • V := by module
  have e2 : ∀ u : ℝ, q + t • V + u • V = q + (t + u) • V := fun u => by module
  have h4 : ∀ u : ℝ, 0 < u → t + u ≤ 0 → M.UStrict (q + (t + u) • V) := fun u hu hu' =>
    h3 (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1])
  cases l with
  | nil =>
    refine ⟨⟨by linarith, fun u hu => ?_⟩, by rw [endState, endState, e1]⟩
    rw [e2]
    rcases le_or_gt (t + u) 0 with h | h
    · exact h4 u hu.1 h
    · exact hF.2 _ ⟨h, by linarith [hu.2]⟩
  | cons a l =>
    obtain ⟨-, g1, g2, g3, g4⟩ := hF
    refine ⟨⟨by linarith, fun u hu => ?_, ?_, ?_, ?_⟩, by rw [endState, endState, e1]⟩
    · rw [e2]
      rcases le_or_gt (t + u) 0 with h | h
      · exact h4 u hu.1 h
      · exact g1 _ ⟨h, by linarith [hu.2]⟩
    all_goals rwa [e1]

/-- The flow direction commutes with the end state for a fixed total time. -/
theorem letr_endMap_flow {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    (h0 : M.UStrict q) : ∀ᶠ t : ℝ in 𝓝 0,
      letrEndMap (l.map Prod.fst) ((q + t • V, V), totalTime s l) =
        ((endState q V s l).1 + t • (endState q V s l).2, (endState q V s l).2) := by
  obtain ⟨ε, hε, h1⟩ := letr_exists_moved V h0
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (lt_min hε hF.pos), letr_eventually_longer l q V s hF]
    with t ht h2
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, lt_min_iff] at ht
  obtain ⟨s', l', g1, g2, g3, g4, g5⟩ := h2
  have hts : t < s' := by
    rcases eq_or_ne l [] with rfl | hl
    · have h3 : l' = [] := by simpa using g1
      subst h3
      rw [stab_totalTime_nil, stab_totalTime_nil] at g3
      linarith [hF.pos]
    · rw [g5 hl]; exact (le_abs_self t).trans_lt ht.2
  obtain ⟨k1, k2⟩ := h1 t ht.1 s' l' g2 hts
  have h5 : totalTime (s' - t) l' = totalTime s l := by
    have : totalTime (s' - t) l' = totalTime s' l' - t := by simp only [totalTime]; ring
    rw [this, g3]; ring
  have h6 := (letr_endMap_follows l' _ _ _ k1).1
  rw [g1, h5, k2, g4] at h6
  exact h6

/-- The change of the speed along a segment: the variation `(0, V)` becomes `(τ V', V')`. -/
theorem letr_tangentMap_speed (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s x : ℝ),
    Follows q V s l → tangentMap q V s l (x • V, V) =
      ((x + totalTime s l) • (endState q V s l).2, (endState q V s l).2) := by
  induction l with
  | nil =>
    intro q V s x _
    rw [tangentMap_nil, freeMap_apply, stab_totalTime_nil, ← add_smul]; rfl
  | cons a l ih =>
    rintro q V s x ⟨-, -, -, h1, h2⟩
    have h3 : a.1.kick (q + s • V) V (x • V + s • V) = 0 := by
      rw [← add_smul, map_smul, Phys.kick_flow _ _ _ h1.ne, smul_zero]
    have h4 : a.1.out (q + s • V) (x • V + s • V) = (x + s) • a.1.out (q + s • V) V := by
      rw [← add_smul]; exact map_smul _ _ _
    rw [tangentMap_cons, h3, h4, add_zero, ih _ _ _ _ h2, totalTime_cons, add_assoc]; rfl

/-- The conormal `(z, w)` is carried to `(b, -a)`, where `(a, b)` is the image of `(-w, z)` under the
tangent map: this is the transposed inverse, because the tangent map is symplectic. -/
theorem letr_exists_conormal {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    {n : Conf ι ν × Conf ι ν} (hn : n ≠ 0) (h1 : n.1 ∈ M.velSpace) (h2 : n.2 ∈ M.velSpace)
    (h3 : M.massInner n.1 V = 0) (h4 : M.massInner n.2 V = 0) :
    ∃ m : Conf ι ν × Conf ι ν, m ≠ 0 ∧ m.1 ∈ M.velSpace ∧ m.2 ∈ M.velSpace ∧
      M.massInner m.1 (endState q V s l).2 = 0 ∧ M.massInner m.2 (endState q V s l).2 = 0 ∧
      ∀ ξ : Conf ι ν × Conf ι ν, M.massInner m.1 (tangentMap q V s l ξ).1 +
        M.massInner m.2 (tangentMap q V s l ξ).2 = M.massInner n.1 ξ.1 + M.massInner n.2 ξ.2 := by
  have key : ∀ ξ : Conf ι ν × Conf ι ν,
      M.massInner (tangentMap q V s l (-n.2, n.1)).2 (tangentMap q V s l ξ).1 +
        M.massInner (-(tangentMap q V s l (-n.2, n.1)).1) (tangentMap q V s l ξ).2 =
      M.massInner n.1 ξ.1 + M.massInner n.2 ξ.2 := by
    intro ξ
    have h := tangentMap_symplectic l q V s hF ξ (-n.2, n.1)
    simp only [stab_neg_right] at h
    rw [stab_neg_left, mInner_comm (tangentMap q V s l (-n.2, n.1)).2,
      mInner_comm (tangentMap q V s l (-n.2, n.1)).1, mInner_comm n.1, mInner_comm n.2]
    linarith
  obtain ⟨m1, m2⟩ := tangentMap_mem l q V s (-n.2, n.1) (neg_mem h2) h1
  have k1 : M.massInner (tangentMap q V s l (-n.2, n.1)).2 (endState q V s l).2 = 0 := by
    have h := key (V, 0)
    rw [tangentMap_flow l q V s hF, h3] at h
    simpa using h
  refine ⟨((tangentMap q V s l (-n.2, n.1)).2, -(tangentMap q V s l (-n.2, n.1)).1), fun h => ?_,
    m2, neg_mem m1, k1, ?_, key⟩
  · obtain ⟨e1, e2⟩ := Prod.ext_iff.1 h
    have h5 := key n
    simp only at e1 e2
    rw [e1, e2] at h5
    simp only [Prod.fst_zero, Prod.snd_zero, mInner_zero_left, add_zero] at h5
    have h6 := mInner_self_nonneg (M := M) n.1
    have h7 := mInner_self_nonneg (M := M) n.2
    exact hn (Prod.ext (mInner_self_eq_zero.1 (by linarith)) (mInner_self_eq_zero.1 (by linarith)))
  · have h := key ((0 : ℝ) • V, V)
    rw [letr_tangentMap_speed l q V s 0 hF, h4, zero_smul, mInner_zero_right] at h
    simp only [mInner_smul_right, k1, mul_zero, zero_add, add_zero] at h
    exact h

theorem letr_tangentMap_snd_mem (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ)
    (ξ : Conf ι ν × Conf ι ν), ξ.2 ∈ M.velSpace → (tangentMap q V s l ξ).2 ∈ M.velSpace := by
  induction l with
  | nil => intro q V s ξ h; exact h
  | cons a l ih =>
    rintro q V s ⟨p, w⟩ h
    rw [tangentMap_cons]
    exact ih _ _ _ _ (add_mem (out_mem _ _ h) (kick_mem _ _ _ _))

/-- The end state of a word for a fixed total time, as a map of the lifted states: near every state
that follows the contacts it is an analytic local diffeomorphism, and it commutes with the flow
direction. -/
theorem letr_exists_transportMap (cs : List M.Contact) (τ : ℝ) : ∃ Φ : M.LState → M.LState,
    ∀ (x : M.LState) (s : ℝ) (l : List (M.Contact × ℝ)), M.UStrict x.1 → l.map Prod.fst = cs →
      Follows x.1 x.2.1 s l → totalTime s l = τ →
      ((Φ x).1, (Φ x).2.1) = endState x.1 x.2.1 s l ∧ ContDiffAt ℝ ω Φ x ∧
      (∃ f : M.LState ≃L[ℝ] M.LState, HasFDerivAt Φ (f : M.LState →L[ℝ] M.LState) x ∧
        ∀ ξ : M.LState, ((f ξ).1, (f ξ).2.1) = tangentMap x.1 x.2.1 s l (ξ.1, ξ.2.1)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, Φ (x.1 + t • x.2.1, x.2) = ((Φ x).1 + t • (Φ x).2.1, (Φ x).2) := by
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective M.velSpace.subtype
    M.velSpace.ker_subtype
  have hP1 : ∀ v : M.velSpace, P v.1 = v := fun v => LinearMap.congr_fun hP v
  have hP2 : ∀ w ∈ M.velSpace, (P w).1 = w := fun w hw => congrArg Subtype.val (hP1 ⟨w, hw⟩)
  -- the inclusion of the lifted states and a linear retraction
  let j : M.LState →L[ℝ] Conf ι ν × Conf ι ν :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      (M.velSpace.subtypeL.comp (ContinuousLinearMap.snd ℝ (Conf ι ν) M.velSpace))
  let g : Conf ι ν × Conf ι ν →L[ℝ] M.LState :=
    (ContinuousLinearMap.fst ℝ _ _).prod
      ((LinearMap.toContinuousLinearMap P).comp (ContinuousLinearMap.snd ℝ _ _))
  have hj : ∀ x : M.LState, j x = (x.1, x.2.1) := fun x => rfl
  have hg : ∀ z : Conf ι ν × Conf ι ν, z.2 ∈ M.velSpace → ((g z).1, (g z).2.1) = z := fun z hz =>
    Prod.ext rfl (hP2 _ hz)
  have hg' : ∀ z z' : Conf ι ν × Conf ι ν, z.2 ∈ M.velSpace → z = z' →
      ((g z).1, (g z).2.1) = z' := fun z z' h h' => (hg z h).trans h'
  refine ⟨fun x => g (letrEndMap cs (j x, τ)), ?_⟩
  rintro x s l h0 rfl hF rfl
  obtain ⟨h1, h2⟩ := letr_endMap_follows l _ _ _ hF
  have hmem : (endState x.1 x.2.1 s l).2 ∈ M.velSpace := by
    rw [← h1]; exact letr_endMap_mem _ _ x.2.2
  have hend : ((g (letrEndMap (l.map Prod.fst) (j x, totalTime s l))).1,
      (g (letrEndMap (l.map Prod.fst) (j x, totalTime s l))).2.1) = endState x.1 x.2.1 s l :=
    hg' _ _ (letr_endMap_mem _ _ x.2.2) h1
  refine ⟨hend, ?_, ?_, ?_⟩
  · have h3 : ContDiffAt ℝ ω (fun x : M.LState => (j x, totalTime s l)) x :=
      j.contDiff.contDiffAt.prodMk contDiffAt_const
    exact g.contDiff.contDiffAt.comp x
      (ContDiffAt.comp (g := letrEndMap (l.map Prod.fst)) x h2 h3)
  · set A := tangentMap x.1 x.2.1 s l with hA
    let D : M.LState →L[ℝ] M.LState := g.comp ((LinearMap.toContinuousLinearMap A).comp j)
    have hD : ∀ ξ : M.LState, ((D ξ).1, (D ξ).2.1) = A (ξ.1, ξ.2.1) := fun ξ =>
      hg _ (letr_tangentMap_snd_mem l _ _ _ _ ξ.2.2)
    have hinj : Function.Injective (D : M.LState →ₗ[ℝ] M.LState) := by
      intro ξ η h
      have h3 : D ξ = D η := h
      have h4 : A (ξ.1, ξ.2.1) = A (η.1, η.2.1) := by rw [← hD, ← hD, h3]
      have h5 := tangentMap_injective hF h4
      exact Prod.ext (Prod.ext_iff.1 h5).1 (Subtype.ext (Prod.ext_iff.1 h5).2)
    let f :=
      (LinearEquiv.ofInjectiveEndo (D : M.LState →ₗ[ℝ] M.LState) hinj).toContinuousLinearEquiv
    have hf : ∀ ξ, f ξ = D ξ := fun ξ => rfl
    refine ⟨f, ?_, fun ξ => by rw [hf]; exact hD ξ⟩
    have h3 : HasFDerivAt (fun x : M.LState => g (letrEndMap (l.map Prod.fst) (j x, totalTime s l))) D
        x := by
      have h4 := letr_hasFDerivAt_endMap hF h0
      exact (g.hasFDerivAt.comp x (HasFDerivAt.comp (g := fun z : Conf ι ν × Conf ι ν =>
        letrEndMap (l.map Prod.fst) (z, totalTime s l)) x h4 j.hasFDerivAt))
    exact h3.congr_fderiv (ContinuousLinearMap.ext fun ξ => (hf ξ).symm)
  · filter_upwards [letr_endMap_flow hF h0] with t ht
    have h3 : letrEndMap (l.map Prod.fst) (j (x.1 + t • x.2.1, x.2), totalTime s l) =
        ((endState x.1 x.2.1 s l).1 + t • (endState x.1 x.2.1 s l).2,
          (endState x.1 x.2.1 s l).2) := ht
    have h4 := hg' _ _ (by rw [h3]; exact hmem) h3
    rw [← hend] at h4
    exact Prod.ext (Prod.ext_iff.1 h4).1 (Subtype.ext (Prod.ext_iff.1 h4).2)

/-! ### The local diffeomorphism of a word -/

/-- The local homeomorphism `e` carries every state of the open set `U` to its end state after a
regular segment of the total time `τ`; its derivative is the tangent map, and it commutes with the
flow direction. -/
@[expose] def LetrChart (τ : ℝ) (e : OpenPartialHomeomorph M.LState M.LState) (U : Set M.LState) :
    Prop :=
  IsOpen U ∧ U ⊆ M.interiorStates ∧ U ⊆ e.source ∧
    ∀ x ∈ U, ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2.1 s l ∧ totalTime s l = τ ∧
      ((e x).1, (e x).2.1) = endState x.1 x.2.1 s l ∧ ContDiffAt ℝ ω e x ∧
      (∃ f : M.LState ≃L[ℝ] M.LState, HasFDerivAt e (f : M.LState →L[ℝ] M.LState) x ∧
        ∀ ξ : M.LState, ((f ξ).1, (f ξ).2.1) = tangentMap x.1 x.2.1 s l (ξ.1, ξ.2.1)) ∧
      ∀ᶠ t : ℝ in 𝓝 0, e (x.1 + t • x.2.1, x.2) = ((e x).1 + t • (e x).2.1, (e x).2)

theorem letr_exists_chart {x₀ : M.LState} (hi : x₀ ∈ M.interiorStates) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x₀.1 x₀.2.1 s l) {V : Set M.LState} (hV : V ∈ 𝓝 x₀) :
    ∃ (e : OpenPartialHomeomorph M.LState M.LState) (U : Set M.LState),
      LetrChart (totalTime s l) e U ∧ x₀ ∈ U ∧ U ⊆ V := by
  obtain ⟨Φ, hΦ⟩ := letr_exists_transportMap (l.map Prod.fst) (totalTime s l)
  obtain ⟨-, a2, ⟨f₀, a3, -⟩, -⟩ := hΦ x₀ s l hi.1 rfl hF rfl
  set e := a2.toOpenPartialHomeomorph Φ a3 (by simp) with he
  have hx₀e : x₀ ∈ e.source := a2.mem_toOpenPartialHomeomorph_source a3 (by simp)
  have hj : Continuous fun x : M.LState => ((x.1, x.2.1) : Conf ι ν × Conf ι ν) := by fun_prop
  have h1 : ∀ᶠ x : M.LState in 𝓝 x₀, M.UStrict x.1 ∧ ∃ s' l',
      l'.map Prod.fst = l.map Prod.fst ∧ Follows x.1 x.2.1 s' l' ∧
      totalTime s' l' = totalTime s l :=
    hj.continuousAt.eventually (letr_eventually_follows hF hi.1)
  obtain ⟨U, hU, hUo, hxU⟩ := mem_nhds_iff.1 (inter_mem (inter_mem (inter_mem hV
    (Comp.comp_isOpen_interiorStates.mem_nhds hi)) (e.open_source.mem_nhds hx₀e)) h1)
  refine ⟨e, U, ⟨hUo, fun x h => (hU h).1.1.2, fun x h => (hU h).1.2, fun x h => ?_⟩, hxU,
    fun x h => (hU h).1.1.1⟩
  obtain ⟨h2, s', l', g1, g2, g3⟩ := (hU h).2
  exact ⟨s', l', g2, g3, hΦ x s' l' h2 g1 g2 g3⟩

section Chart

variable {τ : ℝ} {e : OpenPartialHomeomorph M.LState M.LState} {U : Set M.LState}

/-- The value of the local diffeomorphism at a state with a given segment. -/
theorem LetrChart.letr_eq (h : LetrChart τ e U) {x x' : M.LState} (hx : x ∈ U) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2.1 s l) (hs : totalTime s l = τ)
    (hx' : (x'.1, x'.2.1) = endState x.1 x.2.1 s l) : e x = x' := by
  obtain ⟨s', l', g1, g2, g3, -⟩ := h.2.2.2 x hx
  obtain ⟨rfl, rfl⟩ := Follows.stab_unique l' _ _ s' s l g1 hF (g2.trans hs.symm)
  have h1 := g3.trans hx'.symm
  exact Prod.ext (Prod.ext_iff.1 h1).1 (Subtype.ext (Prod.ext_iff.1 h1).2)

theorem LetrChart.letr_mem (h : LetrChart τ e U) {x : M.LState} (hx : x ∈ U) :
    e x ∈ M.interiorStates := by
  obtain ⟨s', l', g1, -, g3, -⟩ := h.2.2.2 x hx
  refine ⟨?_, fun h2 => ?_⟩
  · have := Follows.stab_strict_end l' _ _ _ g1
    rw [← g3] at this; exact this
  · have h3 := letr_endState_massInner l' _ _ _ g1
    rw [← g3] at h3
    simp only [h2, Submodule.coe_zero, mInner_zero_left] at h3
    exact (h.2.1 hx).2 (Subtype.ext (mInner_self_eq_zero.1 h3.symm))

theorem LetrChart.letr_isOpen_image (h : LetrChart τ e U) : IsOpen (e '' U) :=
  e.isOpen_image_of_subset_source h.1 h.2.2.1

/-- Almost every state of the domain belongs to the lift of an invariant set at the same time as its
image. -/
theorem LetrChart.letr_ae (h : LetrChart τ e U) (hτ : τ ≠ 0) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {E : Set M.UPhase}
    (hE : IsInvariant T E) : ∀ᵐ x ∂(Measure.addHaar : Measure M.LState), x ∈ U →
      (M.toPhase (e x) ∈ E ↔ M.toPhase x ∈ E) := by
  filter_upwards [letr_ae_follows hT hν hN hE hτ] with x h1 hx
  obtain ⟨s', l', g1, g2, g3, -⟩ := h.2.2.2 x hx
  exact h1 (h.2.1 hx) (e x) s' l' g1 g2 g3.symm

theorem LetrChart.letr_image_null (h : LetrChart τ e U) (hτ : τ ≠ 0) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {E : Set M.UPhase}
    (hE : IsInvariant T E) {S : Set M.LState} (hS : S ⊆ U)
    (h0 : (Measure.addHaar : Measure M.LState) (S ∩ M.toPhase ⁻¹' E) = 0) :
    (Measure.addHaar : Measure M.LState) ((e '' S) ∩ M.toPhase ⁻¹' E) = 0 := by
  have k1 := ae_iff.1 (h.letr_ae hτ hT hν hN hE)
  have k2 : (Measure.addHaar : Measure M.LState) (S ∩ {x | M.toPhase (e x) ∈ E}) = 0 := by
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h0 k1)
    by_cases k3 : M.toPhase x ∈ E
    · exact Or.inl ⟨hx.1, k3⟩
    · exact Or.inr fun k4 => k3 ((k4 (hS hx.1)).1 hx.2)
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ (f := e) ?_ k2)
  · rintro _ ⟨⟨x, hx, rfl⟩, h1⟩
    exact ⟨x, ⟨hx, h1⟩, rfl⟩
  · intro x hx
    obtain ⟨-, -, -, -, -, -, ⟨f, b3, -⟩, -⟩ := h.2.2.2 x (hS hx.1)
    exact b3.differentiableAt.differentiableWithinAt

theorem LetrChart.letr_preimage_null (h : LetrChart τ e U) (hτ : τ ≠ 0)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {E : Set M.UPhase} (hE : IsInvariant T E) {S : Set M.LState}
    (h0 : (Measure.addHaar : Measure M.LState) (S ∩ M.toPhase ⁻¹' E) = 0) :
    (Measure.addHaar : Measure M.LState) ((U ∩ e ⁻¹' S) ∩ M.toPhase ⁻¹' E) = 0 := by
  have k1 := ae_iff.1 (h.letr_ae hτ hT hν hN hE)
  have k2 : (Measure.addHaar : Measure M.LState) (e.symm '' ((S ∩ M.toPhase ⁻¹' E) ∩ e '' U)) = 0 := by
    refine addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ ?_
      (measure_mono_null inter_subset_left h0)
    rintro _ ⟨-, x, hx, rfl⟩
    obtain ⟨-, -, -, -, -, -, ⟨f, b3, -⟩, -⟩ := h.2.2.2 x hx
    have hxs := h.2.2.1 hx
    rw [← e.left_inv hxs] at b3
    have b4 := e.hasFDerivAt_symm (e.map_source hxs) b3
    exact b4.differentiableAt.differentiableWithinAt
  refine measure_mono_null (fun x hx => ?_) (measure_union_null k2 k1)
  by_cases k3 : M.toPhase (e x) ∈ E
  · exact Or.inl ⟨e x, ⟨⟨hx.1.2, k3⟩, x, hx.1.1, rfl⟩, e.left_inv (h.2.2.1 hx.1.1)⟩
  · exact Or.inr fun k4 => k3 ((k4 hx.1.1).2 hx.2)

theorem letr_isInvariant_compl {T : ℝ → M.UPhase → M.UPhase} {E : Set M.UPhase}
    (hE : IsInvariant T E) : IsInvariant T Eᶜ := ⟨hE.1.compl, fun t => (hE.2 t).compl⟩

theorem LetrChart.letr_image_one (h : LetrChart τ e U) (hτ : τ ≠ 0) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {S : Set M.LState}
    (hS : S ⊆ U) (h0 : OneComponent T S) : OneComponent T (e '' S) := fun E hE =>
  (h0 E hE).imp (h.letr_image_null hτ hT hν hN hE hS)
    (h.letr_image_null hτ hT hν hN (letr_isInvariant_compl hE) hS)

theorem LetrChart.letr_preimage_one (h : LetrChart τ e U) (hτ : τ ≠ 0)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {S : Set M.LState} (h0 : OneComponent T S) :
    OneComponent T (U ∩ e ⁻¹' S) := fun E hE =>
  (h0 E hE).imp (h.letr_preimage_null hτ hT hν hN hE)
    (h.letr_preimage_null hτ hT hν hN (letr_isInvariant_compl hE))

end Chart

/-! ### Local ergodicity along a word and near a wall -/

/-- Local ergodicity is carried along regular segments in both directions. -/
theorem locallyErgodic_transport (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) {x x' : M.LState}
    (hx : x ∈ M.interiorStates) {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2.1 s l)
    (h : (x'.1, x'.2.1) = endState x.1 x.2.1 s l) : LocallyErgodic T x ↔ LocallyErgodic T x' := by
  have hτ := hF.totalTime_pos.ne'
  constructor
  · rintro ⟨O, hO, hxO, -, hc⟩
    obtain ⟨e, U, he, hxU, hUO⟩ := letr_exists_chart hx hF (hO.mem_nhds hxO)
    refine ⟨e '' U, he.letr_isOpen_image, ⟨x, hxU, he.letr_eq hxU hF rfl h⟩, ?_,
      he.letr_image_one hτ hT hν hN Subset.rfl (Comp.comp_mono hc hUO)⟩
    rintro _ ⟨y, hy, rfl⟩
    exact he.letr_mem hy
  · rintro ⟨O, hO, hxO, -, hc⟩
    obtain ⟨e, U, he, hxU, -⟩ := letr_exists_chart hx hF univ_mem
    refine ⟨U ∩ e ⁻¹' O, (e.continuousOn.mono he.2.2.1).isOpen_inter_preimage he.1 hO, ⟨hxU, ?_⟩,
      fun y hy => he.2.1 hy.1, he.letr_preimage_one hτ hT hν hN hc⟩
    rw [mem_preimage, he.letr_eq hxU hF rfl h]
    exact hxO

/-- There is no wall through a locally ergodic state. -/
theorem letr_not_wall {T : ℝ → M.UPhase → M.UPhase} {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {x : M.LState} (hx : x ∈ W)
    (h0 : φ x = 0) (hl : LocallyErgodic T x) : False := by
  obtain ⟨O, hO, hxO, -, hone⟩ := hl
  obtain ⟨E, hE, hp, hm⟩ := hw.separates
  obtain ⟨hn, hn1, hn2, -, -, hd⟩ := hw.conormal x hx h0
  have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ x := hw.smooth.contDiffAt (hw.isOpen.mem_nhds hx)
  have hdiff : DifferentiableAt ℝ φ x := hcd.differentiableAt (by simp)
  have hcont : ContinuousOn φ W := hw.smooth.continuousOn
  set ξ : M.LState := ((n x).1, ⟨(n x).2, hn2⟩) with hξ
  have hpos : 0 < fderiv ℝ φ x ξ := by
    rw [hd]
    rcases ne_or_eq (n x).1 0 with h1 | h1
    · exact add_pos_of_pos_of_nonneg (mInner_self_pos h1) (mInner_self_nonneg _)
    · refine add_pos_of_nonneg_of_pos (mInner_self_nonneg _) (mInner_self_pos fun h2 => hn ?_)
      exact Prod.ext h1 h2
  -- the function takes both signs near the state
  have hline : HasDerivAt (fun t : ℝ => φ (x + t • ξ)) (fderiv ℝ φ x ξ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • ξ) ξ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x
    have h2 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • ξ) := by
      simpa using hdiff.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, x + t • ξ ∈ O ∩ W := by
    have h1 : Continuous fun t : ℝ => x + t • ξ := by fun_prop
    refine h1.continuousAt.eventually ((hO.inter hw.isOpen).mem_nhds ?_)
    simpa using ⟨hxO, hx⟩
  have hslope := hline.tendsto_slope_zero
  have hs : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < t⁻¹ • (φ (x + t • ξ)) ∧ x + t • ξ ∈ O ∩ W := by
    refine ((hslope.eventually (lt_mem_nhds hpos)).mono fun t ht => ?_).and
      (hnear.filter_mono nhdsWithin_le_nhds)
    simpa [h0] using ht
  have hplus : (O ∩ (W ∩ {y | 0 < φ y})).Nonempty := by
    have h0' : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t ht => ne_of_gt (mem_Ioi.1 ht)
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ :=
      ((hs.filter_mono (nhdsWithin_mono (0 : ℝ) h0')).and self_mem_nhdsWithin).exists
    refine ⟨_, h2.1, h2.2, ?_⟩
    have h4 : (0 : ℝ) < t⁻¹ := inv_pos.2 h3
    exact (mul_pos_iff_of_pos_left h4).1 h1
  have hminus : (O ∩ (W ∩ {y | φ y < 0})).Nonempty := by
    have h0' : Iio (0 : ℝ) ⊆ {0}ᶜ := fun t ht => ne_of_lt (mem_Iio.1 ht)
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ :=
      ((hs.filter_mono (nhdsWithin_mono (0 : ℝ) h0')).and self_mem_nhdsWithin).exists
    refine ⟨_, h2.1, h2.2, ?_⟩
    have h4 : t⁻¹ < 0 := inv_lt_zero.2 h3
    exact not_le.1 fun h5 => absurd h1 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h4.le h5))
  have hop : IsOpen (O ∩ (W ∩ {y | 0 < φ y})) :=
    hO.inter (hcont.isOpen_inter_preimage hw.isOpen isOpen_Ioi)
  have hom : IsOpen (O ∩ (W ∩ {y | φ y < 0})) :=
    hO.inter (hcont.isOpen_inter_preimage hw.isOpen isOpen_Iio)
  rcases hone E hE with h1 | h1
  · refine hop.measure_ne_zero (Measure.addHaar : Measure M.LState) hplus ?_
    refine measure_mono_null (fun y hy => ?_) (measure_union_null h1 hp)
    by_cases hy1 : y ∈ M.toPhase ⁻¹' E
    · exact Or.inl ⟨hy.1, hy1⟩
    · exact Or.inr ⟨hy.2, hy1⟩
  · refine hom.measure_ne_zero (Measure.addHaar : Measure M.LState) hminus ?_
    refine measure_mono_null (fun y hy => ?_) (measure_union_null h1 hm)
    by_cases hy1 : y ∈ M.toPhase ⁻¹' E
    · exact Or.inr ⟨hy.2, hy1⟩
    · exact Or.inl ⟨hy.1, hy1⟩

/-- In the domain of a wall exactly the points of the wall are not locally ergodic. -/
theorem IsWall.locallyErgodic_iff {T : ℝ → M.UPhase → M.UPhase} {W : Set M.LState}
    {φ : M.LState → ℝ} {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {x : M.LState}
    (hx : x ∈ W) : LocallyErgodic T x ↔ φ x ≠ 0 := by
  refine ⟨fun h h0 => letr_not_wall hw hx h0 h, fun h => ?_⟩
  have hc : ContinuousOn φ W := hw.smooth.continuousOn
  rcases lt_or_gt_of_ne h with h | h
  · exact ⟨W ∩ {x | φ x < 0}, hc.isOpen_inter_preimage hw.isOpen isOpen_Iio, ⟨hx, h⟩,
      fun y hy => hw.subset hy.1, hw.negative_side⟩
  · exact ⟨W ∩ {x | 0 < φ x}, hc.isOpen_inter_preimage hw.isOpen isOpen_Ioi, ⟨hx, h⟩,
      fun y hy => hw.subset hy.1, hw.positive_side⟩

/-! ### Transport of walls -/

/-- A wall is carried to a wall by a regular segment of the flow; the function of the new wall is the
old one, composed with the inverse of the flow. -/
theorem IsWall.transport_strong {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {x₀ : M.LState} (hx : x₀ ∈ W)
    (h0 : φ x₀ = 0) {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows x₀.1 x₀.2.1 s l) :
    ∃ W' φ' n', IsWall T W' φ' n' ∧ ∃ x' ∈ W', φ' x' = 0 ∧
      (x'.1, x'.2.1) = endState x₀.1 x₀.2.1 s l ∧
      (∀ ξ : Conf ι ν × Conf ι ν, ξ.1 ∈ M.velSpace → ξ.2 ∈ M.velSpace →
        M.massInner (n' x').1 (tangentMap x₀.1 x₀.2.1 s l ξ).1 +
          M.massInner (n' x').2 (tangentMap x₀.1 x₀.2.1 s l ξ).2 =
        M.massInner (n x₀).1 ξ.1 + M.massInner (n x₀).2 ξ.2) ∧
      ∀ O ∈ 𝓝 x₀, ∀ᶠ y in 𝓝 x', ∃ x ∈ O, φ x = φ' y ∧ ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)),
        Follows x.1 x.2.1 s' l' ∧ totalTime s' l' = totalTime s l ∧
        endState x.1 x.2.1 s' l' = (y.1, y.2.1) := by
  have hτ := hF.totalTime_pos.ne'
  obtain ⟨e, U, he, hxU, hUW⟩ := letr_exists_chart (hw.subset hx) hF (hw.isOpen.mem_nhds hx)
  have hUs := he.2.2.1
  have hl : ∀ x ∈ U, e.symm (e x) = x := fun x h => e.left_inv (hUs h)
  have hW'o : IsOpen (e '' U) := he.letr_isOpen_image
  -- the conormals
  have hcon : ∀ x ∈ U, φ x = 0 → ∃ m : Conf ι ν × Conf ι ν,
      (m ≠ 0 ∧ m.1 ∈ M.velSpace ∧ m.2 ∈ M.velSpace ∧ M.massInner m.1 (e x).2.1 = 0 ∧
        M.massInner m.2 (e x).2.1 = 0 ∧ ∀ ξ : M.LState,
          fderiv ℝ (fun x' => φ (e.symm x')) (e x) ξ =
            M.massInner m.1 ξ.1 + M.massInner m.2 ξ.2.1) ∧
      ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2.1 s' l' →
        totalTime s' l' = totalTime s l →
        ∀ ξ : Conf ι ν × Conf ι ν,
          M.massInner m.1 (tangentMap x.1 x.2.1 s' l' ξ).1 +
            M.massInner m.2 (tangentMap x.1 x.2.1 s' l' ξ).2 =
          M.massInner (n x).1 ξ.1 + M.massInner (n x).2 ξ.2 := by
    intro x h hz
    obtain ⟨s', l', g2, g3, b1, b2, ⟨f, b3, b4⟩, -⟩ := he.2.2.2 x h
    obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hw.conormal _ (hUW h) hz
    obtain ⟨m, m1, m2, m3, m4, m5, m6⟩ := letr_exists_conormal g2 c1 c2 c3 c4 c5
    rw [← b1] at m4 m5
    refine ⟨m, ⟨m1, m2, m3, m4, m5, fun ξ => ?_⟩, fun s'' l'' g2' g3' => ?_⟩
    · have hd : DifferentiableAt ℝ φ (e.symm (e x)) := by
        rw [hl x h]
        exact (hw.smooth.contDiffAt (hw.isOpen.mem_nhds (hUW h))).differentiableAt (by simp)
      have k0 : HasFDerivAt e (f : M.LState →L[ℝ] M.LState) (e.symm (e x)) := by rwa [hl x h]
      have k1 : HasFDerivAt e.symm (f.symm : M.LState →L[ℝ] M.LState) (e x) :=
        e.hasFDerivAt_symm (e.map_source (hUs h)) k0
      have k2 := (hd.hasFDerivAt.comp (e x) k1).fderiv
      change fderiv ℝ (φ ∘ e.symm) (e x) ξ = _
      rw [k2, hl x h]
      change fderiv ℝ φ x (f.symm ξ) = _
      rw [c6]
      have k3 := m6 ((f.symm ξ).1, (f.symm ξ).2.1)
      rw [← b4, f.apply_symm_apply] at k3
      exact k3.symm
    · obtain ⟨rfl, rfl⟩ := Follows.stab_unique l' _ _ s' s'' l'' g2 g2' (g3.trans g3'.symm)
      exact m6
  choose! m hm using hcon
  have hside : ∀ P : ℝ → Prop, e '' U ∩ {y | P (φ (e.symm y))} ⊆ e '' (U ∩ {x | P (φ x)}) := by
    rintro P _ ⟨⟨x, hxU, rfl⟩, h⟩
    rw [mem_ofPred_eq, hl x hxU] at h
    exact ⟨x, ⟨hxU, h⟩, rfl⟩
  have hone : ∀ P : ℝ → Prop, OneComponent T (W ∩ {x | P (φ x)}) →
      OneComponent T (e '' U ∩ {y | P (φ (e.symm y))}) := fun P h =>
    Comp.comp_mono (he.letr_image_one hτ hT hν hN inter_subset_left
      (Comp.comp_mono h (inter_subset_inter_left _ hUW))) (hside P)
  have hnull : ∀ (P : ℝ → Prop) (E : Set M.UPhase), IsInvariant T E →
      (Measure.addHaar : Measure M.LState) ((W ∩ {x | P (φ x)}) ∩ M.toPhase ⁻¹' E) = 0 →
      (Measure.addHaar : Measure M.LState)
        ((e '' U ∩ {y | P (φ (e.symm y))}) ∩ M.toPhase ⁻¹' E) = 0 := fun P E hE h =>
    measure_mono_null (inter_subset_inter_left _ (hside P))
      (he.letr_image_null hτ hT hν hN hE inter_subset_left
        (measure_mono_null (inter_subset_inter_left _ (inter_subset_inter_left _ hUW)) h))
  refine ⟨e '' U, fun y => φ (e.symm y), fun y => m (e.symm y),
    ⟨hW'o, ?_, ?_, ⟨e x₀, ⟨x₀, hxU, rfl⟩, by simp only [hl x₀ hxU, h0]⟩, ?_, ?_, ?_,
      hone (fun r => 0 < r) hw.positive_side, hone (fun r => r < 0) hw.negative_side⟩,
    e x₀, ⟨x₀, hxU, rfl⟩, by simp only [hl x₀ hxU, h0], ?_, ?_, ?_⟩
  · rintro _ ⟨x, h, rfl⟩
    exact he.letr_mem h
  · rintro _ ⟨x, h, rfl⟩
    obtain ⟨-, -, -, -, -, b2, ⟨f, b3, -⟩, -⟩ := he.2.2.2 x h
    have k0 : HasFDerivAt e (f : M.LState →L[ℝ] M.LState) (e.symm (e x)) := by rwa [hl x h]
    have k1 : ContDiffAt ℝ ω e (e.symm (e x)) := by rwa [hl x h]
    have k2 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) e.symm (e x) :=
      (e.contDiffAt_symm (e.map_source (hUs h)) k0 k1).of_le le_top
    have k3 : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ (e.symm (e x)) := by
      rw [hl x h]; exact hw.smooth.contDiffAt (hw.isOpen.mem_nhds (hUW h))
    exact (ContDiffAt.comp (e x) k3 k2).contDiffWithinAt
  · rintro _ ⟨x, h, rfl⟩ hz
    simp only [hl x h] at hz ⊢
    exact (hm x h hz).1
  · rintro _ ⟨x, h, rfl⟩ hz
    simp only [hl x h] at hz
    obtain ⟨-, -, -, -, -, -, -, b4⟩ := he.2.2.2 x h
    have hc : Continuous fun t : ℝ => ((x.1 + t • x.2.1, x.2) : M.LState) := by fun_prop
    have k1 : ∀ᶠ t : ℝ in 𝓝 0, ((x.1 + t • x.2.1, x.2) : M.LState) ∈ U :=
      hc.continuousAt.eventually (he.1.mem_nhds (by simpa using h))
    filter_upwards [b4, k1, hw.flow_invariant _ (hUW h) hz] with t t1 t2 t3
    rw [← t1, hl _ t2]
    exact t3
  · obtain ⟨E, hE, k1, k2⟩ := hw.separates
    exact ⟨E, hE, hnull (fun r => 0 < r) Eᶜ (letr_isInvariant_compl hE) k1,
      hnull (fun r => r < 0) E hE k2⟩
  · obtain ⟨s', l', g2, g3, b1, -⟩ := he.2.2.2 x₀ hxU
    obtain ⟨rfl, rfl⟩ := Follows.stab_unique l' _ _ s' s l g2 hF g3
    exact b1
  · intro ξ _ _
    simp only [hl x₀ hxU]
    exact (hm x₀ hxU h0).2 s l hF rfl ξ
  · intro O hO
    have h1 : ∀ᶠ y in 𝓝 (e x₀), e.symm y ∈ O := e.tendsto_symm (hUs hxU) hO
    filter_upwards [h1, hW'o.mem_nhds ⟨x₀, hxU, rfl⟩] with y hy hyU
    obtain ⟨x, hxU', rfl⟩ := hyU
    refine ⟨e.symm (e x), hy, rfl, ?_⟩
    rw [hl x hxU']
    obtain ⟨s', l', g2, g3, b1, -⟩ := he.2.2.2 x hxU'
    exact ⟨s', l', g2, g3, b1.symm⟩

/-! ### The growth of the conormal and the return -/

/-- The spatial norm grows at least at the rate of the initial pairing. -/
theorem letr_norm_fst_ge (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ p w : Conf ι ν,
    M.massInner p p + 2 * totalTime s l * M.massInner p w ≤
      M.massInner (tangentMap q V s l (p, w)).1 (tangentMap q V s l (p, w)).1 := by
  have hfree : ∀ (s : ℝ) (p w : Conf ι ν), M.massInner p p + 2 * s * M.massInner p w ≤
      M.massInner (p + s • w) (p + s • w) := by
    intro s p w
    have h1 := mul_nonneg (sq_nonneg s) (mInner_self_nonneg (M := M) w)
    simp only [mInner_add_left, mInner_add_right, mInner_smul_left, mInner_smul_right]
    rw [mInner_comm w p]
    linarith
  induction l with
  | nil =>
    intro q V s hF p w
    rw [stab_totalTime_nil]
    exact hfree s p w
  | cons a l ih =>
    intro q V s hF p w
    obtain ⟨hs, _, h3, h4, h5⟩ := hF
    have h8 := kick_nonneg a.1 (q + s • V) V (p + s • w) h3.1 h4
    have h9 := ih _ _ _ h5 (a.1.out (q + s • V) (p + s • w))
      (a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w))
    rw [← tangentMap_cons, mInner_add_right (a.1.out (q + s • V) (p + s • w)),
      mInner_out _ _ _ _ h3.1, mInner_out _ _ _ _ h3.1] at h9
    have h10 := hfree s p w
    have h11 : M.massInner p w ≤ M.massInner (p + s • w) w := by
      rw [mInner_add_left, mInner_smul_left]
      linarith [mul_nonneg hs.le (mInner_self_nonneg (M := M) w)]
    have h12 := mul_nonneg h5.totalTime_pos.le (by linarith : 0 ≤ M.massInner (p + s • w) w +
      M.massInner (a.1.out (q + s • V) (p + s • w)) (a.1.kick (q + s • V) V (p + s • w)) -
      M.massInner p w)
    rw [totalTime_cons]
    linarith

/-- The second entry of a transported conormal grows at least linearly in time, at the rate `-2 Q`. -/
theorem letr_conormal_growth {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) {n n' : Conf ι ν × Conf ι ν} (hn : n.1 ∈ M.velSpace ∧ n.2 ∈ M.velSpace)
    (hn' : n'.1 ∈ M.velSpace ∧ n'.2 ∈ M.velSpace)
    (h : ∀ ξ : Conf ι ν × Conf ι ν, ξ.1 ∈ M.velSpace → ξ.2 ∈ M.velSpace →
      M.massInner n'.1 (tangentMap q V s l ξ).1 + M.massInner n'.2 (tangentMap q V s l ξ).2 =
        M.massInner n.1 ξ.1 + M.massInner n.2 ξ.2) :
    M.massInner n.2 n.2 - 2 * totalTime s l * M.massInner n.1 n.2 ≤ M.massInner n'.2 n'.2 := by
  obtain ⟨z, w⟩ := n
  obtain ⟨z', w'⟩ := n'
  set η := tangentMap q V s l (w, -z) with hη
  have hηm := tangentMap_mem l q V s (w, -z) hn.2 (M.velSpace.neg_mem hn.1)
  set S : Submodule ℝ (Conf ι ν × Conf ι ν) := M.velSpace.prod M.velSpace
  have hmaps : ∀ ξ ∈ S, tangentMap q V s l ξ ∈ S := fun ξ hξ =>
    tangentMap_mem l q V s ξ hξ.1 hξ.2
  have hsurj := LinearMap.surjective_of_injective (f := (tangentMap q V s l).restrict hmaps)
    (fun a b hab => Subtype.ext (tangentMap_injective hF (congrArg Subtype.val hab)))
  have hw' : w' = η.1 := by
    have hm : w' - η.1 ∈ M.velSpace := M.velSpace.sub_mem hn'.2 hηm.1
    obtain ⟨ξ, hξ⟩ := hsurj ⟨(0, w' - η.1), M.velSpace.zero_mem, hm⟩
    have h1 : tangentMap q V s l ξ = (0, w' - η.1) := congrArg Subtype.val hξ
    have h3 := h ξ ξ.2.1 ξ.2.2
    have h4 := tangentMap_symplectic l q V s hF (w, -z) ξ
    rw [h1] at h3 h4
    simp only [mInner_zero_right, zero_add, sub_zero, stab_neg_left] at h3 h4
    refine sub_eq_zero.1 (mInner_self_eq_zero (M := M).1 ?_)
    rw [mInner_sub_left, h3, h4]
    ring
  have h5 := letr_norm_fst_ge l q V s hF w (-z)
  rw [← hη, ← hw', stab_neg_right, mInner_comm w z] at h5
  simp only
  linarith

/-- Two functions with the same zeros near a common zero have proportional conormals there. -/
theorem letr_proportional {f g : M.LState → ℝ} {f' g' : M.LState →L[ℝ] ℝ} {x : M.LState}
    (hf : HasStrictFDerivAt f f' x) (hg : HasStrictFDerivAt g g' x) (h0 : f x = 0)
    (h : ∀ᶠ y in 𝓝 x, f y = 0 → g y = 0) {m n : Conf ι ν × Conf ι ν}
    (hm2 : m.2 ∈ M.velSpace) (hn2 : n.2 ∈ M.velSpace) (hn : n ≠ 0)
    (hfm : ∀ ξ : M.LState, f' ξ = M.massInner m.1 ξ.1 + M.massInner m.2 ξ.2.1)
    (hgn : ∀ ξ : M.LState, g' ξ = M.massInner n.1 ξ.1 + M.massInner n.2 ξ.2.1) :
    ∃ a b : ℝ, a ≠ 0 ∧ a • m = b • n := by
  have hext : IsLocalExtrOn g {y | f y = f x} x := by
    left
    have h1 : ∀ᶠ y in 𝓝[{y | f y = f x}] x, g y = 0 := by
      filter_upwards [h.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with y h2 h3
      exact h2 (h3.trans h0)
    filter_upwards [h1] with y hy
    rw [hy, h.self_of_nhds h0]
  obtain ⟨a, b, hab, h1⟩ := hext.exists_multipliers_of_hasStrictFDerivAt_1d hf hg
  have h2 : ∀ ξ : M.LState, a * (M.massInner m.1 ξ.1 + M.massInner m.2 ξ.2.1) +
      b * (M.massInner n.1 ξ.1 + M.massInner n.2 ξ.2.1) = 0 := by
    intro ξ
    have h3 := DFunLike.congr_fun h1 ξ
    rw [← hfm, ← hgn]
    exact h3
  have h3 : a • m + b • n = 0 := by
    have h4 : a • m.2 + b • n.2 ∈ M.velSpace :=
      add_mem (M.velSpace.smul_mem a hm2) (M.velSpace.smul_mem b hn2)
    have h5 := h2 (a • m.1 + b • n.1, ⟨a • m.2 + b • n.2, h4⟩)
    have h6 : M.massInner (a • m.1 + b • n.1) (a • m.1 + b • n.1) +
        M.massInner (a • m.2 + b • n.2) (a • m.2 + b • n.2) = 0 := by
      rw [← h5]
      simp only [mInner_add_left, mInner_smul_left]
      ring
    have h7 := mInner_self_nonneg (M := M) (a • m.1 + b • n.1)
    have h8 := mInner_self_nonneg (M := M) (a • m.2 + b • n.2)
    have h9 : a • m.1 + b • n.1 = 0 := mInner_self_eq_zero (M := M).1 (by linarith)
    have h10 : a • m.2 + b • n.2 = 0 := mInner_self_eq_zero (M := M).1 (by linarith)
    exact Prod.ext h9 h10
  refine ⟨a, -b, fun ha => ?_, by rw [neg_smul]; exact eq_neg_of_add_eq_zero_left h3⟩
  rw [ha, zero_smul, zero_add] at h3
  rcases smul_eq_zero.1 h3 with hb | hb
  · exact hab (by rw [ha, hb]; rfl)
  · exact hn hb

/-- When the quadratic form of the conormals of a wall is negative, the conormal grows until the orbit
comes back to the wall, and at the return the rate `-Q(n')/‖w'‖` is large. -/
theorem return_rate {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) {W W' : Set M.LState} {φ φ' : M.LState → ℝ}
    {n n' : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) (hw' : IsWall T W' φ' n') {c₁ : ℝ}
    (hc₁ : 0 < c₁) (hQ : ∀ x ∈ W, φ x = 0 → M.massInner (n x).1 (n x).2 ≤
      -c₁ * (M.massInner (n x).1 (n x).1 + M.massInner (n x).2 (n x).2))
    {x₀ x' : M.LState} (hx : x₀ ∈ W) (h0 : φ x₀ = 0) (hx' : x' ∈ W') (h0' : φ' x' = 0) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x₀.1 x₀.2.1 s l)
    (hend : (x'.1, x'.2.1) = endState x₀.1 x₀.2.1 s l)
    (hn : ∀ ξ : Conf ι ν × Conf ι ν, ξ.1 ∈ M.velSpace → ξ.2 ∈ M.velSpace →
      M.massInner (n' x').1 (tangentMap x₀.1 x₀.2.1 s l ξ).1 +
        M.massInner (n' x').2 (tangentMap x₀.1 x₀.2.1 s l ξ).2 =
      M.massInner (n x₀).1 ξ.1 + M.massInner (n x₀).2 ξ.2)
    {h : Conf ι ν} (hh : h ∈ M.utranslations) (hret : (x'.1 + h, x'.2) ∈ W) :
    (n' x').2 ≠ 0 ∧
    c₁ * √(2 * totalTime s l * c₁ * (M.massInner (n x₀).1 (n x₀).1 +
      M.massInner (n x₀).2 (n x₀).2)) * M.massNorm (n' x').2 ≤
        -M.massInner (n' x').1 (n' x').2 := by
  obtain ⟨a1, a2, a3, -, -, -⟩ := hw.conormal x₀ hx h0
  obtain ⟨b1, b2, b3, -, -, b6⟩ := hw'.conormal x' hx' h0'
  have hτ := hF.totalTime_pos
  -- the growth of the second entry
  have hpos : 0 < M.massInner (n x₀).1 (n x₀).1 + M.massInner (n x₀).2 (n x₀).2 := by
    rcases ne_or_eq (n x₀).1 0 with h1 | h1
    · exact add_pos_of_pos_of_nonneg (mInner_self_pos h1) (mInner_self_nonneg _)
    · refine add_pos_of_nonneg_of_pos (mInner_self_nonneg _) (mInner_self_pos fun h2 => a1 ?_)
      exact Prod.ext h1 h2
  have hgrow : 2 * totalTime s l * c₁ * (M.massInner (n x₀).1 (n x₀).1 +
      M.massInner (n x₀).2 (n x₀).2) ≤ M.massInner (n' x').2 (n' x').2 := by
    have h1 := letr_conormal_growth hF ⟨a2, a3⟩ ⟨b2, b3⟩ hn
    have h2 := mul_le_mul_of_nonneg_left (hQ x₀ hx h0) (by positivity : 0 ≤ 2 * totalTime s l)
    have h3 := mInner_self_nonneg (M := M) (n x₀).2
    linarith
  have hw0 : (n' x').2 ≠ 0 := by
    intro h1
    rw [h1, mInner_zero_left] at hgrow
    have : 0 < 2 * totalTime s l * c₁ * (M.massInner (n x₀).1 (n x₀).1 +
      M.massInner (n x₀).2 (n x₀).2) := by positivity
    linarith
  refine ⟨hw0, ?_⟩
  -- the translated wall has the same points
  have hsub : ∀ y : M.LState, y + (h, 0) = (y.1 + h, y.2) := fun y => Prod.ext rfl (add_zero _)
  have hzero : ∀ y ∈ W', y + (h, 0) ∈ W → φ' y = 0 → φ (y + (h, 0)) = 0 := by
    intro y hy hyW hy0
    by_contra h1
    have h2 := (IsWall.locallyErgodic_iff hw hyW).2 h1
    have h3 := (Comp.locallyErgodic_invariant hT hν hN h2).2.2 (-h) (neg_mem hh)
    rw [hsub] at h3
    simp only [add_neg_cancel_right] at h3
    exact (IsWall.locallyErgodic_iff hw' hy).1 h3 hy0
  have hret' : x' + (h, 0) ∈ W := by rw [hsub]; exact hret
  have hy0 := hzero x' hx' hret' h0'
  obtain ⟨c1, c2, c3, -, -, c6⟩ := hw.conormal _ hret' hy0
  have hcont : Continuous fun y : M.LState => y + (h, 0) := by fun_prop
  have hs1 : HasStrictFDerivAt φ' (fderiv ℝ φ' x') x' :=
    (hw'.smooth.contDiffAt (hw'.isOpen.mem_nhds hx')).hasStrictFDerivAt_fderiv (by simp)
  have hs2 : HasStrictFDerivAt φ (fderiv ℝ φ (x' + (h, 0))) (x' + (h, 0)) :=
    (hw.smooth.contDiffAt (hw.isOpen.mem_nhds hret')).hasStrictFDerivAt_fderiv (by simp)
  have hs3 : HasStrictFDerivAt (fun y : M.LState => φ (y + (h, 0))) (fderiv ℝ φ (x' + (h, 0))) x' :=
    hs2.comp x' ((hasStrictFDerivAt_id x').add_const (h, 0))
  have hev : ∀ᶠ y in 𝓝 x', φ' y = 0 → φ (y + (h, 0)) = 0 := by
    filter_upwards [hw'.isOpen.mem_nhds hx', hcont.continuousAt.eventually
      (hw.isOpen.mem_nhds hret')] with y h1 h2
    exact hzero y h1 h2
  obtain ⟨a, b, ha, hab⟩ := letr_proportional hs1 hs3 h0' hev b3 c3 c1 b6 c6
  -- the quadratic form at the return
  have hab1 : a • (n' x').1 = b • (n (x' + (h, 0))).1 := congrArg Prod.fst hab
  have hab2 : a • (n' x').2 = b • (n (x' + (h, 0))).2 := congrArg Prod.snd hab
  have hrate : c₁ * M.massInner (n' x').2 (n' x').2 ≤ -M.massInner (n' x').1 (n' x').2 := by
    have h1 : a ^ 2 * M.massInner (n' x').1 (n' x').2 =
        b ^ 2 * M.massInner (n (x' + (h, 0))).1 (n (x' + (h, 0))).2 := by
      have := congrArg₂ M.massInner hab1 hab2
      simp only [mInner_smul_left, mInner_smul_right] at this
      linarith
    have h2 : a ^ 2 * M.massInner (n' x').2 (n' x').2 =
        b ^ 2 * M.massInner (n (x' + (h, 0))).2 (n (x' + (h, 0))).2 := by
      have := congrArg₂ M.massInner hab2 hab2
      simp only [mInner_smul_left, mInner_smul_right] at this
      linarith
    have h3 := mul_le_mul_of_nonneg_left (hQ _ hret' hy0) (sq_nonneg b)
    have h4 := mul_nonneg (mul_nonneg (sq_nonneg b) hc₁.le)
      (mInner_self_nonneg (M := M) (n (x' + (h, 0))).1)
    have h5 : a ^ 2 * (c₁ * M.massInner (n' x').2 (n' x').2) ≤
        a ^ 2 * -M.massInner (n' x').1 (n' x').2 := by
      have h6 : a ^ 2 * (c₁ * M.massInner (n' x').2 (n' x').2) =
        c₁ * (a ^ 2 * M.massInner (n' x').2 (n' x').2) := by ring
      rw [h6, h2, mul_neg, h1]
      linarith
    exact le_of_mul_le_mul_left h5 (by positivity)
  refine le_trans ?_ hrate
  have h1 : √(2 * totalTime s l * c₁ * (M.massInner (n x₀).1 (n x₀).1 +
      M.massInner (n x₀).2 (n x₀).2)) ≤ M.massNorm (n' x').2 := Real.sqrt_le_sqrt hgrow
  have h2 : M.massNorm (n' x').2 * M.massNorm (n' x').2 = M.massInner (n' x').2 (n' x').2 :=
    Real.mul_self_sqrt (mInner_self_nonneg _)
  rw [← h2, mul_assoc]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)) hc₁.le

end Letr

alias locallyErgodic_transport := Letr.locallyErgodic_transport
alias IsWall.locallyErgodic_iff := Letr.IsWall.locallyErgodic_iff
alias IsWall.transport_strong := Letr.IsWall.transport_strong
alias return_rate := Letr.return_rate

end Model

end HardBallsBox
