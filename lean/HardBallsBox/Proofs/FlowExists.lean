-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.FlowMeasure
public import HardBallsBox.Proofs.OutgoingRegular
public import HardBallsBox.Proofs.SingularNull

/-!
# Existence of the unfolded billiard flow

An interior state that does not run into a singular hit, forward or backward in time, has a regular
trajectory for all times: by the uniform collision bound its collisions do not accumulate. The states
that run into a singular hit are zeros of countably many functions with nonzero differentials, hence
a null set.

A point of the phase space is called good when its lifts follow words of arbitrarily long total time
in both directions. The set of the lifted states with a word longer than `n` is open, and the
projection to the phase space is an open map, so the good points form a countable intersection of open
sets. Through every good point there is exactly one regular trajectory, up to the translations that are
divided out, and it defines the flow; all other points stay at rest.

At a time without a collision the flow is jointly continuous in the time and the good point, since
nearby states follow the same contacts; negative times follow by the reversal of the velocity. At the
other times the flow is the limit from the right, so it is a pointwise limit of measurable functions.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Flex

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Time reversal -/

/-- The left limit of the velocity. -/
@[expose] noncomputable def flexLeft (v : ℝ → Conf ι ν) (u : ℝ) : Conf ι ν := limUnder (𝓝[<] u) v

theorem flexLeft_eq {v : ℝ → Conf ι ν} {u a : ℝ} {w : Conf ι ν} (ha : a < u)
    (h : ∀ s ∈ Ioo a u, v s = w) : flexLeft v u = w := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  filter_upwards [Ioo_mem_nhdsLT ha] with s hs
  exact (h s hs).symm

/-- A regular time of a trajectory is a regular time of the reversed trajectory. Its velocity is the
negative of the left limit, which is the velocity itself at a time without a collision. -/
theorem flex_reverse {q v : ℝ → Conf ι ν} {t : ℝ} (h : M.RegularAt q v t) :
    M.RegularAt (fun s => q (-s)) (fun s => -flexLeft v (-s)) (-t) ∧
      (M.UStrict (q t) → flexLeft v t = v t) := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := h
  have hvm : flexLeft v t = vm := flexLeft_eq (sub_lt_self t hε) fun s hs => (h1 s hs).1
  refine ⟨⟨-v t, ε, hε, fun u hu => ⟨?_, ?_⟩, fun u hu => ?_, ?_⟩, fun hs => ?_⟩
  · have h4 : flexLeft v (-u) = v t := flexLeft_eq (a := t) (by linarith [hu.2]) fun s hs =>
      (h2 s ⟨hs.1.le, by linarith [hs.2, hu.1]⟩).1
    simp only [h4]
  · simp only [neg_neg]
    rw [(h2 (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2]
    module
  · simp only [neg_neg, hvm]
    rcases hu.1.eq_or_lt with rfl | hlt
    · simp [hvm]
    have h4 : flexLeft v (-u) = vm := flexLeft_eq (a := t - ε) (by linarith [hu.2]) fun s hs =>
      (h1 s ⟨hs.1, by linarith [hs.2]⟩).1
    rw [h4, (h1 (-u) ⟨by linarith [hu.2], by linarith⟩).2]
    exact ⟨rfl, by module⟩
  · simp only [neg_neg, hvm]
    rcases h3 with ⟨h4, h5⟩ | ⟨c, h4, h5, h6⟩
    · exact Or.inl ⟨by rw [h4], h5⟩
    · refine Or.inr ⟨c, h4, ?_, ?_⟩
      · rw [map_neg, inner_neg_right, h6, c.inner_rel_out _ _ h4.1]
        linarith
      · have h7 : c.out (q t) (-v t) = -c.out (q t) (v t) := by unfold Contact.out; rw [map_neg]
        rw [h7, h6, out_out c _ _ h4.1]
  · rcases h3 with ⟨h4, -⟩ | ⟨c, h4, -⟩
    · rw [hvm, h4]
    · exact absurd h4.1 (hs c).ne'

/-- A forward orbit of `(q, V)` and one of `(q, -V)` form a trajectory for all times. -/
theorem flex_glue {q₀ V₀ : Conf ι ν} (h0 : M.UStrict q₀)
    (h1 : ∃ Q W, M.IsForwardOrbit Q W (q₀, V₀)) (h2 : ∃ Q W, M.IsForwardOrbit Q W (q₀, -V₀)) :
    ∃ q v : ℝ → Conf ι ν, (∀ t, M.RegularAt q v t) ∧ q 0 = q₀ ∧ v 0 = V₀ := by
  obtain ⟨Q, W, hQ, ⟨ε, hε, hf⟩, hreg⟩ := h1
  obtain ⟨Q', W', hQ', ⟨ε', hε', hf'⟩, hreg'⟩ := h2
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hQ
  obtain ⟨h3, h4⟩ := Prod.ext_iff.1 hQ'
  simp only at h3 h4 h0
  have hreg := (regularOn_iff _ _ _).1 hreg
  have hreg' := (regularOn_iff _ _ _).1 hreg'
  refine ⟨fun t => if t < 0 then Q' (-t) else Q t, fun t => if t < 0 then -flexLeft W' (-t) else W t,
    fun t => ?_, by simp, by simp⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h5 := (flex_reverse (hreg' (-t) (neg_pos.2 ht))).1
    rw [neg_neg] at h5
    refine Good.good_congr h5 (neg_pos.2 ht) fun u hu => ?_
    have hu0 : u < 0 := by linarith [hu.2]
    simp only [ite_eq_left hu0, and_self]
  · refine ⟨W 0, min ε ε', lt_min hε hε', fun u hu => ?_, fun u hu => ?_,
      Or.inl ⟨by simp, by simpa using h0⟩⟩
    · have hu0 : u < 0 := hu.2
      have hu1 : -u < ε' := by linarith [hu.1, min_le_right ε ε']
      have h6 : flexLeft W' (-u) = W' 0 := flexLeft_eq (a := 0) (by linarith) fun s hs =>
        (hf' s ⟨hs.1.le, hs.2.trans hu1⟩).1
      simp only [ite_eq_left hu0, lt_irrefl, ite_false, h6]
      rw [(hf' (-u) ⟨by linarith, hu1⟩).2, h3, h4]
      exact ⟨neg_neg _, by module⟩
    · have hu0 : ¬ u < 0 := not_lt.2 hu.1
      simp only [ite_eq_right hu0, lt_irrefl, ite_false]
      obtain ⟨h6, h7⟩ := hf u ⟨hu.1, by linarith [hu.2, min_le_left ε ε']⟩
      exact ⟨h6, by rw [h7, sub_zero]⟩
  · refine Good.good_congr (hreg t ht) ht fun u hu => ?_
    have hu0 : ¬ u < 0 := by linarith [hu.1]
    simp only [ite_eq_right hu0, and_self]

/-- The velocity stays in `𝒵`. -/
theorem flex_mem_velSpace {q v : ℝ → Conf ι ν} (h : ∀ t, M.RegularAt q v t)
    (h0 : v 0 ∈ M.velSpace) (t : ℝ) : v t ∈ M.velSpace := by
  have hloc : ∀ t, ∀ᶠ u in 𝓝 t, (v u ∈ M.velSpace ↔ v t ∈ M.velSpace) := by
    intro t
    obtain ⟨vm, ε, hε, h1, h2, h3⟩ := h t
    have h4 : vm ∈ M.velSpace ↔ v t ∈ M.velSpace := by
      rcases h3 with ⟨h4, -⟩ | ⟨c, h4, -, h5⟩
      · rw [h4]
      · rw [h5]
        exact ⟨out_mem c _, fun h6 => by simpa only [out_out c _ _ h4.1] using out_mem c (q t) h6⟩
    filter_upwards [Ioo_mem_nhds (sub_lt_self t hε) (lt_add_of_pos_right t hε)] with u hu
    rcases lt_or_ge u t with hut | hut
    · rw [(h1 u ⟨hu.1, hut⟩).1, h4]
    · rw [(h2 u ⟨hut, hu.2⟩).1]
  have hclopen : IsClopen {t | v t ∈ M.velSpace} := by
    refine ⟨⟨?_⟩, ?_⟩
    · exact isOpen_iff_mem_nhds.2 fun t ht => (hloc t).mono fun u hu hu' => ht (hu.1 hu')
    · exact isOpen_iff_mem_nhds.2 fun t ht => (hloc t).mono fun u hu => hu.2 ht
  exact (Set.eq_univ_iff_forall.1 (hclopen.eq_univ ⟨0, h0⟩)) t

/-! ### Orbits of points of the phase space -/

/-- The trajectory `(q, v)` is regular for all times and passes at the time zero through a lift of
the point `x` of the phase space. -/
@[expose] def FlexOrbit (x : M.UPhase) (q v : ℝ → Conf ι ν) : Prop :=
  (∀ t, M.RegularAt q v t) ∧ M.uproj (q 0) = x.1 ∧ v 0 = x.2.1

theorem FlexOrbit.mem {x : M.UPhase} {q v : ℝ → Conf ι ν} (h : FlexOrbit x q v) (t : ℝ) :
    v t ∈ M.velSpace :=
  flex_mem_velSpace h.1 (by rw [h.2.2]; exact x.2.2) t

theorem FlexOrbit.unique {x : M.UPhase} {q v q' v' : ℝ → Conf ι ν} (h : FlexOrbit x q v)
    (h' : FlexOrbit x q' v') (t : ℝ) : M.uproj (q t) = M.uproj (q' t) ∧ v t = v' t := by
  have hh : -q 0 + q' 0 ∈ M.utranslations := QuotientAddGroup.eq.1 (h.2.1.trans h'.2.1.symm)
  have h2 := Liou.flo_unique (q := q') (v := v') (q' := fun w => q (1 * w + 0) + (-q 0 + q' 0))
    (v' := fun w => (1 : ℝ) • v (1 * w + 0)) h'.1
    (fun τ => Liou.flo_regular_transform one_pos hh (h.1 _))
    (by simp) (by simp [h.2.2, h'.2.2]) t
  simp only [one_mul, one_smul, add_zero] at h2
  exact ⟨by rw [h2.1, Comp.comp_uproj_add hh], h2.2.symm⟩

/-! ### Good points -/

/-- The point of the phase space under a lifted state, with the same speed. -/
@[expose] def flexPr (z : M.LState) : M.UPhase := (M.uproj z.1, z.2)

theorem flexPr_isOpenMap : IsOpenMap (flexPr (M := M)) :=
  (QuotientAddGroup.isOpenMap_coe : IsOpenMap M.uproj).prodMap IsOpenMap.id

theorem flexPr_continuous : Continuous (flexPr (M := M)) :=
  (QuotientAddGroup.continuous_mk : Continuous M.uproj).prodMap continuous_id

theorem flexPr_surjective (x : M.UPhase) : ∃ z : M.LState, flexPr z = x := by
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective x.1
  exact ⟨(q, x.2), Prod.ext hq rfl⟩

variable (M) in
/-- The interior states that follow a word with a total time above `n`. -/
@[expose] def flexLong (n : ℕ) : Set M.LState :=
  {z | M.UStrict z.1 ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows z.1 z.2.1 s l ∧
    (n : ℝ) < totalTime s l}

theorem flexLong_isOpen (n : ℕ) : IsOpen (flexLong M n) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro z ⟨h0, s, l, hF, hn⟩
  obtain ⟨F, -, -, hev⟩ := follows_persist_strict hF h0
  have hc : Continuous fun z : M.LState => ((z.1, z.2.1) : Conf ι ν × Conf ι ν) := by fun_prop
  filter_upwards [hc.continuousAt.eventually hev] with y hy
  obtain ⟨h1, s', l', -, h2, h3, -⟩ := hy
  exact ⟨h1, s', l', h2, by rw [h3]; exact hn⟩

/-- The states with long words are invariant under the translations that are divided out. -/
theorem flexLong_congr {n : ℕ} {z z' : M.LState} (h : flexPr z = flexPr z')
    (hz : z ∈ flexLong M n) : z' ∈ flexLong M n := by
  obtain ⟨h0, s, l, hF, hn⟩ := hz
  have hq : M.uproj z.1 = M.uproj z'.1 := congrArg Prod.fst h
  have hv : z.2 = z'.2 := (Prod.ext_iff.1 h).2
  have h0' : M.UStrict z'.1 := (Comp.comp_strict_congr hq).1 h0
  have hh : -z.1 + z'.1 ∈ M.utranslations := QuotientAddGroup.eq.1 hq
  obtain ⟨q, v, h1, h2, h3, h4⟩ := exists_trajectory_of_follows h0 hF
  have hT := hF.totalTime_pos
  have h5 : M.IsURegularTrajectoryOn (Icc 0 (totalTime s l))
      (fun w => q (1 * w + 0) + (-z.1 + z'.1)) (fun w => (1 : ℝ) • v (1 * w + 0)) :=
    (regularOn_iff _ _ _).2 fun u hu => Liou.flo_regular_transform one_pos hh
      ((regularOn_iff _ _ _).1 h1 _ (by simpa using hu))
  have h6 : M.UStrict (q (totalTime s l)) := by
    have h7 := hF.stab_strict_end
    rwa [← h4] at h7
  have h7 : M.UStrict (q (1 * totalTime s l + 0) + (-z.1 + z'.1)) := by
    rw [one_mul, add_zero]
    exact (Comp.comp_strict_congr (Comp.comp_uproj_add hh)).2 h6
  have h8 : q (1 * 0 + 0) + (-z.1 + z'.1) = z'.1 := by
    rw [mul_zero, add_zero, h2]; abel
  obtain ⟨s', l', -, h9, h10, -, -⟩ := exists_follows_of_regular hT h5
    ((ustrict_iff _).1 (by simp only [h8]; exact h0')).2 ((ustrict_iff _).1 h7).2
  simp only [h8] at h9
  refine ⟨h0', s', l', ?_, by rw [h10]; exact hn⟩
  have h11 : (1 : ℝ) • v (1 * 0 + 0) = z'.2.1 := by
    rw [one_smul, mul_zero, add_zero, h3, hv]
  rwa [h11] at h9

variable (M) in
/-- The good points of the phase space: their lifts follow words of arbitrarily long total time in
both directions. -/
@[expose] def flexGood : Set M.UPhase :=
  {x | ∀ n, x ∈ flexPr '' flexLong M n ∧ (x.1, -x.2) ∈ flexPr '' flexLong M n}

theorem flexGood_measurable : MeasurableSet (flexGood M) := by
  have h1 : flexGood M = ⋂ n, (flexPr '' flexLong M n ∩
      (fun x : M.UPhase => ((x.1, -x.2) : M.UPhase)) ⁻¹' (flexPr '' flexLong M n)) := by
    ext x; simp [flexGood]
  have hc : Continuous fun x : M.UPhase => ((x.1, -x.2) : M.UPhase) := by fun_prop
  rw [h1]
  refine MeasurableSet.iInter fun n => ?_
  have h2 := flexPr_isOpenMap _ (flexLong_isOpen (M := M) n)
  exact (h2.inter (h2.preimage hc)).measurableSet

theorem flexGood_neg {x : M.UPhase} (hx : x ∈ flexGood M) :
    ((x.1, -x.2) : M.UPhase) ∈ flexGood M := fun n =>
  ⟨(hx n).2, by simpa only [neg_neg] using (hx n).1⟩

theorem flexGood_iff (z : M.LState) :
    flexPr z ∈ flexGood M ↔ ∀ n, z ∈ flexLong M n ∧ ((z.1, -z.2) : M.LState) ∈ flexLong M n := by
  refine forall_congr' fun n => and_congr ?_ ?_
  · exact ⟨fun ⟨y, hy, h⟩ => flexLong_congr h hy, fun h => ⟨z, h, rfl⟩⟩
  · exact ⟨fun ⟨y, hy, h⟩ => flexLong_congr h hy, fun h => ⟨_, h, rfl⟩⟩

/-- Every lift of a good point has a regular trajectory for all times. -/
theorem flex_exists_lift {z : M.LState} (hz : flexPr z ∈ flexGood M) :
    ∃ q v : ℝ → Conf ι ν, (∀ t, M.RegularAt q v t) ∧ q 0 = z.1 ∧ v 0 = z.2.1 := by
  have h := (flexGood_iff z).1 hz
  have h0 : M.UStrict z.1 := (h 0).1.1
  have key : ∀ w : M.LState, (∀ n, w ∈ flexLong M n) → ∃ Q W, M.IsForwardOrbit Q W (w.1, w.2.1) := by
    intro w hw
    refine Outr.outr_glue (Outr.outr_free_of ∅ (fun c _ => (hw 0).1 c) (by simp)) fun T => ?_
    obtain ⟨n, hn⟩ := exists_nat_ge T
    obtain ⟨-, s, l, h1, h2⟩ := hw n
    exact ⟨s, l, h1, hn.trans h2.le⟩
  exact flex_glue h0 (key z fun n => (h n).1) (key (z.1, -z.2) fun n => (h n).2)

theorem flex_exists_orbit {x : M.UPhase} (hx : x ∈ flexGood M) :
    ∃ q v : ℝ → Conf ι ν, FlexOrbit x q v := by
  obtain ⟨z, rfl⟩ := flexPr_surjective x
  obtain ⟨q, v, h1, h2, h3⟩ := flex_exists_lift hx
  exact ⟨q, v, h1, by rw [h2]; rfl, h3⟩

theorem FlexOrbit.strict {x : M.UPhase} (hx : x ∈ flexGood M) {q v : ℝ → Conf ι ν}
    (h : FlexOrbit x q v) : M.UStrict (q 0) := by
  obtain ⟨z, rfl⟩ := flexPr_surjective x
  exact (Comp.comp_strict_congr h.2.1).2 ((flexGood_iff z).1 hx 0).1.1

/-! ### The flow -/

open Classical in
/-- The flow: good points move along their regular trajectories, all other points stay at rest. -/
noncomputable def flexFlow (t : ℝ) (x : M.UPhase) : M.UPhase :=
  if h : x ∈ flexGood M then
    (M.uproj ((flex_exists_orbit h).choose t),
      ⟨(flex_exists_orbit h).choose_spec.choose t, (flex_exists_orbit h).choose_spec.choose_spec.mem t⟩)
  else x

theorem flexFlow_of_notMem {x : M.UPhase} (hx : x ∉ flexGood M) (t : ℝ) : flexFlow t x = x := by
  rw [flexFlow, dite_eq_right hx]

theorem flexFlow_eq {x : M.UPhase} (hx : x ∈ flexGood M) {q v : ℝ → Conf ι ν}
    (h : FlexOrbit x q v) (t : ℝ) : flexFlow t x = (M.uproj (q t), ⟨v t, h.mem t⟩) := by
  rw [flexFlow, dite_eq_left hx]
  obtain ⟨h1, h2⟩ := (flex_exists_orbit hx).choose_spec.choose_spec.unique h t
  exact Prod.ext h1 (Subtype.ext h2)

/-- The flow on a state that follows a word. -/
theorem flexFlow_follows {z : M.LState} (hz : flexPr z ∈ flexGood M) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows z.1 z.2.1 s l) :
    (flexFlow (totalTime s l) (flexPr z)).1 = M.uproj (endState z.1 z.2.1 s l).1 ∧
      (flexFlow (totalTime s l) (flexPr z)).2.1 = (endState z.1 z.2.1 s l).2 := by
  obtain ⟨q, v, h1, h2, h3⟩ := flex_exists_lift hz
  have h0 : M.UStrict z.1 := ((flexGood_iff z).1 hz 0).1.1
  obtain ⟨q', v', h4, h5, h6, h7⟩ := exists_trajectory_of_follows h0 hF
  obtain ⟨h8, h9⟩ := stab_regular_unique (fun τ _ => h1 τ) ((regularOn_iff _ _ _).1 h4)
    (h2.trans h5.symm) (h3.trans h6.symm) _ ⟨hF.totalTime_pos.le, le_rfl⟩
  rw [flexFlow_eq hz (q := q) (v := v) ⟨h1, by rw [h2]; rfl, h3⟩, ← h7]
  exact ⟨by rw [h8], h9⟩

/-- Time reversal of the flow. -/
theorem flexFlow_neg {x : M.UPhase} (hx : x ∈ flexGood M) (t : ℝ) :
    (flexFlow t (x.1, -x.2)).1 = (flexFlow (-t) x).1 ∧
      ((flexFlow (-t) x).1 ∈ interior M.uconfSpace →
        (flexFlow t (x.1, -x.2)).2 = -(flexFlow (-t) x).2) := by
  obtain ⟨q, v, h⟩ := flex_exists_orbit hx
  have h1 : FlexOrbit (x.1, -x.2) (fun s => q (-s)) (fun s => -flexLeft v (-s)) := by
    refine ⟨fun s => ?_, ?_, ?_⟩
    · have h2 := (flex_reverse (h.1 (-s))).1
      rwa [neg_neg] at h2
    · simp only [neg_zero]; exact h.2.1
    · simp only [neg_zero]
      rw [(flex_reverse (h.1 0)).2 (h.strict hx), h.2.2]
      rfl
  rw [flexFlow_eq hx h, flexFlow_eq (flexGood_neg hx) h1]
  refine ⟨rfl, fun h2 => Subtype.ext ?_⟩
  exact congrArg Neg.neg ((flex_reverse (h.1 (-t))).2 ((Comp.comp_strict_iff_mem _).2 h2))

/-! ### Continuity at times without a collision -/

/-- Continuity on a set descends along open continuous maps. -/
theorem flex_within {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]
    {Ψ : X → Y} (ho : IsOpenMap Ψ) (hc : Continuous Ψ) {f : Y → Z} {S : Set Y} {a : X}
    (h : ContinuousWithinAt (f ∘ Ψ) (Ψ ⁻¹' S) a) : ContinuousWithinAt f S (Ψ a) := by
  intro U hU
  have h1 : ∀ᶠ p in 𝓝 a, Ψ p ∈ S → f (Ψ p) ∈ U := eventually_nhdsWithin_iff.1 (h hU)
  refine mem_map.2 (eventually_nhdsWithin_iff.2 ?_)
  rw [← ho.map_nhds_eq hc.continuousAt]
  exact eventually_map.2 h1

/-- The flow is jointly continuous at positive times without a collision. -/
theorem flex_continuous_pos {t₀ : ℝ} {x₀ : M.UPhase} (ht : 0 < t₀) (hx : x₀ ∈ flexGood M)
    (hs : (flexFlow t₀ x₀).1 ∈ interior M.uconfSpace) :
    ContinuousWithinAt (fun p : ℝ × M.UPhase => flexFlow p.1 p.2) (univ ×ˢ flexGood M) (t₀, x₀) := by
  obtain ⟨z₀, rfl⟩ := flexPr_surjective x₀
  obtain ⟨q, v, h1, h2, h3⟩ := flex_exists_lift hx
  rw [flexFlow_eq hx (q := q) (v := v) ⟨h1, by rw [h2]; rfl, h3⟩] at hs
  have hs' : M.UStrict (q t₀) := (Comp.comp_strict_iff_mem _).2 hs
  have h0 : M.UStrict z₀.1 := ((flexGood_iff z₀).1 hx 0).1.1
  obtain ⟨s, l, -, hF, hT, -, -⟩ := exists_follows_of_regular ht
    ((regularOn_iff _ _ _).2 fun u _ => h1 u) ((ustrict_iff _).1 (by rw [h2]; exact h0)).2
    ((ustrict_iff _).1 hs').2
  rw [h2, h3] at hF
  obtain ⟨G, L, hG, -, -, hev⟩ := follows_persist l ∅ z₀.1 z₀.2.1 s Set.finite_empty hF
    (fun c _ => h0 c) (by simp)
  rw [hT] at hG hev
  set κ : ℝ × M.LState → (Conf ι ν × Conf ι ν) × ℝ := fun p => ((p.2.1, p.2.2.1), p.1) with hκ
  have hκc : Continuous κ := by fun_prop
  have hGc : ContinuousAt (fun p => G (κ p)) (t₀, z₀) :=
    ContinuousAt.comp (f := κ) (g := G) hG.continuousAt hκc.continuousAt
  have hflow : ∀ᶠ p : ℝ × M.LState in 𝓝 (t₀, z₀), flexPr p.2 ∈ flexGood M →
      (flexFlow p.1 (flexPr p.2)).1 = M.uproj (G (κ p)).1 ∧
        (flexFlow p.1 (flexPr p.2)).2.1 = (G (κ p)).2 := by
    filter_upwards [hκc.continuousAt.eventually hev] with p hp hgood
    obtain ⟨s', l', -, h4, h5, h6⟩ := hp (by simp)
    have h7 := flexFlow_follows hgood h4
    rw [h5, h6] at h7
    exact h7
  have hopen : IsOpenMap fun p : ℝ × M.LState => (p.1, flexPr p.2) :=
    IsOpenMap.id.prodMap flexPr_isOpenMap
  have hcont : Continuous fun p : ℝ × M.LState => (p.1, flexPr p.2) :=
    continuous_id.prodMap flexPr_continuous
  refine flex_within (a := (t₀, z₀)) hopen hcont ?_
  have hat := hflow.self_of_nhds hx
  have hev' : ∀ᶠ p in 𝓝[(fun p : ℝ × M.LState => (p.1, flexPr p.2)) ⁻¹' (univ ×ˢ flexGood M)] (t₀, z₀),
      (flexFlow p.1 (flexPr p.2)).1 = M.uproj (G (κ p)).1 ∧
        (flexFlow p.1 (flexPr p.2)).2.1 = (G (κ p)).2 :=
    eventually_nhdsWithin_iff.2 (hflow.mono fun p hp h => hp h.2)
  have hproj : Continuous M.uproj := QuotientAddGroup.continuous_mk
  refine ContinuousWithinAt.prodMk (f := fun p : ℝ × M.LState => (flexFlow p.1 (flexPr p.2)).1)
    (g := fun p : ℝ × M.LState => (flexFlow p.1 (flexPr p.2)).2) ?_ ?_
  · exact ((hproj.continuousAt.comp hGc.fst).continuousWithinAt).congr_of_eventuallyEq
      (hev'.mono fun p hp => hp.1) hat.1
  · refine tendsto_subtype_rng.2 ?_
    exact (hGc.snd.continuousWithinAt).congr_of_eventuallyEq (hev'.mono fun p hp => hp.2) hat.2

/-- The flow is jointly continuous at all times without a collision, except for the time zero. -/
theorem flex_continuous {t₀ : ℝ} {x₀ : M.UPhase} (ht : t₀ ≠ 0) (hx : x₀ ∈ flexGood M)
    (hs : (flexFlow t₀ x₀).1 ∈ interior M.uconfSpace) :
    ContinuousWithinAt (fun p : ℝ × M.UPhase => flexFlow p.1 p.2) (univ ×ˢ flexGood M) (t₀, x₀) := by
  rcases lt_or_gt_of_ne ht with ht | ht
  swap
  · exact flex_continuous_pos ht hx hs
  set R : ℝ × M.UPhase → ℝ × M.UPhase := fun p => (-p.1, (p.2.1, -p.2.2)) with hR
  have hRc : Continuous R := by fun_prop
  have h1 := flexFlow_neg hx (-t₀)
  rw [neg_neg] at h1
  have h2 := flex_continuous_pos (neg_pos.2 ht) (flexGood_neg hx) (by rw [h1.1]; exact hs)
  have h3 : ContinuousWithinAt (fun p : ℝ × M.UPhase => flexFlow (R p).1 (R p).2)
      (univ ×ˢ flexGood M) (t₀, x₀) :=
    ContinuousWithinAt.comp (f := R) (t := univ ×ˢ flexGood M)
      (g := fun p : ℝ × M.UPhase => flexFlow p.1 p.2) h2 hRc.continuousWithinAt
      fun p hp => ⟨trivial, flexGood_neg hp.2⟩
  have h4 : ∀ᶠ p in 𝓝[univ ×ˢ flexGood M] (t₀, x₀),
      (flexFlow (R p).1 (R p).2).1 ∈ interior M.uconfSpace :=
    h3.fst.eventually (isOpen_interior.mem_nhds (by simp only [hR, h1.1]; exact hs))
  have h5 : ∀ p : ℝ × M.UPhase, p.2 ∈ flexGood M →
      (flexFlow (R p).1 (R p).2).1 ∈ interior M.uconfSpace →
      flexFlow p.1 p.2 = ((flexFlow (R p).1 (R p).2).1, -(flexFlow (R p).1 (R p).2).2) := by
    intro p hp hint
    have h6 := flexFlow_neg hp (-p.1)
    rw [neg_neg] at h6
    simp only [hR] at hint ⊢
    refine Prod.ext h6.1.symm ?_
    rw [h6.2 (by rw [← h6.1]; exact hint), neg_neg]
  refine (h3.fst.prodMk h3.snd.neg).congr_of_eventuallyEq ?_
    (h5 (t₀, x₀) hx (by simp only [hR, h1.1]; exact hs))
  filter_upwards [h4, self_mem_nhdsWithin] with p hp hp'
  exact h5 p hp'.2 hp

/-! ### Measurability -/

variable (M) in
/-- The pairs of a time and a good point without a collision at this time. -/
@[expose] def flexFree : Set (ℝ × M.UPhase) :=
  {p | p.1 ≠ 0 ∧ p.2 ∈ flexGood M ∧ (flexFlow p.1 p.2).1 ∈ interior M.uconfSpace}

theorem flexFree_measurable : MeasurableSet (flexFree M) := by
  set U : Set (ℝ × M.UPhase) := ⋃₀ {V | IsOpen V ∧ V ∩ (univ ×ˢ flexGood M) ⊆
    {p | (flexFlow p.1 p.2).1 ∈ interior M.uconfSpace}} with hU
  have hUo : IsOpen U := isOpen_sUnion fun V hV => hV.1
  have h1 : flexFree M = U ∩ ({p | p.1 ≠ 0} ∩ univ ×ˢ flexGood M) := by
    ext p
    constructor
    · rintro ⟨h2, h3, h4⟩
      refine ⟨?_, h2, trivial, h3⟩
      have h5 := (flex_continuous h2 h3 h4).fst.eventually (isOpen_interior.mem_nhds h4)
      obtain ⟨V, hV, hpV, hVs⟩ := mem_nhdsWithin.1 h5
      exact ⟨V, ⟨hV, hVs⟩, hpV⟩
    · rintro ⟨⟨V, ⟨-, hVs⟩, hpV⟩, h2, h3⟩
      exact ⟨h2, h3.2, hVs ⟨hpV, h3⟩⟩
  rw [h1]
  refine hUo.measurableSet.inter (MeasurableSet.inter ?_ (MeasurableSet.univ.prod flexGood_measurable))
  exact (measurableSet_eq_fun measurable_fst measurable_const).compl

/-- Shortly after every time a good point has no collision, and the flow is continuous from the right. -/
theorem flex_right {x : M.UPhase} (hx : x ∈ flexGood M) (t : ℝ) :
    (∀ᶠ u in 𝓝[>] t, (u, x) ∈ flexFree M) ∧
      Tendsto (fun u => flexFlow u x) (𝓝[>] t) (𝓝 (flexFlow t x)) := by
  obtain ⟨q, v, h⟩ := flex_exists_orbit hx
  obtain ⟨vm, ε, hε, -, h2, -⟩ := h.1 t
  have hIoo : Ioo t (t + ε) ∈ 𝓝[>] t := Ioo_mem_nhdsGT (lt_add_of_pos_right t hε)
  have hproj : Continuous M.uproj := QuotientAddGroup.continuous_mk
  constructor
  · have h0 : ∀ᶠ u in 𝓝[>] t, u ≠ 0 := by
      rcases eq_or_ne t 0 with rfl | h0
      · filter_upwards [self_mem_nhdsWithin] with u hu
        exact (show (0 : ℝ) < u from hu).ne'
      · exact mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds h0)
    filter_upwards [hIoo, h0] with u hu hu0
    refine ⟨hu0, hx, ?_⟩
    rw [flexFlow_eq hx h]
    refine (Comp.comp_strict_iff_mem _).1 ((h.1 u).strict hu.1 fun w hw => ?_)
    rw [(h2 w ⟨hw.1.le, hw.2.trans hu.2⟩).1, (h2 u ⟨hu.1.le, hu.2⟩).1]
  · have h3 : Continuous fun u : ℝ => (M.uproj (q t + (u - t) • v t), (flexFlow t x).2) :=
      (hproj.comp (by fun_prop)).prodMk continuous_const
    have h4 := (h3.tendsto t).mono_left (nhdsWithin_le_nhds (s := Ioi t))
    simp only [sub_self, zero_smul, add_zero] at h4
    rw [flexFlow_eq hx h] at h4 ⊢
    refine h4.congr' ?_
    filter_upwards [hIoo] with u hu
    obtain ⟨h5, h6⟩ := h2 u ⟨hu.1.le, hu.2⟩
    rw [flexFlow_eq hx h]
    exact Prod.ext (by rw [h6]) (Subtype.ext h5.symm)

theorem flexFlow_measurable : Measurable fun p : ℝ × M.UPhase => flexFlow p.1 p.2 := by
  classical
  have hpm : TopologicalSpace.PseudoMetrizableSpace M.UReduced :=
    inferInstanceAs (TopologicalSpace.PseudoMetrizableSpace (Conf ι ν ⧸ M.utranslations))
  set F : ℝ × M.UPhase → M.UPhase := fun p => flexFlow p.1 p.2 with hF
  set P : ℝ × M.UPhase → M.UPhase := (flexFree M).piecewise F fun p => p.2 with hP
  have hPm : Measurable P := by
    refine ContinuousOn.measurable_piecewise (fun p hp => ?_) continuous_snd.continuousOn
      flexFree_measurable
    exact (flex_continuous hp.1 hp.2.1 hp.2.2).mono fun p' hp' => ⟨trivial, hp'.2.1⟩
  have hshift : ∀ m : ℕ, Measurable fun p : ℝ × M.UPhase => (p.1 + 1 / ((m : ℝ) + 1), p.2) :=
    fun m => (measurable_fst.add_const _).prodMk measurable_snd
  refine measurable_of_tendsto_metrizable (fun m => hPm.comp (hshift m)) (tendsto_pi_nhds.2 ?_)
  rintro ⟨t, x⟩
  by_cases hx : x ∈ flexGood M
  · obtain ⟨h1, h2⟩ := flex_right hx t
    have h3 : Tendsto (fun m : ℕ => t + 1 / ((m : ℝ) + 1)) atTop (𝓝[>] t) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun m => ?_⟩
      · simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      · exact lt_add_of_pos_right t Nat.one_div_pos_of_nat
    refine (h2.comp h3).congr' ?_
    filter_upwards [h3.eventually h1] with m hm
    exact (piecewise_eq_of_mem (flexFree M) F (fun p => p.2) hm).symm
  · have h1 : ∀ m : ℕ, (P ∘ fun p : ℝ × M.UPhase => (p.1 + 1 / ((m : ℝ) + 1), p.2)) (t, x) = x :=
      fun m => piecewise_eq_of_notMem _ _ _ fun h => hx h.2.1
    simp only [h1, hF, flexFlow_of_notMem hx]
    exact tendsto_const_nhds

/-! ### Almost every point is good -/

/-- The states that run into a singular hit form a null set. -/
theorem flex_singular_null :
    (Measure.addHaar : Measure M.LState)
      {z | ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular z.1 z.2.1 s l} = 0 := by
  have hC := Outr.outr_countable_contact M
  have h1 : μH[(Module.finrank ℝ M.LState : ℝ)]
      {z : M.LState | ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular z.1 z.2.1 s l} = 0 := by
    refine Outr.outr_null_of_local (F := ℝ)
      (f := fun (j : List M.Contact × Outr.EndType M) (y : M.LState) =>
        Outr.endFun j.2 (Outr.runHits j.1 (Outr.inclL M y))) ?_ ?_ (Nat.cast_nonneg _)
    · rintro z ⟨s, l, hE⟩
      obtain ⟨j, h2, h3, a, ha, b, -, -, hab, h4⟩ := Outr.outr_endsSingular l _ _ _ hE
      have h5 : HasFDerivAt (fun y : M.LState =>
          Outr.endFun j (Outr.runHits (l.map Prod.fst) (Outr.inclL M y)))
          ((fderiv ℝ (fun x => Outr.endFun j (Outr.runHits (l.map Prod.fst) x)) (z.1, z.2.1)).comp
            (Outr.inclL M)) z :=
        HasFDerivAt.comp (g := fun x => Outr.endFun j (Outr.runHits (l.map Prod.fst) x))
          (f := Outr.inclL M) z (h3.differentiableAt one_ne_zero).hasFDerivAt
          (Outr.inclL M).hasFDerivAt
      refine ⟨(l.map Prod.fst, j), h3.comp z (Outr.inclL M).contDiff.contDiffAt, h2, ?_⟩
      simp only
      rw [h5.fderiv]
      have ha0 : a ≠ 0 := by
        rintro rfl
        simp at hab
      have h6 := mInner_self_pos (M := M) ha0
      intro r
      refine ⟨(r / M.massInner a a) • (a, 0), ?_⟩
      rw [map_smul]
      change (r / M.massInner a a) •
        (fderiv ℝ (fun x => Outr.endFun j (Outr.runHits (l.map Prod.fst) x)) (z.1, z.2.1)) (a, 0) = r
      rw [h4]
      simp only [mInner_zero_right, add_zero, smul_eq_mul]
      field_simp
    · rw [Module.finrank_self]
      simp
  exact Measure.absolutelyContinuous_isAddHaarMeasure (Measure.addHaar : Measure M.LState)
    μH[(Module.finrank ℝ M.LState : ℝ)] h1

/-- An interior state that does not run into a singular hit follows words of any total time. -/
theorem flex_long_of {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {z : M.LState} (h0 : M.UStrict z.1) {b : ℝ} (hb : 0 < b) (hE : M.kinetic (b • z.2.1) = 1 / 2)
    (hn : ¬ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular z.1 z.2.1 s l) (n : ℕ) :
    ((z.1, b • z.2) : M.LState) ∈ flexLong M n := by
  have hns : ∀ (s : ℝ) (l : List (M.Contact × ℝ)), ¬ EndsSingular z.1 (b • z.2.1) s l := by
    intro s l h
    have h1 := (Ssnu.ssnu_scale (inv_pos.2 hb) l _ _ _ h).1
    rw [inv_smul_smul₀ hb.ne'] at h1
    exact hn ⟨_, _, h1⟩
  refine ⟨h0, ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ((n : ℝ) / ε₀)
  obtain ⟨s, l, hF, h1 | h1⟩ := Outr.outr_long_word ((n : ℝ) + 1) (k * N₀ + 1) z.1 (b • z.2.1)
    (Outr.outr_free_of ∅ (fun c _ => h0 c) (by simp)) hns
  · exact ⟨s, l, hF, by linarith⟩
  · refine ⟨s, l, hF, lt_of_lt_of_le ?_ (Outr.outr_word_time hcoll hF
      (M.velSpace.smul_mem b z.2.2) hE (k := k) (by omega))⟩
    rwa [div_lt_iff₀ hε₀] at hk

theorem flex_ae_good (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) : ∀ᵐ x ∂M.uliouville, x ∈ flexGood M := by
  refine (uliouville_null_iff (one_le_two.trans hν) hN flexGood_measurable.compl).2 ?_
  set B : Set M.LState :=
    {z | ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular z.1 z.2.1 s l} with hB
  have h1 : (Measure.addHaar : Measure M.LState) B = 0 := flex_singular_null
  have h2 := (Comp.comp_quasi (Comp.compScale M (-1) (by norm_num))).preimage_null h1
  refine measure_mono_null ?_ (measure_union_null h1 h2)
  rintro z ⟨⟨h3, h4⟩, h5⟩
  by_contra hcon
  rw [mem_union, not_or] at hcon
  obtain ⟨h6, h7⟩ := hcon
  have hV : z.2.1 ≠ 0 := fun h => h4 (Subtype.ext h)
  have hb : 0 < (M.massNorm z.2.1)⁻¹ := inv_pos.2 (Comp.comp_massNorm_pos hV)
  have hE : M.kinetic ((M.massNorm z.2.1)⁻¹ • z.2.1) = 1 / 2 := Ssnu.ssnu_kinetic_unit hV
  have h8 : ¬ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular z.1 (-z.2).1 s l := by
    rintro ⟨s, l, h⟩
    refine h7 ⟨s, l, ?_⟩
    have h9 : (-1 : ℝ) • z.2 = -z.2 := neg_one_smul ℝ z.2
    change EndsSingular z.1 ((-1 : ℝ) • z.2).1 s l
    rw [h9]
    exact h
  have hE' : M.kinetic ((M.massNorm z.2.1)⁻¹ • (-z.2).1) = 1 / 2 := by
    rw [← hE]
    simp [kinetic, massInner]
  refine h5 ((flexGood_iff ((z.1, (M.massNorm z.2.1)⁻¹ • z.2) : M.LState)).2 fun n => ⟨?_, ?_⟩)
  · exact flex_long_of hε₀ hcoll h3 hb hE h6 n
  · have h9 := flex_long_of (z := (z.1, -z.2)) hε₀ hcoll h3 hb hE' h8 n
    simpa only [smul_neg] using h9

/-! ### The theorem -/

/-- Almost every state of the unfolded system has a regular trajectory for all times, and the unfolded
billiard flow exists. -/
theorem exists_uBilliardFlow (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) :
    ∃ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T := by
  refine ⟨flexFlow, flexFlow_measurable, ?_⟩
  filter_upwards [flex_ae_good hν hN hε₀ hcoll] with x hx
  obtain ⟨q, v, h⟩ := flex_exists_orbit hx
  refine ⟨?_, q, v, (regularOn_iff _ _ _).2 fun t _ => h.1 t, fun t => ?_⟩
  · rw [flexFlow_eq hx h]
    exact Prod.ext h.2.1 (Subtype.ext h.2.2)
  · rw [flexFlow_eq hx h]
    exact ⟨rfl, rfl⟩

end Flex

alias exists_uBilliardFlow := Flex.exists_uBilliardFlow

end Model

end HardBallsBox
