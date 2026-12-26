-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.PhaseFolding
public import HardBallsBox.Proofs.FoldTrajectory
public import HardBallsBox.Proofs.SimpleCrossings
public import HardBallsBox.Proofs.Liouville
public import HardBallsBox.Proofs.Folding
public import HardBallsBox.Proofs.Trajectory
public import HardBallsBox.Proofs.Conormal

/-!
# The physical flow is a factor of the unfolded flow

A regular unfolded trajectory is determined by its reduced initial state. At every fixed time the
states whose ball coordinates lie on a fold form a null set: the shear `(q, V) ↦ (q + s V, V)`
preserves the product measure, along its orbits the bad parameters are isolated from the right, and
Fubini's theorem applies. Off this null set the folded trajectory is the physical trajectory of the
folded state, by the uniqueness of regular trajectories.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Model

namespace Semi

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-! ### Translated unfolded trajectories -/

omit [Fintype ι] [LinearOrder ι] in
theorem shiftVec_apply (n : Fin ν → ℤ) (s : Fin ν) : M.shiftVec n s = n s * M.period s := rfl

/-- The relative position of a contact changes by a lattice vector under a translation. -/
theorem exists_relVel_eq_shiftVec {h : Conf ι ν} (hh : h ∈ M.utranslations) (e : M.Symbol) :
    ∃ k : Fin ν → ℤ, e.relVel h = M.shiftVec k := by
  have h1 : ∀ s, ∃ k : ℤ, h e.i s - ((e.ε s : ℤ) : ℝ) * h e.j s = k * M.period s := by
    intro s
    by_cases hs : s ∈ M.box
    · obtain ⟨a, ha⟩ := hh.1 s hs e.i
      obtain ⟨b, hb⟩ := hh.1 s hs e.j
      refine ⟨a - (e.ε s : ℤ) * b, ?_⟩
      rw [ha, hb, period, ite_eq_left hs]
      push_cast
      ring
    · obtain ⟨c, hc⟩ := hh.2 s hs
      obtain ⟨a, ha⟩ := hc e.i
      obtain ⟨b, hb⟩ := hc e.j
      refine ⟨a - b, ?_⟩
      rw [ha, hb, period, ite_eq_right hs, e.parity s hs]
      push_cast
      ring
  choose k hk using h1
  refine ⟨k, ?_⟩
  ext s
  rw [relVel_apply, shiftVec_apply, hk]

omit [Fintype ι] [LinearOrder ι] in
theorem shiftVec_sub (n k : Fin ν → ℤ) : M.shiftVec (n - k) = M.shiftVec n - M.shiftVec k := by
  ext s
  rw [PiLp.sub_apply, shiftVec_apply, shiftVec_apply, shiftVec_apply, Pi.sub_apply]
  push_cast
  ring

variable {M} in
/-- A translation of the unfolded torus carries regular trajectories to regular trajectories. -/
theorem uregular_add_translation {q v : ℝ → Conf ι ν} (hq : M.IsURegularTrajectoryOn univ q v)
    {h : Conf ι ν} (hh : h ∈ M.utranslations) :
    M.IsURegularTrajectoryOn univ (fun t => q t + h) v := by
  choose k hk using exists_relVel_eq_shiftVec M hh
  have h1 : ∀ (c c' : M.Contact) (p : Conf ι ν), c'.e = c.e → c'.n = c.n - k c.e →
      c.rel (p + h) = c'.rel p := by
    intro c c' p he hn
    unfold Contact.rel
    rw [he, hn, map_add, hk, shiftVec_sub]
    abel
  rw [regularOn_iff] at hq ⊢
  intro t ht
  obtain ⟨vm, ε, hε, hl, hr, hcase⟩ := hq t ht
  refine ⟨vm, ε, hε, fun u hu => ⟨(hl u hu).1, ?_⟩, fun u hu => ⟨(hr u hu).1, ?_⟩, ?_⟩
  · change q u + h = q t + h + (u - t) • vm
    rw [(hl u hu).2]; abel
  · change q u + h = q t + h + (u - t) • v t
    rw [(hr u hu).2]; abel
  · rcases hcase with ⟨hv, hs⟩ | ⟨c, hc, hneg, hout⟩
    · refine Or.inl ⟨hv, fun c => ?_⟩
      rw [h1 c ⟨c.e, c.n - k c.e, c.lt⟩ (q t) rfl rfl]
      exact hs _
    · have h2 : (⟨c.e, c.n + k c.e, c.lt⟩ : M.Contact).rel (q t + h) = c.rel (q t) :=
        h1 _ _ _ rfl (by simp)
      refine Or.inr ⟨⟨c.e, c.n + k c.e, c.lt⟩, ⟨by rw [h2]; exact hc.1, fun c' hc' => ?_⟩, ?_, ?_⟩
      · rw [h1 c' ⟨c'.e, c'.n - k c'.e, c'.lt⟩ (q t) rfl rfl]
        refine hc.2 _ fun h3 => hc' ?_
        subst h3
        cases c'
        simp
      · rw [h2]; exact hneg
      · rw [hout]
        unfold Contact.out
        rw [h2]

variable {M} in
/-- A regular trajectory stays regular when the clock is shifted. -/
theorem uregular_shift_time {q v : ℝ → Conf ι ν} (hq : M.IsURegularTrajectoryOn univ q v) (r : ℝ) :
    M.IsURegularTrajectoryOn univ (fun t => q (t + r)) (fun t => v (t + r)) := by
  intro t _
  obtain ⟨hadm, vm, ε, hε, hl, hr, hcase⟩ := hq (t + r) (mem_univ _)
  refine ⟨hadm, vm, ε, hε, fun u hu => ?_, fun u hu => ?_, hcase⟩
  · obtain ⟨h1, h2⟩ := hl (u + r) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨h1, ?_⟩
    change q (u + r) = q (t + r) + (u - t) • vm
    rw [h2, add_sub_add_right_eq_sub]
  · obtain ⟨h1, h2⟩ := hr (u + r) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    refine ⟨h1, ?_⟩
    change q (u + r) = q (t + r) + (u - t) • v (t + r)
    rw [h2, add_sub_add_right_eq_sub]

/-! ### Uniqueness of unfolded trajectories -/

/-- The incoming velocity `a` and the outgoing velocity `b` at the unfolded position `p`. -/
def UPassage (p a b : Conf ι ν) : Prop :=
  (b = a ∧ M.UStrict p) ∨ ∃ c : M.Contact, c.Only p ∧ inner ℝ (c.rel p) (c.e.relVel a) < 0 ∧
    b = c.out p a

variable {M} in
/-- At a given position the incoming and the outgoing velocity determine each other. -/
theorem UPassage.eq_iff {p a b a' b' : Conf ι ν} (h : UPassage M p a b)
    (h' : UPassage M p a' b') : a = a' ↔ b = b' := by
  rcases h with ⟨h1, h2⟩ | ⟨c, hc, -, h2⟩ <;> rcases h' with ⟨h1', h2'⟩ | ⟨c', hc', -, h2'⟩
  · rw [h1, h1']
  · exact absurd hc'.1 (h2 c').ne'
  · exact absurd hc.1 (h2' c).ne'
  · obtain rfl : c' = c := by
      by_contra hne
      exact absurd hc'.1 (hc.2 c' hne).ne'
    rw [h2, h2']
    refine ⟨fun h => by rw [h], fun h => ?_⟩
    rw [← out_out c' p a hc.1, h, out_out c' p a' hc.1]

variable {M} in
/-- Around every time, two regular unfolded trajectories agree everywhere or nowhere. -/
theorem uregular_local_unique {q v q' v' : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn univ q v)
    (h' : M.IsURegularTrajectoryOn univ q' v') (t : ℝ) :
    ∃ ε > 0, ∀ u ∈ Ioo (t - ε) (t + ε),
      (q u = q' u ∧ v u = v' u) ↔ (q t = q' t ∧ v t = v' t) := by
  rw [regularOn_iff] at h h'
  obtain ⟨a, ε, hε, hl, hr, hc⟩ := h t (mem_univ t)
  obtain ⟨a', ε', hε', hl', hr', hc'⟩ := h' t (mem_univ t)
  have key : q t = q' t → (a = a' ↔ v t = v' t) := by
    intro hqt
    have h1 : UPassage M (q t) a (v t) := hc
    have h2 : UPassage M (q t) a' (v' t) := by rw [hqt]; exact hc'
    exact h1.eq_iff h2
  refine ⟨min ε ε', lt_min hε hε', fun u hu => ?_⟩
  have hm1 := min_le_left ε ε'
  have hm2 := min_le_right ε ε'
  rcases lt_or_ge u t with hut | hut
  · obtain ⟨e1, e2⟩ := hl u ⟨by linarith [hu.1], hut⟩
    obtain ⟨e1', e2'⟩ := hl' u ⟨by linarith [hu.1], hut⟩
    rw [e1, e2, e1', e2']
    constructor
    · rintro ⟨h1, h2⟩
      rw [h2] at h1
      have h3 := add_right_cancel h1
      exact ⟨h3, (key h3).1 h2⟩
    · rintro ⟨h1, h2⟩
      have h3 := (key h1).2 h2
      exact ⟨by rw [h1, h3], h3⟩
  · obtain ⟨e1, e2⟩ := hr u ⟨hut, by linarith [hu.2]⟩
    obtain ⟨e1', e2'⟩ := hr' u ⟨hut, by linarith [hu.2]⟩
    rw [e1, e2, e1', e2']
    constructor
    · rintro ⟨h1, h2⟩
      rw [h2] at h1
      exact ⟨add_right_cancel h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [h1, h2], h2⟩

variable {M} in
/-- A regular unfolded trajectory is determined by its state at time `0`. -/
theorem uregular_unique {q v q' v' : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn univ q v)
    (h' : M.IsURegularTrajectoryOn univ q' v') (hq : q 0 = q' 0) (hv : v 0 = v' 0) (t : ℝ) :
    q t = q' t ∧ v t = v' t := by
  set A : Set ℝ := {t | q t = q' t ∧ v t = v' t} with hA
  have hnhds : ∀ t, ∀ᶠ u in 𝓝 t, u ∈ A ↔ t ∈ A := by
    intro t
    obtain ⟨ε, hε, h1⟩ := uregular_local_unique h h' t
    filter_upwards [Ioo_mem_nhds (show t - ε < t by linarith) (show t < t + ε by linarith)]
      with u hu using h1 u hu
  have hopen : IsOpen A := isOpen_iff_mem_nhds.2 fun t ht => by
    filter_upwards [hnhds t] with u hu using hu.2 ht
  have hclosed : IsClosed A := isOpen_compl_iff.1 <| isOpen_iff_mem_nhds.2 fun t ht => by
    filter_upwards [hnhds t] with u hu using fun hu' => ht (hu.1 hu')
  have huniv : A = univ := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, hq, hv⟩
  have : t ∈ A := huniv ▸ mem_univ t
  exact this

/-! ### The folds -/

/-- The classes with a ball coordinate on a fold. -/
def foldWalls : Set M.UReduced :=
  {p | ∃ q, M.uproj q = p ∧ ∃ i, ∃ s ∈ M.box, ∃ k : ℤ, q i s = k * M.width s}

omit [Fintype ι] [LinearOrder ι] in
/-- Being on a fold does not depend on the representative. -/
theorem on_fold_add {q h : Conf ι ν} (hh : h ∈ M.utranslations) {i : ι} {s : Fin ν}
    (hs : s ∈ M.box) (hq : ∃ k : ℤ, (q + h) i s = k * M.width s) :
    ∃ k : ℤ, q i s = k * M.width s := by
  obtain ⟨k, hk⟩ := hq
  obtain ⟨n, hn⟩ := hh.1 s hs i
  refine ⟨k - 2 * n, ?_⟩
  simp only [Pi.add_apply, PiLp.add_apply] at hk
  push_cast
  linear_combination hk - hn

omit [Fintype ι] [LinearOrder ι] in
theorem uproj_mem_foldWalls {q : Conf ι ν} : M.uproj q ∈ foldWalls M ↔
    ∃ i, ∃ s ∈ M.box, ∃ k : ℤ, q i s = k * M.width s := by
  refine ⟨?_, fun h => ⟨q, rfl, h⟩⟩
  rintro ⟨p, hp, i, s, hs, hk⟩
  have h1 : -q + p ∈ M.utranslations := QuotientAddGroup.eq.1 hp.symm
  refine ⟨i, s, hs, on_fold_add M h1 hs ?_⟩
  rwa [add_neg_cancel_left]

/-- The multiples of a positive number form a closed set. -/
theorem isClosed_multiples {a : ℝ} (ha : 0 < a) : IsClosed {x : ℝ | ∃ k : ℤ, x = k * a} := by
  have h : {x : ℝ | ∃ k : ℤ, x = k * a} = (fun x => x / a) ⁻¹' range ((↑) : ℤ → ℝ) := by
    ext x
    simp only [mem_ofPred_eq, mem_preimage, mem_range]
    refine exists_congr fun k => ?_
    rw [eq_div_iff ha.ne', eq_comm]
  rw [h]
  exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage (continuous_id.div_const a)

theorem isClosed_foldWalls : IsClosed (foldWalls M) := by
  have h1 : IsQuotientMap (M.uproj : Conf ι ν → M.UReduced) := 
    QuotientAddGroup.isQuotientMap_mk _
  rw [← h1.isClosed_preimage]
  have h2 : M.uproj ⁻¹' foldWalls M =
      ⋃ i, ⋃ s, ⋃ _ : s ∈ M.box, {q : Conf ι ν | ∃ k : ℤ, q i s = k * M.width s} := by
    ext q
    rw [mem_preimage, uproj_mem_foldWalls]
    simp only [mem_iUnion, mem_ofPred_eq, exists_prop]
  rw [h2]
  refine isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun s =>
    isClosed_iUnion_of_finite fun hs => ?_
  exact (isClosed_multiples (M.width_pos hs)).preimage (continuous_ball_coord i s)

/-- A line that starts on a multiple of `a` with nonzero speed, or off the multiples, meets no
multiple for a short time. -/
theorem eventually_off_multiples {a : ℝ} (ha : 0 < a) (x w : ℝ)
    (h : (∃ k : ℤ, x = k * a) → w ≠ 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ¬ ∃ k : ℤ, x + r * w = k * a := by
  have hc : Tendsto (fun r : ℝ => x + r * w) (𝓝[>] 0) (𝓝 x) := by
    have h1 : Continuous fun r : ℝ => x + r * w := by fun_prop
    have h2 := h1.tendsto 0
    simp only [zero_mul, add_zero] at h2
    exact h2.mono_left nhdsWithin_le_nhds
  by_cases hx : ∃ k : ℤ, x = k * a
  · obtain ⟨k₀, hk₀⟩ := hx
    have hw := h ⟨k₀, hk₀⟩
    filter_upwards [hc (Ioo_mem_nhds (show x - a < x by linarith) (show x < x + a by linarith)),
      self_mem_nhdsWithin] with r hr hr0
    rintro ⟨k, hk⟩
    have hr' : x + r * w ∈ Ioo (x - a) (x + a) := hr
    rw [hk, hk₀] at hr'
    have h1 : (k₀ : ℝ) - 1 < k := by
      refine lt_of_mul_lt_mul_right ?_ ha.le
      linarith [hr'.1]
    have h2 : (k : ℝ) < k₀ + 1 := by
      refine lt_of_mul_lt_mul_right ?_ ha.le
      linarith [hr'.2]
    have h3 : k = k₀ := by
      have h4 : k₀ - 1 < k := by exact_mod_cast h1
      have h5 : k < k₀ + 1 := by exact_mod_cast h2
      omega
    rw [h3, hk₀] at hk
    have h4 : r * w = 0 := by linarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · exact (ne_of_gt hr0) h5
    · exact hw h5
  · exact hc ((isClosed_multiples ha).isOpen_compl.mem_nhds hx)

/-! ### A Fubini argument along the lines of a flow -/

/-- A measurable set of a group that every orbit of a one-parameter family of translations meets in
countably many parameters is a null set. -/
theorem null_of_countable_lines {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (μ : Measure G) [SFinite μ] [μ.IsAddRightInvariant] {φ : ℝ → G} (hφ : Continuous φ)
    {B : Set G} (hB : MeasurableSet B) (h : ∀ p, {s | p + φ s ∈ B}.Countable) : μ B = 0 := by
  set E : Set (ℝ × G) := {x | x.2 + φ x.1 ∈ B} with hE
  have hEm : MeasurableSet E := by
    have h1 : Continuous fun x : ℝ × G => x.2 + φ x.1 :=
      continuous_snd.add (hφ.comp continuous_fst)
    exact h1.measurable hB
  have h0 : ((volume : Measure ℝ).prod μ) E = 0 := by
    rw [Measure.prod_apply_symm hEm, lintegral_eq_zero_of_ae_eq_zero]
    exact Eventually.of_forall fun p => (h p).measure_zero volume
  obtain ⟨s, hs⟩ := (Measure.measure_ae_null_of_prod_null h0).exists
  have h2 : μ ((fun p => p + φ s) ⁻¹' B) = 0 := hs
  rwa [measure_preimage_add_right] at h2

/-- A set of real numbers with a gap to the right of each of its points is countable. -/
theorem countable_of_right_gaps {C : Set ℝ}
    (h : ∀ s ∈ C, ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ, s + r ∉ C) : C.Countable := by
  have h0 : C ⊆ {x ∈ C | 𝓝[C ∩ Ioi x] x = ⊥} := by
    intro s hs
    refine ⟨hs, ?_⟩
    obtain ⟨δ, hδ, h1⟩ := h s hs
    rw [← empty_mem_iff_bot, mem_nhdsWithin]
    refine ⟨Iio (s + δ), isOpen_Iio, by simpa using hδ, ?_⟩
    rintro u ⟨hu1, hu2, hu3⟩
    have hu1' : u < s + δ := hu1
    have hu3' : s < u := hu3
    refine (h1 (u - s) ⟨by linarith, by linarith⟩ ?_).elim
    rwa [add_sub_cancel]
  exact countable_setOfPred_isolated_right_within.mono h0

/-! ### Almost no state is on a fold at a given time -/

/-- The orbit of `x` is a regular trajectory. -/
def HasOrbit (T : ℝ → M.UPhase → M.UPhase) (x : M.UPhase) : Prop :=
  T 0 x = x ∧ ∃ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn univ q v ∧
    ∀ t, M.uproj (q t) = (T t x).1 ∧ v t = (T t x).2.1

/-- The orbits of `x` cross the folds with nonzero speed. -/
def CrossesFolds (x : M.UPhase) : Prop :=
  ∀ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn univ q v → M.uproj (q 0) = x.1 → v 0 = x.2.1 →
    ∀ t, ∀ i, ∀ s ∈ M.box, (∃ k : ℤ, q t i s = k * M.width s) → v t i s ≠ 0

variable {M} in
/-- When the state `x` is moved a short way along its velocity, its orbit is off the folds at time
`t`. -/
theorem exists_right_gap {T : ℝ → M.UPhase → M.UPhase} {x : M.UPhase} (hx : HasOrbit M T x)
    (hx' : CrossesFolds M x) (t : ℝ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ r ∈ Ioo (0 : ℝ) δ, ∀ y : M.UPhase,
      y.1 = x.1 + M.uproj (r • x.2.1) → y.2 = x.2 → HasOrbit M T y →
        (T t y).1 ∉ foldWalls M := by
  obtain ⟨hx0, q, v, hq, hqv⟩ := hx
  have h1 : M.uproj (q 0) = x.1 := by rw [(hqv 0).1, hx0]
  have h2 : v 0 = x.2.1 := by rw [(hqv 0).2, hx0]
  obtain ⟨-, -, ε, hε, -, hr, -⟩ := hq 0 (mem_univ _)
  obtain ⟨-, -, ε', hε', -, hr', -⟩ := hq t (mem_univ _)
  have h3 : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i, ∀ s, s ∈ M.box →
      ¬ ∃ k : ℤ, q t i s + r * v t i s = k * M.width s :=
    eventually_all.2 fun i => eventually_all.2 fun s => by
      by_cases hs : s ∈ M.box
      · filter_upwards [eventually_off_multiples (M.width_pos hs) (q t i s) (v t i s)
          (hx' q v hq h1 h2 t i s hs)] with r hr _ using hr
      · exact Eventually.of_forall fun r h => (hs h).elim
  obtain ⟨δ, hδ, h4⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h3
  have hδ' : 0 < δ := hδ
  refine ⟨min δ (min ε ε'), lt_min hδ' (lt_min hε hε'), ?_⟩
  rintro r ⟨hr0, hr1⟩ y hy1 hy2 ⟨hy0, q', v', hq', hqv'⟩ hmem
  have hr2 : r < δ := hr1.trans_le (min_le_left _ _)
  have hr3 : r < ε := hr1.trans_le ((min_le_right _ _).trans (min_le_left _ _))
  have hr4 : r < ε' := hr1.trans_le ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨e1, e2⟩ := hr r ⟨hr0.le, by linarith⟩
  obtain ⟨-, e4⟩ := hr' (t + r) ⟨by linarith, by linarith⟩
  have h5 : M.uproj (q r) = M.uproj (q' 0) := by
    rw [(hqv' 0).1, hy0, hy1, ← h1, ← h2, e2, sub_zero]
    rfl
  have h6 : -q r + q' 0 ∈ M.utranslations := QuotientAddGroup.eq.1 h5
  have h7 : v r = v' 0 := by rw [e1, h2, (hqv' 0).2, hy0, hy2]
  obtain ⟨h8, -⟩ := uregular_unique (uregular_add_translation (uregular_shift_time hq r) h6) hq'
    (by simp only [zero_add, add_neg_cancel_left]) (by simpa only [zero_add] using h7) t
  rw [← (hqv' t).1, uproj_mem_foldWalls] at hmem
  obtain ⟨i, s, hs, hk⟩ := hmem
  rw [← h8] at hk
  obtain ⟨k, hk'⟩ := on_fold_add M h6 hs hk
  refine h4 ⟨hr0, hr2⟩ i s hs ⟨k, ?_⟩
  rw [← hk', e4, add_sub_cancel_left]
  simp only [Pi.add_apply, PiLp.add_apply, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]

omit [LinearOrder ι] in
/-- The normalized measure of the unfolded system has a density with respect to the product of the
Haar measure and the measure on the velocity sphere. -/
theorem uliouville_absolutelyContinuous :
    M.uliouville ≪ (Measure.addHaar : Measure M.UReduced).prod M.sphereMeasure := by
  unfold uliouville uliouville₀
  exact Measure.smul_absolutelyContinuous.trans
    (Measure.restrict_le_self.absolutelyContinuous.prod Measure.AbsolutelyContinuous.rfl)

variable {M} in
/-- At every fixed time almost every state has no ball coordinate on a fold. -/
theorem ae_off_foldWalls {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (t : ℝ) :
    ∀ᵐ x ∂M.uliouville, (T t x).1 ∉ foldWalls M := by
  have hgood : ∀ᵐ x ∂M.uliouville, HasOrbit M T x ∧ CrossesFolds M x := by
    filter_upwards [hT.trajectory, M.ae_simple_crossings hT] with x h1 h2
    exact ⟨h1, fun q v hq h3 h4 t i s hs hk => (h2 q v hq h3 h4 t i s hs hk).2.1⟩
  obtain ⟨N, hN, hNm, hN0⟩ := exists_measurable_superset_of_null (ae_iff.1 hgood)
  have hgood' : ∀ x ∉ N, HasOrbit M T x ∧ CrossesFolds M x := by
    intro x hx
    by_contra h
    exact hx (hN h)
  have hTm : Measurable fun x : M.UPhase => (T t x).1 :=
    (hT.measurable.comp measurable_prodMk_left).fst
  set A : Set M.UPhase := Nᶜ ∩ (fun x => (T t x).1) ⁻¹' foldWalls M with hA
  have hAm : MeasurableSet A := hNm.compl.inter (hTm (isClosed_foldWalls M).measurableSet)
  have hA0 : ((Measure.addHaar : Measure M.UReduced).prod M.sphereMeasure) A = 0 := by
    rw [Measure.prod_apply_symm hAm, lintegral_eq_zero_of_ae_eq_zero]
    refine Eventually.of_forall fun V => ?_
    have hφ : Continuous fun s : ℝ => M.uproj (s • V.1) :=
      QuotientAddGroup.continuous_mk.comp (continuous_id.smul continuous_const)
    refine null_of_countable_lines _ hφ (measurable_prodMk_right hAm) fun p => ?_
    refine countable_of_right_gaps fun s hs => ?_
    have hs' : (p + M.uproj (s • V.1), V) ∈ A := hs
    obtain ⟨h1, h2⟩ := hgood' _ hs'.1
    obtain ⟨δ, hδ, h3⟩ := exists_right_gap h1 h2 t
    refine ⟨δ, hδ, fun r hr hmem => ?_⟩
    have hmem' : (p + M.uproj ((s + r) • V.1), V) ∈ A := hmem
    refine h3 r hr (p + M.uproj ((s + r) • V.1), V) ?_ rfl (hgood' _ hmem'.1).1 hmem'.2
    change p + M.uproj ((s + r) • V.1) = p + M.uproj (s • V.1) + M.uproj (r • V.1)
    rw [add_smul, add_assoc]
    rfl
  have hA1 : M.uliouville A = 0 := uliouville_absolutelyContinuous M hA0
  filter_upwards [compl_mem_ae_iff.2 hN0, compl_mem_ae_iff.2 hA1] with x h1 h2 h3
  exact h2 ⟨h1, h3⟩

/-! ### The factor map -/

set_option linter.unusedVariables false in
/-- Proposition 2.4 (1): the physical flow is a factor of the unfolded flow. -/
theorem folding_semiconj (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hne : (interior M.confSpace).Nonempty) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) {S : ℝ → M.Phase → M.Phase} (hS : M.IsBilliardFlow S)
    {π : M.UPhase → M.Phase} (hπ : Measurable π)
    (hπ' : ∀ (q : Conf ι ν) (V : M.velSpace), (π (M.uproj q, V)).1 = M.proj (M.foldConf q) ∧
      (π (M.uproj q, V)).2.1 = M.foldVel q V) (t : ℝ) :
    ∀ᵐ x ∂M.uliouville, π (T t x) = S t (π x) := by
  obtain ⟨π₀, -, hf, hmp, -⟩ := M.exists_phase_folding hν hN hne
  have hππ : π = π₀ := by
    funext x
    obtain ⟨p, V⟩ := x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective p
    exact Prod.ext ((hπ' q V).1.trans (hf q V).1.symm)
      (Subtype.ext ((hπ' q V).2.trans (hf q V).2.symm))
  rw [← hππ] at hmp
  filter_upwards [hT.trajectory, M.ae_simple_crossings hT,
    hmp.quasiMeasurePreserving.ae hS.trajectory, ae_off_foldWalls hT 0, ae_off_foldWalls hT t]
    with x hx hsimple hy h0 ht
  obtain ⟨hx0, q, v, hq, hqv⟩ := hx
  obtain ⟨hy0, q', v', hq', hqv'⟩ := hy
  have hx1 : M.uproj (q 0) = x.1 := by rw [(hqv 0).1, hx0]
  have hx2 : v 0 = x.2.1 := by rw [(hqv 0).2, hx0]
  obtain ⟨w, hw, hwt⟩ := M.regular_of_unfolded isOpen_univ hq
    fun τ _ i s hs hk => hsimple q v hq hx1 hx2 τ i s hs hk
  have key : ∀ τ, (T τ x).1 ∉ foldWalls M →
      (π (T τ x)).1 = M.proj (M.foldConf (q τ)) ∧ (π (T τ x)).2.1 = w τ := by
    intro τ hτ
    rw [← (hqv τ).1, uproj_mem_foldWalls] at hτ
    have h1 : T τ x = (M.uproj (q τ), (T τ x).2) := Prod.ext (hqv τ).1.symm rfl
    have h2 := hπ' (q τ) (T τ x).2
    rw [← h1, ← (hqv τ).2] at h2
    refine ⟨h2.1, h2.2.trans (hwt τ (mem_univ _) fun i s hs k hk => hτ ⟨i, s, hs, k, hk⟩).symm⟩
  have hw' : M.IsRegularTrajectory (fun τ => M.foldConf (q τ)) w := hw
  obtain ⟨k1, k2⟩ := key 0 h0
  rw [hx0] at k1 k2
  obtain ⟨k3, k4⟩ := key t ht
  have h1 : M.proj (M.foldConf (q 0)) = M.proj (q' 0) := by rw [(hqv' 0).1, hy0, k1]
  have h2 : w 0 = v' 0 := by rw [(hqv' 0).2, hy0, k2]
  have hh : -M.foldConf (q 0) + q' 0 ∈ M.translations := QuotientAddGroup.eq.1 h1
  obtain ⟨h3, h4⟩ := (hw'.add_translation hh).unique hq' (by abel) h2 t
  refine Prod.ext ?_ (Subtype.ext ?_)
  · rw [k3, ← (hqv' t).1]
    refine QuotientAddGroup.eq.2 ?_
    have h5 : -M.foldConf (q t) + q' t = -M.foldConf (q 0) + q' 0 := by rw [← h3]; abel
    rw [h5]
    exact hh
  · rw [k4, ← (hqv' t).2, h4]

end Semi

alias folding_semiconj := Semi.folding_semiconj

end Model

end HardBallsBox
