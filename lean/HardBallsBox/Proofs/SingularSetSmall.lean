-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.SlimBase
public import HardBallsBox.Proofs.SingularVisits
public import HardBallsBox.Proofs.TubeLimsup
public import HardBallsBox.Proofs.BackwardCuts
public import HardBallsBox.Proofs.CutVolume

/-!
# The volume of the states whose orbit comes near a singularity at an arbitrary time

The states of a small ball whose orbit comes near a singularity after `k` steps are sorted by the
number `m` of the visits to the open set `U` up to that time. The ball lies in `U`, so that for a
given final state and a given `m` there is at most one `k` and at most one initial state, up to the
lattice of the periods. The flow preserves the volume. So the states with a given `m` have at most the
volume of a tube of radius `C ε θ ^ m` around finitely many Lipschitz graphs, and the sum over `m` is
a geometric series. This gives the bound `O(ε)`, and it makes the part with many visits small.

For a fixed `m` the final states with at most `m` visits after an initial state in a closed set form a
set whose indicator function is upper semicontinuous at almost every state that runs into a
singularity soon: such a state has more than `m` visits in its past, and so have the states near it,
so that only finitely many numbers of steps matter. When the closed sets decrease to a set that almost
no such state has met in the past, the indicator functions tend to zero almost everywhere on the
graphs, and the volume of the tube is `o(ε)`.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal Pointwise

namespace Model

namespace Ssml

open Cuts

/-! ### Maps that preserve the volume, piece by piece -/

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- The preimage of a measurable set in an open set on which the map is continuous. -/
theorem ssml_measurable_preimage {D : Set E} (hD : IsOpen D) {F : E → E} (hc : ContinuousOn F D)
    {B : Set E} (hB : MeasurableSet B) : MeasurableSet (D ∩ F ⁻¹' B) := by
  have h1 : MeasurableSet ((D.domRestrict F) ⁻¹' B) := hc.domRestrict.measurable hB
  have h2 := hD.measurableSet.subtype_image h1
  convert h2 using 1
  ext x
  exact ⟨fun h => ⟨⟨x, h.1⟩, h.2, rfl⟩, fun ⟨z, hz, hx⟩ => hx ▸ ⟨z.2, hz⟩⟩

/-- Countably many injective maps with derivatives of determinant one on measurable pieces, when the
images of the pieces are disjoint. -/
theorem ssml_measure_le_pieces {J : Type*} [Countable J] {D : J → Set E} (hD : ∀ j, IsOpen (D j))
    {F : J → E → E} (hinj : ∀ j, InjOn (F j) (D j))
    (hF : ∀ j, ∀ y ∈ D j, ∃ L : E →L[ℝ] E, HasFDerivAt (F j) L y ∧ |L.det| = 1) {Q : J → Set E}
    (hQ : ∀ j, MeasurableSet (Q j)) (hQD : ∀ j, Q j ⊆ D j)
    (hdisj : ∀ j j', ∀ y ∈ Q j, ∀ y' ∈ Q j', F j y = F j' y' → j = j') {A : J → Set E}
    (hA : ∀ j, A j ⊆ Q j) {T : Set E} (hT : ∀ j, ∀ y ∈ A j, F j y ∈ T) : μ (⋃ j, A j) ≤ μ T := by
  classical
  have hXm : ∀ j, MeasurableSet (F j '' Q j) := by
    intro j
    choose! L hL hdet using hF j
    exact measurable_image_of_fderivWithin (hQ j)
      (fun x hx => (hL x (hQD j hx)).hasFDerivWithinAt) ((hinj j).mono (hQD j))
  have hXd : Pairwise (Function.onFun Disjoint fun j => F j '' Q j) := by
    intro j j' hne
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨y, hy, rfl⟩ ⟨y', hy', h⟩
    exact hne (hdisj j j' y hy y' hy' h.symm)
  calc μ (⋃ j, A j) ≤ ∑' j, μ (A j) := measure_iUnion_le _
    _ ≤ ∑' j, μ.restrict T (F j '' Q j) := by
        refine tsum_le_tsum fun j => ?_
        rw [Measure.restrict_apply (hXm j)]
        refine (cut_measure_le_image μ (hD j) (hinj j) (hF j) ((hA j).trans (hQD j))).trans
          (measure_mono ?_)
        rintro _ ⟨y, hy, rfl⟩
        exact ⟨⟨y, hA j hy, rfl⟩, hT j y hy⟩
    _ = μ.restrict T (⋃ j, F j '' Q j) := (measure_iUnion hXd hXm).symm
    _ ≤ μ.restrict T univ := measure_mono (subset_univ _)
    _ = μ T := by rw [Measure.restrict_apply_univ]

end Volume

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {ν : ℕ} {M : Model ι ν}

/-! ### The numbers of the visits -/

/-- Of two pasts of a state the longer one passes through the shorter one. -/
theorem ssml_ap_before {r r' : ℝ} (hr : 0 < r) (hrr : r < r') {y w z : Conf ι ν × Conf ι ν}
    (hy : M.UStrict y.1) (hw : M.UStrict w.1) (h : M.AfterPath r y z) (h' : M.AfterPath r' w z) :
    M.AfterPath (r' - r) w y := by
  have h1 := cut_ap_rest hr hrr (cut_rev_strict (cut_ap_strict h)) (cut_ap_rev hy h)
    (cut_ap_rev hw h')
  have h2 := cut_ap_rev (cut_rev_strict hy) h1
  rwa [cutRev_cutRev, cutRev_cutRev] at h2

/-- The states on the shorter past are states on the longer one. -/
theorem ssml_ap_shift {h : ℝ} (hh : 0 < h) {k k' : ℕ} (hkk : k < k') {w w' z : Conf ι ν × Conf ι ν}
    (hw : M.UStrict w.1) (hw' : M.UStrict w'.1) (H : M.AfterPath (k * h) w z)
    (H' : M.AfterPath (k' * h) w' z) {i : ℕ} (hi : 1 ≤ i) (hik : i ≤ k) {y : Conf ι ν × Conf ι ν}
    (hy : M.AfterPath (i * h) w y) : M.AfterPath (((k' - k + i : ℕ) : ℝ) * h) w' y := by
  have hi0 : 0 < (i : ℝ) * h := mul_pos (by exact_mod_cast hi) hh
  rcases hik.eq_or_lt with rfl | hlt
  · have h1 : y = z := cut_ap_unique hi0 hy H
    rw [h1, Nat.sub_add_cancel hkk.le]
    exact H'
  · have h1 : (i : ℝ) * h < k * h := mul_lt_mul_of_pos_right (by exact_mod_cast hlt) hh
    have h2 := cut_ap_rest hi0 h1 hw hy H
    have h3 : (k : ℝ) * h < k' * h := mul_lt_mul_of_pos_right (by exact_mod_cast hkk) hh
    have h4 := ssml_ap_before (sub_pos.2 h1) (by linarith) (cut_ap_strict hy) hw' h2 H'
    have h5 : ((k' - k + i : ℕ) : ℝ) * h = k' * h - (k * h - i * h) := by
      rw [Nat.cast_add, Nat.cast_sub hkk.le]; ring
    rw [h5]
    exact h4

/-- The longer past has at least as many visits. -/
theorem ssml_visits_le (U : Set M.UPhase) {h : ℝ} (hh : 0 < h) {k k' : ℕ} (hkk : k < k')
    {w w' z : Conf ι ν × Conf ι ν} (hw : M.UStrict w.1) (hw' : M.UStrict w'.1)
    (H : M.AfterPath (k * h) w z) (H' : M.AfterPath (k' * h) w' z) :
    M.pathVisits U h k w ≤ M.pathVisits U h k' w' := by
  refine Set.ncard_le_ncard_of_injOn (fun i => k' - k + i) ?_ ?_
    ((Set.finite_Icc 1 k').subset fun i hi => ⟨hi.1, hi.2.1⟩)
  · rintro i ⟨hi1, hik, y, hy, hyU⟩
    have h1 : 1 ≤ k' - k + i ∧ k' - k + i ≤ k' := by omega
    exact ⟨h1.1, h1.2, y, ssml_ap_shift hh hkk hw hw' H H' hi1 hik hy, hyU⟩
  · intro i _ j _ hij
    simp only at hij
    omega

/-- When the shorter past starts in `U`, then the longer one has more visits. -/
theorem ssml_visits_lt {U : Set M.UPhase} {h : ℝ} (hh : 0 < h) {k k' : ℕ} (hk : 1 ≤ k) (hkk : k < k')
    {w w' z : Conf ι ν × Conf ι ν} (hw : M.UStrict w.1) (hw' : M.UStrict w'.1)
    (hwU : M.toPhase (M.restState w) ∈ U) (H : M.AfterPath (k * h) w z)
    (H' : M.AfterPath (k' * h) w' z) : M.pathVisits U h k w < M.pathVisits U h k' w' := by
  have hinj : Function.Injective fun i : ℕ => k' - k + i := fun i j hij => by
    simp only at hij
    omega
  have hk0 : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast hk) hh
  have h1 : (k : ℝ) * h < k' * h := mul_lt_mul_of_pos_right (by exact_mod_cast hkk) hh
  have h2 := ssml_ap_before hk0 h1 hw hw' H H'
  rw [pathVisits, pathVisits, ← Set.ncard_image_of_injective _ hinj]
  refine Set.ncard_lt_ncard ⟨?_, fun hsub => ?_⟩
    ((Set.finite_Icc 1 k').subset fun i hi => ⟨hi.1, hi.2.1⟩)
  · rintro _ ⟨i, ⟨hi1, hik, y, hy, hyU⟩, rfl⟩
    have h3 : 1 ≤ k' - k + i ∧ k' - k + i ≤ k' := by omega
    exact ⟨h3.1, h3.2, y, ssml_ap_shift hh hkk hw hw' H H' hi1 hik hy, hyU⟩
  · obtain ⟨i, ⟨hi1, -⟩, hi⟩ := hsub (a := k' - k)
      ⟨by omega, by omega, w, by rw [Nat.cast_sub hkk.le, sub_mul]; exact h2, hwU⟩
    simp only at hi
    omega

/-- The states with a given number of visits form a measurable set. -/
theorem ssml_measurable_visits {U : Set M.UPhase} (hU : IsOpen U) {h : ℝ} (hh : 0 < h) (k m : ℕ) :
    MeasurableSet {y : Conf ι ν × Conf ι ν | M.UStrict y.1 ∧ M.pathVisits U h k y = m} := by
  have h1 : ∀ m : ℕ, IsOpen {y : Conf ι ν × Conf ι ν | M.UStrict y.1 ∧ m ≤ M.pathVisits U h k y} := by
    intro m
    refine isOpen_iff_mem_nhds.2 fun y hy => ?_
    have ho : IsOpen {z : Conf ι ν × Conf ι ν | M.UStrict z.1} :=
      Comp.comp_isOpen_strict.preimage continuous_fst
    filter_upwards [cut_visits_lsc hU hh k hy.1, ho.mem_nhds hy.1] with z h2 h3
    exact ⟨h3, hy.2.trans h2⟩
  have h2 : {y : Conf ι ν × Conf ι ν | M.UStrict y.1 ∧ M.pathVisits U h k y = m} =
      {y | M.UStrict y.1 ∧ m ≤ M.pathVisits U h k y} \
        {y | M.UStrict y.1 ∧ m + 1 ≤ M.pathVisits U h k y} := by
    ext y
    constructor
    · rintro ⟨h3, h4⟩
      exact ⟨⟨h3, h4.ge⟩, fun h5 => by have := h5.2; omega⟩
    · rintro ⟨⟨h3, h4⟩, h5⟩
      exact ⟨h3, le_antisymm (not_lt.1 fun h6 => h5 ⟨h3, h6⟩) h4⟩
  rw [h2]
  exact (h1 m).measurableSet.diff (h1 (m + 1)).measurableSet

/-! ### The final states with few visits -/

variable (M) in
/-- The states that are reached from a state of `K` after some number of steps with at most `m` visits to
`U` on the way. -/
@[expose] def ssmlReach (U : Set M.UPhase) (h : ℝ) (K : Set (Conf ι ν × Conf ι ν)) (m : ℕ) :
    Set (Conf ι ν × Conf ι ν) :=
  {z | ∃ k : ℕ, 1 ≤ k ∧ ∃ w ∈ K, M.AfterPath (k * h) w z ∧ M.pathVisits U h k w ≤ m}

/-- The states of a small ball whose orbit comes near a state of `S` with exactly `m` visits to `U` before
that time, at an arbitrary time: their volume is at most the volume of the part of a tube around `S`
that is reached with at most `m` visits. -/
theorem ssml_tube_le {Λ : AddSubgroup (Conf ι ν)} {B : Set (Conf ι ν)} (hΛc : Countable Λ)
    (hΛt : ∀ g ∈ Λ, g ∈ M.utranslations) {ε₁ : ℝ} (hΛd : ∀ g ∈ Λ, ‖g‖ < ε₁ → g = 0)
    (hBm : MeasurableSet B) {R₁ : ℝ} (hBb : ∀ q ∈ B, ‖q‖ ≤ R₁) (hBc : ∀ q, ∃ g ∈ Λ, q + g ∈ B)
    {x₀ : Conf ι ν × Conf ι ν} {ρ : ℝ} (hρ : 2 * ρ < ε₁) {U : Set M.UPhase} (hU : IsOpen U)
    (hball : ∀ y ∈ Metric.closedBall x₀ ρ, M.UStrict y.1 ∧ M.toPhase (M.restState y) ∈ U) {R₂ : ℝ}
    (hvel : ∀ y ∈ Metric.closedBall x₀ ρ, ∀ r z, M.AfterPath r y z → ‖z.2‖ ≤ R₂) {N : ℕ}
    {ℓ₀ ℓ₁ : ℝ} {S : Set (Conf ι ν × Conf ι ν)}
    (hS : ∀ b ∈ Metric.closedBall 0 (max R₁ R₂ + 1), M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ →
      b ∈ S) {h : ℝ} (hh : 0 < h) (K : Set (Conf ι ν × Conf ι ν)) (m : ℕ) {r : ℝ} (hr1 : r ≤ 1) :
    (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) {y ∈ Metric.ball x₀ ρ | y ∈ K ∧
      ∃ k : ℕ, 1 ≤ k ∧ M.pathVisits U h k y = m ∧ ∃ z, M.AfterPath (k * h) y z ∧
        ∃ b, M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧ dist z b ≤ r} ≤
    (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) {z | z ∈ ssmlReach M U h (cutHull Λ K) m ∧
      ∃ s ∈ S, dist z s ≤ r} := by
  have hr : ∀ n : ℕ, 0 < ((n + 1 : ℕ) : ℝ) * h := fun n => mul_pos (by positivity) hh
  set D : ℕ × Λ → Set (Conf ι ν × Conf ι ν) := fun j =>
    cutDom M (((j.1 + 1 : ℕ) : ℝ) * h) ∩ Metric.ball x₀ ρ with hDdef
  set F : ℕ × Λ → Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν := fun j y =>
    cutMap M (((j.1 + 1 : ℕ) : ℝ) * h) y + ((j.2 : Conf ι ν), 0) with hFdef
  set Q : ℕ × Λ → Set (Conf ι ν × Conf ι ν) := fun j =>
    (D j ∩ cutMap M (((j.1 + 1 : ℕ) : ℝ) * h) ⁻¹' {z | z.1 + (j.2 : Conf ι ν) ∈ B}) ∩
      {y | M.UStrict y.1 ∧ M.pathVisits U h (j.1 + 1) y = m} with hQdef
  set A : ℕ × Λ → Set (Conf ι ν × Conf ι ν) := fun j =>
    {y ∈ Q j | y ∈ K ∧ ∃ b, M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
      dist (cutMap M (((j.1 + 1 : ℕ) : ℝ) * h) y) b ≤ r} with hAdef
  have hDo : ∀ j, IsOpen (D j) := fun j => (cut_isOpen_dom (hr j.1)).inter Metric.isOpen_ball
  have hap : ∀ j, ∀ y ∈ D j, M.AfterPath (((j.1 + 1 : ℕ) : ℝ) * h) (y + ((j.2 : Conf ι ν), 0))
      (F j y) := fun j y hy =>
    cut_ap_translate (hΛt _ j.2.2) (cut_after_cutMap (hr j.1) hy.1)
  have hst : ∀ j, ∀ y ∈ D j, M.UStrict (y + (((j : ℕ × Λ).2 : Conf ι ν), 0)).1 := fun j y hy =>
    cut_strict_translate (hΛt _ j.2.2) hy.1.1
  have hinU : ∀ j, ∀ y ∈ D j, M.toPhase (M.restState (y + (((j : ℕ × Λ).2 : Conf ι ν), 0))) ∈ U := by
    intro j y hy
    rw [cut_toPhase_translate (hΛt _ j.2.2)]
    exact (hball y (Metric.ball_subset_closedBall hy.2)).2
  refine le_trans (measure_mono ?_) (ssml_measure_le_pieces Measure.addHaar hDo (F := F) ?_ ?_
    (Q := Q) ?_ ?_ ?_ (A := A) ?_ ?_)
  · rintro y ⟨hy, hyK, k, hk, hkm, z, hz, b, hb, hzb⟩
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    have hys := (hball y (Metric.ball_subset_closedBall hy)).1
    obtain ⟨g, hg, h1⟩ := hBc z.1
    have h2 := cutMap_eq (hr n) hz
    refine mem_iUnion.2 ⟨(n, ⟨g, hg⟩), ⟨⟨⟨⟨⟨hys, z, hz⟩, hy⟩, ?_⟩, hys, hkm⟩, hyK, b, hb, ?_⟩⟩
    · change (cutMap M (((n + 1 : ℕ) : ℝ) * h) y).1 + g ∈ B
      rw [h2]; exact h1
    · change dist (cutMap M (((n + 1 : ℕ) : ℝ) * h) y) b ≤ r
      rw [h2]; exact hzb
  · intro j y hy y' hy' heq
    exact cut_injOn (hr j.1) hy.1 hy'.1 (add_right_cancel heq)
  · intro j y hy
    obtain ⟨L, h1, h2⟩ := (cut_hasFDerivAt (hr j.1) hy.1).2
    exact ⟨L, h1.add_const _, h2⟩
  · intro j
    refine MeasurableSet.inter (ssml_measurable_preimage (hDo j) (fun y hy =>
      (cut_continuousAt (hr j.1) hy.1).continuousWithinAt) ?_) (ssml_measurable_visits hU hh _ m)
    have h1 : Continuous fun z : Conf ι ν × Conf ι ν => z.1 + (j.2 : Conf ι ν) :=
      continuous_fst.add continuous_const
    exact h1.measurable hBm
  · exact fun j y hy => hy.1.1
  · rintro j j' y hy y' hy' heq
    have h1 := hap j y hy.1.1
    have h2 := hap j' y' hy'.1.1
    rw [← heq] at h2
    have e1 : M.pathVisits U h (j.1 + 1) (y + ((j.2 : Conf ι ν), 0)) = m := by
      rw [cut_visits_translate (hΛt _ j.2.2)]; exact hy.2.2
    have e2 : M.pathVisits U h (j'.1 + 1) (y' + ((j'.2 : Conf ι ν), 0)) = m := by
      rw [cut_visits_translate (hΛt _ j'.2.2)]; exact hy'.2.2
    have hjj : j.1 = j'.1 := by
      rcases lt_trichotomy j.1 j'.1 with h3 | h3 | h3
      · have h4 := ssml_visits_lt hh (by omega) (Nat.add_lt_add_right h3 1) (hst j y hy.1.1)
          (hst j' y' hy'.1.1) (hinU j y hy.1.1) h1 h2
        omega
      · exact h3
      · have h4 := ssml_visits_lt hh (by omega) (Nat.add_lt_add_right h3 1) (hst j' y' hy'.1.1)
          (hst j y hy.1.1) (hinU j' y' hy'.1.1) h2 h1
        omega
    refine Prod.ext hjj ?_
    rw [← hjj] at h2
    have h3 := cut_ap_injective (hr j.1) (hst j y hy.1.1) (hst j' y' hy'.1.1) h1 h2
    have h4 : y.1 + (j.2 : Conf ι ν) = y'.1 + (j'.2 : Conf ι ν) := congrArg Prod.fst h3
    have h5 : (j.2 : Conf ι ν) - j'.2 = y'.1 - y.1 := by
      rw [sub_eq_sub_iff_add_eq_add, add_comm, h4]
    have h6 : ‖(j.2 : Conf ι ν) - j'.2‖ < ε₁ := by
      rw [h5, ← dist_eq_norm]
      have h7 : dist y'.1 y.1 ≤ dist y' y := le_max_left _ _
      have h8 := dist_triangle_right y' y x₀
      have h9 := Metric.mem_ball.1 hy.1.1.2
      have h10 := Metric.mem_ball.1 hy'.1.1.2
      linarith
    exact Subtype.ext (sub_eq_zero.1 (hΛd _ (sub_mem j.2.2 j'.2.2) h6))
  · exact fun j y hy => hy.1
  · rintro j y ⟨hy, hyK, b, hb, hzb⟩
    have hyD := hy.1.1
    have hd : dist (F j y) (b + ((j.2 : Conf ι ν), 0)) =
        dist (cutMap M (((j.1 + 1 : ℕ) : ℝ) * h) y) b := dist_add_right _ _ _
    refine ⟨⟨j.1 + 1, by omega, _, ⟨-j.2, neg_mem j.2.2, by rw [cut_add_sub]; exact hyK⟩,
      hap j y hyD, ?_⟩, b + ((j.2 : Conf ι ν), 0), hS _ ?_
        (cut_singularSoon_translate (hΛt _ j.2.2) hb), by rw [hd]; exact hzb⟩
    · rw [cut_visits_translate (hΛt _ j.2.2)]
      exact hy.2.2.le
    · have h1 : ‖F j y‖ ≤ max R₁ R₂ := by
        refine max_le_max (hBb _ hy.1.2) ?_
        change ‖(cutMap M (((j.1 + 1 : ℕ) : ℝ) * h) y).2 + 0‖ ≤ R₂
        rw [add_zero]
        exact hvel y (Metric.ball_subset_closedBall hyD.2) _ _ (cut_after_cutMap (hr j.1) hyD.1)
      rw [Metric.mem_closedBall, dist_zero_right]
      have h3 := dist_triangle_left (b + ((j.2 : Conf ι ν), 0)) 0 (F j y)
      rw [hd, dist_zero_right, dist_zero_right] at h3
      linarith

/-- The indicator function of the reached states is upper semicontinuous at the states with a regular
past that contains more than `m` visits. -/
theorem ssml_reach_usc {U : Set M.UPhase} (hU : IsOpen U) {h : ℝ} (hh : 0 < h)
    {K : Set (Conf ι ν × Conf ι ν)} (hKs : ∀ w ∈ K, M.UStrict w.1) (hK : IsClosed K) {m : ℕ}
    {b : Conf ι ν × Conf ι ν} (hb : ∀ k : ℕ, 1 ≤ k → ∃ w, M.UStrict w.1 ∧ M.AfterPath (k * h) w b)
    (hv : ∃ (k : ℕ) (y : Conf ι ν × Conf ι ν), 1 ≤ k ∧ M.UStrict y.1 ∧ M.AfterPath (k * h) y b ∧
      m + 1 ≤ M.pathVisits U h k y) :
    UpperSemicontinuousAt ((ssmlReach M U h K m).indicator fun _ => (1 : ℝ≥0∞)) b := by
  classical
  intro c hc
  by_cases hbr : b ∈ ssmlReach M U h K m
  · rw [indicator_of_mem hbr] at hc
    exact Eventually.of_forall fun z => (indicator_le_self' (fun _ _ => bot_le) z).trans_lt hc
  rw [indicator_of_notMem hbr] at hc
  have hpos : ∀ k : ℕ, 1 ≤ k → 0 < (k : ℝ) * h := fun k hk => mul_pos (by exact_mod_cast hk) hh
  obtain ⟨n, y, hn, hys, hy, hyv⟩ := hv
  obtain ⟨P, hPb, hPc, hP⟩ := cut_past (hpos n hn) hys hy
  have h1 := hPc.eventually (by rw [hPb]; exact cut_visits_lsc hU hh n hys)
  have h2 : ∀ᶠ z in 𝓝 b, ∀ k ∈ Finset.Icc 1 n, ∀ w ∈ K, M.AfterPath (k * h) w z →
      ¬ M.pathVisits U h k w ≤ m := by
    refine (Finset.eventually_all _).2 fun k hk => ?_
    have hk1 := (Finset.mem_Icc.1 hk).1
    obtain ⟨w, hws, hw⟩ := hb k hk1
    obtain ⟨P', hPb', hPc', hP'⟩ := cut_past (hpos k hk1) hws hw
    by_cases hwK : w ∈ K
    · have hwv : ¬ M.pathVisits U h k w ≤ m := fun h3 => hbr ⟨k, hk1, w, hwK, hw, h3⟩
      have h3 := hPc'.eventually (by rw [hPb']; exact cut_visits_lsc hU hh k hws)
      filter_upwards [h3, hP'] with z hz1 hz2 w' hw' H
      rw [cut_ap_injective (hpos k hk1) (hKs _ hw') hz2.1 H hz2.2]
      omega
    · have h3 := hPc'.eventually (by rw [hPb']; exact hK.isOpen_compl.mem_nhds hwK)
      filter_upwards [h3, hP'] with z hz1 hz2 w' hw' H
      refine absurd ?_ hz1
      rw [← cut_ap_injective (hpos k hk1) (hKs _ hw') hz2.1 H hz2.2]
      exact hw'
  filter_upwards [h1, h2, hP] with z hz1 hz2 hz3
  rw [indicator_of_notMem]
  · exact hc
  rintro ⟨k, hk, w, hwK, hw, hwv⟩
  rcases le_or_gt k n with h3 | h3
  · exact hz2 k (Finset.mem_Icc.2 ⟨hk, h3⟩) w hwK hw hwv
  · have := ssml_visits_le U hh h3 hz3.1 (hKs _ hwK) hz3.2 hw
    omega

/-- When the sets decrease and no past of the state lies in all of them, then the state is not reached
from the later sets with at most `m` visits. -/
theorem ssml_reach_tendsto (U : Set M.UPhase) {h : ℝ} (hh : 0 < h)
    {K : ℕ → Set (Conf ι ν × Conf ι ν)} (hKs : ∀ j, ∀ w ∈ K j, M.UStrict w.1) (hKm : Antitone K)
    {m : ℕ} {b : Conf ι ν × Conf ι ν}
    (hb : ∀ k : ℕ, 1 ≤ k → ∃ j, ∀ w ∈ K j, ¬ M.AfterPath (k * h) w b)
    (hv : ∃ (k : ℕ) (y : Conf ι ν × Conf ι ν), 1 ≤ k ∧ M.UStrict y.1 ∧ M.AfterPath (k * h) y b ∧
      m + 1 ≤ M.pathVisits U h k y) :
    Tendsto (fun j => (ssmlReach M U h (K j) m).indicator (fun _ => (1 : ℝ≥0∞)) b) atTop (𝓝 0) := by
  obtain ⟨n, y, hn, hys, hy, hyv⟩ := hv
  choose! J hJ using hb
  have h1 : ∀ᶠ j in atTop, ∀ k ∈ Finset.Icc 1 n, J k ≤ j :=
    (Finset.eventually_all _).2 fun k _ => eventually_ge_atTop (J k)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h1] with j hj
  rw [indicator_of_notMem]
  rintro ⟨k, hk, w, hwK, hw, hwv⟩
  rcases le_or_gt k n with h3 | h3
  · exact hJ k hk w (hKm (hj k (Finset.mem_Icc.2 ⟨hk, h3⟩)) hwK) hw
  · have := ssml_visits_le U hh h3 hys (hKs j _ hwK) hy hw
    omega

/-- Almost no state that runs into a singularity soon has a past in all the sets, up to translations. -/
theorem ssml_past_null {N : ℕ} {ℓ₀ ℓ₁ : ℝ} {Λ : AddSubgroup (Conf ι ν)} (hΛc : Countable Λ)
    (hΛt : ∀ g ∈ Λ, g ∈ M.utranslations) {ε₁ : ℝ} (hΛd : ∀ g ∈ Λ, ‖g‖ < ε₁ → g = 0)
    {x₀ : Conf ι ν × Conf ι ν} {ρ : ℝ} (hρ : 2 * ρ < ε₁)
    (hball : ∀ y ∈ Metric.closedBall x₀ ρ, M.UStrict y.1) {h : ℝ} (hh : 0 < h) {d : ℝ}
    {F : ℕ → Set (Conf ι ν × Conf ι ν)}
    (hF : ∀ k : ℕ, 1 ≤ k → μH[d] {b : Conf ι ν × Conf ι ν | M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
      ∃ y ∈ Metric.closedBall x₀ ρ, (∀ j, y ∈ F j) ∧ M.AfterPath (k * h) y b} = 0) :
    μH[d] {b : Conf ι ν × Conf ι ν | M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
      ¬ ∀ k : ℕ, 1 ≤ k → ∃ j, ∀ w ∈ cutHull Λ (F j ∩ Metric.closedBall x₀ ρ),
        ¬ M.AfterPath (k * h) w b} = 0 := by
  set A : ℕ → Set (Conf ι ν × Conf ι ν) := fun k =>
    {b | 1 ≤ k ∧ M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
      ∃ y ∈ Metric.closedBall x₀ ρ, (∀ j, y ∈ F j) ∧ M.AfterPath (k * h) y b} with hA
  have h0 : ∀ k, μH[d] (A k) = 0 := fun k => by
    by_cases hk : 1 ≤ k
    · exact measure_mono_null (fun b hb => hb.2) (hF k hk)
    · exact measure_mono_null (t := ∅) (fun b hb => hk hb.1) measure_empty
  have h1 : ∀ p : ℕ × Λ, μH[d] ((fun b => b + (((p.2 : Conf ι ν), 0) : Conf ι ν × Conf ι ν)) ⁻¹' A p.1)
      = 0 := fun p => by
    rw [measure_preimage_add_right]; exact h0 p.1
  refine measure_mono_null ?_ (measure_iUnion_null h1)
  rintro b ⟨hb, hn⟩
  push Not at hn
  obtain ⟨k, hk, hw⟩ := hn
  choose w hwK hwb using hw
  choose g hg hwg using hwK
  have hr : 0 < (k : ℝ) * h := mul_pos (by exact_mod_cast hk) hh
  have hsw : ∀ j, M.UStrict (w j).1 := fun j => by
    have h3 := Tran.ustrict_translation (neg_mem (hΛt _ (hg j))) (hball _ (hwg j).2)
    have h4 : (w j + (g j, 0)).1 + -g j = (w j).1 := add_neg_cancel_right _ _
    rwa [h4] at h3
  have hww : ∀ j, w j = w 0 := fun j => cut_ap_injective hr (hsw j) (hsw 0) (hwb j) (hwb 0)
  have hgg : ∀ j, g j = g 0 := fun j => by
    refine sub_eq_zero.1 (hΛd _ (sub_mem (hg j) (hg 0)) ?_)
    have h2 : ‖g j - g 0‖ ≤ dist (w j + (g j, 0)) (w 0 + (g 0, 0)) := by
      refine le_trans ?_ (le_max_left _ _)
      change ‖g j - g 0‖ ≤ dist ((w j).1 + g j) ((w 0).1 + g 0)
      rw [hww j, dist_add_left, dist_eq_norm]
    have h3 := dist_triangle_right (w j + (g j, 0)) (w 0 + (g 0, 0)) x₀
    have h4 := Metric.mem_closedBall.1 (hwg j).2
    have h5 := Metric.mem_closedBall.1 (hwg 0).2
    linarith
  refine mem_iUnion.2 ⟨(k, ⟨g 0, hg 0⟩), hk, cut_singularSoon_translate (hΛt _ (hg 0)) hb,
    w 0 + (g 0, 0), (hwg 0).2, fun j => ?_, cut_ap_translate (hΛt _ (hg 0)) (hwb 0)⟩
  have h2 := (hwg j).1
  rwa [hww j, hgg j] at h2

/-- A tube around a bounded set in finitely many Lipschitz graphs has a volume of the order of its
radius. -/
theorem ssml_tube_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] {k : ℕ} {S : Set E}
    (hS : Bornology.IsBounded S) {m : ℕ} {L : ℝ≥0} (e : Fin m → E ≃L[ℝ] (Fin k → ℝ) × ℝ)
    (g : Fin m → (Fin k → ℝ) → ℝ) (hg : ∀ i, LipschitzWith L (g i))
    (hSg : ∀ x ∈ S, ∃ i, (e i x).2 = g i (e i x).1) :
    ∃ (C : ℝ≥0) (r₀ : ℝ), 0 < r₀ ∧ r₀ ≤ 1 ∧
      ∀ r ∈ Ioo 0 r₀, μ {z | ∃ s ∈ S, dist z s ≤ r} ≤ ENNReal.ofReal r * C := by
  obtain ⟨C₁, hC₁⟩ := Tubl.tube_limsup μ hS e g hg hSg
  have h1 := hC₁ (fun _ => 1) (fun _ => le_rfl) (by
    refine measure_mono_null (t := ∅) ?_ measure_empty
    rintro x ⟨-, hx⟩
    exact hx fun c hc => Eventually.of_forall fun _ => hc) 1 one_pos
  set a : ℝ≥0∞ := C₁ * ∫⁻ x in closure S, 1 ∂μH[(k : ℝ)] + ENNReal.ofReal 1 with ha
  have hat : a ≠ ⊤ := by
    refine ENNReal.add_ne_top.2 ⟨ENNReal.mul_ne_top ENNReal.coe_ne_top ?_, ENNReal.ofReal_ne_top⟩
    rw [setLIntegral_const, one_mul]
    exact cut_closure_finite hS e g hg hSg
  obtain ⟨u, hu, h2⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 h1
  refine ⟨a.toNNReal, min u 1, lt_min hu one_pos, min_le_right _ _, fun r hr => ?_⟩
  rw [ENNReal.coe_toNNReal hat]
  refine (measure_mono ?_).trans (h2 ⟨hr.1, hr.2.trans_le (min_le_left _ _)⟩)
  rintro z ⟨s, hs, hzs⟩
  exact ⟨s, hs, by rw [mul_one]; exact ENNReal.ofReal_le_ofReal hzs⟩

/-! ### The theorem -/

/-- The states near a given one whose orbit comes near a singularity, within a distance `C ε` contracted by
a factor for each visit to `U`, at an arbitrary time: their volume is `O(ε)`, and it is `o(ε)` near a
closed set that almost no state running into a singularity soon has met in the past. -/
theorem singular_set_small (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs)
    (hs : M.Settled) {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1) (hE : M.speed x₀ = 1)
    {U : Set M.UPhase} (hU : IsOpen U) (hxU : M.toPhase (M.restState x₀) ∈ U) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) {h : ℝ} (hh : 0 < h) (N : ℕ) {ℓ₀ ℓ₁ : ℝ} (hℓ : 0 < ℓ₀) :
    ∃ ρ₀ > (0 : ℝ), ∀ ρ ∈ Ioc 0 ρ₀, ∀ C > (0 : ℝ),
      (∃ K₀ : ℝ, ∀ᶠ ε : ℝ in 𝓝[>] 0, (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
        {y ∈ Metric.ball x₀ ρ | NearSingular U h θ C N ℓ₀ ℓ₁ ε y} ≤ ENNReal.ofReal (K₀ * ε)) ∧
      ∀ F : ℕ → Set (Conf ι ν × Conf ι ν), (∀ j, IsClosed (F j)) → Antitone F →
        (∀ k : ℕ, 1 ≤ k → μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
          {b : Conf ι ν × Conf ι ν | M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
            ∃ y ∈ Metric.closedBall x₀ ρ, (∀ j, y ∈ F j) ∧ M.AfterPath (k * h) y b} = 0) →
        ∀ δ > (0 : ℝ), ∃ j, ∀ᶠ ε : ℝ in 𝓝[>] 0, (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
          {y ∈ Metric.ball x₀ ρ | y ∈ F j ∧ NearSingular U h θ C N ℓ₀ ℓ₁ ε y} ≤
            ENNReal.ofReal (δ * ε) := by
  classical
  obtain ⟨N₀, ε₀, hε₀, hcoll⟩ := hs.collision
  obtain ⟨T, hT, -⟩ := hs.flow
  have hM := hs.nondegenerate
  obtain ⟨Λ, B, hΛc, hΛcl, hΛt, ⟨ε₁, hε₁, hΛd⟩, hBm, hBb, hBc⟩ := cut_exists_lattice M
  obtain ⟨ρ₀, hρ0, hρ₁, hball₀⟩ := cut_exists_ball hx hE isOpen_univ (mem_univ x₀) hU hxU hε₁
  obtain ⟨R₁, hR₁⟩ := hBb.exists_norm_le
  obtain ⟨R₂, hR₂⟩ := cut_velocity_bound (M := M) x₀ ρ₀
  obtain ⟨S, n₁, hn₁, hS1, hS2, hSb, hS0, m₁, L, e, g, hg, hSg⟩ :=
    cut_graphs hν hN hin hT N (ℓ₁ := ℓ₁) hℓ (max R₁ R₂ + 1)
  have hn : (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 = n₁ := by rw [hn₁]; push_cast; ring
  obtain ⟨C₁, hC₁⟩ := Tubl.tube_limsup (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) hSb e g hg hSg
  obtain ⟨C₂, r₀, hr₀, hr₀1, hC₂⟩ :=
    ssml_tube_bound (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) hSb e g hg hSg
  refine ⟨ρ₀, hρ0, fun ρ hρm C hC => ?_⟩
  have hρ : 2 * ρ < ε₁ := by linarith [hρm.2]
  have hball : ∀ y ∈ Metric.closedBall x₀ ρ, M.UStrict y.1 ∧ M.toPhase (M.restState y) ∈ U :=
    fun y hy => (hball₀ y (Metric.closedBall_subset_closedBall hρm.2 hy)).2
  set q : ℝ≥0∞ := ENNReal.ofReal θ with hq
  have hq1 : q < 1 := by rw [hq]; exact ENNReal.ofReal_lt_one.2 hθ.2
  have hqi : (1 - q)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq1).ne'
  -- the states sorted by the number of the visits
  set A : Set (Conf ι ν × Conf ι ν) → ℝ → ℕ → Set (Conf ι ν × Conf ι ν) := fun K ε m =>
    {y ∈ Metric.ball x₀ ρ | y ∈ K ∧ ∃ k : ℕ, 1 ≤ k ∧ M.pathVisits U h k y = m ∧
      ∃ z, M.AfterPath (k * h) y z ∧ ∃ b, M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
        dist z b ≤ C * ε * θ ^ m} with hA
  have hcov : ∀ K ε, ∀ y ∈ Metric.ball x₀ ρ, y ∈ K → NearSingular U h θ C N ℓ₀ ℓ₁ ε y →
      ∃ m, y ∈ A K ε m := by
    rintro K ε y hy hyK ⟨k, hk, z, hz, b, hb, hzb⟩
    exact ⟨_, hy, hyK, k, hk, rfl, z, hz, b, hb, hzb⟩
  have hkey : ∀ K, ∀ ε : ℝ, C * ε ∈ Ioo 0 r₀ → ∀ m,
      (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (A K ε m) ≤
        (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) {z | z ∈ ssmlReach M U h (cutHull Λ K) m ∧
          ∃ s ∈ S, dist z s ≤ C * ε * θ ^ m} := by
    intro K ε hε m
    refine ssml_tube_le hΛc hΛt hΛd hBm hR₁ hBc hρ hU hball
      (fun y hy => hR₂ y (Metric.closedBall_subset_closedBall hρm.2 hy)) hS1 hh K m ?_
    exact (mul_le_of_le_one_right hε.1.le (pow_le_one₀ hθ.1.le hθ.2.le)).trans (hε.2.le.trans hr₀1)
  -- the part with many visits
  have htail : ∀ K, ∀ ε : ℝ, C * ε ∈ Ioo 0 r₀ → ∀ J,
      (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (⋃ m, A K ε (J + m)) ≤
        ENNReal.ofReal (C * ε) * (C₂ * (q ^ J * (1 - q)⁻¹)) := by
    intro K ε hε J
    have h1 : ∀ m, (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (A K ε (J + m)) ≤
        ENNReal.ofReal (C * ε) * (C₂ * q ^ J) * q ^ m := by
      intro m
      have h2 : C * ε * θ ^ (J + m) ∈ Ioo 0 r₀ := by
        refine ⟨mul_pos hε.1 (pow_pos hθ.1 _), lt_of_le_of_lt ?_ hε.2⟩
        exact mul_le_of_le_one_right hε.1.le (pow_le_one₀ hθ.1.le hθ.2.le)
      calc _ ≤ _ := hkey K ε hε (J + m)
        _ ≤ _ := measure_mono fun z hz => hz.2
        _ ≤ _ := hC₂ _ h2
        _ = ENNReal.ofReal (C * ε) * (C₂ * q ^ J) * q ^ m := by
            rw [ENNReal.ofReal_mul hε.1.le, ENNReal.ofReal_pow hθ.1.le, ← hq, pow_add]
            ring
    calc _ ≤ ∑' m, (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (A K ε (J + m)) :=
          measure_iUnion_le _
      _ ≤ ∑' m, ENNReal.ofReal (C * ε) * (C₂ * q ^ J) * q ^ m := tsum_le_tsum h1
      _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]; ring
  have hCε : Tendsto (fun ε : ℝ => C * ε) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun ε : ℝ => C * ε) (𝓝 0) (𝓝 (C * 0)) := tendsto_id.const_mul C
      rw [mul_zero] at h1
      exact h1.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with ε hε
      exact mul_pos hC hε
  have hsmall : ∀ᶠ ε : ℝ in 𝓝[>] 0, C * ε ∈ Ioo 0 r₀ := hCε.eventually (Ioo_mem_nhdsGT hr₀)
  refine ⟨⟨C * (C₂ * (1 - q)⁻¹).toReal, ?_⟩, fun F hFc hFa hF0 δ hδ => ?_⟩
  · filter_upwards [hsmall] with ε hε
    have h1 : (C₂ : ℝ≥0∞) * (1 - q)⁻¹ ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top hqi
    calc _ ≤ (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (⋃ m, A univ ε (0 + m)) := by
          refine measure_mono ?_
          rintro y ⟨hy, hyn⟩
          obtain ⟨m, hm⟩ := hcov univ ε y hy (mem_univ _) hyn
          exact mem_iUnion.2 ⟨m, by rw [zero_add]; exact hm⟩
      _ ≤ _ := htail univ ε hε 0
      _ = ENNReal.ofReal (C * (C₂ * (1 - q)⁻¹).toReal * ε) := by
          rw [pow_zero, one_mul, mul_right_comm, ENNReal.ofReal_mul hε.1.le, ENNReal.ofReal_toReal h1]
  -- the closed sets of the pasts
  set K₀ : ℕ → Set (Conf ι ν × Conf ι ν) := fun j => F j ∩ Metric.closedBall x₀ ρ with hK₀
  set K : ℕ → Set (Conf ι ν × Conf ι ν) := fun j => cutHull Λ (K₀ j) with hK
  have hKcl : ∀ j, IsClosed (K j) := fun j =>
    cut_isClosed_hull hΛcl ((isCompact_closedBall x₀ ρ).inter_left (hFc j))
  have hKs : ∀ j, ∀ w ∈ K j, M.UStrict w.1 := by
    rintro j w ⟨a, ha, hw⟩
    have h3 := Tran.ustrict_translation (neg_mem (hΛt _ ha)) (hball _ hw.2).1
    have h4 : (w + (a, 0)).1 + -a = w.1 := add_neg_cancel_right _ _
    rwa [h4] at h3
  have hKm : Antitone K := by
    rintro j j' hj w ⟨a, ha, hw⟩
    exact ⟨a, ha, hFa hj hw.1, hw.2⟩
  set H : ℕ → ℕ → Conf ι ν × Conf ι ν → ℝ≥0∞ := fun j m =>
    (ssmlReach M U h (K j) m).indicator fun _ => (1 : ℝ≥0∞) with hH
  have hH1 : ∀ j m x, H j m x ≤ 1 := fun j m x => indicator_le_self' (fun _ _ => bot_le) x
  -- the exceptional states of the graphs
  have hreg : μH[(n₁ : ℝ)] {b : Conf ι ν × Conf ι ν | M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
      ¬ ∀ k : ℕ, 1 ≤ k → ∃ w, M.UStrict w.1 ∧ M.AfterPath (k * h) w b} = 0 := by
    have h1 : ∀ k : ℕ, μH[(n₁ : ℝ)] {b : Conf ι ν × Conf ι ν |
        M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
          ¬ ∃ w, M.UStrict w.1 ∧ M.AfterPath (((k + 1 : ℕ) : ℝ) * h) w b} = 0 := fun k => by
      have h2 := Cutn.backward_regular_null hν hN hM hε₀ hcoll N (ℓ₁ := ℓ₁) hℓ
        (r := ((k + 1 : ℕ) : ℝ) * h) (mul_pos (by positivity) hh)
      rwa [hn] at h2
    refine measure_mono_null ?_ (measure_iUnion_null h1)
    rintro b ⟨hb, h2⟩
    push Not at h2
    obtain ⟨k, hk, h3⟩ := h2
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    exact mem_iUnion.2 ⟨n, hb, fun ⟨w, hw1, hw2⟩ => h3 w hw1 hw2⟩
  have hvis : ∀ m : ℕ, μH[(n₁ : ℝ)] {b : Conf ι ν × Conf ι ν |
      M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧ ¬ ∃ (k : ℕ) (y : Conf ι ν × Conf ι ν), 1 ≤ k ∧
        M.UStrict y.1 ∧ M.AfterPath (k * h) y b ∧ m + 1 ≤ M.pathVisits U h k y} = 0 := fun m => by
    have h1 := singular_visits hν hN hin hs hU ⟨x₀, hx, by rw [hE]; exact one_pos, hxU⟩ hh N
      (ℓ₁ := ℓ₁) hℓ (m + 1)
    rwa [hn] at h1
  have hpast := ssml_past_null hΛc hΛt hΛd hρ (fun y hy => (hball y hy).1) hh hF0
  rw [hn] at hpast
  have husc : ∀ j m, μH[(n₁ : ℝ)] {x ∈ closure S | ¬ UpperSemicontinuousAt (H j m) x} = 0 := by
    intro j m
    refine measure_mono_null ?_ (measure_union_null hS0 (measure_union_null hreg (hvis m)))
    rintro x ⟨h1, h2⟩
    by_cases hxS : x ∈ S
    · refine Or.inr ?_
      by_contra h3
      simp only [mem_union, mem_ofPred_eq, not_or, not_and, not_not] at h3
      exact h2 (ssml_reach_usc hU hh (hKs j) (hKcl j) (h3.1 (hS2 x hxS)) (h3.2 (hS2 x hxS)))
    · exact Or.inl ⟨h1, hxS⟩
  have hlim : ∀ m, μH[(n₁ : ℝ)] {x ∈ closure S | ¬ Tendsto (fun j => H j m x) atTop (𝓝 0)} = 0 := by
    intro m
    refine measure_mono_null ?_ (measure_union_null hS0 (measure_union_null hpast (hvis m)))
    rintro x ⟨h1, h2⟩
    by_cases hxS : x ∈ S
    · refine Or.inr ?_
      by_contra h3
      rw [mem_union, not_or] at h3
      have h4 := not_not.1 fun h5 => h3.1 ⟨hS2 x hxS, h5⟩
      have h6 := not_not.1 fun h5 => h3.2 ⟨hS2 x hxS, h5⟩
      exact h2 (ssml_reach_tendsto U hh hKs hKm h4 h6)
    · exact Or.inl ⟨h1, hxS⟩
  -- the integrals over the closure
  set κ : Measure (Conf ι ν × Conf ι ν) := μH[(n₁ : ℝ)].restrict (closure S) with hκ
  have hκfin : IsFiniteMeasure κ :=
    ⟨by rw [hκ, Measure.restrict_apply_univ]; exact (cut_closure_finite hSb e g hg hSg).lt_top⟩
  have hae : ∀ {P : Conf ι ν × Conf ι ν → Prop}, μH[(n₁ : ℝ)] {x ∈ closure S | ¬ P x} = 0 →
      ∀ᵐ x ∂κ, P x := by
    intro P hP
    rw [ae_iff, hκ, Measure.restrict_apply' isClosed_closure.measurableSet]
    refine measure_mono_null ?_ hP
    rintro x ⟨h1, h2⟩
    exact ⟨h2, h1⟩
  have hint : ∀ m, Tendsto (fun j => (C₁ : ℝ≥0∞) * ∫⁻ x, H j m x ∂κ) atTop (𝓝 0) := by
    intro m
    have h1 := lintegral_tendsto_of_tendsto_of_antitone (μ := κ) (f := fun j x => H j m x)
      (F := fun _ => 0) (fun j => cut_aemeasurable (ae_iff.1 (hae (husc j m))))
      (Eventually.of_forall fun x j j' hj => by
        refine indicator_le_indicator_of_subset ?_ (fun _ => bot_le) x
        rintro z ⟨k, hk, w, hw, h2⟩
        exact ⟨k, hk, w, hKm hj hw, h2⟩)
      (by
        refine ne_top_of_le_ne_top (measure_ne_top κ univ) ((lintegral_mono (hH1 0 m)).trans ?_)
        rw [lintegral_const, one_mul]) (hae (hlim m))
    rw [lintegral_zero] at h1
    simpa using ENNReal.Tendsto.const_mul h1 (Or.inr ENNReal.coe_ne_top)
  -- the choice of the number of the visits
  obtain ⟨J, hJ⟩ : ∃ J : ℕ, ENNReal.ofReal C * (C₂ * (q ^ J * (1 - q)⁻¹)) ≤ ENNReal.ofReal (δ / 2) := by
    have h1 : Tendsto (fun J : ℕ => ENNReal.ofReal C * (C₂ * (1 - q)⁻¹) * q ^ J) atTop (𝓝 0) := by
      have h2 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal C * (C₂ * (1 - q)⁻¹))
        (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1) (Or.inr (ENNReal.mul_ne_top
          ENNReal.ofReal_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hqi)))
      rwa [mul_zero] at h2
    obtain ⟨J, h3⟩ := (h1.eventually_le_const (ENNReal.ofReal_pos.2 (half_pos hδ))).exists
    exact ⟨J, le_trans (le_of_eq (by ring)) h3⟩
  set δ' : ℝ := δ / (4 * C * ((J : ℝ) + 1)) with hδ'
  have hδ'0 : 0 < δ' := by positivity
  obtain ⟨j, hj⟩ : ∃ j, ∀ m ∈ Finset.range J, C₁ * ∫⁻ x, H j m x ∂κ ≤ ENNReal.ofReal δ' :=
    ((Finset.eventually_all _).2 fun m _ =>
      (hint m).eventually_le_const (ENNReal.ofReal_pos.2 hδ'0)).exists
  refine ⟨j, ?_⟩
  have htube : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ m ∈ Finset.range J,
      (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) {z | ∃ s ∈ S, ENNReal.ofReal (dist z s) ≤
        ENNReal.ofReal (C * ε) * H j m z} ≤
      ENNReal.ofReal (C * ε) * (C₁ * ∫⁻ x, H j m x ∂κ + ENNReal.ofReal δ') :=
    (Finset.eventually_all _).2 fun m _ => hCε.eventually (hC₁ (H j m) (hH1 j m) (husc j m) δ' hδ'0)
  filter_upwards [htube, hsmall, self_mem_nhdsWithin] with ε h1 h2 hε
  have hε' : 0 < ε := hε
  have hfew : ∀ m ∈ Finset.range J, (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (A (K₀ j) ε m) ≤
      ENNReal.ofReal (C * ε * (2 * δ')) := by
    intro m hm
    calc _ ≤ _ := hkey (K₀ j) ε h2 m
      _ ≤ (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) {z | ∃ s ∈ S, ENNReal.ofReal (dist z s) ≤
            ENNReal.ofReal (C * ε) * H j m z} := by
          refine measure_mono ?_
          rintro z ⟨hz, s, hsS, hzs⟩
          refine ⟨s, hsS, ?_⟩
          rw [show H j m z = 1 from indicator_of_mem hz _, mul_one]
          exact ENNReal.ofReal_le_ofReal (hzs.trans
            (mul_le_of_le_one_right h2.1.le (pow_le_one₀ hθ.1.le hθ.2.le)))
      _ ≤ _ := h1 m hm
      _ ≤ ENNReal.ofReal (C * ε) * (ENNReal.ofReal δ' + ENNReal.ofReal δ') := by
          gcongr
          exact hj m hm
      _ = _ := by rw [← ENNReal.ofReal_add hδ'0.le hδ'0.le, ← ENNReal.ofReal_mul h2.1.le, two_mul]
  calc _ ≤ (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
          ((⋃ m ∈ Finset.range J, A (K₀ j) ε m) ∪ ⋃ m, A (K₀ j) ε (J + m)) := by
        refine measure_mono ?_
        rintro y ⟨hy, hyF, hyn⟩
        obtain ⟨m, hm⟩ := hcov (K₀ j) ε y hy ⟨hyF, Metric.ball_subset_closedBall hy⟩ hyn
        rcases lt_or_ge m J with h3 | h3
        · exact Or.inl (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 h3, hm⟩)
        · exact Or.inr (mem_iUnion.2 ⟨m - J, by rw [Nat.add_sub_cancel' h3]; exact hm⟩)
    _ ≤ ∑ m ∈ Finset.range J, ENNReal.ofReal (C * ε * (2 * δ')) +
          ENNReal.ofReal (C * ε) * (C₂ * (q ^ J * (1 - q)⁻¹)) :=
        (measure_union_le _ _).trans (add_le_add ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum hfew)) (htail (K₀ j) ε h2 J))
    _ ≤ ENNReal.ofReal (δ / 2 * ε) + ENNReal.ofReal (δ / 2 * ε) := by
        refine add_le_add ?_ ?_
        · rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg J)]
          refine ENNReal.ofReal_le_ofReal ?_
          have h3 : (J : ℝ) * (C * ε * (2 * δ')) = J / (J + 1) * (δ / 2 * ε) := by
            rw [hδ']
            field_simp
            ring
          rw [h3]
          exact mul_le_of_le_one_left (by positivity) ((div_le_one (by positivity)).2 (by linarith))
        · rw [mul_comm C ε, ENNReal.ofReal_mul hε'.le, mul_assoc, mul_comm (δ / 2) ε,
            ENNReal.ofReal_mul hε'.le]
          gcongr
    _ = ENNReal.ofReal (δ * ε) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring

end Ssml

alias singular_set_small := Ssml.singular_set_small

end Model

end HardBallsBox
