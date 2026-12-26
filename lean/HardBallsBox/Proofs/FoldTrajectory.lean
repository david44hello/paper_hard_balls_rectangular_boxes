-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.System
public import HardBallsBox.Proofs.Folding
public import HardBallsBox.Proofs.Mass

/-!
# Folding of regular trajectories

A regular trajectory of the unfolded system folds to a regular trajectory of the physical system.
On both sides of every time the folded path is a straight line, and its velocity is the unfolded one
with the signs of the sheet. Away from the folds these signs are common to both sides and they
carry the contact and its reflection to the physical contact and its reflection. At a time when one
coordinate is on a fold, its sign changes and nothing else: this is the reflection in a wall.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

/-! ### The rooftop map along a ray -/

theorem foldTraj_cell {a : ℝ} (k : ℤ) {y : ℝ} (h0 : k * a ≤ y) (h1 : y ≤ (k + 1) * a) :
    fold a y = (if Even k then (1 : ℝ) else -1) * (y - k * a) + if Even k then 0 else a := by
  rcases Int.even_or_odd' k with ⟨m, hm | hm⟩
  · have he : Even k := ⟨m, by omega⟩
    have h2 := fold_units a (y - k * a) 1 m
    have h3 := fold_of_mem (a := a) (x := y - k * a) (by linarith) (by linarith)
    have h4 : (((1 : ℤˣ) : ℤ) : ℝ) * (y - k * a) + 2 * m * a = y := by
      rw [hm]; push_cast; ring
    rw [h4, h3] at h2
    simp [he, h2]
  · have he : ¬ Even k := by rw [Int.not_even_iff_odd]; exact ⟨m, hm⟩
    have h2 := fold_units a ((k + 1) * a - y) (-1) (m + 1)
    have h3 := fold_of_mem (a := a) (x := (k + 1) * a - y) (by linarith) (by linarith)
    have h4 : (((-1 : ℤˣ) : ℤ) : ℝ) * ((k + 1) * a - y) + 2 * ((m + 1 : ℤ) : ℝ) * a = y := by
      rw [hm]; push_cast; ring
    rw [h4, h3] at h2
    rw [h2]
    simp only [he, ite_false]
    ring

theorem foldTraj_sign_cell {a : ℝ} (ha : 0 < a) (k : ℤ) {y : ℝ} (h0 : k * a ≤ y)
    (h1 : y < (k + 1) * a) : Model.foldSign a y = if Even k then (1 : ℝ) else -1 := by
  have h : ⌊y / a⌋ = k := Int.floor_eq_iff.2 ⟨(le_div_iff₀ ha).2 h0, (div_lt_iff₀ ha).2 h1⟩
  unfold Model.foldSign
  rw [h]

/-- Along a ray the rooftop map is linear for a short time, with the slope given by the sign of the
sheet. -/
theorem foldTraj_ray {a : ℝ} (ha : 0 < a) (x V : ℝ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ((∀ k : ℤ, x ≠ k * a) → σ = Model.foldSign a x) ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ),
        Model.foldSign a (x + u * V) = σ ∧ fold a (x + u * V) = fold a x + u * (σ * V) := by
  have key : ∃ k : ℤ, (k * a ≤ x ∧ x ≤ (k + 1) * a) ∧
      ∀ᶠ u in 𝓝[>] (0 : ℝ), k * a ≤ x + u * V ∧ x + u * V < (k + 1) * a := by
    have hc : Tendsto (fun u : ℝ => x + u * V) (𝓝 0) (𝓝 x) := by
      have : Continuous fun u : ℝ => x + u * V := by fun_prop
      simpa using this.tendsto 0
    have hc' := hc.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
    rcases le_or_gt 0 V with hV | hV
    · have h1 : (⌊x / a⌋ : ℝ) * a ≤ x := (le_div_iff₀ ha).1 (Int.floor_le _)
      have h2 : x < (⌊x / a⌋ + 1) * a := (div_lt_iff₀ ha).1 (Int.lt_floor_add_one _)
      refine ⟨⌊x / a⌋, ⟨h1, h2.le⟩, ?_⟩
      filter_upwards [hc'.eventually_lt_const h2, self_mem_nhdsWithin] with u hu hu0
      exact ⟨by linarith [mul_nonneg (le_of_lt (mem_Ioi.1 hu0)) hV], hu⟩
    · have h1 : ((⌈x / a⌉ - 1 : ℤ) : ℝ) * a < x := by
        push_cast
        exact (lt_div_iff₀ ha).1 (by linarith [Int.ceil_lt_add_one (x / a)])
      have h2 : x ≤ (((⌈x / a⌉ - 1 : ℤ) : ℝ) + 1) * a := by
        push_cast
        rw [sub_add_cancel]
        exact (div_le_iff₀ ha).1 (Int.le_ceil _)
      refine ⟨⌈x / a⌉ - 1, ⟨h1.le, h2⟩, ?_⟩
      filter_upwards [hc'.eventually_const_lt h1, self_mem_nhdsWithin] with u hu hu0
      exact ⟨hu.le, by linarith [mul_neg_of_pos_of_neg (mem_Ioi.1 hu0) hV]⟩
  obtain ⟨k, hx, hu⟩ := key
  refine ⟨if Even k then 1 else -1, by split_ifs <;> simp, fun h => ?_, ?_⟩
  · refine (foldTraj_sign_cell ha k hx.1 (lt_of_le_of_ne hx.2 ?_)).symm
    simpa using h (k + 1)
  · filter_upwards [hu] with u hu
    refine ⟨foldTraj_sign_cell ha k hu.1 hu.2, ?_⟩
    rw [foldTraj_cell k hu.1 hu.2.le, foldTraj_cell k hx.1 hx.2]
    ring

/-- From a lower fold the rooftop map goes up, from an upper fold it goes down. -/
theorem foldTraj_ray_fold {a x V σ : ℝ} (ha : 0 < a) (hσ : σ = 1 ∨ σ = -1)
    (h : ∀ᶠ u in 𝓝[>] (0 : ℝ), fold a (x + u * V) = fold a x + u * (σ * V)) :
    (fold a x = 0 → σ * V = |V|) ∧ (fold a x = a → σ * V = -|V|) := by
  obtain ⟨u, hu, hu0⟩ := (h.and self_mem_nhdsWithin).exists
  have hu0 : 0 < u := hu0
  have habs : |σ * V| = |V| := by rcases hσ with rfl | rfl <;> simp
  constructor
  · intro h0
    have h1 := fold_nonneg a (x + u * V)
    rw [hu, h0, zero_add] at h1
    rw [← habs, abs_of_nonneg (nonneg_of_mul_nonneg_right h1 hu0)]
  · intro h0
    have h1 := fold_le_self ha (x + u * V)
    rw [hu, h0] at h1
    rw [← habs, abs_of_nonpos (by by_contra h2; nlinarith [mul_pos hu0 (not_le.1 h2)]), neg_neg]

/-- When a representative attains the folded distance, the sign of the sheet carries the difference
to the folded difference. -/
theorem foldTraj_attained {a : ℝ} (ha : 0 < a) {x z : ℝ} (hx : ∀ k : ℤ, x ≠ k * a)
    (h : |fold a x - fold a z| = |x - z|) :
    fold a x - fold a z = Model.foldSign a x * (x - z) := by
  obtain ⟨σ, hσ, hσx, hu⟩ := foldTraj_ray ha x (z - x)
  rw [← hσx hx]
  obtain ⟨u, ⟨⟨-, hu⟩, hu0⟩, hu1⟩ :=
    ((hu.and self_mem_nhdsWithin).and (nhdsWithin_le_nhds (Iio_mem_nhds one_pos))).exists
  have hu0 : 0 < u := hu0
  have hu1 : u < 1 := hu1
  have h1 := abs_fold_sub_fold_le a z (x + u * (z - x))
  have h2 : z - (x + u * (z - x)) = (1 - u) * (z - x) := by ring
  rw [hu, h2, abs_mul, abs_of_pos (by linarith : 0 < 1 - u)] at h1
  rcases abs_eq_abs.1 h with h3 | h3 <;> rcases hσ with rfl | rfl
  · linarith
  · have h4 : fold a z - (fold a x + u * (-1 * (z - x))) = (1 + u) * (z - x) := by
      linear_combination -h3
    rw [h4, abs_mul, abs_of_pos (by linarith : 0 < 1 + u)] at h1
    have h5 : |z - x| = 0 := le_antisymm (by nlinarith [abs_nonneg (z - x)]) (abs_nonneg _)
    have h6 := abs_eq_zero.1 h5
    linear_combination h3 - 2 * h6
  · have h4 : fold a z - (fold a x + u * (1 * (z - x))) = (1 + u) * (x - z) := by
      linear_combination -h3
    rw [h4, abs_mul, abs_of_pos (by linarith : 0 < 1 + u), abs_sub_comm x z] at h1
    have h5 : |z - x| = 0 := le_antisymm (by nlinarith [abs_nonneg (z - x)]) (abs_nonneg _)
    have h6 := abs_eq_zero.1 h5
    linear_combination h3 + 2 * h6
  · linarith

theorem foldTraj_eq_mul_of_zero {a : ℝ} (ha : 0 < a) {x : ℝ} (h : fold a x = 0) :
    ∃ k : ℤ, x = k * a := by
  obtain ⟨σ, n, hx⟩ := exists_eq_fold ha x
  exact ⟨2 * n, by rw [hx, h]; push_cast; ring⟩

theorem foldTraj_eq_mul_of_width {a : ℝ} (ha : 0 < a) {x : ℝ} (h : fold a x = a) :
    ∃ k : ℤ, x = k * a := by
  obtain ⟨σ, n, hx⟩ := exists_eq_fold ha x
  exact ⟨σ + 2 * n, by rw [hx, h]; push_cast; ring⟩

/-- On a fold the rooftop map has one of its two extreme values. -/
theorem foldTraj_fold_mul {a : ℝ} (ha : 0 < a) (k : ℤ) : fold a (k * a) = 0 ∨ fold a (k * a) = a := by
  rw [foldTraj_cell (a := a) k le_rfl (by linarith)]
  by_cases h : Even k <;> simp [h]

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-! ### Folding of velocities -/

theorem foldTraj_vel_box (q V : Conf ι ν) (i : ι) {s : Fin ν} (hs : s ∈ M.box) :
    M.foldVel q V i s = foldSign (M.width s) (q i s) * V i s := by simp [foldVel, hs]

theorem foldTraj_vel_periodic (q V : Conf ι ν) (i : ι) {s : Fin ν} (hs : s ∉ M.box) :
    M.foldVel q V i s = V i s := by simp [foldVel, hs]

theorem foldTraj_vel_sub (q V W : Conf ι ν) :
    M.foldVel q (V - W) = M.foldVel q V - M.foldVel q W := by
  funext i; ext s
  by_cases hs : s ∈ M.box <;> simp [foldVel, hs, mul_sub]

theorem foldTraj_vel_smul (q V : Conf ι ν) (c : ℝ) :
    M.foldVel q (c • V) = c • M.foldVel q V := by
  funext i; ext s
  by_cases hs : s ∈ M.box <;> simp [foldVel, hs, mul_left_comm]

theorem foldTraj_vel_neg (q V : Conf ι ν) : M.foldVel q (-V) = -M.foldVel q V := by
  have h := M.foldTraj_vel_smul q V (-1)
  simpa using h

theorem foldTraj_sign_sq (a x : ℝ) : foldSign a x * foldSign a x = 1 := by
  unfold foldSign; split_ifs <;> simp

theorem foldTraj_massInner (q V W : Conf ι ν) :
    M.massInner (M.foldVel q V) (M.foldVel q W) = M.massInner V W := by
  unfold massInner
  refine Finset.sum_congr rfl fun i _ => ?_
  congr 1
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  by_cases hs : s ∈ M.box
  · rw [foldTraj_vel_box _ _ _ _ hs, foldTraj_vel_box _ _ _ _ hs]
    simp only [RCLike.inner_apply, conj_trivial]
    linear_combination (W i s * V i s) * foldTraj_sign_sq (M.width s) (q i s)
  · rw [foldTraj_vel_periodic _ _ _ _ hs, foldTraj_vel_periodic _ _ _ _ hs]

/-- Folding of velocities commutes with reflections. -/
theorem foldTraj_reflect (q e V : Conf ι ν) :
    M.foldVel q (M.reflect e V) = M.reflect (M.foldVel q e) (M.foldVel q V) := by
  unfold reflect
  rw [foldTraj_vel_sub, foldTraj_vel_smul, foldTraj_massInner]

/-- A ray folds to a ray for a short time. -/
theorem foldTraj_confRay (q V : Conf ι ν) : ∃ W : Conf ι ν,
    (∀ᶠ u in 𝓝[>] (0 : ℝ), M.foldVel (q + u • V) V = W ∧
      M.foldConf (q + u • V) = M.foldConf q + u • W) ∧
    (∀ i, ∀ s ∉ M.box, W i s = V i s) ∧
    ∀ i, ∀ s ∈ M.box, (fold (M.width s) (q i s) = 0 → W i s = |V i s|) ∧
      (fold (M.width s) (q i s) = M.width s → W i s = -|V i s|) ∧
      ((∀ k : ℤ, q i s ≠ k * M.width s) → W i s = M.foldVel q V i s) := by
  have key : ∀ i s, ∃ w : ℝ, (∀ᶠ u in 𝓝[>] (0 : ℝ), M.foldVel (q + u • V) V i s = w ∧
      M.foldConf (q + u • V) i s = M.foldConf q i s + u * w) ∧ (s ∉ M.box → w = V i s) ∧
      (s ∈ M.box → (fold (M.width s) (q i s) = 0 → w = |V i s|) ∧
        (fold (M.width s) (q i s) = M.width s → w = -|V i s|) ∧
        ((∀ k : ℤ, q i s ≠ k * M.width s) → w = M.foldVel q V i s)) := by
    intro i s
    by_cases hs : s ∈ M.box
    · obtain ⟨σ, hσ, hσx, hu⟩ := foldTraj_ray (M.width_pos hs) (q i s) (V i s)
      have hf := foldTraj_ray_fold (M.width_pos hs) hσ (hu.mono fun _ h => h.2)
      refine ⟨σ * V i s, ?_, fun h => (h hs).elim, fun _ => ⟨hf.1, hf.2, fun h => ?_⟩⟩
      · filter_upwards [hu] with u hu
        rw [foldTraj_vel_box _ _ _ _ hs, foldConf_box _ _ _ hs, foldConf_box _ _ _ hs]
        simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
        rw [hu.1, hu.2]
        exact ⟨rfl, rfl⟩
      · rw [foldTraj_vel_box _ _ _ _ hs, hσx h]
    · refine ⟨V i s, Eventually.of_forall fun u => ?_, fun _ => rfl, fun h => (hs h).elim⟩
      rw [foldTraj_vel_periodic _ _ _ _ hs, foldConf_periodic _ _ _ hs, foldConf_periodic _ _ _ hs]
      simp
  choose w hw1 hw2 hw3 using key
  refine ⟨fun i => WithLp.toLp 2 (w i), ?_, hw2, hw3⟩
  filter_upwards [eventually_all.2 fun i => eventually_all.2 (hw1 i)] with u hu
  constructor
  · funext i; ext s; exact (hu i s).1
  · funext i; ext s; exact (hu i s).2

/-! ### Contacts away from the folds -/

theorem foldTraj_abs_eq {u w : EuclideanSpace ℝ (Fin ν)} (h : ∀ s, |u s| ≤ |w s|)
    (h' : ‖w‖ ≤ ‖u‖) (s : Fin ν) : |u s| = |w s| := by
  by_contra hne
  have hlt : |u s| < |w s| := lt_of_le_of_ne (h s) hne
  have h1 : ‖u‖ ^ 2 < ‖w‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    refine Finset.sum_lt_sum (fun t _ => ?_) ⟨s, Finset.mem_univ s, ?_⟩
    · rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (h t) 2
    · rw [Real.norm_eq_abs, Real.norm_eq_abs]
      exact pow_lt_pow_left₀ hlt (abs_nonneg _) two_ne_zero
  exact absurd (pow_le_pow_left₀ (norm_nonneg _) h' 2) (not_le.2 h1)

theorem foldTraj_rel_apply (q : Conf ι ν) (i j : ι) (n : Fin ν → ℤ) (s : Fin ν) :
    M.rel q i j n s = q i s - q j s - n s * M.len s := rfl

/-- The lattice shift of the physical contact under an unfolded one. -/
@[expose] def foldTrajShift (n : Fin ν → ℤ) : Fin ν → ℤ := fun s => if s ∈ M.box then 0 else n s

theorem foldTraj_isShift (n : Fin ν → ℤ) : M.IsShift (M.foldTrajShift n) := fun s hs => by
  simp [foldTrajShift, hs]

theorem foldTraj_rel_le (q : Conf ι ν) (i j : ι) {ε : Fin ν → ℤˣ} (hε : M.IsParity ε)
    (n : Fin ν → ℤ) (s : Fin ν) :
    |M.rel (M.foldConf q) i j (M.foldTrajShift n) s| ≤ |M.urel q i j ε n s| := by
  rw [foldTraj_rel_apply, urel_apply]
  by_cases hs : s ∈ M.box
  · have h := (abs_fold_sub_fold (M.width s) (M.width_pos hs) (q i s) (q j s)).2 ⟨ε s, n s, rfl⟩
    rw [foldConf_box _ _ _ hs, foldConf_box _ _ _ hs]
    simp only [foldTrajShift, hs, ite_true, period, Int.cast_zero, zero_mul, sub_zero]
    refine h.trans_eq ?_
    congr 1; ring
  · rw [foldConf_periodic _ _ _ hs, foldConf_periodic _ _ _ hs]
    simp [foldTrajShift, hs, period, hε s hs]

/-- Every physical contact of the folded configuration lies under an unfolded contact. -/
theorem foldTraj_exists_uactive {q : Conf ι ν} (hq : M.UAdmissible q) {i j : ι} (hij : i < j)
    {n : Fin ν → ℤ} (hn : M.IsShift n) (h : ‖M.rel (M.foldConf q) i j n‖ = 2 * M.radius) :
    ∃ (e : M.Symbol) (n' : Fin ν → ℤ), e.i = i ∧ e.j = j ∧ M.foldTrajShift n' = n ∧
      M.UActive q e n' := by
  have key : ∀ s, ∃ (e : ℤˣ) (m : ℤ), (s ∉ M.box → e = 1 ∧ m = n s) ∧
      |q i s - ((e : ℤ) : ℝ) * q j s - m * M.period s| ≤ |M.rel (M.foldConf q) i j n s| := by
    intro s
    rw [foldTraj_rel_apply]
    by_cases hs : s ∈ M.box
    · obtain ⟨e, m, h⟩ := (abs_fold_sub_fold (M.width s) (M.width_pos hs) (q i s) (q j s)).1
      refine ⟨e, m, fun h => (h hs).elim, ?_⟩
      rw [foldConf_box _ _ _ hs, foldConf_box _ _ _ hs, hn s hs]
      simp only [hs, ite_true, period, Int.cast_zero, zero_mul, sub_zero]
      rw [h]
      refine le_of_eq ?_
      congr 1; ring
    · refine ⟨1, n s, fun _ => ⟨rfl, rfl⟩, ?_⟩
      rw [foldConf_periodic _ _ _ hs, foldConf_periodic _ _ _ hs]
      simp [hs, period]
  choose e m he hem using key
  have hpar : M.IsParity e := fun s hs => (he s hs).1
  refine ⟨⟨i, j, e, hij.ne, hpar⟩, m, rfl, rfl, ?_, hij, ?_⟩
  · funext s
    by_cases hs : s ∈ M.box
    · simp [foldTrajShift, hs, hn s hs]
    · simp [foldTrajShift, hs, (he s hs).2]
  · refine le_antisymm ?_ (hq i j hij.ne e hpar m)
    rw [← h]
    exact norm_le_of_abs_le hem

/-- Without a coordinate on a fold no wall is active. -/
theorem foldTraj_not_wall {q : Conf ι ν} (i : ι) {s : Fin ν} (hs : s ∈ M.box)
    (hf : ∀ k : ℤ, q i s ≠ k * M.width s) :
    M.foldConf q i s ≠ 0 ∧ M.foldConf q i s ≠ M.width s := by
  rw [foldConf_box _ _ _ hs]
  constructor <;> intro h
  · obtain ⟨k, hk⟩ := foldTraj_eq_mul_of_zero (M.width_pos hs) h
    exact hf k hk
  · obtain ⟨k, hk⟩ := foldTraj_eq_mul_of_width (M.width_pos hs) h
    exact hf k hk

/-- Off the folds a free configuration folds to one without active constraints. -/
theorem foldTraj_free {q : Conf ι ν} (hq : M.UAdmissible q) (hfree : ∀ e n, ¬ M.UActive q e n)
    (hf : ∀ i, ∀ s ∈ M.box, ∀ k : ℤ, q i s ≠ k * M.width s) (c : Constraint ι ν) :
    ¬ M.Active (M.foldConf q) c := by
  rcases c with ⟨i, s⟩ | ⟨i, s⟩ | ⟨i, j, n⟩
  · rintro ⟨hs, h⟩
    exact (M.foldTraj_not_wall i hs (hf i s hs)).1 h
  · rintro ⟨hs, h⟩
    exact (M.foldTraj_not_wall i hs (hf i s hs)).2 h
  · rintro ⟨hij, hn, h⟩
    obtain ⟨e, n', -, -, -, h1⟩ := M.foldTraj_exists_uactive hq hij hn h
    exact hfree e n' h1

/-- At a contact the coordinates of the relative vector and of the physical one agree up to signs. -/
theorem foldTraj_rel_eq {q : Conf ι ν} (hq : M.UAdmissible q) {e : M.Symbol} {n : Fin ν → ℤ}
    (h : M.UActive q e n) (s : Fin ν) :
    |M.rel (M.foldConf q) e.i e.j (M.foldTrajShift n) s| = |M.urel q e.i e.j e.ε n s| := by
  refine foldTraj_abs_eq (M.foldTraj_rel_le q e.i e.j e.parity n) ?_ s
  rw [h.2]
  exact ((admissible_foldConf_iff M q).2 hq).2 _ _ e.ne _ (M.foldTraj_isShift n)

/-- The signs of the sheet of both balls carry the relative vector to the physical one. -/
theorem foldTraj_rel_sign {q : Conf ι ν} (hq : M.UAdmissible q)
    (hf : ∀ i, ∀ s ∈ M.box, ∀ k : ℤ, q i s ≠ k * M.width s) {e : M.Symbol} {n : Fin ν → ℤ}
    (h : M.UActive q e n) {s : Fin ν} (hs : s ∈ M.box) :
    M.rel (M.foldConf q) e.i e.j (M.foldTrajShift n) s =
        foldSign (M.width s) (q e.i s) * M.urel q e.i e.j e.ε n s ∧
      M.rel (M.foldConf q) e.i e.j (M.foldTrajShift n) s =
        foldSign (M.width s) (q e.j s) * (((e.ε s : ℤ) : ℝ) * M.urel q e.i e.j e.ε n s) := by
  have ha := M.width_pos hs
  have h1 := M.foldTraj_rel_eq hq h s
  have hR : M.rel (M.foldConf q) e.i e.j (M.foldTrajShift n) s =
      fold (M.width s) (q e.i s) - fold (M.width s) (q e.j s) := by
    rw [foldTraj_rel_apply, foldConf_box _ _ _ hs, foldConf_box _ _ _ hs]
    simp [foldTrajShift, hs]
  have hU : M.urel q e.i e.j e.ε n s =
      q e.i s - (((e.ε s : ℤ) : ℝ) * q e.j s + 2 * n s * M.width s) := by
    rw [urel_apply]; simp only [period, hs, ite_true]; ring
  have hε := units_mul_self (e.ε s)
  have hU' : q e.j s - (((e.ε s : ℤ) : ℝ) * q e.i s + 2 * ((-(e.ε s * n s) : ℤ) : ℝ) * M.width s) =
      -(((e.ε s : ℤ) : ℝ) * M.urel q e.i e.j e.ε n s) := by
    rw [hU]; push_cast; linear_combination (-q e.j s) * hε
  rw [hR] at h1 ⊢
  constructor
  · have h2 := foldTraj_attained ha (hf e.i s hs)
      (z := ((e.ε s : ℤ) : ℝ) * q e.j s + 2 * n s * M.width s) (by rw [fold_units, h1, hU])
    rwa [fold_units, ← hU] at h2
  · have h2 := foldTraj_attained ha (hf e.j s hs)
      (z := ((e.ε s : ℤ) : ℝ) * q e.i s + 2 * ((-(e.ε s * n s) : ℤ) : ℝ) * M.width s)
      (by rw [fold_units, hU', abs_neg, abs_mul, abs_units, one_mul, ← h1, abs_sub_comm])
    rw [fold_units, hU'] at h2
    linear_combination -h2

theorem foldTraj_single_apply (i b : ι) (x : EuclideanSpace ℝ (Fin ν)) (s : Fin ν) :
    (Pi.single i x : Conf ι ν) b s = if b = i then x s else 0 := by
  by_cases h : b = i
  · subst h; simp
  · simp [h]

theorem foldTraj_sum_gen (e : M.Symbol) (z : EuclideanSpace ℝ (Fin ν)) (b : ι) (s : Fin ν) :
    (∑ t, z t • e.gen t) b s = (if b = e.i then (M.mass e.i)⁻¹ * z s else 0) -
      if b = e.j then (M.mass e.j)⁻¹ * (((e.ε s : ℤ) : ℝ) * z s) else 0 := by
  have h1 : (∑ t, z t • e.gen t) b s = ∑ t, z t * e.gen t b s := by
    rw [Finset.sum_apply]
    simp
  have h2 : ∀ t, e.gen t b s = if t = s then ((if b = e.i then (M.mass e.i)⁻¹ else 0) -
      if b = e.j then ((e.ε s : ℤ) : ℝ) * (M.mass e.j)⁻¹ else 0) else 0 := by
    intro t
    rw [Symbol.gen, Pi.sub_apply, PiLp.sub_apply, foldTraj_single_apply, foldTraj_single_apply]
    by_cases hts : t = s
    · subst hts
      simp
    · have hts' : ¬ s = t := fun h => hts h.symm
      simp [hts, hts']
  rw [h1, Finset.sum_congr rfl fun t _ => by rw [h2 t]]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  split_ifs <;> ring

/-- The gradient of a contact is carried to the gradient of the physical contact. -/
theorem foldTraj_grad {q : Conf ι ν} (hq : M.UAdmissible q)
    (hf : ∀ i, ∀ s ∈ M.box, ∀ k : ℤ, q i s ≠ k * M.width s) {e : M.Symbol} {n : Fin ν → ℤ}
    (h : M.UActive q e n) :
    M.foldVel q (∑ s, M.urel q e.i e.j e.ε n s • e.gen s) =
      M.grad (M.foldConf q) (.pair e.i e.j (M.foldTrajShift n)) := by
  funext b; ext s
  have hR : M.grad (M.foldConf q) (.pair e.i e.j (M.foldTrajShift n)) b s =
      (if b = e.i then (M.mass e.i)⁻¹ * M.rel (M.foldConf q) e.i e.j (M.foldTrajShift n) s else 0) -
      if b = e.j then (M.mass e.j)⁻¹ * M.rel (M.foldConf q) e.i e.j (M.foldTrajShift n) s
        else 0 := by
    rw [grad, Pi.sub_apply, PiLp.sub_apply, foldTraj_single_apply, foldTraj_single_apply]
    rfl
  rw [hR]
  by_cases hs : s ∈ M.box
  · obtain ⟨h1, h2⟩ := M.foldTraj_rel_sign hq hf h hs
    rw [foldTraj_vel_box _ _ _ _ hs, foldTraj_sum_gen]
    by_cases hi : b = e.i
    · have hj : ¬ b = e.j := fun hj => e.ne (hi.symm.trans hj)
      simp only [hi, e.ne, ite_true, ite_false, h1]; ring
    · by_cases hj : b = e.j
      · simp only [hj, e.ne.symm, ite_true, ite_false, h2]; ring
      · simp [hi, hj]
  · have h1 : M.rel (M.foldConf q) e.i e.j (M.foldTrajShift n) s = M.urel q e.i e.j e.ε n s := by
      rw [foldTraj_rel_apply, urel_apply, foldConf_periodic _ _ _ hs, foldConf_periodic _ _ _ hs]
      simp [foldTrajShift, hs, period, e.parity s hs]
    rw [foldTraj_vel_periodic _ _ _ _ hs, foldTraj_sum_gen, h1, e.parity s hs]
    simp

theorem foldTraj_normal {q : Conf ι ν} (hq : M.UAdmissible q)
    (hf : ∀ i, ∀ s ∈ M.box, ∀ k : ℤ, q i s ≠ k * M.width s) {e : M.Symbol} {n : Fin ν → ℤ}
    (h : M.UActive q e n) :
    M.foldVel q (M.unormal q e n) =
      M.normal (M.foldConf q) (.pair e.i e.j (M.foldTrajShift n)) := by
  unfold normal unormal massNorm
  rw [← M.foldTraj_grad hq hf h, foldTraj_massInner, foldTraj_vel_smul]

/-- Off the folds a simple contact folds to a simple contact. -/
theorem foldTraj_contact {q : Conf ι ν} (hq : M.UAdmissible q)
    (hf : ∀ i, ∀ s ∈ M.box, ∀ k : ℤ, q i s ≠ k * M.width s) {e : M.Symbol} {n : Fin ν → ℤ}
    (h : ∀ e' n', M.UActive q e' n' ↔ e' = e ∧ n' = n) (c : Constraint ι ν) :
    M.Active (M.foldConf q) c ↔ c = .pair e.i e.j (M.foldTrajShift n) := by
  have hact : M.UActive q e n := (h e n).2 ⟨rfl, rfl⟩
  constructor
  · intro hc
    rcases c with ⟨i, s⟩ | ⟨i, s⟩ | ⟨i, j, m⟩
    · exact ((M.foldTraj_not_wall i hc.1 (hf i s hc.1)).1 hc.2).elim
    · exact ((M.foldTraj_not_wall i hc.1 (hf i s hc.1)).2 hc.2).elim
    · obtain ⟨hij, hm, h1⟩ := hc
      obtain ⟨e', n', rfl, rfl, rfl, h2⟩ := M.foldTraj_exists_uactive hq hij hm h1
      obtain ⟨rfl, rfl⟩ := (h e' n').1 h2
      rfl
  · rintro rfl
    refine ⟨hact.1, M.foldTraj_isShift n, le_antisymm ?_ ?_⟩
    · rw [← hact.2]
      exact norm_le_of_abs_le (M.foldTraj_rel_le q e.i e.j e.parity n)
    · exact ((admissible_foldConf_iff M q).2 hq).2 _ _ e.ne _ (M.foldTraj_isShift n)

/-! ### Reflection in a wall -/

/-- Reflection in the normal of a wall changes the sign of one coordinate. -/
theorem foldTraj_wall_reflect (i : ι) (s : Fin ν) {τ : ℝ} (hτ : τ = 1 ∨ τ = -1) {g Wm Wp : Conf ι ν}
    (hg : g = τ • Pi.single i ((M.mass i)⁻¹ • EuclideanSpace.single s (1 : ℝ)))
    (h0 : τ * Wm i s < 0) (h1 : Wp i s = -Wm i s)
    (h2 : ∀ i' s', ¬ (i' = i ∧ s' = s) → Wp i' s' = Wm i' s') :
    M.massInner Wm ((M.massNorm g)⁻¹ • g) < 0 ∧ Wp = M.reflect ((M.massNorm g)⁻¹ • g) Wm := by
  have hm := M.mass_pos i
  have hττ : τ * τ = 1 := by rcases hτ with rfl | rfl <;> norm_num
  have hg1 : ∀ w, M.massInner w g = τ * w i s := by
    intro w
    rw [hg, mInner_smul_right, mInner_single, real_inner_smul_right,
      EuclideanSpace.inner_single_right]
    simp only [conj_trivial, one_mul]
    field_simp
  have hg2 : ∀ b t, g b t = if b = i ∧ t = s then τ * (M.mass i)⁻¹ else 0 := by
    intro b t
    by_cases hb : b = i <;> by_cases ht : t = s <;> simp [hg, hb, ht]
  have hgg : M.massInner g g = (M.mass i)⁻¹ := by
    rw [hg1, hg2]; simp only [and_self, ite_true]; rw [← mul_assoc, hττ, one_mul]
  have hN : 0 < M.massNorm g := by
    unfold massNorm; rw [hgg]; exact Real.sqrt_pos.2 (inv_pos.2 hm)
  have hNN : (M.massNorm g)⁻¹ * (M.massNorm g)⁻¹ = M.mass i := by
    rw [← mul_inv]
    unfold massNorm
    rw [Real.mul_self_sqrt (by rw [hgg]; exact (inv_pos.2 hm).le), hgg, inv_inv]
  refine ⟨?_, ?_⟩
  · rw [mInner_smul_right, hg1]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hN) h0
  · funext b; ext t
    have h3 : M.reflect ((M.massNorm g)⁻¹ • g) Wm b t =
        Wm b t - 2 * M.mass i * (τ * Wm i s) * g b t := by
      unfold reflect
      rw [mInner_smul_right, hg1, ← hNN]
      simp only [Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
      ring
    rw [h3, hg2]
    by_cases hbt : b = i ∧ t = s
    · obtain ⟨rfl, rfl⟩ := hbt
      simp only [and_self, ite_true]
      rw [h1]
      field_simp
      linear_combination (2 * Wm b t) * hττ
    · simp only [hbt, ite_false, mul_zero, sub_zero]
      exact h2 b t hbt

/-- When one coordinate is on a fold and no contact is active, exactly one wall is active, and the
change of the sheet is the reflection in this wall. -/
theorem foldTraj_wall {q : Conf ι ν} (hq : M.UAdmissible q) (hfree : ∀ e n, ¬ M.UActive q e n)
    {i : ι} {s : Fin ν} (hs : s ∈ M.box) {k : ℤ} (hk : q i s = k * M.width s)
    (hone : ∀ i', ∀ s' ∈ M.box, (∃ k : ℤ, q i' s' = k * M.width s') → i' = i ∧ s' = s)
    {x : ℝ} (hx : x ≠ 0) {Wm Wp : Conf ι ν}
    (h0 : fold (M.width s) (q i s) = 0 → Wp i s = |x| ∧ Wm i s = -|x|)
    (h1 : fold (M.width s) (q i s) = M.width s → Wp i s = -|x| ∧ Wm i s = |x|)
    (h2 : ∀ i' s', ¬ (i' = i ∧ s' = s) → Wp i' s' = Wm i' s') :
    ∃ c, (∀ c', M.Active (M.foldConf q) c' ↔ c' = c) ∧
      M.massInner Wm (M.normal (M.foldConf q) c) < 0 ∧
      Wp = M.reflect (M.normal (M.foldConf q) c) Wm := by
  have ha := M.width_pos hs
  have hx' : 0 < |x| := abs_pos.2 hx
  have hpair : ∀ i' j' n, ¬ M.Active (M.foldConf q) (.pair i' j' n) := by
    rintro i' j' n ⟨hij, hn, h⟩
    obtain ⟨e, n', -, -, -, h1⟩ := M.foldTraj_exists_uactive hq hij hn h
    exact hfree e n' h1
  have hlow : ∀ i' s', M.Active (M.foldConf q) (.lowerWall i' s') → i' = i ∧ s' = s := by
    rintro i' s' ⟨hs', h⟩
    rw [foldConf_box _ _ _ hs'] at h
    exact hone i' s' hs' (foldTraj_eq_mul_of_zero (M.width_pos hs') h)
  have hupp : ∀ i' s', M.Active (M.foldConf q) (.upperWall i' s') → i' = i ∧ s' = s := by
    rintro i' s' ⟨hs', h⟩
    rw [foldConf_box _ _ _ hs'] at h
    exact hone i' s' hs' (foldTraj_eq_mul_of_width (M.width_pos hs') h)
  rcases foldTraj_fold_mul ha k with h | h <;> rw [← hk] at h
  · obtain ⟨hp, hm⟩ := h0 h
    refine ⟨.lowerWall i s, fun c' => ⟨fun hc => ?_, ?_⟩, ?_⟩
    · rcases c' with ⟨i', s'⟩ | ⟨i', s'⟩ | ⟨i', j', n⟩
      · obtain ⟨rfl, rfl⟩ := hlow i' s' hc
        rfl
      · obtain ⟨rfl, rfl⟩ := hupp i' s' hc
        have h3 := hc.2
        rw [foldConf_box _ _ _ hs, h] at h3
        exact absurd h3 ha.ne
      · exact (hpair _ _ _ hc).elim
    · rintro rfl
      exact ⟨hs, by rw [foldConf_box _ _ _ hs, h]⟩
    · exact M.foldTraj_wall_reflect i s (τ := 1) (Or.inl rfl) (by simp [grad])
        (by rw [hm]; linarith) (by rw [hp, hm, neg_neg]) h2
  · obtain ⟨hp, hm⟩ := h1 h
    refine ⟨.upperWall i s, fun c' => ⟨fun hc => ?_, ?_⟩, ?_⟩
    · rcases c' with ⟨i', s'⟩ | ⟨i', s'⟩ | ⟨i', j', n⟩
      · obtain ⟨rfl, rfl⟩ := hlow i' s' hc
        have h3 := hc.2
        rw [foldConf_box _ _ _ hs, h] at h3
        exact absurd h3 ha.ne'
      · obtain ⟨rfl, rfl⟩ := hupp i' s' hc
        rfl
      · exact (hpair _ _ _ hc).elim
    · rintro rfl
      exact ⟨hs, by rw [foldConf_box _ _ _ hs, h]⟩
    · exact M.foldTraj_wall_reflect i s (τ := -1) (Or.inr rfl)
        (by simp only [grad, neg_smul, one_smul]; rw [← Pi.single_neg])
        (by rw [hm]; linarith) (by rw [hp, hm]) h2

/-! ### Folding of trajectories -/

/-- A regular unfolded trajectory folds to a regular physical one, up to the values of the velocity at
the wall hits, when no ball coordinate is on a fold at a collision, at most one is on a fold at any
time, and it crosses the fold with nonzero speed. -/
theorem regular_of_unfolded {I : Set ℝ} (hI : IsOpen I) {q v : ℝ → Conf ι ν}
    (h : M.IsURegularTrajectoryOn I q v)
    (hsimple : ∀ t ∈ I, ∀ i, ∀ s ∈ M.box, (∃ k : ℤ, q t i s = k * M.width s) →
      M.IsFree q t ∧ v t i s ≠ 0 ∧
        ∀ i', ∀ s' ∈ M.box, (∃ k : ℤ, q t i' s' = k * M.width s') → i' = i ∧ s' = s) :
    ∃ w : ℝ → Conf ι ν, M.IsRegularTrajectoryOn I (fun t => M.foldConf (q t)) w ∧
      ∀ t ∈ I, (∀ i, ∀ s ∈ M.box, ∀ k : ℤ, q t i s ≠ k * M.width s) →
        w t = M.foldVel (q t) (v t) := by
  classical
  -- the right limit of the folded velocity
  set w : ℝ → Conf ι ν := fun t => limUnder (𝓝[>] t) fun u => M.foldVel (q u) (v u) with hw
  have hlim : ∀ {t b : ℝ} {W : Conf ι ν}, t < b →
      (∀ u ∈ Ioo t b, M.foldVel (q u) (v u) = W) → w t = W := by
    intro t b W hb h1
    refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
    filter_upwards [Ioo_mem_nhdsGT hb] with u hu
    exact (h1 u hu).symm
  have key : ∀ t ∈ I, (M.Admissible (M.foldConf (q t)) ∧ ∃ vm : Conf ι ν, ∃ ε > 0,
      (∀ u ∈ Ioo (t - ε) t, w u = vm ∧ M.foldConf (q u) = M.foldConf (q t) + (u - t) • vm) ∧
      (∀ u ∈ Ico t (t + ε), w u = w t ∧ M.foldConf (q u) = M.foldConf (q t) + (u - t) • w t) ∧
      ((w t = vm ∧ ∀ c, ¬ M.Active (M.foldConf (q t)) c) ∨
        ∃ c, (∀ c', M.Active (M.foldConf (q t)) c' ↔ c' = c) ∧
          M.massInner vm (M.normal (M.foldConf (q t)) c) < 0 ∧
          w t = M.reflect (M.normal (M.foldConf (q t)) c) vm)) ∧
      ((∀ i, ∀ s ∈ M.box, ∀ k : ℤ, q t i s ≠ k * M.width s) →
        w t = M.foldVel (q t) (v t)) := by
    intro t ht
    obtain ⟨hq, vm, ε, hε, hl, hr, hcase⟩ := h t ht
    obtain ⟨Wp, hWp, hWp1, hWp2⟩ := M.foldTraj_confRay (q t) (v t)
    obtain ⟨Wn, hWn, hWn1, hWn2⟩ := M.foldTraj_confRay (q t) (-vm)
    obtain ⟨δp, hδp, hP⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hWp
    obtain ⟨δn, hδn, hN⟩ := mem_nhdsGT_iff_exists_Ioo_subset.1 hWn
    have hδp : 0 < δp := hδp
    have hδn : 0 < δn := hδn
    set ε' := min ε (min δp δn) with hε'
    have hε'0 : 0 < ε' := lt_min hε (lt_min hδp hδn)
    have hle1 : ε' ≤ ε := min_le_left _ _
    have hle2 : ε' ≤ δp := (min_le_right _ _).trans (min_le_left _ _)
    have hle3 : ε' ≤ δn := (min_le_right _ _).trans (min_le_right _ _)
    have hright : ∀ u ∈ Ioo t (t + ε'), M.foldVel (q u) (v u) = Wp ∧
        M.foldConf (q u) = M.foldConf (q t) + (u - t) • Wp := by
      intro u hu
      obtain ⟨h1, h2⟩ := hr u ⟨hu.1.le, by linarith [hu.2]⟩
      have h3 := hP (show u - t ∈ Ioo 0 δp from ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      rw [h1, h2]
      exact h3
    have hleft : ∀ u ∈ Ioo (t - ε') t, M.foldVel (q u) (v u) = -Wn ∧
        M.foldConf (q u) = M.foldConf (q t) + (u - t) • (-Wn) := by
      intro u hu
      obtain ⟨h1, h2⟩ := hl u ⟨by linarith [hu.1], hu.2⟩
      have h3 := hN (show t - u ∈ Ioo 0 δn from ⟨by linarith [hu.2], by linarith [hu.1]⟩)
      have h4 : q t + (t - u) • (-vm) = q u := by rw [h2]; module
      obtain ⟨h5, h6⟩ := h3
      rw [h4] at h5 h6
      refine ⟨?_, by rw [h6]; module⟩
      rw [h1, ← h5, foldTraj_vel_neg, neg_neg]
    have hwt : ∀ u ∈ Ico t (t + ε'), w u = Wp := fun u hu =>
      hlim hu.2 fun u' hu' => (hright u' ⟨hu.1.trans_lt hu'.1, hu'.2⟩).1
    have hwt0 : w t = Wp := hwt t ⟨le_rfl, by linarith⟩
    have hnofold : (∀ i, ∀ s ∈ M.box, ∀ k : ℤ, q t i s ≠ k * M.width s) →
        Wp = M.foldVel (q t) (v t) ∧ -Wn = M.foldVel (q t) vm := by
      intro hf
      constructor
      · funext i; ext s
        by_cases hs : s ∈ M.box
        · exact (hWp2 i s hs).2.2 (hf i s hs)
        · rw [hWp1 i s hs, foldTraj_vel_periodic _ _ _ _ hs]
      · rw [← neg_neg vm, foldTraj_vel_neg]
        congr 1
        funext i; ext s
        by_cases hs : s ∈ M.box
        · exact (hWn2 i s hs).2.2 (hf i s hs)
        · rw [hWn1 i s hs, foldTraj_vel_periodic _ _ _ _ hs]
    refine ⟨⟨(admissible_foldConf_iff M _).2 hq, -Wn, ε', hε'0, fun u hu => ⟨?_, (hleft u hu).2⟩,
      fun u hu => ⟨by rw [hwt u hu, hwt0], ?_⟩, ?_⟩, fun hf => by rw [hwt0, (hnofold hf).1]⟩
    · exact hlim hu.2 fun u' hu' => (hleft u' ⟨hu.1.trans hu'.1, hu'.2⟩).1
    · rw [hwt0]
      rcases hu.1.eq_or_lt with rfl | hu1
      · simp
      · exact (hright u ⟨hu1, hu.2⟩).2
    rw [hwt0]
    by_cases hf : ∀ i, ∀ s ∈ M.box, ∀ k : ℤ, q t i s ≠ k * M.width s
    · obtain ⟨h1, h2⟩ := hnofold hf
      rw [h1, h2]
      rcases hcase with ⟨h3, h4⟩ | ⟨e, n, h3, h4, h5⟩
      · exact Or.inl ⟨by rw [h3], M.foldTraj_free hq h4 hf⟩
      · have hact : M.UActive (q t) e n := (h3 e n).2 ⟨rfl, rfl⟩
        refine Or.inr ⟨_, M.foldTraj_contact hq hf h3, ?_, ?_⟩
        · rw [← M.foldTraj_normal hq hf hact, foldTraj_massInner]
          exact h4
        · rw [← M.foldTraj_normal hq hf hact, ← foldTraj_reflect, h5]
    · push Not at hf
      obtain ⟨i, s, hs, k, hk⟩ := hf
      obtain ⟨hfree, hne, hone⟩ := hsimple t ht i s hs ⟨k, hk⟩
      have hvm : v t = vm := by
        rcases hcase with h3 | ⟨e, n, h3, -⟩
        · exact h3.1
        · exact (hfree e n ((h3 e n).2 ⟨rfl, rfl⟩)).elim
      refine Or.inr (M.foldTraj_wall hq hfree hs hk hone hne ?_ ?_ ?_)
      · intro h0
        refine ⟨(hWp2 i s hs).1 h0, ?_⟩
        have h1 := (hWn2 i s hs).1 h0
        simp only [Pi.neg_apply, PiLp.neg_apply, abs_neg] at h1 ⊢
        rw [h1, hvm]
      · intro h0
        refine ⟨(hWp2 i s hs).2.1 h0, ?_⟩
        have h1 := (hWn2 i s hs).2.1 h0
        simp only [Pi.neg_apply, PiLp.neg_apply, abs_neg] at h1 ⊢
        rw [h1, hvm, neg_neg]
      · intro i' s' hne'
        by_cases hs' : s' ∈ M.box
        · have hf' : ∀ k : ℤ, q t i' s' ≠ k * M.width s' := fun k' hk' =>
            hne' (hone i' s' hs' ⟨k', hk'⟩)
          have h1 := (hWn2 i' s' hs').2.2 hf'
          rw [(hWp2 i' s' hs').2.2 hf', Pi.neg_apply, PiLp.neg_apply, h1, foldTraj_vel_neg,
            Pi.neg_apply, PiLp.neg_apply, neg_neg, hvm]
        · rw [hWp1 i' s' hs', Pi.neg_apply, PiLp.neg_apply, hWn1 i' s' hs', Pi.neg_apply,
            PiLp.neg_apply, neg_neg, hvm]
  exact ⟨w, fun t ht => (key t ht).1, fun t ht => (key t ht).2⟩

end Model

end HardBallsBox
