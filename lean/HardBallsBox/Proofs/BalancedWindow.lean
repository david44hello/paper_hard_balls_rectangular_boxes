-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.SignFlips
public import HardBallsBox.Proofs.AvoidingNull
public import HardBallsBox.Proofs.TailKinds
public import HardBallsBox.Proofs.Trajectory
public import HardBallsBox.Proofs.Stable

/-!
# Orbits with balanced parities that have a sufficient window in the smaller system

When the parities on the axes in `S` are balanced, a change of signs turns the orbit into an orbit
of the smaller system in which these axes are periodic. Fix an axis `s` in `S`. In the smaller
system two balls may have opposite positions on this axis, up to periods, and be near each other on
the other axes. In the original system the positions of such balls overlap, for the opposite parity
on `s`. So the transformed orbit avoids an open set of positions, and almost every orbit with a
sufficient window on a hypersurface with a negative quadratic form visits this set.

The open set contains a strict configuration: if in a strict configuration no two balls are near
each other on the axes different from `s`, then the coordinates on `s` can be chosen freely, and one
ball can be moved until its distance from the nearest other one, measured on the other axes, is
slightly less than the diameter. A common translation along `s` makes the two positions on `s`
opposite.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Bwin

section Geometry

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {ν : ℕ} {M : Model κ ν}

/-- The vector with the coordinate on the axis `s` replaced by zero. -/
@[expose] noncomputable def dropAxis (s : Fin ν) :
    EuclideanSpace ℝ (Fin ν) →ₗ[ℝ] EuclideanSpace ℝ (Fin ν) where
  toFun z := WithLp.toLp 2 fun t => if t = s then 0 else z t
  map_add' u w := by ext t; by_cases h : t = s <;> simp [h]
  map_smul' c w := by ext t; by_cases h : t = s <;> simp [h]

theorem dropAxis_apply (s : Fin ν) (z : EuclideanSpace ℝ (Fin ν)) (t : Fin ν) :
    dropAxis s z t = if t = s then 0 else z t := rfl

theorem norm_sq_dropAxis (s : Fin ν) (z : EuclideanSpace ℝ (Fin ν)) :
    ‖z‖ ^ 2 = ‖dropAxis s z‖ ^ 2 + z s ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  have h : ∀ t, ‖z t‖ ^ 2 = ‖dropAxis s z t‖ ^ 2 + if t = s then z s ^ 2 else 0 := by
    intro t
    rw [dropAxis_apply]
    by_cases ht : t = s <;> simp [ht]
  rw [Finset.sum_congr rfl fun t _ => h t, Finset.sum_add_distrib, Finset.sum_ite_eq']
  simp

variable (M) in
/-- The positions at which two balls overlap, when the parity on the axis `s` is reversed. -/
def oppositeNear (s : Fin ν) : Set (Conf κ ν) :=
  {q | ∃ i j, i < j ∧ ∃ ε, M.IsParity ε ∧ ∃ n,
    ‖M.urel q i j (Function.update ε s (-1)) n‖ < 2 * M.radius}

theorem isOpen_oppositeNear (s : Fin ν) : IsOpen (oppositeNear M s) := by
  rw [isOpen_iff_mem_nhds]
  rintro q ⟨i, j, hij, ε, hε, n, h⟩
  have h1 : Continuous fun q : Conf κ ν => ‖M.urel q i j (Function.update ε s (-1)) n‖ := by
    unfold urel
    fun_prop
  filter_upwards [h1.continuousAt.eventually_lt_const h] with q' h'
  exact ⟨i, j, hij, ε, hε, n, h'⟩

theorem latticeInvariant_oppositeNear (s : Fin ν) : M.LatticeInvariant (oppositeNear M s) := by
  rintro m q ⟨i, j, hij, ε, hε, n, h⟩
  refine ⟨i, j, hij, ε, hε,
    fun t => n t + m i t - ((Function.update ε s (-1) t : ℤˣ) : ℤ) * m j t, ?_⟩
  convert h using 2
  ext t
  change q i t + m i t * M.period t - (((Function.update ε s (-1) t : ℤˣ) : ℤ) : ℝ) *
      (q j t + m j t * M.period t) -
      ((n t + m i t - ((Function.update ε s (-1) t : ℤˣ) : ℤ) * m j t : ℤ) : ℝ) * M.period t =
    q i t - (((Function.update ε s (-1) t : ℤˣ) : ℤ) : ℝ) * q j t - n t * M.period t
  push_cast
  ring

/-- If two balls of a strict configuration are near each other on the axes different from the periodic
axis `s`, then a common translation leads to a strict configuration in the open set. -/
theorem exists_opposite_of_near {s : Fin ν} (hs : s ∉ M.box) {q : Conf κ ν} (hq : M.UStrict q)
    {i j : κ} (hij : i < j) {ε : Fin ν → ℤˣ} (hε : M.IsParity ε) {n : Fin ν → ℤ}
    (h : ‖dropAxis s (M.urel q i j ε n)‖ < 2 * M.radius) :
    ∃ q' ∈ oppositeNear M s, M.UStrict q' := by
  set a : ℝ := -(q i s + q j s) / 2 with ha
  refine ⟨fun k => WithLp.toLp 2 fun t => q k t + if t = s then a else 0,
    ⟨i, j, hij, ε, hε, Function.update n s 0, ?_⟩, fun c => ?_⟩
  · convert h using 2
    ext t
    rw [dropAxis_apply]
    change (q i t + if t = s then a else 0) - (((Function.update ε s (-1) t : ℤˣ) : ℤ) : ℝ) *
        (q j t + if t = s then a else 0) - ((Function.update n s 0 t : ℤ) : ℝ) * M.period t =
      if t = s then 0 else q i t - ((ε t : ℤ) : ℝ) * q j t - n t * M.period t
    by_cases ht : t = s
    · subst ht
      simp [ha]
      ring
    · simp [ht]
  · convert hq c using 2
    ext t
    change (q c.e.i t + if t = s then a else 0) - ((c.e.ε t : ℤ) : ℝ) *
        (q c.e.j t + if t = s then a else 0) - c.n t * M.period t =
      q c.e.i t - ((c.e.ε t : ℤ) : ℝ) * q c.e.j t - c.n t * M.period t
    by_cases ht : t = s
    · subst ht
      rw [c.e.parity t hs]
      simp
    · simp [ht]

omit [LinearOrder κ] in
/-- Points on a circle, one for each ball, with positive distances from each other. -/
theorem exists_heights {P : ℝ} (hP : 0 < P) :
    ∃ h : κ → ℝ, ∃ δ > (0 : ℝ), ∀ k l, k ≠ l → ∀ m : ℤ, δ ≤ |h k - h l - m * P| := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · exact ⟨fun _ => 0, 1, one_pos, fun k => (hκ.false k).elim⟩
  have hN : 0 < Fintype.card κ := Fintype.card_pos
  have hN' : (0 : ℝ) < Fintype.card κ := by exact_mod_cast hN
  refine ⟨fun k => ((Fintype.equivFin κ k : ℕ) : ℝ) * (P / Fintype.card κ), P / Fintype.card κ,
    div_pos hP hN', fun k l hkl m => ?_⟩
  set x : ℤ := ((Fintype.equivFin κ k : ℕ) : ℤ) - ((Fintype.equivFin κ l : ℕ) : ℤ) with hx
  have h1 : x ≠ 0 := by
    intro h2
    refine hkl ((Fintype.equivFin κ).injective (Fin.ext ?_))
    omega
  have h2 : |x| < Fintype.card κ := by
    have h3 := (Fintype.equivFin κ k).2
    have h4 := (Fintype.equivFin κ l).2
    rw [abs_lt]
    omega
  have h3 : x - m * Fintype.card κ ≠ 0 := by
    intro h4
    exact h1 (Int.eq_zero_of_abs_lt_dvd ⟨m, by linarith [mul_comm m (Fintype.card κ : ℤ)]⟩ h2)
  have h4 : (1 : ℝ) ≤ |((x - m * Fintype.card κ : ℤ) : ℝ)| := by
    rw [← Int.cast_abs]
    exact_mod_cast Int.one_le_abs h3
  have h5 : ((Fintype.equivFin κ k : ℕ) : ℝ) * (P / Fintype.card κ) -
      ((Fintype.equivFin κ l : ℕ) : ℝ) * (P / Fintype.card κ) - m * P =
      ((x - m * Fintype.card κ : ℤ) : ℝ) * (P / Fintype.card κ) := by
    rw [hx]
    push_cast
    field_simp
  change _ ≤ |((Fintype.equivFin κ k : ℕ) : ℝ) * (P / Fintype.card κ) -
      ((Fintype.equivFin κ l : ℕ) : ℝ) * (P / Fintype.card κ) - m * P|
  rw [h5, abs_mul, abs_of_pos (div_pos hP hN')]
  exact le_mul_of_one_le_left (div_pos hP hN').le h4

/-- If there is a strict configuration, then there is one in which two balls are near each other on the
axes different from the periodic axis `s`. -/
theorem exists_near {s : Fin ν} (hs : s ∉ M.box) (hN : 2 ≤ Fintype.card κ) {q : Conf κ ν}
    (hq : M.UStrict q) :
    ∃ q', M.UStrict q' ∧ ∃ i j, i < j ∧ ∃ ε, M.IsParity ε ∧ ∃ n,
      ‖dropAxis s (M.urel q' i j ε n)‖ < 2 * M.radius := by
  by_cases hfar : ∃ i j, i < j ∧ ∃ ε, M.IsParity ε ∧ ∃ n,
      ‖dropAxis s (M.urel q i j ε n)‖ < 2 * M.radius
  · exact ⟨q, hq, hfar⟩
  push Not at hfar
  have hr := M.radius_pos
  obtain ⟨h, δ, hδ, hh⟩ := exists_heights (κ := κ) (P := M.period s) (by
    simpa [period, hs] using M.len_pos s)
  -- the first ball and another one
  have hne : (Finset.univ : Finset κ).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_univ]; omega)
  set i := (Finset.univ : Finset κ).min' hne with hi
  have hmin : ∀ k, i ≤ k := fun k => Finset.min'_le _ _ (Finset.mem_univ k)
  obtain ⟨j, hj⟩ := Fintype.exists_ne_of_one_lt_card (by omega) i
  have hij : i < j := lt_of_le_of_ne (hmin j) hj.symm
  -- a distance slightly less than the diameter
  obtain ⟨c, hc0, hc2, hc⟩ : ∃ c : ℝ, 0 < c ∧ c < 2 * M.radius ∧
      (2 * M.radius) ^ 2 < c ^ 2 + δ ^ 2 := by
    set η := min M.radius (δ ^ 2 / (4 * M.radius)) with hη
    have h1 : 0 < η := lt_min hr (by positivity)
    have h2 : η ≤ M.radius := min_le_left _ _
    have h3 : η * (4 * M.radius) ≤ δ ^ 2 := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    exact ⟨2 * M.radius - η, by linarith, by linarith, by nlinarith [mul_pos h1 h1]⟩
  -- the forbidden centres for the first ball, on the other axes
  let Z : Set (EuclideanSpace ℝ (Fin ν)) := {z | ∃ k, i < k ∧ ∃ ε, M.IsParity ε ∧
    ∃ n : Fin ν → ℤ,
      z = dropAxis s (WithLp.toLp 2 fun t => ((ε t : ℤ) : ℝ) * q k t + n t * M.period t)}
  have hjZ : dropAxis s (q j) ∈ Z := by
    refine ⟨j, hij, fun _ => 1, fun _ _ => rfl, 0, ?_⟩
    congr 1
    ext t
    simp
  have hsub : ∀ (x : EuclideanSpace ℝ (Fin ν)) (k : κ) (ε : Fin ν → ℤˣ) (n : Fin ν → ℤ),
      x - (WithLp.toLp 2 fun t => ((ε t : ℤ) : ℝ) * q k t + n t * M.period t) =
        WithLp.toLp 2 fun t => x t - ((ε t : ℤ) : ℝ) * q k t - n t * M.period t := by
    intro x k ε n
    ext t
    change x t - (((ε t : ℤ) : ℝ) * q k t + n t * M.period t) = _
    ring
  have hcont : Continuous fun x : EuclideanSpace ℝ (Fin ν) => Metric.infDist (dropAxis s x) Z :=
    (Metric.continuous_infDist_pt Z).comp (LinearMap.continuous_of_finiteDimensional _)
  obtain ⟨x, hx⟩ : c ∈ range fun x : EuclideanSpace ℝ (Fin ν) =>
      Metric.infDist (dropAxis s x) Z := by
    refine mem_range_of_exists_le_of_exists_ge hcont ⟨q j, ?_⟩ ⟨q i, ?_⟩
    · exact (Metric.infDist_zero_of_mem hjZ).trans_le hc0.le
    · refine (Metric.le_infDist ⟨_, hjZ⟩).2 ?_
      rintro _ ⟨k, hk, ε, hε, n, rfl⟩
      rw [dist_eq_norm, ← map_sub, hsub]
      exact hc2.le.trans (hfar i k hk ε hε n)
  replace hx : Metric.infDist (dropAxis s x) Z = c := hx
  -- the new configuration
  let q' : Conf κ ν := fun k => WithLp.toLp 2 fun t =>
    if t = s then h k else if k = i then x t else q k t
  have hrel1 : ∀ (k : κ) (ε : Fin ν → ℤˣ) (n : Fin ν → ℤ), k ≠ i →
      dropAxis s (M.urel q' i k ε n) = dropAxis s x -
        dropAxis s (WithLp.toLp 2 fun t => ((ε t : ℤ) : ℝ) * q k t + n t * M.period t) := by
    intro k ε n hk
    rw [← map_sub, hsub]
    ext t
    rw [dropAxis_apply, dropAxis_apply]
    by_cases ht : t = s
    · rw [ite_eq_left ht, ite_eq_left ht]
    · rw [ite_eq_right ht, ite_eq_right ht]
      simp [urel, q', ht, hk]
  refine ⟨q', fun a => ?_, ?_⟩
  · have h1 : c ≤ ‖dropAxis s (a.rel q')‖ := by
      rw [a.rel_eq_urel]
      have h2 : a.e.j ≠ i := ((hmin _).trans_lt a.lt).ne'
      by_cases h3 : a.e.i = i
      · rw [h3, hrel1 _ _ _ h2, ← dist_eq_norm, ← hx]
        exact Metric.infDist_le_dist_of_mem
          ⟨a.e.j, h3 ▸ a.lt, a.e.ε, a.e.parity, a.n, rfl⟩
      · refine hc2.le.trans ((hfar _ _ a.lt _ a.e.parity a.n).trans_eq ?_)
        congr 1
        ext t
        rw [dropAxis_apply, dropAxis_apply]
        by_cases ht : t = s
        · rw [ite_eq_left ht, ite_eq_left ht]
        · rw [ite_eq_right ht, ite_eq_right ht]
          simp [urel, q', ht, h2, h3]
    have h4 : δ ^ 2 ≤ (a.rel q') s ^ 2 := by
      have h5 : (a.rel q') s = h a.e.i - h a.e.j - a.n s * M.period s := by
        rw [a.rel_eq_urel]
        simp [urel, q', a.e.parity s hs]
      rw [h5, ← sq_abs (h a.e.i - h a.e.j - a.n s * M.period s)]
      exact pow_le_pow_left₀ hδ.le (hh _ _ a.e.ne _) 2
    refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [norm_sq_dropAxis s (a.rel q')]
    have h6 := pow_le_pow_left₀ hc0.le h1 2
    linarith
  · obtain ⟨_, ⟨k, hk, ε, hε, n, rfl⟩, h1⟩ :=
      (Metric.infDist_lt_iff ⟨_, hjZ⟩).1 (hx.trans_lt hc2)
    refine ⟨i, k, hk, ε, hε, n, ?_⟩
    rw [hrel1 _ _ _ hk.ne', ← dist_eq_norm]
    exact h1

theorem exists_opposite {s : Fin ν} (hs : s ∉ M.box) (hN : 2 ≤ Fintype.card κ) {q : Conf κ ν}
    (hq : M.UStrict q) : ∃ q' ∈ oppositeNear M s, M.UStrict q' := by
  obtain ⟨q', hq', i, j, hij, ε, hε, n, h⟩ := exists_near hs hN hq
  exact exists_opposite_of_near hs hq' hij hε h

end Geometry

section Transfer

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

open Kind

/-- The embedding with the signs `σ` on the axes in `S`. -/
noncomputable def flipEmbedding {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ) :
    SignedEmbedding M (M.sub Finset.univ S hS) :=
  embedSub Finset.univ S hS (fun k s => if s ∈ S then σ s k else 1)
    fun _ hs _ => ite_eq_right fun h => hs (hS h)

theorem flipEmbedding_map {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ)
    (q : Conf ι ν) : (flipEmbedding hS σ).map q = signFlips S σ q := by
  ext k s
  rw [SignedEmbedding.map_apply]
  change (((if s ∈ S then σ s k else 1 : ℤˣ) : ℤ) : ℝ) * q k s =
    if s ∈ S then ((σ s k : ℤ) : ℝ) * q k s else q k s
  split_ifs <;> simp

/-- The changes of signs as a linear isomorphism of the configurations. -/
noncomputable def flipEquiv {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ) :
    Conf ι ν ≃ₗ[ℝ] Conf (Finset.univ : Finset ι) ν :=
  { (flipEmbedding hS σ).map with
    invFun := fun p i => WithLp.toLp 2 fun s =>
      (((if s ∈ S then σ s i else 1 : ℤˣ) : ℤ) : ℝ) * p ⟨i, Finset.mem_univ i⟩ s
    left_inv := fun q => by
      ext i s
      change (((if s ∈ S then σ s i else 1 : ℤˣ) : ℤ) : ℝ) *
        ((((if s ∈ S then σ s i else 1 : ℤˣ) : ℤ) : ℝ) * q i s) = q i s
      rw [← mul_assoc, unit_sq, one_mul]
    right_inv := fun p => by
      ext i s
      change (((if s ∈ S then σ s i else 1 : ℤˣ) : ℤ) : ℝ) *
        ((((if s ∈ S then σ s i else 1 : ℤˣ) : ℤ) : ℝ) * p i s) = p i s
      rw [← mul_assoc, unit_sq, one_mul] }

theorem flipEquiv_apply {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ)
    (q : Conf ι ν) : flipEquiv hS σ q = signFlips S σ q := flipEmbedding_map hS σ q

/-- The changes of signs of the positions and of the velocities. -/
noncomputable def flipStates {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ) :
    (Conf ι ν × Conf ι ν) ≃L[ℝ]
      (Conf (Finset.univ : Finset ι) ν × Conf (Finset.univ : Finset ι) ν) :=
  (flipEquiv hS σ).toContinuousLinearEquiv.prodCongr (flipEquiv hS σ).toContinuousLinearEquiv

theorem flipStates_apply {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ)
    (x : Conf ι ν × Conf ι ν) :
    flipStates hS σ x = (signFlips S σ x.1, signFlips S σ x.2) :=
  Prod.ext (flipEquiv_apply hS σ x.1) (flipEquiv_apply hS σ x.2)

/-- The changes of signs are isometries of the mass metrics. -/
theorem massInner_signFlips {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ)
    (z w : Conf ι ν) :
    (M.sub Finset.univ S hS).massInner (signFlips S σ z) (signFlips S σ w) = M.massInner z w := by
  have h : ∀ k : (Finset.univ : Finset ι),
      (M.sub Finset.univ S hS).mass k * inner ℝ (signFlips S σ z k) (signFlips S σ w k) =
        M.mass k * inner ℝ (z k) (w k) := by
    intro k
    rw [← flipEmbedding_map hS σ, ← flipEmbedding_map hS σ]
    exact congrArg (M.mass k * ·) (inner_signDiag ((flipEmbedding hS σ).σ k) (z k) (w k))
  unfold massInner
  rw [Finset.sum_congr rfl fun k _ => h k]
  exact Finset.sum_coe_sort Finset.univ fun i => M.mass i * inner ℝ (z i) (w i)

/-- The transformed admissible positions are not in the open set. -/
theorem signFlips_notMem {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ) {s : Fin ν}
    (hs : s ∈ S) {q : Conf ι ν} (hq : M.UAdmissible q) :
    signFlips S σ q ∉ oppositeNear (M.sub Finset.univ S hS) s := by
  rintro ⟨i, j, hij, ε, hε, n, h⟩
  rw [← flipEmbedding_map hS σ] at h
  set E := flipEmbedding hS σ with hE
  set ε' := Function.update ε s (-1) with hε'
  have h1 : (M.sub Finset.univ S hS).urel (E.map q) i j ε' n = signDiag (E.σ i)
      (M.urel q i j (fun t => E.σ i t * ε' t * E.σ j t) fun t => (E.σ i t : ℤ) * n t) := by
    ext t
    change ((E.σ i t : ℤ) : ℝ) * q i t - ((ε' t : ℤ) : ℝ) * (((E.σ j t : ℤ) : ℝ) * q j t) -
        n t * (M.sub Finset.univ S hS).period t =
      ((E.σ i t : ℤ) : ℝ) * (q i t - (((E.σ i t * ε' t * E.σ j t : ℤˣ) : ℤ) : ℝ) * q j t -
        (((E.σ i t : ℤ) * n t : ℤ) : ℝ) * M.period t)
    rw [E.period]
    push_cast
    linear_combination (((ε' t : ℤ) : ℝ) * ((E.σ j t : ℤ) : ℝ) * q j t + n t * M.period t) *
      unit_sq (E.σ i t)
  rw [h1, norm_signDiag] at h
  refine absurd h (not_lt.2 (hq i j (fun h2 => hij.ne (Subtype.ext h2)) _ (fun t ht => ?_) _))
  have h2 : t ∉ S := fun h3 => ht (hS h3)
  have h3 : t ≠ s := fun h4 => h2 (h4 ▸ hs)
  have h4 : ε' t = 1 := by
    rw [hε', Function.update_of_ne h3]
    exact hε t fun h5 => ht (Finset.mem_sdiff.1 h5).1
  change E.σ i t * ε' t * E.σ j t = 1
  rw [E.sign t ht, E.sign t ht, h4, one_mul, one_mul]

/-- A regular forward orbit of an interior state has no collision at the time zero. -/
theorem symbolsOn_Ici_subset {q v : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.UStrict (q 0)) : M.symbolsOn (Ici 0) q v ⊆ M.symbolsOn (Ioi 0) q v := by
  intro e he
  obtain ⟨τ, hτ, c, hc, h1⟩ := (mem_symbolsOn_iff h subset_rfl e).1 he
  refine (mem_symbolsOn_iff h Ioi_subset_Ici_self e).2 ⟨τ, lt_of_le_of_ne hτ ?_, c, hc, h1⟩
  rintro rfl
  exact (h0 c).ne' h1

end Transfer

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The orbits with balanced parities on the axes in `S` that have a sufficient window in the smaller
system form a thin set. -/
theorem thin_balanced_window (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs)
    {S : Finset (Fin ν)} (hS : S ⊆ M.box) (hne : S.Nonempty)
    (hs : (M.sub Finset.univ S hS).Settled) (σ : Fin ν → ι → ℤˣ) :
    M.Thin {x ∈ M.Within (M.balancedSymbols S σ) |
      (M.sub Finset.univ S hS).WindowLater (signFlips S σ x.1, signFlips S σ x.2)} := by
  intro W φ hW hWi hφ hd
  obtain ⟨s, hsS⟩ := hne
  rcases W.eq_empty_or_nonempty with hemp | ⟨x₀, hx₀⟩
  · simp [hemp]
  have hcard : 2 ≤ Fintype.card (Finset.univ : Finset ι) := by
    rwa [Fintype.card_coe, Finset.card_univ]
  have : Nonempty (Finset.univ : Finset ι) := Fintype.card_pos_iff.1 (by omega)
  set M' := M.sub Finset.univ S hS with hM'
  set Ψ := flipStates hS σ with hΨ
  have hstrict : ∀ q, M.UStrict q → M'.UStrict (signFlips S σ q) := by
    intro q hq
    rw [← flipEmbedding_map hS σ]
    exact (flipEmbedding hS σ).map_strict hq
  have hsbox : s ∉ M'.box := fun h => (Finset.mem_sdiff.1 h).2 hsS
  obtain ⟨p, hpO, hp⟩ := exists_opposite hsbox hcard (hstrict _ (hWi x₀ hx₀))
  obtain ⟨N₀, ε₀, hε₀, hcoll⟩ := hs.collision
  obtain ⟨T, hT, hmix⟩ := hs.flow
  have hfr : Module.finrank ℝ (Conf (Finset.univ : Finset ι) ν × Conf (Finset.univ : Finset ι) ν) =
      Module.finrank ℝ (Conf ι ν × Conf ι ν) := Ψ.toLinearEquiv.finrank_eq.symm
  have key := avoiding_null (M := M') hν hcard hs.nondegenerate hin hε₀ hcoll hT hmix
    (W := Ψ.symm ⁻¹' W) (hW.preimage Ψ.symm.continuous) (φ := fun y => φ (Ψ.symm y)) ?_ ?_ ?_
    (isOpen_oppositeNear (M := M') s) (latticeInvariant_oppositeNear s) ⟨p, hpO, hp⟩
    (Θ := univ) fun a => ⟨a + 1, mem_univ _, lt_add_one a⟩
  · rw [hfr] at key
    have hd0 : (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
      have h1 : 1 ≤ Module.finrank ℝ (Conf ι ν × Conf ι ν) := by
        have h2 : 1 ≤ Fintype.card ι * ν := Nat.mul_pos (by omega) (by omega)
        have h3 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
          rw [Module.finrank_pi_fintype]
          simp
        rw [Module.finrank_prod, h3]
        omega
      exact sub_nonneg.2 (by exact_mod_cast h1)
    refine measure_mono_null ?_ (le_antisymm
      ((Ψ.antilipschitzWith.hausdorffMeasure_preimage_le hd0 _).trans
        (by rw [key, mul_zero])) zero_le)
    rintro x ⟨hxW, h0, ⟨hx1, q, v, hq, hsym⟩, q', v', hq', b, hb, hfree, hwin⟩
    have h1 : Ψ.symm (Ψ x) = x := Ψ.symm_apply_apply x
    have h2 : q 0 = x.1 := congrArg Prod.fst hq.2
    have h3 := (flips_trajectory hq.1 hS
      ((symbolsOn_Ici_subset hq.1 (h2 ▸ hx1)).trans hsym)).1
    have h4 : (signFlips S σ (q 0), signFlips S σ (v 0)) =
        (signFlips S σ x.1, signFlips S σ x.2) := by
      rw [← hq.2]
    have h5 := stab_regular_unique (T := b)
      (fun τ hτ => (regularOn_iff _ _ _).1 h3 τ hτ.1)
      (fun τ hτ => (regularOn_iff _ _ _).1 hq'.1 τ hτ.1)
      (congrArg Prod.fst (h4.trans hq'.2.symm)) (congrArg Prod.snd (h4.trans hq'.2.symm)) b
      ⟨hb.le, le_rfl⟩
    refine ⟨by rwa [mem_preimage, h1], by rwa [h1], fun t => signFlips S σ (q t),
      fun t => signFlips S σ (v t), ⟨h3, h4.trans (flipStates_apply hS σ x).symm⟩,
      ⟨b, hb, ?_, ?_⟩, 0, fun u _ hu => signFlips_notMem hS σ hsS (hq.1 u hu.le).1⟩
    · intro e n
      have h6 := hfree e n
      rw [← h5.1] at h6
      exact h6
    · rw [← h5.1, ← h5.2] at hwin
      exact hwin
  · intro y hy
    have h1 := hstrict _ (hWi _ hy)
    have h2 : y = (signFlips S σ (Ψ.symm y).1, signFlips S σ (Ψ.symm y).2) := by
      rw [← flipStates_apply hS σ, ← hΨ, Ψ.apply_symm_apply]
    rw [h2]
    exact h1
  · exact (hφ.contDiffOn hW.uniqueDiffOn).comp Ψ.symm.contDiff.contDiffOn fun y hy => hy
  · intro y hy h0
    obtain ⟨z, w, hzw, hL⟩ := hd _ hy h0
    refine ⟨signFlips S σ z, signFlips S σ w, by rwa [massInner_signFlips], fun ξ => ?_⟩
    have h1 : fderiv ℝ (fun y => φ (Ψ.symm y)) y =
        (fderiv ℝ φ (Ψ.symm y)).comp (Ψ.symm : _ →L[ℝ] _) :=
      ((hφ _ hy).differentiableAt.hasFDerivAt.comp y Ψ.symm.hasFDerivAt).fderiv
    have h2 : ξ = (signFlips S σ (Ψ.symm ξ).1, signFlips S σ (Ψ.symm ξ).2) := by
      rw [← flipStates_apply hS σ, ← hΨ, Ψ.apply_symm_apply]
    rw [h1]
    change fderiv ℝ φ (Ψ.symm y) (Ψ.symm ξ) = _
    rw [hL]
    conv_rhs => rw [h2]
    rw [massInner_signFlips, massInner_signFlips]

end Bwin

alias thin_balanced_window := Bwin.thin_balanced_window

end Model

end HardBallsBox
