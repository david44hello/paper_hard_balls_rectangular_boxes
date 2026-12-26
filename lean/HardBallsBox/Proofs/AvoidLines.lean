-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.AvoidingNull
public import HardBallsBox.Proofs.AvoidingVolume
public import HardBallsBox.Proofs.Mass
public import HardBallsBox.Proofs.Stable
public import HardBallsBox.Proofs.FoldFactor

/-!
# Two balls come near each other in all directions but one

In a system of two balls without walls the positions at which the distance of the two balls, without
its component on one axis, is smaller than a given bound form an open set that is invariant under
lattice translations. It contains a configuration without contact: the relative vector has half a
period on the distinguished axis and a common multiple of the half periods on the other axes. So
the orbits that avoid this set at an unbounded set of times are exceptional.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Avln

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Numbers -/

/-- The nearest multiple of a period has a distance of at most half a period. -/
theorem avln_exists_near {P : ℝ} (hP : 0 < P) (a : ℝ) : ∃ n : ℤ, (a - n * P) ^ 2 ≤ (P / 2) ^ 2 := by
  refine ⟨round (a / P), ?_⟩
  have h1 := abs_sub_round (a / P)
  have h2 : a - round (a / P) * P = (a / P - round (a / P)) * P := by
    field_simp
  rw [h2, mul_pow, div_pow, ← sq_abs (a / P - round (a / P))]
  have h3 : |a / P - round (a / P)| ^ 2 ≤ (1 / 2) ^ 2 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 2
  nlinarith [sq_nonneg P]

/-- A number between zero and half a period is its own distance to the multiples of the period. -/
theorem avln_le_shift {P a : ℝ} (h0 : 0 ≤ a) (h1 : a ≤ P / 2) (n : ℤ) :
    a ^ 2 ≤ (a - n * P) ^ 2 := by
  rcases le_or_gt n 0 with hn | hn
  · have h2 : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    have h3 : (n : ℝ) * P ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h2 (by linarith)
    exact pow_le_pow_left₀ h0 (by linarith) 2
  · have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have h3 : P ≤ n * P := le_mul_of_one_le_left (by linarith) h2
    rw [← neg_sq (a - n * P)]
    exact pow_le_pow_left₀ h0 (by linarith) 2

/-- A factor that moves a sum of squares into a given interval. -/
theorem avln_exists_factor {K a b : ℝ} (haK : a < K) (hab : a < b) (hb : 0 < b) :
    ∃ l : ℝ, 0 ≤ l ∧ l ≤ 1 ∧ a < l ^ 2 * K ∧ l ^ 2 * K < b := by
  rcases lt_or_ge K b with h | h
  · exact ⟨1, zero_le_one, le_rfl, by simpa using haK, by simpa using h⟩
  · have hK0 : 0 < K := hb.trans_le h
    set m := (max 0 a + b) / 2 with hm
    have h1 : max 0 a < b := max_lt hb hab
    have h2 : 0 ≤ m := by have := le_max_left 0 a; linarith
    have h3 : a < m := by have := le_max_right 0 a; linarith
    have h4 : m < b := by linarith
    have h5 : √(m / K) ^ 2 * K = m := by
      rw [Real.sq_sqrt (div_nonneg h2 hK0.le)]
      field_simp
    refine ⟨√(m / K), Real.sqrt_nonneg _, ?_, by rw [h5]; exact h3, by rw [h5]; exact h4⟩
    rw [Real.sqrt_le_iff, one_pow, div_le_one hK0]
    exact ⟨zero_le_one, h4.le.trans h⟩

/-! ### The open set of positions -/

variable (M) in
/-- The positions at which the balls `i` and `j` are, up to a lattice vector, near each other in all
directions but the axis `s`. -/
def avlnSet (i j : ι) (s : Fin ν) (c : ℝ) : Set (Conf ι ν) :=
  {q | ∃ n : Fin ν → ℤ, c ^ 2 + ∑ s' ∈ Finset.univ.erase s,
    (q i s' - q j s' - n s' * M.period s') ^ 2 < (2 * M.radius) ^ 2}

omit [Fintype ι] [LinearOrder ι] in
theorem avln_isOpen (i j : ι) (s : Fin ν) (c : ℝ) : IsOpen (avlnSet M i j s c) := by
  have h : avlnSet M i j s c = ⋃ n : Fin ν → ℤ, {q | c ^ 2 + ∑ s' ∈ Finset.univ.erase s,
      (q i s' - q j s' - n s' * M.period s') ^ 2 < (2 * M.radius) ^ 2} := by
    ext q
    simp [avlnSet]
  rw [h]
  refine isOpen_iUnion fun n => isOpen_lt ?_ continuous_const
  fun_prop

omit [Fintype ι] [LinearOrder ι] in
theorem avln_lattice (i j : ι) (s : Fin ν) (c : ℝ) : M.LatticeInvariant (avlnSet M i j s c) := by
  rintro k q ⟨n, hn⟩
  refine ⟨fun s' => n s' + k i s' - k j s', lt_of_eq_of_lt ?_ hn⟩
  congr 1
  refine Finset.sum_congr rfl fun s' _ => ?_
  simp only [PiLp.add_apply, Semi.shiftVec_apply]
  push_cast
  ring

/-! ### A configuration without contact -/

omit [Fintype ι] [LinearOrder ι] in
theorem avln_period_pos (hbox : M.box = ∅) (s : Fin ν) : 0 < M.period s := by
  simpa [period, hbox] using M.len_pos s

/-- Without walls the relative vector of a contact is a difference of positions, up to periods. -/
theorem avln_rel_apply (hbox : M.box = ∅) (e : M.Contact) (q : Conf ι ν) (s : Fin ν) :
    e.rel q s = q e.e.i s - q e.e.j s - e.n s * M.period s := by
  have h : e.e.ε s = 1 := e.e.parity s (by simp [hbox])
  rw [Contact.rel, PiLp.sub_apply, relVel_apply, Semi.shiftVec_apply, h]
  simp

/-- When a configuration without contact exists, the half periods are long enough. -/
theorem avln_half_periods (hbox : M.box = ∅) {i j : ι} (hij : i ≠ j) {q : Conf ι ν}
    (hq : M.UStrict q) : (2 * M.radius) ^ 2 < ∑ s, (M.period s / 2) ^ 2 := by
  wlog hlt : i < j generalizing i j
  · exact this hij.symm (lt_of_le_of_ne (not_lt.1 hlt) hij.symm)
  choose n hn using fun s => avln_exists_near (avln_period_pos hbox s) (q i s - q j s)
  let e : M.Contact := ⟨⟨i, j, fun _ => 1, hij, fun _ _ => rfl⟩, n, hlt⟩
  have h1 := pow_lt_pow_left₀ (hq e) (by have := M.radius_pos; linarith) two_ne_zero
  rw [EuclideanSpace.real_norm_sq_eq] at h1
  refine h1.trans_le (Finset.sum_le_sum fun s _ => ?_)
  rw [avln_rel_apply hbox]
  exact hn s

/-- There is a configuration without contact in the open set. -/
theorem avln_exists_strict (hN : Fintype.card ι = 2) (hbox : M.box = ∅) {i j : ι} (hij : i ≠ j)
    (s : Fin ν) {c : ℝ} (hc0 : 0 ≤ c) (hc : c < 2 * M.radius) (hc' : 2 * c < M.period s)
    (hK : (2 * M.radius) ^ 2 < ∑ s, (M.period s / 2) ^ 2) :
    ∃ q ∈ avlnSet M i j s c, M.UStrict q := by
  have hsum := Finset.add_sum_erase Finset.univ (fun s' => (M.period s' / 2) ^ 2)
    (Finset.mem_univ s)
  have hc1 : c ^ 2 < (M.period s / 2) ^ 2 := pow_lt_pow_left₀ (by linarith) hc0 two_ne_zero
  have hc2 : c ^ 2 < (2 * M.radius) ^ 2 := pow_lt_pow_left₀ hc hc0 two_ne_zero
  obtain ⟨l, hl0, hl1, hl2, hl3⟩ := avln_exists_factor
    (K := ∑ s' ∈ Finset.univ.erase s, (M.period s' / 2) ^ 2)
    (a := (2 * M.radius) ^ 2 - (M.period s / 2) ^ 2) (b := (2 * M.radius) ^ 2 - c ^ 2)
    (by linarith) (by linarith) (by linarith)
  rw [Finset.mul_sum] at hl2 hl3
  let d : EuclideanSpace ℝ (Fin ν) :=
    WithLp.toLp 2 fun s' => if s' = s then M.period s / 2 else l * (M.period s' / 2)
  have hds : d s = M.period s / 2 := by simp [d]
  have hds' : ∀ s' ∈ Finset.univ.erase s, d s' = l * (M.period s' / 2) := fun s' hs' => by
    simp [d, Finset.ne_of_mem_erase hs']
  have hd0 : ∀ s', 0 ≤ d s' ∧ d s' ≤ M.period s' / 2 := by
    intro s'
    have hP := avln_period_pos hbox s'
    by_cases h : s' = s
    · subst h
      rw [hds]
      exact ⟨by linarith, le_rfl⟩
    · rw [hds' s' (Finset.mem_erase.2 ⟨h, Finset.mem_univ _⟩)]
      exact ⟨mul_nonneg hl0 (by linarith), mul_le_of_le_one_left (by linarith) hl1⟩
  have hsq : ∑ s' ∈ Finset.univ.erase s, d s' ^ 2 =
      ∑ s' ∈ Finset.univ.erase s, l ^ 2 * (M.period s' / 2) ^ 2 :=
    Finset.sum_congr rfl fun s' hs' => by rw [hds' s' hs', mul_pow]
  have hdn : (2 * M.radius) ^ 2 < ∑ s', d s' ^ 2 := by
    rw [← Finset.add_sum_erase Finset.univ (fun s' => d s' ^ 2) (Finset.mem_univ s), hsq]
    simp only [hds]
    linarith
  let q : Conf ι ν := fun a => if a = i then d else 0
  have hqi : q i = d := ite_eq_left rfl
  have hqj : q j = 0 := ite_eq_right hij.symm
  refine ⟨q, ⟨0, ?_⟩, fun e => ?_⟩
  · have h1 : ∑ s' ∈ Finset.univ.erase s, (q i s' - q j s' - ((0 : Fin ν → ℤ) s' : ℤ) *
        M.period s') ^ 2 = ∑ s' ∈ Finset.univ.erase s, d s' ^ 2 :=
      Finset.sum_congr rfl fun s' _ => by simp [hqi, hqj]
    rw [h1, hsq]
    linarith
  · refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
    rw [EuclideanSpace.real_norm_sq_eq]
    refine hdn.trans_le (Finset.sum_le_sum fun s' _ => ?_)
    rw [avln_rel_apply hbox]
    have huniv : ∀ a : ι, a = i ∨ a = j := by
      have h1 : ({i, j} : Finset ι) = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [Finset.card_pair hij, hN])
      intro a
      have h2 : a ∈ ({i, j} : Finset ι) := by rw [h1]; exact Finset.mem_univ a
      simpa using h2
    have hne := e.e.ne
    rcases huniv e.e.i with h1 | h1 <;> rcases huniv e.e.j with h2 | h2
    · exact absurd (h1.trans h2.symm) hne
    · rw [h1, h2, hqi, hqj]
      simpa using avln_le_shift (hd0 s').1 (hd0 s').2 (e.n s')
    · rw [h1, h2, hqi, hqj]
      have h3 := avln_le_shift (hd0 s').1 (hd0 s').2 (-e.n s')
      refine h3.trans_eq ?_
      simp only [PiLp.zero_apply]
      push_cast
      ring
    · exact absurd (h1.trans h2.symm) hne

/-! ### The result -/

/-- Two regular forward orbits of the same state are equal. -/
theorem avln_orbit_unique {q v q' v' : ℝ → Conf ι ν} {x : Conf ι ν × Conf ι ν}
    (h : M.OrbitOf (Ici 0) q v x) (h' : M.OrbitOf (Ici 0) q' v' x) {u : ℝ} (hu : 0 ≤ u) :
    q u = q' u := by
  have h1 : (q 0, v 0) = (q' 0, v' 0) := h.2.trans h'.2.symm
  exact (stab_regular_unique (T := u)
    ((regularOn_iff _ _ _).1 fun τ hτ => h.1 τ hτ.1)
    ((regularOn_iff _ _ _).1 fun τ hτ => h'.1 τ hτ.1)
    (congrArg Prod.fst h1) (congrArg Prod.snd h1) u ⟨hu, le_rfl⟩).1

/-- Two balls of a settled system without walls come near each other in all directions but one, at given
times that tend to infinity, for almost every state and for almost every state on a hypersurface
with a negative quadratic form. -/
theorem avoid_lines (hν : 2 ≤ ν) (hin : SemialgebraicGraphs) (hM : M.Settled)
    (hN : Fintype.card ι = 2) (hbox : M.box = ∅) {i j : ι} (hij : i ≠ j) (s : Fin ν) {c : ℝ}
    (hc0 : 0 ≤ c) (hc : c < 2 * M.radius) (hc' : 2 * c < M.period s) {t : ℕ → ℝ}
    (ht : Tendsto t atTop atTop) {A : Set (Conf ι ν × Conf ι ν)}
    (hA : ∀ x ∈ A, M.UStrict x.1 ∧ ∃ q v, M.OrbitOf (Ici 0) q v x ∧ ∀ k, 0 ≤ t k →
      ∀ n : Fin ν → ℤ, (2 * M.radius) ^ 2 ≤ c ^ 2 + ∑ s' ∈ Finset.univ.erase s,
        (q (t k) i s' - q (t k) j s' - n s' * M.period s') ^ 2) :
    M.Thin {x ∈ A | M.WindowLater x} ∧
      (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) A = 0 := by
  rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · refine ⟨fun W φ _ _ _ _ => ?_, measure_empty⟩
    simp
  have : Nonempty ι := ⟨i⟩
  have hne := avln_exists_strict hN hbox hij s hc0 hc hc' (avln_half_periods hbox hij (hA x₀ hx₀).1)
  obtain ⟨N₀, ε₀, hε₀, hcoll⟩ := hM.collision
  obtain ⟨T, hT, hmix⟩ := hM.flow
  have hO := avln_isOpen (M := M) i j s c
  have hinv := avln_lattice (M := M) i j s c
  have hΘ : ∀ a, ∃ u ∈ range t, a < u := fun a => by
    obtain ⟨k, hk⟩ := (ht.eventually_gt_atTop a).exists
    exact ⟨t k, mem_range_self k, hk⟩
  have havoid : ∀ x ∈ A, ∃ q v, M.OrbitOf (Ici 0) q v x ∧
      ∀ u ∈ range t, (0 : ℝ) < u → q u ∉ avlnSet M i j s c := by
    intro x hx
    obtain ⟨-, q, v, hq, h⟩ := hA x hx
    refine ⟨q, v, hq, ?_⟩
    rintro _ ⟨k, rfl⟩ hk ⟨n, hn⟩
    exact absurd (h k hk.le n) (not_le.2 hn)
  constructor
  · intro W φ hW hWi hφ hd
    refine measure_mono_null ?_ (avoiding_null hν hN.ge hM.nondegenerate hin hε₀ hcoll hT hmix hW hWi
      (fun x hx => (hφ x hx).contDiffAt.contDiffWithinAt) hd hO hinv hne hΘ)
    rintro x ⟨hxW, hx0, hxA, q', v', hq', hb⟩
    obtain ⟨q, v, hq, h⟩ := havoid x hxA
    refine ⟨hxW, hx0, q', v', hq', hb, 0, fun u hu h0 => ?_⟩
    rw [← avln_orbit_unique hq hq' h0.le]
    exact h u hu h0
  · refine measure_mono_null ?_ (avoiding_volume_null (one_le_two.trans hν) hN.ge hT hmix hO hinv hne
      hΘ)
    intro x hx
    obtain ⟨q, v, hq, h⟩ := havoid x hx
    exact ⟨(hA x hx).1, q, v, hq, 0, h⟩

end Avln

alias avoid_lines := Avln.avoid_lines

end Model

end HardBallsBox
