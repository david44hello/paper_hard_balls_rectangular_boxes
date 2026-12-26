-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The positive symmetric pencil

A polynomial solution of an affine symmetric system `(A + s B) j(s) = b` with `A` positive definite
is constant. The impulses of a singular flow-out solve such a system, whose coefficients are the
clock times of the hits.
-/

public section

namespace HardBallsBox

open Finset
open scoped BigOperators

section Pencil

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Vector polynomials that vanish at infinitely many points have zero coefficients. -/
theorem coeff_eq_zero_of_infinite {n : ℕ} (c : ℕ → H) {S : Set ℝ} (hS : S.Infinite)
    (h : ∀ s ∈ S, ∑ k ∈ range n, s ^ k • c k = 0) : ∀ k < n, c k = 0 := by
  intro k hk
  refine ext_inner_right ℝ fun x => ?_
  rw [inner_zero_left]
  set p : Polynomial ℝ := ∑ k ∈ range n, Polynomial.monomial k (inner ℝ (c k) x) with hp
  have hp0 : p = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot p (hS.mono fun s hs => ?_)
    have h1 := congrArg (fun y => inner ℝ y x) (h s hs)
    simp only [sum_inner, real_inner_smul_left, inner_zero_left] at h1
    change p.eval s = 0
    rw [hp, Polynomial.eval_finsetSum, ← h1]
    exact Finset.sum_congr rfl fun k _ => by rw [Polynomial.eval_monomial]; ring
  have h2 : p.coeff k = inner ℝ (c k) x := by
    rw [hp, Polynomial.finsetSum_coeff, Finset.sum_eq_single k]
    · simp
    · intro l _ hl; simp [Polynomial.coeff_monomial, hl]
    · intro h; exact (h (Finset.mem_range.2 hk)).elim
  rw [← h2, hp0, Polynomial.coeff_zero]

/-- **The positive symmetric pencil** (in Lemma 6.9). Let `A` and `B` be symmetric and let `A` be
positive definite. If a vector polynomial `j(s) = ∑ s^k c_k` solves `(A + s B) j(s) = b` for
infinitely many `s`, then it is constant. -/
theorem pencil_polynomial_constant (A B : H →ₗ[ℝ] H) (hA : ∀ x, x ≠ 0 → 0 < inner ℝ (A x) x)
    (hB : ∀ x y, inner ℝ (B x) y = inner ℝ x (B y)) (b : H) {n : ℕ} (c : ℕ → H) {S : Set ℝ}
    (hS : S.Infinite)
    (h : ∀ s ∈ S, (A + s • B) (∑ k ∈ range (n + 1), s ^ k • c k) = b) :
    ∀ k, 1 ≤ k → k ≤ n → c k = 0 := by
  -- the coefficients of the equation
  set d : ℕ → H := fun k => (if k ≤ n then A (c k) else 0) +
    (if k = 0 then -b else if k ≤ n + 1 then B (c (k - 1)) else 0) with hd
  have hd0 : ∀ k < n + 2, d k = 0 := by
    refine coeff_eq_zero_of_infinite d hS fun s hs => ?_
    have h1 := h s hs
    rw [LinearMap.add_apply, LinearMap.smul_apply, map_sum, map_sum] at h1
    simp only [map_smul] at h1
    have h2 : ∑ k ∈ range (n + 2), s ^ k • d k =
        ∑ k ∈ range (n + 1), s ^ k • A (c k) + (s • ∑ k ∈ range (n + 1), s ^ k • B (c k) - b) := by
      simp only [hd, smul_add, Finset.sum_add_distrib]
      congr 1
      · rw [Finset.sum_range_succ]
        simp only [show ¬ n + 1 ≤ n by omega, ite_false, smul_zero, add_zero]
        exact Finset.sum_congr rfl fun k hk => by
          rw [ite_eq_left (Nat.lt_succ_iff.1 (Finset.mem_range.1 hk))]
      · rw [Finset.sum_range_succ', Finset.smul_sum]
        simp only [ite_true, pow_zero, one_smul, ← sub_eq_add_neg]
        congr 1
        refine Finset.sum_congr rfl fun k hk => ?_
        have hk' := Finset.mem_range.1 hk
        rw [ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel, smul_smul, pow_succ']
    rw [h2, ← h1]; abel
  -- descent from the leading coefficient
  have hstep : ∀ i, ∀ k, 1 ≤ k → k + i = n → c k = 0 := by
    intro i
    induction i with
    | zero =>
      intro k hk hkn
      by_contra hne
      have h1 := hd0 k (by omega)
      have h2 := hd0 (k + 1) (by omega)
      simp only [hd, ite_eq_left (show k ≤ n by omega), ite_eq_right (show k ≠ 0 by omega),
        ite_eq_left (show k ≤ n + 1 by omega)] at h1
      simp only [hd, ite_eq_right (show ¬ k + 1 ≤ n by omega), ite_eq_right (show k + 1 ≠ 0 by omega),
        ite_eq_left (show k + 1 ≤ n + 1 by omega), Nat.add_sub_cancel, zero_add] at h2
      have h3 := hA _ hne
      rw [eq_neg_of_add_eq_zero_left h1, inner_neg_left, hB, h2, inner_zero_right] at h3
      simp at h3
    | succ i ih =>
      intro k hk hkn
      by_contra hne
      have h1 := hd0 k (by omega)
      have h2 := hd0 (k + 1) (by omega)
      have h4 := ih (k + 1) (by omega) (by omega)
      simp only [hd, ite_eq_left (show k ≤ n by omega), ite_eq_right (show k ≠ 0 by omega),
        ite_eq_left (show k ≤ n + 1 by omega)] at h1
      simp only [hd, ite_eq_left (show k + 1 ≤ n by omega), ite_eq_right (show k + 1 ≠ 0 by omega),
        ite_eq_left (show k + 1 ≤ n + 1 by omega), Nat.add_sub_cancel, h4, map_zero, zero_add] at h2
      have h3 := hA _ hne
      rw [eq_neg_of_add_eq_zero_left h1, inner_neg_left, hB, h2, inner_zero_right] at h3
      simp at h3
  intro k hk hkn
  exact hstep (n - k) k hk (by omega)

end Pencil

/-- The quadratic form of the kernel `min (T_i, T_r)`: with `T_0 = 0` it is a sum of squares of tail
sums, weighted by the successive differences of the times. -/
theorem sum_min_eq_sum_tail {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] (n : ℕ)
    (T : ℕ → ℝ) (hT : Monotone T) (hT0 : T 0 = 0) (j : ℕ → H) :
    ∑ i ∈ Icc 1 n, ∑ r ∈ Icc 1 n, min (T i) (T r) * inner ℝ (j i) (j r) =
      ∑ i ∈ Icc 1 n, (T i - T (i - 1)) * ‖∑ r ∈ Icc i n, j r‖ ^ 2 := by
  have hmin : ∀ i r, 1 ≤ i → 1 ≤ r → i ≤ n → r ≤ n →
      min (T i) (T r) = ∑ k ∈ Icc 1 n, if k ≤ i ∧ k ≤ r then T k - T (k - 1) else 0 := by
    intro i r _ _ hi hr
    have htel : ∀ m, m ≤ n → ∑ k ∈ Icc 1 n, (if k ≤ m then T k - T (k - 1) else 0) = T m := by
      intro m hm
      rw [← Finset.sum_filter]
      have : (Icc 1 n).filter (fun k => k ≤ m) = Icc 1 m := by
        ext k; simp only [Finset.mem_filter, Finset.mem_Icc]; omega
      rw [this]
      clear this hm
      induction m with
      | zero => simp [hT0]
      | succ m ih => rw [Finset.sum_Icc_succ_top (by omega), ih]; simp
    rw [← hT.map_min, ← htel (min i r) (by omega)]
    exact Finset.sum_congr rfl fun k _ => by simp only [le_min_iff]
  have h1 : ∀ k ∈ Icc 1 n, (T k - T (k - 1)) * ‖∑ r ∈ Icc k n, j r‖ ^ 2 =
      ∑ i ∈ Icc 1 n, ∑ r ∈ Icc 1 n,
        (if k ≤ i ∧ k ≤ r then T k - T (k - 1) else 0) * inner ℝ (j i) (j r) := by
    intro k hk
    have hset : Icc k n = (Icc 1 n).filter (fun i => k ≤ i) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_Icc] at hk ⊢; omega
    rw [← real_inner_self_eq_norm_sq, sum_inner, hset, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : k ≤ i
    · rw [ite_eq_left hi, inner_sum, Finset.sum_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : k ≤ r <;> simp [hi, hr]
    · simp [hi]
  rw [Finset.sum_congr rfl h1]
  symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [Finset.mem_Icc] at hi hr
  rw [hmin i r hi.1 hr.1 hi.2 hr.2, Finset.sum_mul]

end HardBallsBox
