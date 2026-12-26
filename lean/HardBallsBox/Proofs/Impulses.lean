-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib
public import HardBallsBox.Proofs.Pencil

/-!
# The adjoint impulses

The impulses of a singular flow-out are defined by backward substitution. If the times of the hits
move linearly and the conormal keeps vanishing on a contact equation, then the impulses are
constant. At a singularity earlier than all hits the pairing of the conormal with the sum of the
impulses is negative.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators Polynomial

section Kernel

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- The kernel `min (u_i, u_r)` dominates every constant `m ≤ u_i`. -/
theorem impulse_min_kernel_ge {ι : Type*} [DecidableEq ι] (u : ι → ℝ) (j : ι → H) (s : Finset ι) :
    ∀ m, (∀ i ∈ s, m ≤ u i) → m * ‖∑ i ∈ s, j i‖ ^ 2 ≤
      ∑ i ∈ s, ∑ r ∈ s, min (u i) (u r) * inner ℝ (j i) (j r) := by
  induction s using Finset.induction_on_min_value u with
  | empty => intro m _; simp
  | insert a s ha hmin ih =>
    intro m hm
    have h1 := ih (u a) hmin
    have h2 : ∑ i ∈ insert a s, ∑ r ∈ insert a s, min (u i) (u r) * inner ℝ (j i) (j r) =
        u a * ‖j a‖ ^ 2 + 2 * u a * inner ℝ (j a) (∑ i ∈ s, j i) +
          ∑ i ∈ s, ∑ r ∈ s, min (u i) (u r) * inner ℝ (j i) (j r) := by
      have h3 : ∑ r ∈ s, min (u a) (u r) * inner ℝ (j a) (j r) =
          u a * inner ℝ (j a) (∑ i ∈ s, j i) := by
        rw [inner_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r hr => by rw [min_eq_left (hmin r hr)]
      have h4 : ∑ i ∈ s, min (u i) (u a) * inner ℝ (j i) (j a) =
          u a * inner ℝ (j a) (∑ i ∈ s, j i) := by
        rw [inner_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun r hr => by
          rw [min_eq_right (hmin r hr), real_inner_comm]
      rw [Finset.sum_insert ha, Finset.sum_insert ha, h3, min_self, real_inner_self_eq_norm_sq]
      simp only [Finset.sum_insert ha, Finset.sum_add_distrib, h4]
      ring
    have h5 : ‖∑ i ∈ insert a s, j i‖ ^ 2 =
        ‖j a‖ ^ 2 + 2 * inner ℝ (j a) (∑ i ∈ s, j i) + ‖∑ i ∈ s, j i‖ ^ 2 := by
      rw [Finset.sum_insert ha, norm_add_sq_real]
    have h6 : m * ‖∑ i ∈ insert a s, j i‖ ^ 2 ≤ u a * ‖∑ i ∈ insert a s, j i‖ ^ 2 :=
      mul_le_mul_of_nonneg_right (hm a (Finset.mem_insert_self a s)) (sq_nonneg _)
    rw [h2]
    refine h6.trans ?_
    rw [h5]
    linarith

/-- Eliminating `b`: the argument of `Θ_i` in the backward substitution is
`-a - ∑ T_{min (i, r)} j_r`, where `T_i = t_i - τ`. -/
theorem impulse_eliminate {n : ℕ} {a b : H} {t : Fin n → ℝ} {j : Fin n → H} {τ : ℝ}
    (hD : a + b + ∑ i, t i • j i = τ • ∑ i, j i) (i : Fin n) :
    b + ∑ r ∈ Finset.Ioi i, (t r - t i) • j r = -a - ∑ r, (t (min i r) - τ) • j r := by
  have h1 : b = -a - ∑ r, (t r - τ) • j r := by
    have : ∑ r, (t r - τ) • j r = ∑ r, t r • j r - τ • ∑ r, j r := by
      rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun r _ => sub_smul _ _ _
    rw [this, ← hD]; abel
  have h2 : ∑ r ∈ Finset.Ioi i, (t r - t i) • j r =
      ∑ r, (t r - τ) • j r - ∑ r, (t (min i r) - τ) • j r := by
    rw [← Finset.sum_sub_distrib]
    have h3 : Finset.Ioi i = Finset.univ.filter (fun r => i < r) := by ext r; simp
    rw [h3, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs with h
    · rw [min_eq_left h.le, ← sub_smul]; congr 1; ring
    · rw [min_eq_right (not_lt.1 h), sub_self]
  rw [h2, h1]
  abel

end Kernel

section Constant

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- A symmetric nonnegative operator vanishes where its quadratic form vanishes. -/
theorem impulse_apply_eq_zero (Θ : H →ₗ[ℝ] H) (hsymm : ∀ x y, inner ℝ (Θ x) y = inner ℝ x (Θ y))
    (hpos : ∀ x, 0 ≤ inner ℝ (Θ x) x) {x : H} (hx : inner ℝ (Θ x) x ≤ 0) : Θ x = 0 := by
  have h1 : discrim (inner ℝ (Θ (Θ x)) (Θ x)) (2 * inner ℝ (Θ x) (Θ x)) (inner ℝ (Θ x) x) ≤ 0 := by
    refine discrim_le_zero fun r => ?_
    have h2 := hpos (x + r • Θ x)
    simp only [map_add, map_smul, inner_add_left, inner_add_right, real_inner_smul_left,
      real_inner_smul_right] at h2
    rw [hsymm (Θ x) x] at h2
    linarith
  have h3 : inner ℝ (Θ x) x = 0 := le_antisymm hx (hpos x)
  rw [discrim, h3] at h1
  have h4 : inner ℝ (Θ x) (Θ x) = (0 : ℝ) := by nlinarith [sq_nonneg (inner ℝ (Θ x) (Θ x))]
  exact inner_self_eq_zero.1 h4

/-- One step of the descent for the pencil of the impulses. The vectors `J`, `J'` are two successive
coefficients of the impulses, `Y'`, `Y` and `-∑ κ J` those of the arguments of the operators. -/
theorem impulse_descent {n : ℕ} (Θ : Fin n → H →ₗ[ℝ] H)
    (hsymm : ∀ i x y, inner ℝ (Θ i x) y = inner ℝ x (Θ i y))
    (hpos : ∀ i x, 0 ≤ inner ℝ (Θ i x) x) {T κ : Fin n → ℝ} (hT : Monotone T) (hT0 : ∀ i, 0 ≤ T i)
    {J Y' : Fin n → H}
    (hJ : ∀ i, J i = Θ i (-∑ r, (T (min i r) • J r + κ (min i r) • Θ r (Y' r))))
    (hJ' : ∀ i, Θ i (∑ r, κ (min i r) • J r) = 0) : ∀ i, J i = 0 := by
  set Y : Fin n → H := fun i => -∑ r, (T (min i r) • J r + κ (min i r) • Θ r (Y' r)) with hY
  have h1 : ∑ i, inner ℝ (J i) (Y i) = -(∑ i, ∑ r, min (T i) (T r) * inner ℝ (J i) (J r)) -
      ∑ i, ∑ r, κ (min i r) * inner ℝ (J i) (Θ r (Y' r)) := by
    simp only [hY, inner_neg_right, inner_sum, inner_add_right, real_inner_smul_right,
      Finset.sum_add_distrib, Finset.sum_neg_distrib, hT.map_min]
    ring
  have h2 : ∑ i, ∑ r, κ (min i r) * inner ℝ (J i) (Θ r (Y' r)) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have h3 : ∑ i, κ (min i r) * inner ℝ (J i) (Θ r (Y' r)) =
        inner ℝ (∑ i, κ (min r i) • J i) (Θ r (Y' r)) := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun i _ => by rw [real_inner_smul_left, min_comm]
    rw [h3, ← hsymm, hJ', inner_zero_left]
  have h4 := impulse_min_kernel_ge T J Finset.univ 0 fun i _ => hT0 i
  have h5 : ∀ i ∈ Finset.univ, 0 ≤ inner ℝ (J i) (Y i) := fun i _ => by
    rw [hJ i]; exact hpos i _
  have h6 : ∑ i, inner ℝ (J i) (Y i) = 0 :=
    le_antisymm (by rw [h1, h2]; linarith) (Finset.sum_nonneg h5)
  intro i
  have h7 := (Finset.sum_eq_zero_iff_of_nonneg h5).1 h6 i (Finset.mem_univ i)
  rw [hJ i] at h7 ⊢
  exact impulse_apply_eq_zero (Θ i) (hsymm i) (hpos i) h7.le

/-- Vector polynomials that vanish near `0` are zero. -/
theorem impulse_polynomial_ext {p q : PolynomialModule ℝ H}
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), PolynomialModule.eval s p = PolynomialModule.eval s q) : p = q := by
  rw [← sub_eq_zero]
  set d := p - q with hd
  have h1 : ∀ᶠ s in 𝓝 (0 : ℝ), PolynomialModule.eval s d = 0 := by
    filter_upwards [h] with s hs
    rw [hd, map_sub, hs, sub_self]
  have h2 := coeff_eq_zero_of_infinite (n := d.coeff.support.sup id + 1) (fun k => d.coeff k)
    (infinite_of_mem_nhds (0 : ℝ) h1) fun s hs => by
      rw [← hs, PolynomialModule.eval_apply]
      refine (Finsupp.sum_of_support_subset _ (fun k hk => ?_) _ fun k _ => smul_zero _).symm
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup (f := id) hk))
  rw [← PolynomialModule.coeff_eq_zero]
  ext k
  by_cases hk : k < d.coeff.support.sup id + 1
  · exact h2 k hk
  · by_contra hne
    exact hk (Nat.lt_succ_of_le (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne)))

/-- Backward substitution with affine times gives polynomials. -/
theorem impulse_polynomial {n : ℕ} (Θ : Fin n → H →ₗ[ℝ] H) {b : H} {t c : Fin n → ℝ}
    {j : ℝ → Fin n → H}
    (hj : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, j s i = Θ i (b + ∑ r ∈ Finset.Ioi i,
      ((t r - s * c r) - (t i - s * c i)) • j s r)) :
    ∃ q : Fin n → PolynomialModule ℝ H,
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, j s i = PolynomialModule.eval s (q i) := by
  have h1 : ∀ i, ∃ q : PolynomialModule ℝ H, ∀ᶠ s in 𝓝 (0 : ℝ),
      j s i = PolynomialModule.eval s q := by
    intro i
    induction i using (wellFounded_gt (α := Fin n)).induction with
    | _ i ih =>
      have h2 : ∀ r, ∃ q : PolynomialModule ℝ H, i < r → ∀ᶠ s in 𝓝 (0 : ℝ),
          j s r = PolynomialModule.eval s q := by
        intro r
        by_cases hr : i < r
        · obtain ⟨q, hq⟩ := ih r hr
          exact ⟨q, fun _ => hq⟩
        · exact ⟨0, fun h => (hr h).elim⟩
      choose q hq using h2
      refine ⟨PolynomialModule.map ℝ (Θ i) (PolynomialModule.single ℝ 0 b +
        ∑ r ∈ Finset.Ioi i, ((Polynomial.C (t r) - Polynomial.X * Polynomial.C (c r)) -
          (Polynomial.C (t i) - Polynomial.X * Polynomial.C (c i))) • q r), ?_⟩
      have h3 : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ r, i < r → j s r = PolynomialModule.eval s (q r) :=
        eventually_all.2 fun r => by
          by_cases hr : i < r
          · filter_upwards [hq r hr] with s hs _ using hs
          · exact Eventually.of_forall fun s h => (hr h).elim
      filter_upwards [hj, h3] with s hs hs3
      rw [hs i, PolynomialModule.eval_map']
      congr 1
      rw [map_add, map_sum, PolynomialModule.eval_single, pow_zero, one_smul]
      congr 1
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [hs3 r (Finset.mem_Ioi.1 hr), PolynomialModule.eval_smul]
      simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X]
  choose q hq using h1
  exact ⟨q, eventually_all.2 hq⟩

/-- The pairing of a vector polynomial with a fixed vector is a polynomial. -/
theorem impulse_pairing (q : PolynomialModule ℝ H) (z : H) :
    ∃ p : ℝ[X], ∀ s, inner ℝ z (PolynomialModule.eval s q) = p.eval s := by
  induction q using PolynomialModule.induction_linear with
  | zero => exact ⟨0, fun s => by simp⟩
  | add q q' h h' =>
    obtain ⟨p, hp⟩ := h
    obtain ⟨p', hp'⟩ := h'
    exact ⟨p + p', fun s => by rw [map_add, inner_add_right, hp, hp', Polynomial.eval_add]⟩
  | single i m =>
    exact ⟨Polynomial.monomial i (inner ℝ z m), fun s => by
      rw [PolynomialModule.eval_single, real_inner_smul_right, Polynomial.eval_monomial, mul_comm]⟩

/-- A rational root of a contact equation along a line is affine. -/
theorem impulse_root_affine {y₀ y₁ u : G} (hu : u ≠ 0) {ρ : ℝ} {τ : ℝ → ℝ}
    (hq : ∀ᶠ s in 𝓝 (0 : ℝ), ‖y₀ + s • y₁ + τ s • u‖ ^ 2 = ρ) {P Q : ℝ[X]} (hQ : Q.eval 0 ≠ 0)
    (h : ∀ᶠ s in 𝓝 (0 : ℝ), P.eval s = τ s * Q.eval s) :
    ∃ m, ∀ᶠ s in 𝓝 (0 : ℝ), τ s = τ 0 + s * m := by
  have hU : ‖u‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hu)
  set U : ℝ := ‖u‖ ^ 2 with hUdef
  set β₀ : ℝ := inner ℝ y₀ u with hβ₀
  set β₁ : ℝ := inner ℝ y₁ u with hβ₁
  -- the contact equation, multiplied by the leading coefficient and completed to a square
  set E : ℝ[X] := Polynomial.C (β₁ ^ 2 - U * ‖y₁‖ ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (2 * β₀ * β₁ - 2 * U * inner ℝ y₀ y₁) * Polynomial.X +
      Polynomial.C (β₀ ^ 2 - U * (‖y₀‖ ^ 2 - ρ)) with hE
  set β : ℝ[X] := Polynomial.C β₁ * Polynomial.X + Polynomial.C β₀ with hβ
  have hroot : ∀ᶠ s in 𝓝 (0 : ℝ), (U * τ s + β.eval s) ^ 2 = E.eval s := by
    filter_upwards [hq] with s hs
    have h1 : ‖y₀ + s • y₁ + τ s • u‖ ^ 2 = ‖y₀‖ ^ 2 + 2 * s * inner ℝ y₀ y₁ + s ^ 2 * ‖y₁‖ ^ 2 +
        2 * τ s * (β₀ + s * β₁) + τ s ^ 2 * U := by
      rw [norm_add_sq_real, norm_add_sq_real, inner_add_left, real_inner_smul_left,
        real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, norm_smul, norm_smul,
        mul_pow, mul_pow, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
      ring
    rw [h1] at hs
    simp only [hE, hβ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, Polynomial.eval_pow]
    rw [← hs]
    ring
  have hQ0 : Q ≠ 0 := by rintro rfl; simp at hQ
  have hpoly : (Polynomial.C U * P + β * Q) ^ 2 = Q ^ 2 * E := by
    refine Polynomial.eq_of_infinite_eval_eq _ _ ((infinite_of_mem_nhds (0 : ℝ)
      (hroot.and h)).mono fun s hs => ?_)
    obtain ⟨h1, h2⟩ := hs
    change Polynomial.eval s _ = Polynomial.eval s _
    rw [Polynomial.eval_pow, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, h2, ← h1]
    ring
  obtain ⟨R, hR⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (two_ne_zero)).1 (Dvd.intro _ hpoly.symm)
  have hR2 : R ^ 2 = E := by
    rw [hR, mul_pow] at hpoly
    exact mul_left_cancel₀ (pow_ne_zero 2 hQ0) hpoly
  have hdeg : R.natDegree ≤ 1 := by
    have h1 : E.natDegree ≤ 2 := by rw [hE]; exact Polynomial.natDegree_quadratic_le
    rw [← hR2, Polynomial.natDegree_pow] at h1
    omega
  obtain ⟨r₁, r₀, hr⟩ := Polynomial.exists_eq_X_add_C_of_natDegree_le_one hdeg
  have hne : ∀ᶠ s in 𝓝 (0 : ℝ), Q.eval s ≠ 0 := Q.continuous.continuousAt.eventually_ne hQ
  have hτ : ∀ᶠ s in 𝓝 (0 : ℝ), U * τ s = (r₀ - β₀) + s * (r₁ - β₁) := by
    filter_upwards [hne, h] with s hs1 hs2
    have h3 := congrArg (Polynomial.eval s) hR
    simp only [hr, hβ, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X, hs2] at h3
    refine mul_left_cancel₀ hs1 ?_
    linear_combination h3
  refine ⟨(r₁ - β₁) / U, ?_⟩
  have h0 := hτ.self_of_nhds
  filter_upwards [hτ] with s hs
  refine mul_left_cancel₀ hU ?_
  rw [hs, mul_add, h0]
  field_simp
  ring

end Constant

section Impulses

variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup G] [InnerProductSpace ℝ G]

/-- Lemma 6.9 as linear algebra. The impulses `j_i(s)` are defined by backward substitution for the
hit times `t_i - s c_i`. If the two entries `Z(s) = ∑ j_i(s) ≠ 0` and
`D(s) = a + b + ∑ (t_i - s c_i) j_i(s)` of the conormal satisfy `D(s) = τ(s) Z(s)`, where `τ(s)` is
earlier than all hits and solves a contact equation along the translated rays, then the impulses do
not depend on `s`. -/
theorem impulses_constant {n : ℕ} (Θ : Fin n → H →ₗ[ℝ] H)
    (hsymm : ∀ i x y, inner ℝ (Θ i x) y = inner ℝ x (Θ i y))
    (hpos : ∀ i x, 0 ≤ inner ℝ (Θ i x) x) {a b : H} {t c : Fin n → ℝ} (ht : StrictMono t)
    {j : ℝ → Fin n → H} {τ : ℝ → ℝ}
    (hj : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, j s i = Θ i (b + ∑ r ∈ Finset.Ioi i,
      ((t r - s * c r) - (t i - s * c i)) • j s r))
    (hne : ∀ᶠ s in 𝓝 (0 : ℝ), ∑ i, j s i ≠ 0)
    (hD : ∀ᶠ s in 𝓝 (0 : ℝ), a + b + ∑ i, (t i - s * c i) • j s i = τ s • ∑ i, j s i)
    (hτ : ∀ i, τ 0 < t i) {y₀ y₁ u : G} (hu : u ≠ 0) {ρ : ℝ}
    (hq : ∀ᶠ s in 𝓝 (0 : ℝ), ‖y₀ + s • y₁ + τ s • u‖ ^ 2 = ρ) :
    (∀ᶠ s in 𝓝 (0 : ℝ), j s = j 0) ∧
      ∀ i, Θ i (∑ r ∈ Finset.Ioi i, (c r - c i) • j 0 r) = 0 := by
  obtain ⟨q, hjq⟩ := impulse_polynomial Θ hj
  -- the time of the singularity is affine
  obtain ⟨Q, hQ⟩ := impulse_pairing (∑ i, q i) (∑ i, j 0 i)
  obtain ⟨P, hP⟩ := impulse_pairing (PolynomialModule.single ℝ 0 (a + b) +
    ∑ i, (Polynomial.C (t i) - Polynomial.X * Polynomial.C (c i)) • q i) (∑ i, j 0 i)
  have hZ : ∀ᶠ s in 𝓝 (0 : ℝ), Q.eval s = inner ℝ (∑ i, j 0 i) (∑ i, j s i) := by
    filter_upwards [hjq] with s hs
    rw [← hQ, map_sum]
    simp only [hs]
  have hQ0 : Q.eval 0 ≠ 0 := by
    rw [hZ.self_of_nhds]
    exact inner_self_ne_zero.2 hne.self_of_nhds
  have hPQ : ∀ᶠ s in 𝓝 (0 : ℝ), P.eval s = τ s * Q.eval s := by
    filter_upwards [hjq, hD, hZ] with s hs hs2 hs3
    rw [hs3, ← real_inner_smul_right, ← hs2, ← hP, map_add, map_sum, PolynomialModule.eval_single,
      pow_zero, one_smul]
    congr 2
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PolynomialModule.eval_smul, hs i]
    simp only [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
  obtain ⟨m, hm⟩ := impulse_root_affine hu hq hQ0 hPQ
  -- the pencil
  set T : Fin n → ℝ := fun i => t i - τ 0 with hTdef
  set κ : Fin n → ℝ := fun i => -c i - m with hκdef
  set Y : Fin n → PolynomialModule ℝ H := fun i => PolynomialModule.single ℝ 0 (-a) -
    ∑ r, (Polynomial.monomial 0 (T (min i r)) + Polynomial.monomial 1 (κ (min i r))) • q r with hY
  have hqY : ∀ i, q i = PolynomialModule.map ℝ (Θ i) (Y i) := by
    intro i
    refine impulse_polynomial_ext ?_
    filter_upwards [hjq, hj, hD, hm] with s hs hs1 hs2 hs3
    rw [← hs i, hs1 i, PolynomialModule.eval_map',
      impulse_eliminate (t := fun i => t i - s * c i) hs2 i]
    congr 1
    simp only [hY]
    rw [map_sub, map_sum, PolynomialModule.eval_single, pow_zero, one_smul]
    congr 1
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [PolynomialModule.eval_smul, hs r, hs3, Polynomial.eval_add, Polynomial.eval_monomial,
      Polynomial.eval_monomial]
    congr 1
    simp only [hTdef, hκdef]
    ring
  have hcoeff : ∀ i k, (q i).coeff k = Θ i ((Y i).coeff k) := by
    intro i k
    conv_lhs => rw [hqY i]
    simp [PolynomialModule.map]
  have hYc : ∀ i k, (Y i).coeff (k + 1) =
      -∑ r, (T (min i r) • (q r).coeff (k + 1) + κ (min i r) • (q r).coeff k) := by
    intro i k
    have h1 : ∀ x y : PolynomialModule ℝ H, (x - y).coeff = x.coeff - y.coeff := fun x y =>
      map_sub (PolynomialModule.coeffLinearEquiv ℝ ℝ (M := H)) x y
    rw [hY, h1, PolynomialModule.coeff_sum]
    simp [add_smul, _root_.sum_apply, -Polynomial.monomial_zero_left]
  have hbound : ∃ N, ∀ i, ∀ k, N ≤ k → (q i).coeff k = 0 := by
    refine ⟨Finset.univ.sup fun i => (q i).coeff.support.sup id + 1, fun i k hk => ?_⟩
    by_contra hne'
    have h1 : k ≤ (q i).coeff.support.sup id :=
      Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 hne')
    have h2 : (q i).coeff.support.sup id + 1 ≤ _ :=
      Finset.le_sup (f := fun i => (q i).coeff.support.sup id + 1) (Finset.mem_univ i)
    omega
  obtain ⟨N, hN⟩ := hbound
  have hTmono : Monotone T := fun i r h => sub_le_sub_right (ht.monotone h) _
  have hzero : ∀ d k, N ≤ k + 1 + d → ∀ i, (q i).coeff (k + 1) = 0 := by
    intro d
    induction d with
    | zero => exact fun k hk i => hN i _ hk
    | succ d ih =>
      intro k hk
      have h1 := ih (k + 1) (by omega)
      refine impulse_descent Θ hsymm hpos (κ := κ) (Y' := fun r => (Y r).coeff k) hTmono
        (fun i => (sub_pos.2 (hτ i)).le) (fun i => ?_) fun i => ?_
      · simp only [← hcoeff]
        rw [← hYc, ← hcoeff]
      · have h2 := hcoeff i (k + 1 + 1)
        rw [h1 i, hYc] at h2
        simpa [h1] using h2.symm
  have hconst : ∀ i s, PolynomialModule.eval s (q i) = (q i).coeff 0 := by
    intro i s
    have h1 : q i = PolynomialModule.single ℝ 0 ((q i).coeff 0) := by
      rw [← PolynomialModule.coeff_inj]
      ext k
      rcases k with _ | k
      · simp
      · simp [hzero N k (by omega) i]
    conv_lhs => rw [h1]
    simp
  have hjc : ∀ᶠ s in 𝓝 (0 : ℝ), j s = j 0 := by
    filter_upwards [hjq] with s hs
    ext1 i
    rw [hs i, hjq.self_of_nhds i, hconst, hconst]
  refine ⟨hjc, fun i => ?_⟩
  -- compare two values of `s`
  obtain ⟨s, ⟨hs1, hs2⟩, hs0⟩ :=
    ((infinite_of_mem_nhds (0 : ℝ) (hj.and hjc)).sdiff (finite_singleton 0)).nonempty
  have h1 := hs1 i
  have h2 := hj.self_of_nhds i
  rw [hs2, h2] at h1
  have h3 : ∑ r ∈ Finset.Ioi i, ((t r - s * c r) - (t i - s * c i)) • j 0 r =
      ∑ r ∈ Finset.Ioi i, ((t r - 0 * c r) - (t i - 0 * c i)) • j 0 r -
        s • ∑ r ∈ Finset.Ioi i, (c r - c i) • j 0 r := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [smul_smul, ← sub_smul]
    congr 1
    ring
  rw [h3, ← add_sub_assoc, map_sub, map_smul, eq_comm, sub_eq_self] at h1
  exact (smul_eq_zero.1 h1).resolve_left hs0

/-- The positivity at the end of the proof of Proposition 6.10. -/
theorem impulses_positive {n : ℕ} (Θ : Fin n → H →ₗ[ℝ] H)
    (hpos : ∀ i x, 0 ≤ inner ℝ (Θ i x) x) {a b : H} {t : Fin n → ℝ} (ht : StrictMono t)
    {j : Fin n → H} {τ : ℝ}
    (hj : ∀ i, j i = Θ i (b + ∑ r ∈ Finset.Ioi i, (t r - t i) • j r))
    (hne : ∑ i, j i ≠ 0) (hD : a + b + ∑ i, t i • j i = τ • ∑ i, j i) (hτ : ∀ i, τ < t i) :
    inner ℝ a (∑ i, j i) < 0 := by
  rcases n with _ | n
  · simp at hne
  have hmono : Monotone fun i => t i - τ := fun i r h => sub_le_sub_right (ht.monotone h) _
  have h1 : 0 ≤ ∑ i, inner ℝ (j i) (-a - ∑ r, (t (min i r) - τ) • j r) := by
    refine Finset.sum_nonneg fun i _ => ?_
    rw [← impulse_eliminate hD i]
    have h2 := hpos i (b + ∑ r ∈ Finset.Ioi i, (t r - t i) • j r)
    rwa [← hj i] at h2
  have h3 : ∑ i, inner ℝ (j i) (-a - ∑ r, (t (min i r) - τ) • j r) = -inner ℝ a (∑ i, j i) -
      ∑ i, ∑ r, min (t i - τ) (t r - τ) * inner ℝ (j i) (j r) := by
    simp only [inner_sub_right, inner_neg_right, inner_sum, real_inner_smul_right,
      Finset.sum_sub_distrib, Finset.sum_neg_distrib, ← hmono.map_min, real_inner_comm a]
  have h4 := impulse_min_kernel_ge (fun i => t i - τ) j Finset.univ (t 0 - τ)
    fun i _ => hmono (Fin.zero_le i)
  have h5 : 0 < (t 0 - τ) * ‖∑ i, j i‖ ^ 2 :=
    mul_pos (sub_pos.2 (hτ 0)) (pow_pos (norm_pos_iff.2 hne) 2)
  rw [h3] at h1
  linarith

end Impulses

end HardBallsBox
