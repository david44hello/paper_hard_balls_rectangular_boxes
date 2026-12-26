-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Defs

/-!
# Long sides exclude degenerate contacts

When every side is longer than `2 N r`, a pigeonhole argument on every axis gives a gap that no
contact crosses. Cutting the axes there yields one velocity that points strictly into the interior
at every active constraint, which excludes a nontrivial nonnegative relation of the normals.
-/

public section

namespace HardBallsBox

open Set

/-- Points on a segment of length `a > 2 r (N - 1)`: there is a set of points that contains those
at `0`, contains none of those at `a`, and is separated from the other points by more than
`2 r`. -/
theorem exists_gap_segment {ι : Type*} [Fintype ι] (x : ι → ℝ) {a r : ℝ} (hr : 0 < r) (ha : 0 < a)
    (hL : 2 * r * ((Fintype.card ι : ℝ) - 1) < a) :
    ∃ H : Set ι, (∀ i, x i = 0 → i ∈ H) ∧ (∀ i, x i = a → i ∉ H) ∧
      ∀ i ∈ H, ∀ j ∉ H, 2 * r < |x i - x j| := by
  classical
  by_cases h0 : ∃ i₀, x i₀ = 0
  swap
  · exact ⟨∅, fun i hi => (h0 ⟨i, hi⟩).elim, by simp, by simp⟩
  by_cases h1 : ∃ i₁, x i₁ = a
  swap
  · exact ⟨univ, by simp, fun i hi => (h1 ⟨i, hi⟩).elim, by simp⟩
  obtain ⟨i₀, h0⟩ := h0
  obtain ⟨i₁, h1⟩ := h1
  have hne : i₀ ≠ i₁ := by rintro rfl; linarith
  have hcard : 2 ≤ Fintype.card ι := by
    have := Finset.card_le_univ ({i₀, i₁} : Finset ι)
    rwa [Finset.card_pair hne] at this
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card ι = m + 2 := ⟨Fintype.card ι - 2, by omega⟩
  have hmR : (Fintype.card ι : ℝ) - 1 = m + 1 := by rw [hm]; push_cast; ring
  rw [hmR] at hL
  have hm1 : (0 : ℝ) < m + 1 := by positivity
  set δ : ℝ := a / (m + 1) with hδ
  have hδa : (m + 1) * δ = a := by rw [hδ]; field_simp
  have hδr : 2 * r < δ := by rw [hδ, lt_div_iff₀ hm1]; linarith
  have hδ0 : 0 < δ := by linarith
  obtain ⟨k, hk⟩ : ∃ k : Fin (m + 1), ∀ i, x i ≤ k * δ ∨ (k + 1) * δ ≤ x i := by
    by_contra hcon
    push Not at hcon
    choose f hf using hcon
    have hinj : Function.Injective f := by
      intro k l hkl
      have h2 := hf k
      have h3 := hf l
      rw [hkl] at h2
      have h4 : (k : ℝ) < l + 1 := by
        by_contra h; push Not at h; nlinarith
      have h5 : (l : ℝ) < k + 1 := by
        by_contra h; push Not at h; nlinarith
      have h6 : (k : ℕ) < l + 1 := by exact_mod_cast h4
      have h7 : (l : ℕ) < k + 1 := by exact_mod_cast h5
      exact Fin.ext (by omega)
    have hsub : Finset.univ.image f ⊆ (Finset.univ.erase i₀).erase i₁ := by
      intro i hi
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
      have h2 := hf k
      have h3 : (0 : ℝ) ≤ k * δ := by positivity
      have h4 : ((k : ℝ) + 1) * δ ≤ (m + 1) * δ := by
        have : (k : ℝ) + 1 ≤ m + 1 := by exact_mod_cast k.2
        gcongr
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro h; rw [h, h1] at h2; linarith
      · intro h; rw [h, h0] at h2; linarith
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (by simp [hne.symm]),
      Finset.card_erase_of_mem (by simp), Finset.card_univ, Finset.card_univ, Fintype.card_fin,
      hm] at this
    omega
  refine ⟨{i | x i ≤ k * δ}, fun i hi => ?_, fun i hi => ?_, fun i hi j hj => ?_⟩
  · simp only [mem_ofPred_eq, hi]; positivity
  · simp only [mem_ofPred_eq, hi, not_le]
    have : (k : ℝ) + 1 ≤ m + 1 := by exact_mod_cast k.2
    nlinarith
  · simp only [mem_ofPred_eq] at hi hj
    have h2 := (hk j).resolve_left hj
    rw [abs_sub_comm, lt_abs]
    left
    linarith

/-- Points on a circle of circumference `L > 2 r N`: there are lifts such that every difference
of at most `2 r` modulo `L` is the difference of the lifts. -/
theorem exists_lift_circle {ι : Type*} [Fintype ι] [Nonempty ι] (x : ι → ℝ) {L r : ℝ} (hr : 0 < r)
    (hL : 2 * Fintype.card ι * r < L) :
    ∃ y : ι → ℝ, ∀ i j, ∀ n : ℤ, |x i - x j - n * L| ≤ 2 * r → x i - x j - n * L = y i - y j := by
  classical
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have hN : 0 < Fintype.card ι := Fintype.card_pos_iff.2 ⟨i₀⟩
  set N := Fintype.card ι with hNdef
  have hNR : (0 : ℝ) < N := by exact_mod_cast hN
  have hL0 : 0 < L := by nlinarith
  set δ : ℝ := L / N with hδ
  have hδL : N * δ = L := by rw [hδ]; field_simp
  have hδr : 2 * r < δ := by rw [hδ, lt_div_iff₀ hNR]; linarith
  have hδ0 : 0 < δ := by linarith
  set f : ι → ℝ := fun i => Int.fract ((x i - x i₀) / L) * L with hf
  have hf0 : ∀ i, 0 ≤ f i := fun i => mul_nonneg (Int.fract_nonneg _) hL0.le
  have hfL : ∀ i, f i < L := fun i => by
    have := Int.fract_lt_one ((x i - x i₀) / L)
    simp only [hf]; nlinarith
  have hfx : ∀ i, ∃ m : ℤ, x i = x i₀ + f i + m * L := fun i => by
    refine ⟨⌊(x i - x i₀) / L⌋, ?_⟩
    have h1 : (x i - x i₀) / L * L = x i - x i₀ := by field_simp
    have h2 := Int.floor_add_fract ((x i - x i₀) / L)
    simp only [hf]
    nlinarith
  have hfi₀ : f i₀ = 0 := by simp [hf]
  obtain ⟨k, hk⟩ : ∃ k : Fin N, ∀ i, f i ≤ k * δ ∨ (k + 1) * δ ≤ f i := by
    by_contra hcon
    push Not at hcon
    choose g hg using hcon
    have hinj : Function.Injective g := by
      intro k l hkl
      have h2 := hg k
      have h3 := hg l
      rw [hkl] at h2
      have h4 : (k : ℝ) < l + 1 := by
        by_contra h; push Not at h; nlinarith
      have h5 : (l : ℝ) < k + 1 := by
        by_contra h; push Not at h; nlinarith
      have h6 : (k : ℕ) < l + 1 := by exact_mod_cast h4
      have h7 : (l : ℕ) < k + 1 := by exact_mod_cast h5
      exact Fin.ext (by omega)
    have hsub : Finset.univ.image g ⊆ Finset.univ.erase i₀ := by
      intro i hi
      obtain ⟨k, -, rfl⟩ := Finset.mem_image.1 hi
      have h2 := hg k
      have h3 : (0 : ℝ) ≤ k * δ := by positivity
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro h; rw [h, hfi₀] at h2; linarith
    have := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem (by simp),
      Finset.card_univ, Finset.card_univ, Fintype.card_fin] at this
    omega
  set y : ι → ℝ := fun i => if f i ≤ k * δ then f i else f i - L with hy
  have hkδ : (k : ℝ) * δ + δ ≤ L := by
    have : (k : ℝ) + 1 ≤ N := by exact_mod_cast k.2
    nlinarith
  have hyl : ∀ i, (k + 1) * δ - L ≤ y i ∧ y i ≤ k * δ := fun i => by
    simp only [hy]
    split_ifs with h
    · exact ⟨by nlinarith [hf0 i], h⟩
    · have h2 := (hk i).resolve_left h
      have h3 := hfL i
      have h4 : (0 : ℝ) ≤ k * δ := by positivity
      exact ⟨by linarith, by linarith⟩
  have hyx : ∀ i, ∃ m : ℤ, x i = x i₀ + y i + m * L := fun i => by
    obtain ⟨m, hm⟩ := hfx i
    simp only [hy]
    split_ifs with h
    · exact ⟨m, hm⟩
    · exact ⟨m + 1, by rw [hm]; push_cast; ring⟩
  refine ⟨y, fun i j n hn => ?_⟩
  obtain ⟨mi, hmi⟩ := hyx i
  obtain ⟨mj, hmj⟩ := hyx j
  have h1 : x i - x j - n * L = y i - y j + ((mi - mj - n : ℤ) : ℝ) * L := by
    rw [hmi, hmj]; push_cast; ring
  have h2 : (mi - mj - n : ℤ) = 0 := by
    by_contra h0
    have h3 : (1 : ℝ) ≤ |((mi - mj - n : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs h0
    have h4 : L ≤ |((mi - mj - n : ℤ) : ℝ) * L| := by
      rw [abs_mul, abs_of_pos hL0]; nlinarith
    rw [h1] at hn
    have h5 : |((mi - mj - n : ℤ) : ℝ) * L| ≤
        |y i - y j + ((mi - mj - n : ℤ) : ℝ) * L| + |y i - y j| := by
      have := abs_sub (y i - y j + ((mi - mj - n : ℤ) : ℝ) * L) (y i - y j)
      simpa using this
    have h6 : |y i - y j| ≤ L - δ := by
      rw [abs_le]
      constructor <;> nlinarith [(hyl i).1, (hyl i).2, (hyl j).1, (hyl j).2]
    linarith
  rw [h1, h2]; simp

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

omit [Fintype ι] [LinearOrder ι] in
@[simp] theorem rel_apply (q : Conf ι ν) (i j : ι) (n : Fin ν → ℤ) (s : Fin ν) :
    M.rel q i j n s = q i s - q j s - n s * M.len s := rfl

/-- The pairing of the gradient of a constraint with a velocity. -/
noncomputable def gradPair (q w : Conf ι ν) : Constraint ι ν → ℝ
  | .lowerWall i s => w i s
  | .upperWall i s => -w i s
  | .pair i j n => inner ℝ (M.rel q i j n) (w i - w j)

omit [LinearOrder ι] in
theorem massInner_single [DecidableEq ι] (i : ι) (x : EuclideanSpace ℝ (Fin ν)) (w : Conf ι ν) :
    M.massInner (Pi.single i ((M.mass i)⁻¹ • x)) w = inner ℝ x (w i) := by
  unfold massInner
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, real_inner_smul_left, ← mul_assoc,
      mul_inv_cancel₀ (M.mass_pos i).ne', one_mul]
  · intro j _ hj; rw [Pi.single_eq_of_ne hj]; simp
  · simp

omit [LinearOrder ι] in
theorem massInner_sub_left (u u' w : Conf ι ν) :
    M.massInner (u - u') w = M.massInner u w - M.massInner u' w := by
  simp [massInner, inner_sub_left, mul_sub, Finset.sum_sub_distrib]

omit [LinearOrder ι] in
theorem massInner_smul_left (c : ℝ) (u w : Conf ι ν) :
    M.massInner (c • u) w = c * M.massInner u w := by
  simp only [massInner, Pi.smul_apply, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

omit [LinearOrder ι] in
theorem massInner_self_nonneg (u : Conf ι ν) : 0 ≤ M.massInner u u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (M.mass_pos i).le real_inner_self_nonneg

theorem massInner_grad (q w : Conf ι ν) (c : Constraint ι ν) :
    M.massInner (M.grad q c) w = M.gradPair q w c := by
  cases c with
  | lowerWall i s =>
    rw [grad, massInner_single, gradPair, EuclideanSpace.inner_single_left]; simp
  | upperWall i s =>
    rw [grad, ← smul_neg, massInner_single, gradPair, inner_neg_left,
      EuclideanSpace.inner_single_left]; simp
  | pair i j n =>
    rw [grad, massInner_sub_left, massInner_single, massInner_single, gradPair, inner_sub_right]

/-- When some velocity points strictly into the interior at every active constraint, no nontrivial
nonnegative combination of the active normals vanishes. -/
theorem eq_zero_of_exists_inward (q w : Conf ι ν)
    (hw : ∀ c, M.Active q c → 0 < M.gradPair q w c)
    (a : Constraint ι ν →₀ ℝ) (ha : ∀ c ∈ a.support, M.Active q c) (h0 : ∀ c, 0 ≤ a c)
    (hs : (a.sum fun c x => x • M.normal q c) = 0) : a = 0 := by
  classical
  have hlin : ∀ (A : Finset (Constraint ι ν)) (f : Constraint ι ν → Conf ι ν),
      M.massInner (∑ c ∈ A, f c) w = ∑ c ∈ A, M.massInner (f c) w := by
    intro A f
    simp only [massInner, Finset.sum_apply, sum_inner, Finset.mul_sum]
    exact Finset.sum_comm
  have hpos : ∀ c ∈ a.support, 0 < (M.massNorm (M.grad q c))⁻¹ * M.gradPair q w c := by
    intro c hc
    have h1 := hw c (ha c hc)
    refine mul_pos (inv_pos.2 (Real.sqrt_pos.2 ?_)) h1
    refine lt_of_le_of_ne (M.massInner_self_nonneg _) fun h => ?_
    have hz : M.grad q c = 0 := by
      funext i
      have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        mul_nonneg (M.mass_pos i).le real_inner_self_nonneg).1 h.symm i (Finset.mem_univ i)
      exact inner_self_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (M.mass_pos i).ne')
    rw [← massInner_grad, hz] at h1
    simp [massInner] at h1
  have h1 : ∑ c ∈ a.support, a c * ((M.massNorm (M.grad q c))⁻¹ * M.gradPair q w c) = 0 := by
    have h2 := congrArg (fun u => M.massInner u w) hs
    simp only [Finsupp.sum, hlin, massInner_smul_left, normal, massInner_grad] at h2
    rw [h2]
    simp [massInner]
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c hc =>
    mul_nonneg (h0 c) (hpos c hc).le).1 h1
  ext c
  by_contra hc
  have hcs : c ∈ a.support := Finsupp.mem_support_iff.2 hc
  rcases mul_eq_zero.1 (h2 c hcs) with h | h
  · exact hc h
  · exact (hpos c hcs).ne' h

/-- Long sides exclude degenerate contacts. -/
theorem nondegenerate_of_long (hL : ∀ s, 2 * Fintype.card ι * M.radius < M.len s) :
    M.Nondegenerate := by
  classical
  intro q _ a ha h0 hs
  rcases isEmpty_or_nonempty ι with hι | hι
  · ext c
    cases c with
    | lowerWall i s => exact hι.elim i
    | upperWall i s => exact hι.elim i
    | pair i j n => exact hι.elim i
  have hr := M.radius_pos
  have key : ∀ s : Fin ν, ∃ y : ι → ℝ,
      (s ∈ M.box → ∀ i, q i s = 0 → 0 < y i) ∧
      (s ∈ M.box → ∀ i, q i s = M.width s → y i < 0) ∧
      ∀ i j, ∀ n : ℤ, (s ∈ M.box → n = 0) → |q i s - q j s - n * M.len s| ≤ 2 * M.radius →
        q i s - q j s - n * M.len s = y i - y j := by
    intro s
    by_cases hsb : s ∈ M.box
    · have hw : 0 < M.width s := by have := M.box_len s hsb; unfold width; linarith
      obtain ⟨H, h1, h2, h3⟩ := exists_gap_segment (fun i => q i s) hr hw (by
        have := hL s; unfold width; linarith)
      refine ⟨fun i => if i ∈ H then q i s + 1 else q i s - M.width s - 1, fun _ i hi => ?_,
        fun _ i hi => ?_, fun i j n hn hd => ?_⟩
      · simp [h1 i hi, hi]
      · simp [h2 i hi, hi]
      · have hn0 : n = 0 := hn hsb
        subst hn0
        simp only [Int.cast_zero, zero_mul, sub_zero] at hd ⊢
        by_cases hi : i ∈ H <;> by_cases hj : j ∈ H
        · simp [hi, hj]
        · exact absurd hd (not_le.2 (h3 i hi j hj))
        · exact absurd hd (not_le.2 (by rw [abs_sub_comm]; exact h3 j hj i hi))
        · simp [hi, hj]
    · obtain ⟨y, hy⟩ := exists_lift_circle (fun i => q i s) hr (hL s)
      exact ⟨y, fun h => (hsb h).elim, fun h => (hsb h).elim, fun i j n _ hd => hy i j n hd⟩
  choose y hy0 hy1 hy2 using key
  refine M.eq_zero_of_exists_inward q (fun i => WithLp.toLp 2 fun s => y s i) ?_ a ha h0 hs
  intro c hc
  cases c with
  | lowerWall i s => exact hy0 s hc.1 i hc.2
  | upperWall i s => exact neg_pos.2 (hy1 s hc.1 i hc.2)
  | pair i j n =>
    obtain ⟨-, hn, hd⟩ := hc
    have h1 : (WithLp.toLp 2 fun s => y s i : EuclideanSpace ℝ (Fin ν)) - (WithLp.toLp 2 fun s => y s j)
        = M.rel q i j n := by
      ext s
      have h2 : |M.rel q i j n s| ≤ 2 * M.radius := by
        rw [← hd]; exact PiLp.norm_apply_le (M.rel q i j n) s
      rw [rel_apply] at h2
      simpa using (hy2 s i j (n s) (hn s) h2).symm
    simp only [gradPair]
    rw [h1, real_inner_self_eq_norm_sq, hd]
    positivity

end Model

end HardBallsBox
