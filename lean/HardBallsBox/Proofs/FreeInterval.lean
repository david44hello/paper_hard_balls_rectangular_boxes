-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.WallBase
public import HardBallsBox.Proofs.PhaseNull

/-!
# A common free interval before a singularity

Let `σ` be the end of the last free flight of length at least `e` before the first singularity, at
the time `t₀`, of an orbit. By the uniform collision bound there are at most `N₀` hits between `σ`
and `t₀`, and `t₀ - σ` is bounded. During the last flight two other orbits have a bounded number of
hits, so one of finitely many equal parts of it is free for all three orbits. There the positions
are affine functions of the time, and the distance of the velocities is bounded by the distance of
the positions.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Comi

/-! ### Consecutive elements of a set of times -/

/-- `n + 1` consecutive elements of `H` between `τ` and `d`, the first one next to `τ`. -/
def comi_Chain (H : Set ℝ) (d : ℝ) (n : ℕ) (τ : ℝ) : Prop :=
  ∃ θ : ℕ → ℝ, θ 0 = τ ∧ ∀ i ≤ n, θ i < θ (i + 1) ∧ θ (i + 1) < d ∧ θ (i + 1) ∈ H ∧
    ∀ t ∈ Ioo (θ i) (θ (i + 1)), t ∉ H

/-- After every time in `[c, d)` there is a next element of `H` before `d`, if there is any. -/
def comi_Next (H : Set ℝ) (c d : ℝ) : Prop :=
  ∀ τ ∈ Ico c d, (∃ h ∈ H, τ < h ∧ h < d) →
    ∃ τ' ∈ H, τ < τ' ∧ τ' < d ∧ ∀ t ∈ Ioo τ τ', t ∉ H

theorem comi_chain_zero {H : Set ℝ} {d τ τ' : ℝ} (h : τ' ∈ H) (h1 : τ < τ') (h2 : τ' < d)
    (h3 : ∀ t ∈ Ioo τ τ', t ∉ H) : comi_Chain H d 0 τ := by
  refine ⟨fun i => if i = 0 then τ else τ', by simp, fun i hi => ?_⟩
  obtain rfl : i = 0 := by omega
  simp only [ite_true, zero_add, one_ne_zero, ite_false]
  exact ⟨h1, h2, h, h3⟩

theorem comi_chain_cons {H : Set ℝ} {d τ τ' : ℝ} (h : τ' ∈ H) (h1 : τ < τ') (h2 : τ' < d)
    (h3 : ∀ t ∈ Ioo τ τ', t ∉ H) {n : ℕ} (hc : comi_Chain H d n τ') :
    comi_Chain H d (n + 1) τ := by
  obtain ⟨θ, h0, hθ⟩ := hc
  refine ⟨fun i => Nat.casesOn i τ θ, rfl, fun i hi => ?_⟩
  cases i with
  | zero =>
    change τ < θ 0 ∧ θ 0 < d ∧ θ 0 ∈ H ∧ ∀ t ∈ Ioo τ (θ 0), t ∉ H
    rw [h0]
    exact ⟨h1, h2, h, h3⟩
  | succ i => exact hθ i (by omega)

/-- Without `n + 1` consecutive elements after `τ` there are at most `n` elements. -/
theorem comi_finset {H : Set ℝ} {c d : ℝ} (hN : comi_Next H c d) (n : ℕ) : ∀ τ ∈ Ico c d,
    ¬ comi_Chain H d n τ → ∃ F : Finset ℝ, F.card ≤ n ∧ ∀ h ∈ H, τ < h → h < d → h ∈ F := by
  induction n with
  | zero =>
    intro τ hτ hc
    refine ⟨∅, by simp, fun h hH h1 h2 => ?_⟩
    obtain ⟨τ', a1, a2, a3, a4⟩ := hN τ hτ ⟨h, hH, h1, h2⟩
    exact absurd (comi_chain_zero a1 a2 a3 a4) hc
  | succ n ih =>
    intro τ hτ hc
    by_cases hex : ∃ h ∈ H, τ < h ∧ h < d
    · obtain ⟨τ', a1, a2, a3, a4⟩ := hN τ hτ hex
      obtain ⟨F, hF, hF'⟩ := ih τ' ⟨hτ.1.trans a2.le, a3⟩ fun hc' =>
        hc (comi_chain_cons a1 a2 a3 a4 hc')
      refine ⟨insert τ' F, (Finset.card_insert_le _ _).trans (by omega), fun h hH h1 h2 => ?_⟩
      rcases lt_trichotomy h τ' with h3 | h3 | h3
      · exact absurd hH (a4 h ⟨h1, h3⟩)
      · rw [h3]; exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem (hF' h hH h3 h2)
    · exact ⟨∅, by simp, fun h hH h1 h2 => absurd ⟨h, hH, h1, h2⟩ hex⟩

/-- Of `m` equal consecutive intervals one contains no element of a set with fewer than `m`
elements. -/
theorem comi_free_part {F : Finset ℝ} {m : ℕ} (hF : F.card < m) (c : ℝ) {w : ℝ} (hw : 0 < w) :
    ∃ k < m, ∀ h ∈ F, ¬ (c + k * w < h ∧ h < c + (k + 1) * w) := by
  by_contra hcon
  push Not at hcon
  choose! f hf using hcon
  have hmaps : ∀ k ∈ Finset.range m, f k ∈ F := fun k hk => (hf k (Finset.mem_range.1 hk)).1
  obtain ⟨k, hk, k', hk', hne, heq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to (by rwa [Finset.card_range]) hmaps
  have key : ∀ a < m, ∀ a' < m, f a = f a' → a' ≤ a := by
    intro a ha a' ha' h
    have h1 := (hf a ha).2.2
    have h2 := (hf a' ha').2.1
    rw [h] at h1
    have h3 : (a' : ℝ) * w < (a + 1) * w := by linarith
    have h4 : (a' : ℝ) < a + 1 := lt_of_mul_lt_mul_right h3 hw.le
    have h5 : a' < a + 1 := by exact_mod_cast h4
    omega
  exact hne (le_antisymm (key _ (Finset.mem_range.1 hk') _ (Finset.mem_range.1 hk) heq.symm)
    (key _ (Finset.mem_range.1 hk) _ (Finset.mem_range.1 hk') heq))

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Hits and free flights of a regular orbit -/

theorem comi_regularAt_shift {q v : ℝ → Conf ι ν} {a t : ℝ} (h : M.RegularAt q v (a + t)) :
    M.RegularAt (shift q a) (shift v a) t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := h
  refine ⟨vm, ε, hε, fun u hu => ?_, fun u hu => ?_, h3⟩
  · obtain ⟨h5, h6⟩ := h1 (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩
  · obtain ⟨h5, h6⟩ := h2 (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩

/-- Regularity at a time depends only on the past and on a short part of the future. -/
theorem comi_regularAt_congr {q v q' v' : ℝ → Conf ι ν} {t δ : ℝ} (hδ : 0 < δ)
    (h : M.RegularAt q v t) (heq : ∀ u < t + δ, q' u = q u ∧ v' u = v u) :
    M.RegularAt q' v' t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := h
  obtain ⟨hq, hv⟩ := heq t (by linarith)
  refine ⟨vm, min ε δ, lt_min hε hδ, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h4, h5⟩ := heq u (by linarith [hu.2])
    rw [h4, h5, hq]
    exact h1 u ⟨by linarith [hu.1, min_le_left ε δ], hu.2⟩
  · obtain ⟨h4, h5⟩ := heq u (by linarith [hu.2, min_le_right ε δ])
    rw [h4, h5, hq, hv]
    exact h2 u ⟨hu.1, by linarith [hu.2, min_le_left ε δ]⟩
  · rw [hq, hv]; exact h3

theorem comi_strict_of_not_hit {q v : ℝ → Conf ι ν} {t : ℝ} (h : M.RegularAt q v t)
    (hh : ¬ M.IsHit q t) : M.UStrict (q t) := by
  obtain ⟨vm, ε, hε, -, -, h2 | ⟨c, h2, -, -⟩⟩ := h
  · exact h2.2
  · exact absurd ⟨c.e, c.n, (c.uactive_iff _).2 h2.1⟩ hh

theorem comi_not_hit_of_strict {q : ℝ → Conf ι ν} {t : ℝ} (h : M.UStrict (q t)) :
    ¬ M.IsHit q t := fun ⟨e, n, ha⟩ => ((ustrict_iff _).1 h).2 e n ha

/-- After every regular time there is a short free flight. -/
theorem comi_right_free {q v : ℝ → Conf ι ν} {t d : ℝ} (htd : t < d)
    (hreg : ∀ u ∈ Ico t d, M.RegularAt q v u) :
    ∃ ε > 0, t + ε ≤ d ∧ ∀ u ∈ Ioo t (t + ε), ¬ M.IsHit q u := by
  obtain ⟨vm, ε, hε, -, h1, -⟩ := hreg t ⟨le_rfl, htd⟩
  refine ⟨min ε (d - t), lt_min hε (sub_pos.2 htd), by linarith [min_le_right ε (d - t)],
    fun u hu => ?_⟩
  have hu1 : u < t + ε := by linarith [hu.2, min_le_left ε (d - t)]
  have hu2 : u < d := by linarith [hu.2, min_le_right ε (d - t)]
  refine comi_not_hit_of_strict ((hreg u ⟨hu.1.le, hu2⟩).strict hu.1 fun w hw => ?_)
  rw [(h1 w ⟨hw.1.le, hw.2.trans hu1⟩).1, (h1 u ⟨hu.1.le, hu1⟩).1]

/-- The hits of a regular orbit follow each other. -/
theorem comi_next {q v : ℝ → Conf ι ν} {c d : ℝ} (hreg : ∀ u ∈ Ico c d, M.RegularAt q v u) :
    comi_Next {t | M.IsHit q t} c d := by
  rintro τ hτ ⟨h, hH, h1, h2⟩
  set S : Set ℝ := {t | M.IsHit q t ∧ τ < t ∧ t < d} with hS
  have hhS : h ∈ S := ⟨hH, h1, h2⟩
  have hne : S.Nonempty := ⟨h, hhS⟩
  have hbdd : BddBelow S := ⟨τ, fun t ht => ht.2.1.le⟩
  have hinf : sInf S < d := (csInf_le hbdd hhS).trans_lt h2
  obtain ⟨ε, hε, -, hfree⟩ := comi_right_free hτ.2 fun u hu => hreg u ⟨hτ.1.trans hu.1, hu.2⟩
  have h3 : τ + ε ≤ sInf S := le_csInf hne fun t ht => by
    by_contra h4
    exact hfree t ⟨ht.2.1, not_le.1 h4⟩ ht.1
  have hτi : τ < sInf S := by linarith
  have hm : M.IsHit q (sInf S) := by
    by_contra h4
    obtain ⟨ε', hε', -, hfree'⟩ := comi_right_free hinf fun u hu =>
      hreg u ⟨hτ.1.trans (hτi.le.trans hu.1), hu.2⟩
    obtain ⟨t, ht, ht'⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right _ hε')
    rcases (csInf_le hbdd ht).eq_or_lt with h5 | h5
    · rw [h5] at h4; exact h4 ht.1
    · exact hfree' t ⟨h5, ht'⟩ ht.1
  exact ⟨sInf S, hm, hτi, hinf, fun t ht hH' =>
    absurd (csInf_le hbdd ⟨hH', ht.1, ht.2.trans hinf⟩) (not_le.2 ht.2)⟩

/-- Between two hits the orbit flies freely. -/
theorem comi_flight {q v : ℝ → Conf ι ν} {a d : ℝ} (hreg : ∀ u ∈ Ico a d, M.RegularAt q v u)
    (hfree : ∀ u ∈ Ioo a d, ¬ M.IsHit q u) :
    ∀ u ∈ Ico a d, v u = v a ∧ q u = q a + (u - a) • v a := by
  intro u hu
  rcases hu.1.eq_or_lt with h | hau
  · rw [← h]; simp
  have hreg' : ∀ τ ∈ Icc 0 (u - a), M.RegularAt (shift q a) (shift v a) τ := fun τ hτ =>
    comi_regularAt_shift (hreg _ ⟨by linarith [hτ.1], by linarith [hτ.2, hu.2]⟩)
  have hs : M.UStrict (shift q a (u - a)) := by
    unfold shift
    rw [add_sub_cancel]
    exact comi_strict_of_not_hit (hreg u hu) (hfree u ⟨hau, hu.2⟩)
  obtain ⟨s, l, hF, hT, hE, hS⟩ := hasWord_zero (sub_pos.2 hau) hreg' hs
  have hl : l = [] := by
    rcases l with _ | ⟨x, l⟩
    · rfl
    · exfalso
      obtain ⟨τ, hτ, c, -, hc⟩ := (hS x.1.e).2 ⟨x, List.mem_cons_self, rfl⟩
      exact hfree (a + τ) ⟨by linarith [hτ.1], by linarith [hτ.2, hu.2]⟩
        ⟨c.e, c.n, (c.uactive_iff _).2 hc⟩
  subst hl
  rw [stab_totalTime_nil, sub_zero] at hT
  rw [hT] at hE
  simp only [endState, shift, add_zero, add_sub_cancel, Prod.mk.injEq] at hE
  exact ⟨hE.2.symm, hE.1.symm⟩

/-- The end of a free flight, at a regular time. -/
theorem comi_flight_end {q v : ℝ → Conf ι ν} {a b : ℝ} (hab : a < b)
    (hreg : ∀ u ∈ Icc a b, M.RegularAt q v u) (hfree : ∀ u ∈ Ioo a b, ¬ M.IsHit q u) :
    q b = q a + (b - a) • v a ∧ ((v b = v a ∧ M.UStrict (q b)) ∨ ∃ c : M.Contact, c.Only (q b) ∧
      inner ℝ (c.rel (q b)) (c.e.relVel (v a)) < 0 ∧ v b = c.out (q b) (v a)) := by
  have hfl := comi_flight (fun u hu => hreg u ⟨hu.1, hu.2.le⟩) hfree
  obtain ⟨vm, ε, hε, h1, -, h2⟩ := hreg b ⟨hab.le, le_rfl⟩
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt hab (sub_lt_self b hε))
  obtain ⟨h3, h4⟩ := h1 u ⟨(le_max_right _ _).trans_lt hu1, hu2⟩
  obtain ⟨h5, h6⟩ := hfl u ⟨((le_max_left _ _).trans_lt hu1).le, hu2⟩
  have hvm : vm = v a := h3.symm.trans h5
  subst hvm
  refine ⟨?_, h2⟩
  have h7 := h4.symm.trans h6
  rw [← sub_eq_iff_eq_add] at h7
  rw [← h7]
  module

/-- Without a hit in `(0, s)` nothing changes; hence a straight line that touches nothing is a free
flight of the orbit. -/
theorem comi_first_free {q v : ℝ → Conf ι ν} {s d : ℝ} (hsd : s ≤ d)
    (hreg : ∀ u ∈ Ico 0 d, M.RegularAt q v u)
    (hstr : ∀ u ∈ Icc 0 s, M.UStrict (q 0 + u • v 0)) : ∀ u ∈ Ioo 0 s, ¬ M.IsHit q u := by
  intro h hh hH
  have hd : 0 < s := hh.1.trans hh.2
  obtain ⟨τ, h1, h2, h3, h4⟩ := comi_next (fun u (hu : u ∈ Ico 0 s) =>
    hreg u ⟨hu.1, hu.2.trans_le hsd⟩) 0 ⟨le_rfl, hd⟩ ⟨h, hH, hh.1, hh.2⟩
  have h5 := (comi_flight_end h2 (fun u hu => hreg u ⟨hu.1, by linarith [hu.2]⟩) h4).1
  rw [sub_zero] at h5
  refine comi_not_hit_of_strict ?_ h1
  rw [h5]
  exact hstr τ ⟨h2.le, h3.le⟩

/-! ### The velocity along the orbit -/

theorem comi_endState_vel (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → V ∈ M.velSpace → (endState q V s l).2 ∈ M.velSpace ∧
      M.massInner (endState q V s l).2 (endState q V s l).2 = M.massInner V V := by
  induction l with
  | nil => intro q V s _ hV; exact ⟨hV, rfl⟩
  | cons a l ih =>
    intro q V s hF hV
    obtain ⟨h1, h2⟩ := ih _ _ _ hF.2.2.2.2 (out_mem a.1 (q + s • V) hV)
    exact ⟨h1, h2.trans (mInner_out a.1 _ _ _ hF.2.2.1.1)⟩

/-- At a free time the velocity lies in `𝒵` and has the initial speed. -/
theorem comi_speed {q v : ℝ → Conf ι ν} {t : ℝ} (ht : 0 < t)
    (hreg : ∀ u ∈ Icc 0 t, M.RegularAt q v u) (hv : v 0 ∈ M.velSpace) (hh : ¬ M.IsHit q t) :
    v t ∈ M.velSpace ∧ M.massNorm (v t) = M.massNorm (v 0) := by
  obtain ⟨s, l, hF, -, hE, -⟩ :=
    hasWord_zero ht hreg (comi_strict_of_not_hit (hreg t ⟨ht.le, le_rfl⟩) hh)
  obtain ⟨h1, h2⟩ := comi_endState_vel l _ _ _ hF hv
  rw [hE] at h1 h2
  exact ⟨h1, by unfold massNorm; rw [h2]⟩

/-! ### The collision bound for other speeds -/

theorem comi_regularAt_scale {q v : ℝ → Conf ι ν} {k t : ℝ} (hk : 0 < k)
    (h : M.RegularAt q v (k * t)) :
    M.RegularAt (fun s => q (k * s)) (fun s => k • v (k * s)) t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := h
  have hkε : k * (ε / k) = ε := by field_simp
  refine ⟨k • vm, ε / k, div_pos hε hk, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · have a1 : k * (t - ε / k) < k * u := mul_lt_mul_of_pos_left hu.1 hk
    have a2 : k * u < k * t := mul_lt_mul_of_pos_left hu.2 hk
    obtain ⟨h4, h5⟩ := h1 (k * u) ⟨by rw [mul_sub, hkε] at a1; exact a1, a2⟩
    refine ⟨by simp only [h4], ?_⟩
    simp only [h5]
    module
  · have a1 : k * t ≤ k * u := mul_le_mul_of_nonneg_left hu.1 hk.le
    have a2 : k * u < k * (t + ε / k) := mul_lt_mul_of_pos_left hu.2 hk
    obtain ⟨h4, h5⟩ := h2 (k * u) ⟨a1, by rw [mul_add, hkε] at a2; exact a2⟩
    refine ⟨by simp only [h4], ?_⟩
    simp only [h5]
    module
  · rcases h3 with ⟨h4, h5⟩ | ⟨c, h4, h5, h6⟩
    · exact Or.inl ⟨by simp only [h4], h5⟩
    · refine Or.inr ⟨c, h4, ?_, ?_⟩
      · rw [map_smul, real_inner_smul_right]
        exact mul_neg_of_pos_of_neg hk h5
      · simp only [h6]
        exact (map_smul (c.e.refl ((2 * M.radius)⁻¹ • c.rel (q (k * t)))) k vm).symm

/-- The collision bound for speeds up to `2 b`. -/
theorem comi_bound {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) {b : ℝ}
    (hb : 0 < b) {q v : ℝ → Conf ι ν} {T : ℝ} (hreg : ∀ u ∈ Icc 0 T, M.RegularAt q v u)
    (hv : v 0 ∈ M.velSpace) (h1 : b / 2 ≤ M.massNorm (v 0)) (h2 : M.massNorm (v 0) ≤ 2 * b)
    {τ : ℕ → ℝ} (h3 : ∀ i < N₀, τ i ∈ Icc 0 T ∧ M.IsHit q (τ i))
    (h4 : ∀ i, i + 1 < N₀ → τ i < τ (i + 1) ∧ ∀ t ∈ Ioo (τ i) (τ (i + 1)), ¬ M.IsHit q t) :
    ∃ i, i + 1 < N₀ ∧ ε₀ / (2 * b) ≤ τ (i + 1) - τ i := by
  set β := M.massNorm (v 0) with hβ
  have hβ0 : 0 < β := by linarith
  have hβ2 : M.massInner (v 0) (v 0) = β ^ 2 := (Real.sq_sqrt (mInner_self_nonneg _)).symm
  have hinv : ∀ x : ℝ, β⁻¹ * (β * x) = x := fun x => by field_simp
  have hreg' : M.IsURegularTrajectoryOn (Icc 0 (β * T)) (fun s => q (β⁻¹ * s))
      (fun s => β⁻¹ • v (β⁻¹ * s)) := by
    refine (regularOn_iff _ _ _).2 fun u hu => comi_regularAt_scale (inv_pos.2 hβ0) (hreg _ ⟨?_, ?_⟩)
    · exact mul_nonneg (inv_pos.2 hβ0).le hu.1
    · rw [← hinv T]
      exact mul_le_mul_of_nonneg_left hu.2 (inv_pos.2 hβ0).le
  have hE : M.kinetic (β⁻¹ • v (β⁻¹ * 0)) = 1 / 2 := by
    rw [mul_zero, kinetic, mInner_smul_left, mInner_smul_right, hβ2]
    field_simp
  have hZ : β⁻¹ • v (β⁻¹ * 0) ∈ M.velSpace := by
    rw [mul_zero]; exact M.velSpace.smul_mem _ hv
  have h3' : ∀ i < N₀, β * τ i ∈ Icc 0 (β * T) ∧ M.IsHit (fun s => q (β⁻¹ * s)) (β * τ i) := by
    intro i hi
    obtain ⟨h5, h6⟩ := h3 i hi
    refine ⟨⟨mul_nonneg hβ0.le h5.1, mul_le_mul_of_nonneg_left h5.2 hβ0.le⟩, ?_⟩
    unfold IsHit at h6 ⊢
    simpa only [hinv] using h6
  have h4' : ∀ i, i + 1 < N₀ → β * τ i < β * τ (i + 1) ∧
      ∀ t ∈ Ioo (β * τ i) (β * τ (i + 1)), ¬ M.IsHit (fun s => q (β⁻¹ * s)) t := by
    intro i hi
    obtain ⟨h5, h6⟩ := h4 i hi
    refine ⟨mul_lt_mul_of_pos_left h5 hβ0, fun t ht hH => h6 (β⁻¹ * t) ⟨?_, ?_⟩ hH⟩
    · rw [← hinv (τ i)]; exact mul_lt_mul_of_pos_left ht.1 (inv_pos.2 hβ0)
    · rw [← hinv (τ (i + 1))]; exact mul_lt_mul_of_pos_left ht.2 (inv_pos.2 hβ0)
  obtain ⟨i, hi, h5⟩ := hcoll _ _ _ _ hreg' hZ hE (fun i => β * τ i) h3' h4'
  refine ⟨i, hi, ?_⟩
  have h6 : 0 < τ (i + 1) - τ i := sub_pos.2 (h4 i hi).1
  rw [div_le_iff₀ (by positivity)]
  nlinarith

/-- In a time interval where consecutive hits are less than `e` apart there are at most `N₀` hits in
a row. -/
theorem comi_no_chain {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) {b : ℝ}
    (hb : 0 < b) {q v : ℝ → Conf ι ν} {d : ℝ} (hreg : ∀ u ∈ Ico 0 d, M.RegularAt q v u)
    (hv : v 0 ∈ M.velSpace) (h1 : b / 2 ≤ M.massNorm (v 0)) (h2 : M.massNorm (v 0) ≤ 2 * b)
    {e : ℝ} (he : e ≤ ε₀ / (2 * b)) {τ : ℝ} (hτ : 0 ≤ τ)
    (hgap : ∀ t t', τ < t → t < t' → t' < d → M.IsHit q t → (∀ u ∈ Ioo t t', ¬ M.IsHit q u) →
      t' - t < e) : ¬ comi_Chain {t | M.IsHit q t} d N₀ τ := by
  rintro ⟨θ, h0, hθ⟩
  have hmono : ∀ j ≤ N₀ + 1, ∀ i ≤ j, θ i ≤ θ j := by
    intro j
    induction j with
    | zero => intro _ i hi; obtain rfl : i = 0 := by omega
              exact le_rfl
    | succ j ih =>
      intro hj i hi
      rcases hi.eq_or_lt with rfl | hi
      · exact le_rfl
      · exact (ih (by omega) i (by omega)).trans (hθ j (by omega)).1.le
  have hT : θ (N₀ + 1) < d := (hθ N₀ le_rfl).2.1
  have hτ1 : τ < θ 1 := by have := (hθ 0 (Nat.zero_le _)).1; rwa [h0] at this
  obtain ⟨i, hi, h3⟩ := comi_bound hε₀ hcoll hb (T := θ (N₀ + 1))
    (fun u hu => hreg u ⟨hu.1, hu.2.trans_lt hT⟩) hv h1 h2 (τ := fun i => θ (i + 1))
    (fun i hi => ⟨⟨hτ.trans (hτ1.le.trans (hmono _ (by omega) _ (by omega))),
      hmono _ le_rfl _ (by omega)⟩, (hθ i hi.le).2.2.1⟩)
    fun i hi => ⟨(hθ (i + 1) (by omega)).1, (hθ (i + 1) (by omega)).2.2.2⟩
  have h4 := hθ (i + 1) (by omega)
  have h5 := hgap (θ (i + 1)) (θ (i + 1 + 1))
    (hτ1.trans_le (hmono _ (by omega) _ (by omega))) h4.1 h4.2.1 (hθ i (by omega)).2.2.1 h4.2.2.2
  linarith

/-! ### The way into the singularity -/

/-- An orbit that is regular before `t₀` and ends with a free flight into a regular position or into a
transverse hit of one contact can be continued. -/
theorem comi_extend {q v : ℝ → Conf ι ν} {t₀ τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ < t₀)
    (hreg : ∀ u ∈ Ico 0 t₀, M.RegularAt q v u)
    (hfl : ∀ u ∈ Ico τ t₀, v u = v τ ∧ q u = q τ + (u - τ) • v τ) {W : Conf ι ν}
    (hW : (W = v τ ∧ M.UStrict (q τ + (t₀ - τ) • v τ)) ∨
      ∃ c : M.Contact, c.Only (q τ + (t₀ - τ) • v τ) ∧
        inner ℝ (c.rel (q τ + (t₀ - τ) • v τ)) (c.e.relVel (v τ)) < 0 ∧
        W = c.out (q τ + (t₀ - τ) • v τ) (v τ)) :
    ∃ q' v' : ℝ → Conf ι ν, (∀ u ∈ Icc 0 t₀, M.RegularAt q' v' u) ∧ q' 0 = q 0 ∧ v' 0 = v 0 := by
  have ht₀ : 0 < t₀ := h0.trans_lt hτ
  refine ⟨fun u => if u < t₀ then q u else q τ + (t₀ - τ) • v τ + (u - t₀) • W,
    fun u => if u < t₀ then v u else W, fun u hu => ?_, by simp [ht₀], by simp [ht₀]⟩
  rcases hu.2.eq_or_lt with rfl | hlt
  · refine ⟨v τ, u - τ, sub_pos.2 hτ, fun w hw => ?_, fun w hw => ?_, ?_⟩
    · obtain ⟨h1, h2⟩ := hfl w ⟨by linarith [hw.1], hw.2⟩
      simp only [hw.2, ite_true, lt_irrefl, ite_false, sub_self, zero_smul, add_zero]
      exact ⟨h1, by rw [h2]; module⟩
    · simp [not_lt.2 hw.1]
    · simpa using hW
  · refine comi_regularAt_congr (sub_pos.2 hlt) (hreg u ⟨hu.1, hlt⟩) fun w hw => ?_
    rw [add_sub_cancel] at hw
    simp [hw]

/-- The last flight into the singularity. -/
theorem comi_ends_nil {q v : ℝ → Conf ι ν} {t₀ τ : ℝ} (h0 : 0 ≤ τ) (hτ : τ < t₀)
    (hreg : ∀ u ∈ Ico 0 t₀, M.RegularAt q v u)
    (hno : ¬ ∃ q' v' : ℝ → Conf ι ν, (∀ u ∈ Icc 0 t₀, M.RegularAt q' v' u) ∧ q' 0 = q 0 ∧
      v' 0 = v 0)
    (hfree : ∀ u ∈ Ioo τ t₀, ¬ M.IsHit q u) :
    EndsSingular (M := M) (q τ) (v τ) (t₀ - τ) [] := by
  have hfl := comi_flight (fun u (hu : u ∈ Ico τ t₀) => hreg u ⟨h0.trans hu.1, hu.2⟩) hfree
  have hstr : ∀ u ∈ Ioo 0 (t₀ - τ), M.UStrict (q τ + u • v τ) := by
    intro u hu
    have h1 : τ + u ∈ Ioo τ t₀ := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h2 := (hfl (τ + u) ⟨h1.1.le, h1.2⟩).2
    rw [add_sub_cancel_left] at h2
    rw [← h2]
    exact comi_strict_of_not_hit (hreg _ ⟨h0.trans h1.1.le, h1.2⟩) (hfree _ h1)
  refine ⟨sub_pos.2 hτ, hstr, ?_⟩
  by_contra hs
  by_cases hex : ∃ c : M.Contact, c.Only (q τ + (t₀ - τ) • v τ) ∧
      inner ℝ (c.rel (q τ + (t₀ - τ) • v τ)) (c.e.relVel (v τ)) < 0
  · obtain ⟨c, h1, h2⟩ := hex
    exact hno (comi_extend h0 hτ hreg hfl (Or.inr ⟨c, h1, h2, rfl⟩))
  · refine hno (comi_extend h0 hτ hreg hfl (Or.inl ⟨rfl, fun c => ?_⟩))
    have hle : 2 * M.radius ≤ ‖c.rel (q τ + (t₀ - τ) • v τ)‖ := by
      have hcont : Continuous fun u : ℝ => ‖c.rel (q τ + u • v τ)‖ :=
        (c.continuous_rel.comp (by fun_prop)).norm
      have hlim : Tendsto (fun u : ℝ => ‖c.rel (q τ + u • v τ)‖) (𝓝[<] (t₀ - τ))
          (𝓝 ‖c.rel (q τ + (t₀ - τ) • v τ)‖) :=
        (hcont.tendsto (t₀ - τ)).mono_left nhdsWithin_le_nhds
      refine ge_of_tendsto hlim ?_
      filter_upwards [Ioo_mem_nhdsLT (sub_pos.2 hτ)] with u hu
      exact (hstr u hu c).le
    exact lt_of_le_of_ne hle fun h => hs ⟨⟨c, h.symm⟩, hex⟩

/-- A flight and a hit before the way into the singularity. -/
theorem comi_ends_cons {q v : ℝ → Conf ι ν} {a b : ℝ} (hab : a < b)
    (hreg : ∀ u ∈ Icc a b, M.RegularAt q v u) (hfree : ∀ u ∈ Ioo a b, ¬ M.IsHit q u)
    (hhit : M.IsHit q b) {s : ℝ} {l : List (M.Contact × ℝ)}
    (hE : EndsSingular (q b) (v b) s l) :
    ∃ c : M.Contact, EndsSingular (q a) (v a) (b - a) ((c, s) :: l) := by
  have hfl := comi_flight (fun u hu => hreg u ⟨hu.1, hu.2.le⟩) hfree
  obtain ⟨hqb, ⟨-, h1⟩ | ⟨c, h1, h2, h3⟩⟩ := comi_flight_end hab hreg hfree
  · exact absurd hhit (comi_not_hit_of_strict h1)
  refine ⟨c, sub_pos.2 hab, fun u hu => ?_, ?_, ?_, ?_⟩
  · have h4 : a + u ∈ Ioo a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h5 := (hfl (a + u) ⟨h4.1.le, h4.2⟩).2
    rw [add_sub_cancel_left] at h5
    rw [← h5]
    exact comi_strict_of_not_hit (hreg _ ⟨h4.1.le, h4.2.le⟩) (hfree _ h4)
  · rwa [← hqb]
  · rwa [← hqb]
  · rwa [← hqb, ← h3]

/-- After `σ`, where all flights are shorter than `e` and there are at most `n` hits, the orbit runs
into its singularity. -/
theorem comi_ends {q v : ℝ → Conf ι ν} {t₀ σ e : ℝ} (he : 0 < e) (hσ : 0 ≤ σ)
    (hreg : ∀ u ∈ Ico 0 t₀, M.RegularAt q v u)
    (hno : ¬ ∃ q' v' : ℝ → Conf ι ν, (∀ u ∈ Icc 0 t₀, M.RegularAt q' v' u) ∧ q' 0 = q 0 ∧
      v' 0 = v 0)
    (hlast : ∀ r ∈ Ioc σ t₀, ∃ h, M.IsHit q h ∧ r - e < h ∧ h < r) (n : ℕ) : ∀ τ ∈ Ico σ t₀,
    ¬ comi_Chain {t | M.IsHit q t} t₀ n τ → ∃ (s : ℝ) (l : List (M.Contact × ℝ)),
      EndsSingular (q τ) (v τ) s l ∧ l.length ≤ n ∧ totalTime s l = t₀ - τ ∧
        t₀ - τ ≤ (n + 1) * e := by
  have hnil : ∀ (n : ℕ), ∀ τ ∈ Ico σ t₀, (¬ ∃ h ∈ {t | M.IsHit q t}, τ < h ∧ h < t₀) →
      ∃ (s : ℝ) (l : List (M.Contact × ℝ)),
      EndsSingular (q τ) (v τ) s l ∧ l.length ≤ n ∧ totalTime s l = t₀ - τ ∧
        t₀ - τ ≤ (n + 1) * e := by
    intro n τ hτ hex
    refine ⟨t₀ - τ, [], comi_ends_nil (hσ.trans hτ.1) hτ.2 hreg hno
      (fun u hu hH => hex ⟨u, hH, hu.1, hu.2⟩), Nat.zero_le _, stab_totalTime_nil _, ?_⟩
    obtain ⟨h, h1, h2, h3⟩ := hlast t₀ ⟨hτ.1.trans_lt hτ.2, le_rfl⟩
    have h4 : h ≤ τ := by
      by_contra h5
      exact hex ⟨h, h1, not_le.1 h5, h3⟩
    have h5 : 0 ≤ (n : ℝ) * e := by positivity
    linarith
  have hN : comi_Next {t | M.IsHit q t} 0 t₀ := comi_next hreg
  induction n with
  | zero =>
    intro τ hτ hc
    refine hnil 0 τ hτ fun hex => hc ?_
    obtain ⟨τ', a1, a2, a3, a4⟩ := hN τ ⟨hσ.trans hτ.1, hτ.2⟩ hex
    exact comi_chain_zero a1 a2 a3 a4
  | succ n ih =>
    intro τ hτ hc
    by_cases hex : ∃ h ∈ {t | M.IsHit q t}, τ < h ∧ h < t₀
    · obtain ⟨τ', a1, a2, a3, a4⟩ := hN τ ⟨hσ.trans hτ.1, hτ.2⟩ hex
      obtain ⟨s, l, h1, h2, h3, h4⟩ := ih τ' ⟨hτ.1.trans a2.le, a3⟩ fun hc' =>
        hc (comi_chain_cons a1 a2 a3 a4 hc')
      obtain ⟨c, h5⟩ := comi_ends_cons a2
        (fun u hu => hreg u ⟨hσ.trans (hτ.1.trans hu.1), hu.2.trans_lt a3⟩) a4 a1 h1
      refine ⟨τ' - τ, (c, s) :: l, h5, by simpa using h2, ?_, ?_⟩
      · rw [totalTime_cons]
        simp only
        rw [h3]; ring
      · obtain ⟨h, h6, h7, h8⟩ := hlast τ' ⟨hτ.1.trans_lt a2, a3.le⟩
        have h9 : h ≤ τ := by
          by_contra h10
          exact a4 h ⟨not_le.1 h10, h8⟩ h6
        push_cast
        linarith
    · exact hnil (n + 1) τ hτ hex

/-- The end of the last flight of length at least `e`. -/
theorem comi_last_flight {q v : ℝ → Conf ι ν} {t₀ e : ℝ} (he : 0 < e) (het : e ≤ t₀)
    (hreg : ∀ u ∈ Ico 0 t₀, M.RegularAt q v u) (h0 : ∀ u ∈ Ioo 0 e, ¬ M.IsHit q u) :
    ∃ σ ∈ Icc e t₀, (∀ u ∈ Ioo (σ - e) σ, ¬ M.IsHit q u) ∧ (σ < t₀ → M.IsHit q σ) ∧
      ∀ r ∈ Ioc σ t₀, ∃ h, M.IsHit q h ∧ r - e < h ∧ h < r := by
  set R : Set ℝ := Icc e t₀ ∩ ⋂ h ∈ {t | M.IsHit q t}, {r | r ≤ h ∨ h + e ≤ r} with hR
  have hmem : ∀ r, r ∈ R ↔ r ∈ Icc e t₀ ∧ ∀ u ∈ Ioo (r - e) r, ¬ M.IsHit q u := by
    intro r
    simp only [hR, mem_inter_iff, mem_iInter, mem_ofPred_eq]
    refine and_congr_right fun _ => ⟨fun h u hu hH => ?_, fun h u hH => ?_⟩
    · rcases h u hH with h1 | h1
      · linarith [hu.2]
      · linarith [hu.1]
    · by_contra hcon
      push Not at hcon
      exact h u ⟨by linarith [hcon.2], hcon.1⟩ hH
  have hcl : IsClosed (⋂ h ∈ {t | M.IsHit q t}, {r : ℝ | r ≤ h ∨ h + e ≤ r}) :=
    isClosed_biInter fun h _ => (isClosed_le continuous_id continuous_const).union
      (isClosed_le continuous_const continuous_id)
  have hcomp : IsCompact R := isCompact_Icc.inter_right hcl
  have hne : R.Nonempty := ⟨e, (hmem e).2 ⟨⟨le_rfl, het⟩, by rwa [sub_self]⟩⟩
  obtain ⟨σ, hσ, hmax⟩ := hcomp.exists_isGreatest hne
  obtain ⟨h1, h2⟩ := (hmem σ).1 hσ
  refine ⟨σ, h1, h2, fun hlt => ?_, fun r hr => ?_⟩
  · by_contra hH
    obtain ⟨ε, hε, hεt, hfree⟩ := comi_right_free hlt fun u hu =>
      hreg u ⟨he.le.trans (h1.1.trans hu.1), hu.2⟩
    have h3 : σ + ε ∈ R := by
      refine (hmem _).2 ⟨⟨by linarith [h1.1], hεt⟩, fun u hu => ?_⟩
      rcases lt_trichotomy u σ with h4 | h4 | h4
      · exact h2 u ⟨by linarith [hu.1], h4⟩
      · rwa [h4]
      · exact hfree u ⟨h4, hu.2⟩
    linarith [hmax h3]
  · by_contra hcon
    push Not at hcon
    have h3 : r ∈ R := (hmem r).2 ⟨⟨h1.1.trans hr.1.le, hr.2⟩, fun u hu hH =>
      absurd hu.2 (not_lt.2 (hcon u hH hu.1))⟩
    exact absurd (hmax h3) (not_le.2 hr.1)

/-! ### Affine motions -/

/-- Two affine motions that are `η`-near at both ends of an interval of length `Δ` have velocities at
distance at most `2 η / Δ`. -/
theorem comi_affine {x x' V V' : Conf ι ν} {Δ η : ℝ} (hΔ : 0 < Δ) (h0 : M.massNorm (x - x') ≤ η)
    (h1 : M.massNorm (x + Δ • V - (x' + Δ • V')) ≤ η) : M.massNorm (V - V') ≤ 2 / Δ * η := by
  have hη : 0 ≤ η := (Real.sqrt_nonneg _).trans h0
  have hsq : ∀ {y : Conf ι ν}, M.massNorm y ≤ η → M.massInner y y ≤ η ^ 2 := fun h =>
    (Real.sqrt_le_left hη).1 h
  have h2 := stab_sub_le (M := M) (x + Δ • V - (x' + Δ • V')) (x - x')
  rw [show x + Δ • V - (x' + Δ • V') - (x - x') = Δ • (V - V') by module, mInner_smul_left,
    mInner_smul_right] at h2
  have h3 := hsq h0
  have h4 := hsq h1
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  have h5 : Δ ^ 2 * M.massInner (V - V') (V - V') ≤ (2 * η) ^ 2 := by nlinarith
  rw [show 2 / Δ * η = 2 * η / Δ by ring, div_pow, le_div_iff₀ (by positivity)]
  linarith

/-- The velocities of two orbits that fly freely during `[a, a + Δ]` and stay `η`-near. -/
theorem comi_near_velocity {q v q' v' : ℝ → Conf ι ν} {a Δ d η : ℝ} (hΔ : 0 < Δ) (hd : a + Δ < d)
    (hfl : ∀ u ∈ Ico a d, v u = v a ∧ q u = q a + (u - a) • v a)
    (hfl' : ∀ u ∈ Ico a d, v' u = v' a ∧ q' u = q' a + (u - a) • v' a)
    (h : ∀ u ∈ Icc a (a + Δ), M.massNorm (q u - q' u) ≤ η) :
    ∀ t ∈ Icc a (a + Δ), M.massNorm (v t - v' t) ≤ 2 / Δ * η := by
  intro t ht
  have ht' : t ∈ Ico a d := ⟨ht.1, ht.2.trans_lt hd⟩
  rw [(hfl t ht').1, (hfl' t ht').1]
  have h1 := h a ⟨le_rfl, by linarith⟩
  have h2 := h (a + Δ) ⟨by linarith, le_rfl⟩
  have h3 : a + Δ ∈ Ico a d := ⟨by linarith, hd⟩
  rw [(hfl _ h3).2, (hfl' _ h3).2, add_sub_cancel_left] at h2
  exact comi_affine hΔ h1 h2

/-- The hits of an orbit in an interval that is shorter than the bound. -/
theorem comi_few_hits {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) {b : ℝ}
    (hb : 0 < b) {q v : ℝ → Conf ι ν} {c d : ℝ} (hreg : ∀ u ∈ Ico 0 d, M.RegularAt q v u)
    (hv : v 0 ∈ M.velSpace) (h1 : b / 2 ≤ M.massNorm (v 0)) (h2 : M.massNorm (v 0) ≤ 2 * b)
    (hc : 0 ≤ c) (hcd : c < d) (he : d - c ≤ ε₀ / (2 * b)) :
    ∃ F : Finset ℝ, F.card ≤ N₀ ∧ ∀ h, M.IsHit q h → c < h → h < d → h ∈ F :=
  comi_finset (H := {t | M.IsHit q t}) (comi_next hreg) N₀ c ⟨hc, hcd⟩
    (comi_no_chain hε₀ hcoll hb hreg hv h1 h2 he hc fun t t' h3 h4 h5 _ _ => by linarith)

/-! ### The theorem -/

/-- A common free interval of fixed length: before the first singularity of `p` there is a time interval
of a fixed length during which three orbits that stay near each other all fly freely, `p` runs
into its singularity soon after, and the velocities are as near as the positions. The speeds are
between `b/2` and `2 b`. -/
theorem common_free_interval {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {s₀ b : ℝ} (hs₀ : 0 < s₀) (hb : 0 < b) :
    ∃ Δ > (0 : ℝ), ∃ ε₁ ∈ Ioo 0 s₀, ∃ N : ℕ, ∃ ℓ₀ > (0 : ℝ), ∃ ℓ₁ : ℝ, ∃ C > (0 : ℝ),
      ∀ (p x y : M.LState) (qp vp qx vx qy vy : ℝ → Conf ι ν) (t₀ η : ℝ),
        (∀ z ∈ ({p, x, y} : Set M.LState), b / 2 ≤ M.massNorm z.2.1 ∧ M.massNorm z.2.1 ≤ 2 * b ∧
          ∀ u ∈ Icc 0 s₀, M.UStrict (z.1 + u • z.2.1)) →
        s₀ < t₀ → M.Through (Ico 0 t₀) qp vp p → (¬ ∃ q v, M.Through (Icc 0 t₀) q v p) →
        M.Through (Icc 0 (t₀ - ε₁)) qx vx x → M.Through (Icc 0 (t₀ - ε₁)) qy vy y →
        (∀ t ∈ Icc 0 (t₀ - ε₁), M.massNorm (qp t - qy t) ≤ η ∧ M.massNorm (qx t - qy t) ≤ η) →
        ∃ a ≥ (0 : ℝ), a + Δ ≤ t₀ - ε₁ ∧ ∀ t ∈ Icc a (a + Δ),
          (∃ hV : vp t ∈ M.velSpace, ((qp t, ⟨vp t, hV⟩) : M.LState) ∈ M.singularSoon N ℓ₀ ℓ₁) ∧
          M.massNorm (vp t - vy t) ≤ C * η ∧ M.massNorm (vx t - vy t) ≤ C * η ∧
          M.UStrict (qx t) := by
  -- the constants
  obtain ⟨e, he, heε, hes⟩ : ∃ e > (0 : ℝ), e ≤ ε₀ / (2 * b) ∧ e ≤ s₀ :=
    ⟨min (ε₀ / (2 * b)) s₀, lt_min (by positivity) hs₀, min_le_left _ _, min_le_right _ _⟩
  have hm : (0 : ℝ) < 2 * N₀ + 1 := by positivity
  obtain ⟨w, hw, hwe⟩ : ∃ w > (0 : ℝ), (2 * N₀ + 1) * w = 3 * e / 4 :=
    ⟨3 * e / 4 / (2 * N₀ + 1), by positivity, by field_simp⟩
  refine ⟨w / 2, by positivity, e / 16, ⟨by positivity, by linarith⟩, N₀ + 1, e / 8 * (b / 2),
    by positivity, (N₀ + 2) * e * (2 * b), 2 / (w / 2), by positivity, ?_⟩
  rintro p x y qp vp qx vx qy vy t₀ η hz hst ⟨hp, hp0, hp0'⟩ hno ⟨hx, hx0, hx0'⟩ ⟨hy, hy0, hy0'⟩
    hnear
  obtain ⟨hpb, hpb', hpfree⟩ := hz p (by simp)
  obtain ⟨hxb, hxb', -⟩ := hz x (by simp)
  obtain ⟨hyb, hyb', -⟩ := hz y (by simp)
  have hpZ : vp 0 ∈ M.velSpace := by rw [hp0']; exact p.2.2
  have hxZ : vx 0 ∈ M.velSpace := by rw [hx0']; exact x.2.2
  have hyZ : vy 0 ∈ M.velSpace := by rw [hy0']; exact y.2.2
  rw [← hp0'] at hpb hpb'
  rw [← hx0'] at hxb hxb'
  rw [← hy0'] at hyb hyb'
  rw [← hp0, ← hp0'] at hpfree
  rw [regularOn_iff] at hp hx hy
  have hno' : ¬ ∃ q' v' : ℝ → Conf ι ν, (∀ u ∈ Icc 0 t₀, M.RegularAt q' v' u) ∧ q' 0 = qp 0 ∧
      v' 0 = vp 0 := by
    rintro ⟨q', v', h1, h2, h3⟩
    exact hno ⟨q', v', (regularOn_iff _ _ _).2 h1, h2.trans hp0, h3.trans hp0'⟩
  -- the last long flight
  have hfirst := comi_first_free hst.le hp hpfree
  obtain ⟨σ, hσ, hσfree, hσhit, hσlast⟩ := comi_last_flight he (hes.trans hst.le) hp
    fun u hu => hfirst u ⟨hu.1, hu.2.trans_le hes⟩
  have hσ0 : 0 < σ := he.trans_le hσ.1
  -- a common free part
  have hd : σ - e / 8 ≤ t₀ - e / 16 := by linarith [hσ.2]
  have hc0 : 0 ≤ σ - 7 * e / 8 := by linarith [hσ.1]
  have hcd : σ - 7 * e / 8 < σ - e / 8 := by linarith
  have hlen : σ - e / 8 - (σ - 7 * e / 8) ≤ ε₀ / (2 * b) := by linarith
  obtain ⟨Fx, hFx, hFx'⟩ := comi_few_hits hε₀ hcoll hb
    (fun u (hu : u ∈ Ico 0 (σ - e / 8)) => hx u ⟨hu.1, hu.2.le.trans hd⟩) hxZ hxb hxb' hc0 hcd hlen
  obtain ⟨Fy, hFy, hFy'⟩ := comi_few_hits hε₀ hcoll hb
    (fun u (hu : u ∈ Ico 0 (σ - e / 8)) => hy u ⟨hu.1, hu.2.le.trans hd⟩) hyZ hyb hyb' hc0 hcd hlen
  have hcard : (Fx ∪ Fy).card < 2 * N₀ + 1 := by
    have := Finset.card_union_le Fx Fy
    omega
  obtain ⟨k, hk, hkF⟩ := comi_free_part hcard (σ - 7 * e / 8) hw
  set c := σ - 7 * e / 8 + k * w with hc
  have hkw : 0 ≤ (k : ℝ) * w := by positivity
  have hkw' : ((k : ℝ) + 1) * w ≤ 3 * e / 4 := by
    rw [← hwe]
    refine mul_le_mul_of_nonneg_right ?_ hw.le
    exact_mod_cast hk
  have hcw : σ - 7 * e / 8 + (k + 1) * w = c + w := by rw [hc]; ring
  have hcσ : c + w ≤ σ - e / 8 := by rw [← hcw]; linarith
  have hc1 : σ - 7 * e / 8 ≤ c := by linarith
  rw [hcw] at hkF
  have hxfree : ∀ u ∈ Ioo c (c + w), ¬ M.IsHit qx u := fun u hu hH =>
    hkF u (Finset.mem_union_left _ (hFx' u hH (by linarith [hu.1]) (by linarith [hu.2]))) hu
  have hyfree : ∀ u ∈ Ioo c (c + w), ¬ M.IsHit qy u := fun u hu hH =>
    hkF u (Finset.mem_union_right _ (hFy' u hH (by linarith [hu.1]) (by linarith [hu.2]))) hu
  have hpfree' : ∀ u ∈ Ioo c (c + w), ¬ M.IsHit qp u := fun u hu =>
    hσfree u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hflp := comi_flight (a := c + w / 4) (d := c + w)
    (fun u hu => hp u ⟨by linarith [hu.1], by linarith [hu.2, hσ.2]⟩)
    fun u hu => hpfree' u ⟨by linarith [hu.1], hu.2⟩
  have hflx := comi_flight (a := c + w / 4) (d := c + w)
    (fun u hu => hx u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    fun u hu => hxfree u ⟨by linarith [hu.1], hu.2⟩
  have hfly := comi_flight (a := c + w / 4) (d := c + w)
    (fun u hu => hy u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    fun u hu => hyfree u ⟨by linarith [hu.1], hu.2⟩
  have hΔ : 0 < w / 2 := by positivity
  have hΔd : c + w / 4 + w / 2 < c + w := by linarith
  have hnear' : ∀ u ∈ Icc (c + w / 4) (c + w / 4 + w / 2), u ∈ Icc 0 (t₀ - e / 16) := fun u hu =>
    ⟨by linarith [hu.1], by linarith [hu.2]⟩
  refine ⟨c + w / 4, by linarith, by linarith, fun t ht => ?_⟩
  have htI : t ∈ Ioo c (c + w) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨?_, comi_near_velocity hΔ hΔd hflp hfly (fun u hu => (hnear u (hnear' u hu)).1) t ht,
    comi_near_velocity hΔ hΔd hflx hfly (fun u hu => (hnear u (hnear' u hu)).2) t ht,
    comi_strict_of_not_hit (hx t (hnear' t ht)) (hxfree t htI)⟩
  -- the state of `p` runs into its singularity soon
  have ht0 : 0 < t := by linarith [htI.1]
  have htσ : t < σ := by linarith [htI.2]
  have htt₀ : t < t₀ := htσ.trans_le hσ.2
  obtain ⟨hV, hspeed⟩ := comi_speed ht0 (fun u hu => hp u ⟨hu.1, hu.2.trans_lt htt₀⟩) hpZ
    (hpfree' t htI)
  have hstr : M.UStrict (qp t) := comi_strict_of_not_hit (hp t ⟨ht0.le, htt₀⟩) (hpfree' t htI)
  have hσt : ∀ u ∈ Ioo t σ, ¬ M.IsHit qp u := fun u hu =>
    hσfree u ⟨by linarith [hu.1, htI.1], hu.2⟩
  have hV0 : vp t ≠ 0 := by
    intro h
    rw [h, massNorm, mInner_zero_left, Real.sqrt_zero] at hspeed
    linarith
  obtain ⟨l, h1, h2, h3⟩ : ∃ l : List (M.Contact × ℝ), EndsSingular (qp t) (vp t) (σ - t) l ∧
      l.length ≤ N₀ + 1 ∧ totalTime (σ - t) l ≤ (N₀ + 2) * e := by
    have h4 : σ - t ≤ e := by linarith [htI.1]
    have h5 : 0 ≤ (N₀ : ℝ) * e := by positivity
    rcases hσ.2.eq_or_lt with h6 | h6
    · refine ⟨[], ?_, Nat.zero_le _, by rw [stab_totalTime_nil]; linarith⟩
      rw [h6]
      exact comi_ends_nil ht0.le htt₀ hp hno' (by rwa [← h6])
    · obtain ⟨s, l, h7, h8, h9, h10⟩ := comi_ends he hσ0.le hp hno' hσlast N₀ σ ⟨le_rfl, h6⟩
        (comi_no_chain hε₀ hcoll hb hp hpZ hpb hpb' heε hσ0.le fun r r' h11 h12 h13 _ h14 => by
          obtain ⟨h, h15, h16, h17⟩ := hσlast r' ⟨h11.trans h12, h13.le⟩
          by_contra h18
          exact h14 h ⟨by linarith, h17⟩ h15)
      obtain ⟨c', h11⟩ := comi_ends_cons htσ
        (fun u hu => hp u ⟨ht0.le.trans hu.1, hu.2.trans_lt h6⟩) hσt (hσhit h6) h7
      refine ⟨(c', s) :: l, h11, by simpa using h8, ?_⟩
      rw [totalTime_cons]
      simp only
      rw [h9]
      linarith
  refine ⟨hV, ⟨hstr, fun h => hV0 (congrArg Subtype.val h)⟩, σ - t, l, h1, h2, ?_, ?_⟩
  · simp only [hspeed]
    exact mul_le_mul (by linarith [htI.2]) hpb (by positivity) (by linarith)
  · simp only [hspeed]
    exact mul_le_mul h3 hpb' (Real.sqrt_nonneg _) (by positivity)

end Comi

alias common_free_interval := Comi.common_free_interval

end Model

end HardBallsBox
