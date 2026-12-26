-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.WallBase
public import HardBallsBox.Proofs.RateDisplacement

/-!
# Companions of an orbit near a wall

From a state `y` at a small height over a wall one finds a state on the wall whose orbit stays near
the orbit of `y`, or a state whose orbit stays near the orbit of `y` until its first singularity.
The states `x` over the wall with a regular orbit are taken together with a bound `S` for the
distance of the two orbits, and `φ x + (r / 2) S` is minimized over the compact closure of the set
of these pairs. When the orbit of the minimizer is singular, it is the second kind of companion.
When it is regular, the minimizer lies on the wall, since otherwise one could descend along the
vector that is given by the rate of `φ`.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

namespace Coma

/-! ### The mass norm -/

theorem coma_massNorm_eq (x : Conf ι ν) : M.massNorm x =
    ‖(WithLp.toLp 2 fun i => √(M.mass i) • x i : PiLp 2 fun _ : ι => EuclideanSpace ℝ (Fin ν))‖ := by
  rw [PiLp.norm_eq_of_L2, massNorm, massInner]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (M.mass_pos i).le,
    real_inner_self_eq_norm_sq]

/-- The triangle inequality of the mass norm. -/
theorem coma_massNorm_add (x y : Conf ι ν) :
    M.massNorm (x + y) ≤ M.massNorm x + M.massNorm y := by
  rw [coma_massNorm_eq, coma_massNorm_eq, coma_massNorm_eq]
  refine le_trans (le_of_eq ?_) (norm_add_le _ _)
  congr 1
  ext i s
  simp

theorem coma_massNorm_neg (x : Conf ι ν) : M.massNorm (-x) = M.massNorm x := by
  unfold massNorm; rw [stab_neg_left, stab_neg_right, neg_neg]

theorem coma_massNorm_zero : M.massNorm (0 : Conf ι ν) = 0 := by
  unfold massNorm; rw [mInner_zero_left, Real.sqrt_zero]

theorem coma_massNorm_nonneg (x : Conf ι ν) : 0 ≤ M.massNorm x := Real.sqrt_nonneg _

theorem coma_massNorm_sub_le (x y z : Conf ι ν) :
    M.massNorm (x - z) ≤ M.massNorm (x - y) + M.massNorm (y - z) := by
  have h := coma_massNorm_add (M := M) (x - y) (y - z)
  rwa [sub_add_sub_cancel] at h

variable (M) in
/-- The norm is bounded by a multiple of the mass norm. -/
theorem coma_norm_le : ∃ C > 0, ∀ x : Conf ι ν, ‖x‖ ≤ C * M.massNorm x := by
  obtain ⟨C, hC, h⟩ := stab_norm_sq_le M
  refine ⟨√C, Real.sqrt_pos.2 hC, fun x => ?_⟩
  unfold massNorm
  rw [← Real.sqrt_mul hC.le]
  exact Real.le_sqrt_of_sq_le (h x)

/-! ### Regular orbits and their first singular time -/

/-- Regularity at a time depends only on the trajectory near this time. -/
theorem coma_regularAt_congr {q v q' v' : ℝ → Conf ι ν} {τ a b : ℝ} (h : M.RegularAt q v τ)
    (ha : a < τ) (hb : τ < b) (heq : ∀ u ∈ Ioo a b, q' u = q u ∧ v' u = v u) :
    M.RegularAt q' v' τ := by
  obtain ⟨vm, ε, hε, hl, hr, h⟩ := h
  obtain ⟨h1, h2⟩ := heq τ ⟨ha, hb⟩
  refine ⟨vm, min ε (min (τ - a) (b - τ)),
    lt_min hε (lt_min (sub_pos.2 ha) (sub_pos.2 hb)), fun u hu => ?_, fun u hu => ?_, ?_⟩
  · have h3 := min_le_left ε (min (τ - a) (b - τ))
    have h4 := (min_le_right ε (min (τ - a) (b - τ))).trans (min_le_left _ _)
    obtain ⟨h5, h6⟩ := heq u ⟨by linarith [hu.1], hu.2.trans hb⟩
    rw [h5, h6, h1]
    exact hl u ⟨by linarith [hu.1], hu.2⟩
  · have h3 := min_le_left ε (min (τ - a) (b - τ))
    have h4 := (min_le_right ε (min (τ - a) (b - τ))).trans (min_le_right _ _)
    obtain ⟨h5, h6⟩ := heq u ⟨ha.trans_le hu.1, by linarith [hu.2]⟩
    rw [h5, h6, h1, h2]
    exact hr u ⟨hu.1, by linarith [hu.2]⟩
  · rw [h1, h2]; exact h

/-- A free flight. -/
theorem coma_free {x : M.LState} {s : ℝ} (h : ∀ u ∈ Icc 0 s, M.UStrict (x.1 + u • x.2.1)) :
    M.Through (Icc 0 s) (fun u => x.1 + u • x.2.1) (fun _ => x.2.1) x := by
  refine ⟨(regularOn_iff _ _ _).2 fun τ hτ => ?_, by simp, rfl⟩
  exact ⟨x.2.1, 1, one_pos, fun u _ => ⟨rfl, by module⟩, fun u _ => ⟨rfl, by module⟩,
    Or.inl ⟨rfl, h τ hτ⟩⟩

/-- Two regular orbits of one state agree. -/
theorem coma_unique {q v q' v' : ℝ → Conf ι ν} {x : M.LState} {t : ℝ}
    (h : M.Through (Icc 0 t) q v x) (h' : M.Through (Icc 0 t) q' v' x) :
    ∀ u ∈ Icc 0 t, q u = q' u ∧ v u = v' u :=
  stab_regular_unique ((regularOn_iff _ _ _).1 h.1) ((regularOn_iff _ _ _).1 h'.1)
    (h.2.1.trans h'.2.1.symm) (h.2.2.trans h'.2.2.symm)

theorem coma_through_mono {q v : ℝ → Conf ι ν} {x : M.LState} {I J : Set ℝ}
    (h : M.Through I q v x) (hJ : J ⊆ I) : M.Through J q v x :=
  ⟨fun τ hτ => h.1 τ (hJ hτ), h.2⟩

/-- Shortly after a regular time the orbit flies freely. -/
theorem coma_strict_after {q v : ℝ → Conf ι ν} {t : ℝ} (h : M.RegularAt q v t) :
    ∃ δ > (0 : ℝ), ∀ s ∈ Ioo 0 δ, M.UStrict (q t + s • v t) := by
  have key : ∀ E : Set M.Contact, (∀ c : M.Contact, c ∉ E → 2 * M.radius < ‖c.rel (q t)‖) →
      ∃ δ > (0 : ℝ), ∀ s ∈ Ioo 0 δ, ∀ c : M.Contact, c ∉ E →
        2 * M.radius < ‖c.rel (q t + s • v t)‖ := by
    intro E hE
    have hc : Continuous fun s : ℝ => q t + s • v t := by fun_prop
    have h1 : ∀ᶠ s : ℝ in 𝓝 0, q t + s • v t ∈ {q : Conf ι ν | ∀ c : M.Contact, c ∉ E →
        2 * M.radius < ‖c.rel q‖} := by
      refine hc.continuousAt.eventually ((isOpen_avoid E).mem_nhds ?_)
      simpa using hE
    obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨δ, hδ, fun s hs => h2 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos hs.1]
    exact hs.2
  obtain ⟨vm, ε, hε, -, -, ⟨h1, h2⟩ | ⟨c, h1, h2, h3⟩⟩ := h
  · obtain ⟨δ, hδ, h4⟩ := key ∅ fun c _ => h2 c
    exact ⟨δ, hδ, fun s hs c => h4 s hs c (notMem_empty c)⟩
  · obtain ⟨δ, hδ, h4⟩ := key {c} fun c' hc' => h1.2 c' hc'
    refine ⟨δ, hδ, fun s hs c' => ?_⟩
    by_cases hc : c' = c
    · subst hc
      have h5 : c'.rel (q t + s • v t) = c'.rel (q t) + s • c'.e.relVel (v t) := by
        unfold Contact.rel
        rw [map_add, map_smul]; module
      rw [h5]
      refine lt_norm_of_outgoing (by have := M.radius_pos; positivity) h1.1 ?_ hs.1
      rw [h3, c'.inner_rel_out _ _ h1.1]
      linarith
    · exact h4 s hs c' hc

/-- An orbit that is regular up to a time is regular a little longer. -/
theorem coma_extend {q v : ℝ → Conf ι ν} {x : M.LState} {t : ℝ} (ht : 0 ≤ t)
    (h : M.Through (Icc 0 t) q v x) : ∃ δ > (0 : ℝ), M.Through (Icc 0 (t + δ)) q v x := by
  have hreg := (regularOn_iff _ _ _).1 h.1
  obtain ⟨δ, hδ, h1⟩ := coma_strict_after (hreg t ⟨ht, le_rfl⟩)
  obtain ⟨vm, ε, hε, -, hr, -⟩ := hreg t ⟨ht, le_rfl⟩
  have hm : 0 < min ε δ := lt_min hε hδ
  refine ⟨min ε δ / 2, by positivity, (regularOn_iff _ _ _).2 fun τ hτ => ?_, h.2⟩
  rcases le_or_gt τ t with h2 | h2
  · exact hreg τ ⟨hτ.1, h2⟩
  have h3 : τ < t + ε := by linarith [hτ.2, min_le_left ε δ]
  have h4 : τ < t + δ := by linarith [hτ.2, min_le_right ε δ]
  obtain ⟨h5, h6⟩ := hr τ ⟨h2.le, h3⟩
  refine ⟨v t, min (τ - t) (t + ε - τ), lt_min (sub_pos.2 h2) (sub_pos.2 h3), fun u hu => ?_,
    fun u hu => ?_, Or.inl ⟨h5, ?_⟩⟩
  · obtain ⟨h7, h8⟩ := hr u ⟨by linarith [hu.1, min_le_left (τ - t) (t + ε - τ)], hu.2.trans h3⟩
    exact ⟨h7, by rw [h8, h6]; module⟩
  · obtain ⟨h7, h8⟩ := hr u ⟨h2.le.trans hu.1,
      by linarith [hu.2, min_le_right (τ - t) (t + ε - τ)]⟩
    exact ⟨by rw [h7, h5], by rw [h8, h6, h5]; module⟩
  · rw [h6]; exact h1 _ ⟨sub_pos.2 h2, by linarith⟩

/-- Regular orbits up to all times before `t₀` join to one orbit. -/
theorem coma_glue {x : M.LState} (hx : M.UStrict x.1) {t₀ : ℝ} (ht₀ : 0 < t₀)
    (h : ∀ t ∈ Ioo 0 t₀, ∃ q v, M.Through (Icc 0 t) q v x) :
    ∃ q v, M.Through (Ico 0 t₀) q v x := by
  choose! Q W hQ using h
  set q : ℝ → Conf ι ν := fun u => if u < 0 then x.1 + u • x.2.1 else Q ((u + t₀) / 2) u with hq
  set v : ℝ → Conf ι ν := fun u => if u < 0 then x.2.1 else W ((u + t₀) / 2) u with hv
  have hneg : ∀ u < 0, q u = x.1 + u • x.2.1 ∧ v u = x.2.1 := fun u hu => by simp [hq, hv, hu]
  have hpos : ∀ t ∈ Ioo 0 t₀, ∀ u ∈ Icc 0 t, q u = Q t u ∧ v u = W t u := by
    intro t ht u hu
    have h1 : u < t₀ := hu.2.trans_lt ht.2
    have h2 : (u + t₀) / 2 ∈ Ioo 0 t₀ := ⟨by linarith [hu.1], by linarith⟩
    have h3 : u ≤ (u + t₀) / 2 := by linarith
    simp only [hq, hv, not_lt.2 hu.1, ite_false]
    exact coma_unique (coma_through_mono (hQ _ h2) (Icc_subset_Icc_right h3))
      (coma_through_mono (hQ _ ht) (Icc_subset_Icc_right hu.2)) u ⟨hu.1, le_rfl⟩
  have h0 : t₀ / 2 ∈ Ioo 0 t₀ := ⟨by linarith, by linarith⟩
  obtain ⟨hq0, hv0⟩ := hpos _ h0 0 ⟨le_rfl, h0.1.le⟩
  rw [(hQ _ h0).2.1] at hq0
  rw [(hQ _ h0).2.2] at hv0
  refine ⟨q, v, (regularOn_iff _ _ _).2 fun τ hτ => ?_, hq0, hv0⟩
  have h1 : (τ + t₀) / 2 ∈ Ioo 0 t₀ := ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have h2 : τ < (τ + t₀) / 2 := by linarith [hτ.2]
  have h3 := (regularOn_iff _ _ _).1 (hQ _ h1).1 τ ⟨hτ.1, h2.le⟩
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · obtain ⟨vm, ε, hε, -, hr, -⟩ := h3
    refine ⟨x.2.1, min ε ((0 + t₀) / 2), lt_min hε h1.1, fun u hu => ?_, fun u hu => ?_,
      Or.inl ⟨hv0, by rwa [hq0]⟩⟩
    · obtain ⟨h4, h5⟩ := hneg u hu.2
      exact ⟨h5, by rw [h4, hq0, sub_zero]⟩
    · obtain ⟨h4, h5⟩ := hpos _ h1 u ⟨hu.1, by linarith [hu.2, min_le_right ε ((0 + t₀) / 2)]⟩
      obtain ⟨h6, h7⟩ := hr u ⟨hu.1, by linarith [hu.2, min_le_left ε ((0 + t₀) / 2)]⟩
      rw [(hQ _ h1).2.2] at h6 h7
      rw [(hQ _ h1).2.1] at h7
      exact ⟨by rw [h5, h6, hv0], by rw [h4, h7, hq0, hv0]⟩
  · exact coma_regularAt_congr h3 hτ0 h2 fun u hu => hpos _ h1 u ⟨hu.1.le, hu.2.le⟩

/-- A state that flies freely up to `s₀` and has no regular orbit up to `t₁` has a first singular
time between them. -/
theorem coma_first {x : M.LState} {s₀ t₁ : ℝ} (hs₀ : 0 < s₀) (hst : s₀ ≤ t₁)
    (hfree : ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1))
    (hno : ¬ ∃ q v, M.Through (Icc 0 t₁) q v x) :
    ∃ t₀ ∈ Ioc s₀ t₁, (∃ q v, M.Through (Ico 0 t₀) q v x) ∧
      ¬ ∃ q v, M.Through (Icc 0 t₀) q v x := by
  set A : Set ℝ := {t | t ∈ Icc s₀ t₁ ∧ ∃ q v, M.Through (Icc 0 t) q v x} with hA
  have hsA : s₀ ∈ A := ⟨⟨le_rfl, hst⟩, _, _, coma_free hfree⟩
  have hbdd : BddAbove A := ⟨t₁, fun t ht => ht.1.2⟩
  set t₀ := sSup A with ht₀
  have h1 : s₀ ≤ t₀ := le_csSup hbdd hsA
  have h2 : t₀ ≤ t₁ := csSup_le ⟨s₀, hsA⟩ fun t ht => ht.1.2
  have h3 : ¬ ∃ q v, M.Through (Icc 0 t₀) q v x := by
    rintro ⟨q, v, h⟩
    have h4 : t₀ < t₁ := lt_of_le_of_ne h2 fun h5 => hno ⟨q, v, h5 ▸ h⟩
    obtain ⟨δ, hδ, h5⟩ := coma_extend (hs₀.le.trans h1) h
    have h6 : t₀ < min t₁ (t₀ + δ) := lt_min h4 (by linarith)
    refine absurd (le_csSup hbdd ⟨⟨h1.trans h6.le, min_le_left _ _⟩, q, v, ?_⟩) (not_le.2 h6)
    exact coma_through_mono h5 (Icc_subset_Icc_right (min_le_right _ _))
  have h4 : s₀ < t₀ := lt_of_le_of_ne h1 fun h5 => h3 (h5 ▸ hsA.2)
  refine ⟨t₀, ⟨h4, h2⟩, coma_glue ?_ (hs₀.trans h4) fun t ht => ?_, h3⟩
  · simpa using hfree 0 ⟨le_rfl, hs₀.le⟩
  · obtain ⟨t', ⟨-, q, v, h⟩, htt⟩ := exists_lt_of_lt_csSup ⟨s₀, hsA⟩ ht.2
    exact ⟨q, v, coma_through_mono h (Icc_subset_Icc_right htt.le)⟩

/-! ### Limits of companions -/

/-- A bound for the distance to a given orbit passes to the limit of the initial states. -/
theorem coma_limit {p : M.LState} (hp : M.UStrict p.1) {t : ℝ} (ht : 0 < t)
    {qp vp q : ℝ → Conf ι ν} (h : M.Through (Icc 0 t) qp vp p) {S : ℝ} {P : Set (M.LState × ℝ)}
    (hP : ∀ z ∈ P, ∃ q' v', M.Through (Icc 0 t) q' v' z.1 ∧
      ∀ u ∈ Icc 0 t, M.massNorm (q' u - q u) ≤ z.2) (hz : (p, S) ∈ closure P) :
    ∀ u ∈ Icc 0 t, M.massNorm (qp u - q u) ≤ S := by
  intro u hu
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 : ∀ᶠ z : M.LState × ℝ in 𝓝 (p, S), ∃ q' v', M.Through (Icc 0 t) q' v' z.1 ∧
      ∀ u ∈ Icc 0 t, M.massNorm (q' u - qp u) ≤ ε / 2 :=
    (continuous_fst.tendsto (p, S)).eventually (orbit_continuity hp ht h (half_pos hε))
  have h2 : ∀ᶠ z : M.LState × ℝ in 𝓝 (p, S), z.2 < S + ε / 2 :=
    (continuous_snd.tendsto (p, S)).eventually (gt_mem_nhds (by simp only; linarith))
  obtain ⟨z, hzP, ⟨q₁, v₁, h3, h4⟩, h5⟩ :=
    ((mem_closure_iff_frequently.1 hz).and_eventually (h1.and h2)).exists
  obtain ⟨q₂, v₂, h6, h7⟩ := hP z hzP
  have h8 := (coma_unique h3 h6 u hu).1
  have h9 := coma_massNorm_sub_le (M := M) (qp u) (q₁ u) (q u)
  have h10 : M.massNorm (qp u - q₁ u) ≤ ε / 2 := by
    rw [← coma_massNorm_neg, neg_sub]; exact h4 u hu
  have h11 := h7 u hu
  rw [← h8] at h11
  linarith

/-- States whose positions are near at the times `0` and `s₀` of a free flight are near. -/
theorem coma_near (x₁ : M.LState) {ρ r s₀ : ℝ} (hρ : 0 < ρ) (hr : 0 < r) (hs₀ : 0 < s₀) :
    ∃ κ > (0 : ℝ), ∀ y ∈ Metric.ball x₁ κ, ∀ η < 2 * κ / r, ∀ x : M.LState,
      M.massNorm (x.1 - y.1) ≤ η →
      M.massNorm ((x.1 + s₀ • x.2.1) - (y.1 + s₀ • y.2.1)) ≤ η →
      x ∈ Metric.closedBall x₁ (ρ / 2) := by
  obtain ⟨C, hC, hCx⟩ := coma_norm_le M
  set K : ℝ := C * (1 + 2 / s₀) with hK
  have hK0 : 0 < K := by positivity
  have hden : 0 < 1 + 2 * K / r := by positivity
  refine ⟨ρ / 2 / (1 + 2 * K / r), by positivity, fun y hy η hη x h1 h2 => ?_⟩
  set κ := ρ / 2 / (1 + 2 * K / r) with hκ
  have hη0 : 0 ≤ η := (coma_massNorm_nonneg _).trans h1
  have h3 : ‖x.1 - y.1‖ ≤ C * η := (hCx _).trans (mul_le_mul_of_nonneg_left h1 hC.le)
  have h4 : ‖(x.1 + s₀ • x.2.1) - (y.1 + s₀ • y.2.1)‖ ≤ C * η :=
    (hCx _).trans (mul_le_mul_of_nonneg_left h2 hC.le)
  have h5 : s₀ * ‖x.2.1 - y.2.1‖ ≤ 2 * (C * η) := by
    have h6 : s₀ • (x.2.1 - y.2.1) =
        ((x.1 + s₀ • x.2.1) - (y.1 + s₀ • y.2.1)) - (x.1 - y.1) := by module
    have h7 := norm_sub_le ((x.1 + s₀ • x.2.1) - (y.1 + s₀ • y.2.1)) (x.1 - y.1)
    rw [← h6, norm_smul, Real.norm_of_nonneg hs₀.le] at h7
    linarith
  have h6 : ‖x.2.1 - y.2.1‖ ≤ 2 / s₀ * (C * η) := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hs₀]; linarith
  have hCη : 0 ≤ C * η := by positivity
  have h7 : dist x y ≤ K * η := by
    have h8 : K * η = C * η + 2 / s₀ * (C * η) := by rw [hK]; ring
    have h9 : 0 ≤ 2 / s₀ * (C * η) := by positivity
    rw [Prod.dist_eq, h8]
    refine max_le ?_ ?_
    · rw [dist_eq_norm]; linarith
    · rw [Subtype.dist_eq, dist_eq_norm]; linarith
  have h8 : κ * (1 + 2 * K / r) = ρ / 2 := div_mul_cancel₀ _ hden.ne'
  have h9 : K * η ≤ K * (2 * κ / r) := mul_le_mul_of_nonneg_left hη.le hK0.le
  have h10 : K * (2 * κ / r) + κ = κ * (1 + 2 * K / r) := by ring
  rw [Metric.mem_closedBall]
  linarith [dist_triangle x y x₁, Metric.mem_ball.1 hy]

/-- Along a flat vector with the rate `r` the function falls faster than `7 r / 8`. -/
theorem coma_descent {φ : M.LState → ℝ} {p ξ : M.LState} {r : ℝ} (hr : 0 < r)
    (hφ : DifferentiableAt ℝ φ p) (hξ : fderiv ℝ φ p ξ ≤ -r) :
    ∀ᶠ a : ℝ in 𝓝[>] 0, φ (p + a • ξ) < φ p - 7 / 8 * r * a := by
  have h1 : HasDerivAt (fun a : ℝ => p + a • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add p
  have h2 : HasFDerivAt φ (fderiv ℝ φ p) (p + (0 : ℝ) • ξ) := by
    rw [zero_smul, add_zero]; exact hφ.hasFDerivAt
  have h3 : HasDerivAt (fun a : ℝ => φ (p + a • ξ)) (fderiv ℝ φ p ξ) 0 :=
    h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 := (h3.hasDerivWithinAt (s := Ioi 0)).limsup_slope_le' (lt_irrefl (0 : ℝ))
    (show fderiv ℝ φ p ξ < -(7 / 8 * r) by linarith)
  filter_upwards [h4, self_mem_nhdsWithin] with a ha ha0
  have ha0 : 0 < a := ha0
  rw [slope_def_field, sub_zero, div_lt_iff₀ ha0] at ha
  simp only [zero_smul, add_zero] at ha
  linarith

/-! ### The two theorems -/

theorem coma_wall_mono {φ : M.LState → ℝ} {x₁ : M.LState} {ρ η t t' : ℝ} {q q' : ℝ → Conf ι ν}
    (h : WallCompanion φ x₁ ρ η t q) (ht : t' ≤ t) (hq : ∀ u ∈ Icc 0 t', q' u = q u) :
    WallCompanion φ x₁ ρ η t' q' := by
  obtain ⟨x, hx, h0, q₁, v₁, h1, h2⟩ := h
  refine ⟨x, hx, h0, q₁, v₁, coma_through_mono h1 (Icc_subset_Icc_right ht), fun u hu => ?_⟩
  rw [hq u hu]
  exact h2 u ⟨hu.1, hu.2.trans ht⟩

/-- The minimization, for horizons after the common free flight. -/
theorem coma_long {φ : M.LState → ℝ} {x₁ : M.LState} {ρ r s₀ κ : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hs₀ : 0 < s₀) (hφ : ContDiffOn ℝ 1 φ (Metric.ball x₁ ρ))
    (hfree : ∀ x ∈ Metric.ball x₁ ρ, ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1))
    (hrate : ∀ x ∈ Metric.ball x₁ ρ, 0 < φ x → HasRate φ r x)
    (hnear : ∀ y ∈ Metric.ball x₁ κ, ∀ η < 2 * κ / r, ∀ x : M.LState,
      M.massNorm (x.1 - y.1) ≤ η →
      M.massNorm ((x.1 + s₀ • x.2.1) - (y.1 + s₀ • y.2.1)) ≤ η →
      x ∈ Metric.closedBall x₁ (ρ / 2))
    {y : M.LState} (hy : y ∈ Metric.ball x₁ κ) (hy0 : 0 < φ y) (hyκ : φ y < κ) {t₁ : ℝ}
    (hst : s₀ ≤ t₁) {q v : ℝ → Conf ι ν} (hq : M.Through (Icc 0 t₁) q v y) :
    WallCompanion φ x₁ ρ (2 * φ y / r) t₁ q ∨
      ∃ t₀ ∈ Ioc s₀ t₁, SingularCompanion x₁ ρ (2 * φ y / r) t₀ q := by
  have ht₁ : 0 < t₁ := hs₀.trans_le hst
  have hκ : 0 < κ := hy0.trans hyκ
  have hη : 2 * φ y / r < 2 * κ / r := div_lt_div_of_pos_right (by linarith) hr
  have hsub : Metric.closedBall x₁ (ρ / 2) ⊆ Metric.ball x₁ ρ :=
    Metric.closedBall_subset_ball (by linarith)
  have hyb : y ∈ Metric.closedBall x₁ (ρ / 2) := by
    refine hnear y hy 0 (by positivity) y ?_ ?_ <;> rw [sub_self, coma_massNorm_zero]
  -- the position at the end of the common free flight
  have hpos : ∀ x ∈ Metric.ball x₁ ρ, ∀ q' v', M.Through (Icc 0 t₁) q' v' x →
      q' s₀ = x.1 + s₀ • x.2.1 := fun x hx q' v' h =>
    (coma_unique (coma_through_mono h (Icc_subset_Icc_right hst)) (coma_free (hfree x hx)) s₀
      ⟨hs₀.le, le_rfl⟩).1
  have hback : ∀ x ∈ Metric.ball x₁ ρ, ∀ q' v', M.Through (Icc 0 t₁) q' v' x → ∀ S ≤ 2 * φ y / r,
      (∀ t ∈ Icc 0 t₁, M.massNorm (q' t - q t) ≤ S) → x ∈ Metric.closedBall x₁ (ρ / 2) := by
    intro x hx q' v' h S hS h1
    refine hnear y hy S (hS.trans_lt hη) x ?_ ?_
    · rw [← h.2.1, ← hq.2.1]; exact h1 0 ⟨le_rfl, ht₁.le⟩
    · rw [← hpos x hx q' v' h, ← hpos y (hsub hyb) q v hq]; exact h1 s₀ ⟨hs₀.le, hst⟩
  -- the pairs of a state over the wall and a bound for the distance
  set P : Set (M.LState × ℝ) := {z | (z.1 ∈ Metric.closedBall x₁ (ρ / 2) ∧ 0 ≤ z.2) ∧ 0 ≤ φ z.1 ∧
    φ z.1 + r / 2 * z.2 ≤ φ y ∧ ∃ q' v', M.Through (Icc 0 t₁) q' v' z.1 ∧
      ∀ t ∈ Icc 0 t₁, M.massNorm (q' t - q t) ≤ z.2} with hP
  have hyP : (y, (0 : ℝ)) ∈ P := by
    refine ⟨⟨hyb, le_rfl⟩, hy0.le, by simp, q, v, hq, fun t _ => ?_⟩
    rw [sub_self, coma_massNorm_zero]
  have hbound : ∀ a S : ℝ, 0 ≤ a → a + r / 2 * S ≤ φ y → S ≤ 2 * φ y / r := by
    intro a S ha h
    rw [le_div_iff₀ hr]; linarith
  set K : Set (M.LState × ℝ) := Metric.closedBall x₁ (ρ / 2) ×ˢ Icc 0 (2 * φ y / r) with hK
  have hKc : IsCompact K := (isCompact_closedBall _ _).prod isCompact_Icc
  have hcont : ContinuousOn (fun z : M.LState × ℝ => φ z.1) K :=
    (hφ.continuousOn.mono hsub).comp continuousOn_fst fun z hz => hz.1
  have hcont' : ContinuousOn (fun z : M.LState × ℝ => φ z.1 + r / 2 * z.2) K := by
    refine hcont.add (Continuous.continuousOn ?_)
    fun_prop
  have hPK : closure P ⊆ {z ∈ K | 0 ≤ φ z.1} ∩ {z ∈ K | φ z.1 + r / 2 * z.2 ≤ φ y} := by
    refine closure_minimal (fun z hz => ?_)
      ((hKc.isClosed.isClosed_le continuousOn_const hcont).inter
        (hKc.isClosed.isClosed_le hcont' continuousOn_const))
    have hzK : z ∈ K := ⟨hz.1.1, hz.1.2, hbound _ _ hz.2.1 hz.2.2.1⟩
    exact ⟨⟨hzK, hz.2.1⟩, hzK, hz.2.2.1⟩
  have hcl : IsCompact (closure P) := hKc.of_isClosed_subset isClosed_closure
    fun z hz => (hPK hz).1.1
  obtain ⟨⟨p, S⟩, hpP, hmin⟩ := hcl.exists_isMinOn ⟨_, subset_closure hyP⟩
    (hcont'.mono fun z hz => (hPK hz).1.1)
  obtain ⟨⟨hpK, hp0⟩, -, hpy⟩ := hPK hpP
  simp only at hp0 hpy
  have hpb : p ∈ Metric.ball x₁ ρ := hsub hpK.1
  have hS0 : 0 ≤ S := hpK.2.1
  have hSη : S ≤ 2 * φ y / r := hpK.2.2
  have hps : M.UStrict p.1 := by simpa using hfree p hpb 0 ⟨le_rfl, hs₀.le⟩
  by_cases hreg : ∃ qp vp, M.Through (Icc 0 t₁) qp vp p
  · -- the orbit of the minimizer is regular
    left
    obtain ⟨qp, vp, hqp⟩ := hreg
    have hdist := coma_limit hps ht₁ hqp (fun z (hz : z ∈ P) => hz.2.2.2) hpP
    rcases hp0.eq_or_lt with h0 | h0
    · exact ⟨p, hpb, h0.symm, qp, vp, hqp, fun t ht => (hdist t ht).trans hSη⟩
    exfalso
    obtain ⟨ξ, hξ1, hξ2, hξ3⟩ := hrate p hpb h0 t₁ ht₁ qp vp hqp
    have hdiff : DifferentiableAt ℝ φ p :=
      (hφ.differentiableOn one_ne_zero).differentiableAt (Metric.isOpen_ball.mem_nhds hpb)
    have hline : Tendsto (fun a : ℝ => p + a • ξ) (𝓝[>] 0) (𝓝 p) := by
      have h1 : Continuous fun a : ℝ => p + a • ξ := by fun_prop
      have h2 := h1.tendsto 0
      rw [zero_smul, add_zero] at h2
      exact h2.mono_left nhdsWithin_le_nhds
    have h1 := displacement_bound hps ht₁ hqp hξ2 hξ3 (show (1 : ℝ) < 3 / 2 by norm_num)
    have h2 := coma_descent hr hdiff hξ1
    have h3 := hline.eventually (Metric.isOpen_ball.mem_nhds hpb)
    have h4 := (hdiff.continuousAt.tendsto.comp hline).eventually (lt_mem_nhds h0)
    obtain ⟨a, ⟨q', v', h5, h6⟩, h7, h8, h9, ha⟩ :=
      (h1.and (h2.and (h3.and (h4.and self_mem_nhdsWithin)))).exists
    have ha : 0 < a := ha
    have h9 : 0 < φ (p + a • ξ) := h9
    have hra : 0 < r * a := mul_pos hr ha
    have h10 : ∀ t ∈ Icc 0 t₁, M.massNorm (q' t - q t) ≤ S + 3 / 2 * a := fun t ht => by
      linarith [coma_massNorm_sub_le (M := M) (q' t) (qp t) (q t), h6 t ht, hdist t ht]
    have h11 : φ (p + a • ξ) + r / 2 * (S + 3 / 2 * a) < φ p + r / 2 * S := by linarith
    have h12 := hbound _ _ h9.le (h11.le.trans hpy)
    have h13 : (p + a • ξ, S + 3 / 2 * a) ∈ P :=
      ⟨⟨hback _ h8 q' v' h5 _ h12 h10, by positivity⟩, h9.le, h11.le.trans hpy, q', v', h5, h10⟩
    exact absurd (hmin (subset_closure h13)) (not_le.2 h11)
  · -- the orbit of the minimizer runs into a singularity
    right
    obtain ⟨t₀, ht₀, ⟨qp, vp, hqp⟩, hno⟩ := coma_first hs₀ hst (hfree p hpb) hreg
    refine ⟨t₀, ht₀, p, hpb, qp, vp, hqp, hno, fun t ht => ?_⟩
    obtain ⟨t', h1, h2⟩ := exists_between ht.2
    have ht' : 0 < t' := ht.1.trans_lt h1
    refine (coma_limit hps ht' (coma_through_mono hqp fun u hu => ⟨hu.1, hu.2.trans_lt h2⟩)
      (fun z (hz : z ∈ P) => ?_) hpP t ⟨ht.1, h1.le⟩).trans hSη
    obtain ⟨q', v', h3, h4⟩ := hz.2.2.2
    have h5 : Icc 0 t' ⊆ Icc 0 t₁ := Icc_subset_Icc_right (h2.le.trans ht₀.2)
    exact ⟨q', v', coma_through_mono h3 h5, fun u hu => h4 u (h5 hu)⟩

/-- The two alternatives with an explicit condition on the size of the neighbourhood. -/
theorem coma_alternative {φ : M.LState → ℝ} {x₁ : M.LState} {ρ r s₀ κ : ℝ} (hρ : 0 < ρ)
    (hr : 0 < r) (hs₀ : 0 < s₀) (hφ : ContDiffOn ℝ 1 φ (Metric.ball x₁ ρ))
    (hfree : ∀ x ∈ Metric.ball x₁ ρ, ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1))
    (hrate : ∀ x ∈ Metric.ball x₁ ρ, 0 < φ x → HasRate φ r x)
    (hnear : ∀ y ∈ Metric.ball x₁ κ, ∀ η < 2 * κ / r, ∀ x : M.LState,
      M.massNorm (x.1 - y.1) ≤ η →
      M.massNorm ((x.1 + s₀ • x.2.1) - (y.1 + s₀ • y.2.1)) ≤ η →
      x ∈ Metric.closedBall x₁ (ρ / 2))
    {y : M.LState} (hy : y ∈ Metric.ball x₁ κ) (hy0 : 0 < φ y) (hyκ : φ y < κ) {t₁ : ℝ}
    {q v : ℝ → Conf ι ν} (hq : M.Through (Icc 0 t₁) q v y) :
    WallCompanion φ x₁ ρ (2 * φ y / r) t₁ q ∨
      ∃ t₀ ∈ Ioc s₀ t₁, SingularCompanion x₁ ρ (2 * φ y / r) t₀ q := by
  rcases le_or_gt s₀ t₁ with hst | hst
  · exact coma_long hρ hr hs₀ hφ hfree hrate hnear hy hy0 hyκ hst hq
  have hκ : 0 < κ := hy0.trans hyκ
  have hyb : y ∈ Metric.ball x₁ ρ := by
    refine Metric.closedBall_subset_ball (by linarith) (hnear y hy 0 (by positivity) y ?_ ?_) <;>
      rw [sub_self, coma_massNorm_zero]
  have h1 := coma_free (hfree y hyb)
  rcases coma_long hρ hr hs₀ hφ hfree hrate hnear hy hy0 hyκ le_rfl h1 with h2 | ⟨t₀, ht₀, -⟩
  · exact Or.inl (coma_wall_mono h2 hst.le fun u hu =>
      (coma_unique hq (coma_through_mono h1 (Icc_subset_Icc_right hst.le)) u hu).1)
  · exact absurd ht₀.1 (not_lt.2 ht₀.2)

/-- The replacement of the short transverse curves: from a state at a small height over the wall one
finds a companion on the wall that stays near for all times up to the horizon, or a companion with
its first singularity before the horizon. -/
theorem wall_or_singular {φ : M.LState → ℝ} {x₁ : M.LState} {ρ r s₀ : ℝ} (hρ : 0 < ρ) (hr : 0 < r)
    (hs₀ : 0 < s₀) (hφ : ContDiffOn ℝ 1 φ (Metric.ball x₁ ρ))
    (hfree : ∀ x ∈ Metric.ball x₁ ρ, ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1))
    (hrate : ∀ x ∈ Metric.ball x₁ ρ, 0 < φ x → HasRate φ r x) :
    ∃ κ > (0 : ℝ), ∀ y ∈ Metric.ball x₁ κ, 0 < φ y → φ y < κ → ∀ t₁ > (0 : ℝ), ∀ q v,
      M.Through (Icc 0 t₁) q v y → WallCompanion φ x₁ ρ (2 * φ y / r) t₁ q ∨
        ∃ t₀ ∈ Ioc s₀ t₁, SingularCompanion x₁ ρ (2 * φ y / r) t₀ q := by
  obtain ⟨κ, hκ, hnear⟩ := coma_near x₁ hρ hr hs₀
  exact ⟨κ, hκ, fun y hy hy0 hyκ t₁ _ q v hq =>
    coma_alternative hρ hr hs₀ hφ hfree hrate hnear hy hy0 hyκ hq⟩

/-- The choice of the horizon: when there is no companion on the wall up to the time `t₁`, there are
both a companion with a first singularity at a time `t₀ ≤ t₁` and one on the wall up to a time
shortly before. -/
theorem singular_and_wall {φ : M.LState → ℝ} {x₁ : M.LState} {ρ r s₀ : ℝ} (hρ : 0 < ρ)
    (hr : 0 < r) (hs₀ : 0 < s₀) (hφ : ContDiffOn ℝ 1 φ (Metric.ball x₁ ρ))
    (hfree : ∀ x ∈ Metric.ball x₁ ρ, ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1))
    (hrate : ∀ x ∈ Metric.ball x₁ ρ, 0 < φ x → HasRate φ r x) :
    ∃ κ > (0 : ℝ), ∀ y ∈ Metric.ball x₁ κ, 0 < φ y → φ y < κ → ∀ t₁ > (0 : ℝ), ∀ q v,
      M.Through (Icc 0 t₁) q v y → WallCompanion φ x₁ ρ (2 * φ y / r) t₁ q ∨
        ∀ ε₁ ∈ Ioo 0 s₀, ∃ t₀ ∈ Ioc s₀ t₁, SingularCompanion x₁ ρ (2 * φ y / r) t₀ q ∧
          WallCompanion φ x₁ ρ (2 * φ y / r) (t₀ - ε₁) q := by
  obtain ⟨κ, hκ, hall⟩ := wall_or_singular hρ hr hs₀ hφ hfree hrate
  refine ⟨κ, hκ, fun y hy hy0 hyκ t₁ ht₁ q v hq => ?_⟩
  by_cases hw : WallCompanion φ x₁ ρ (2 * φ y / r) t₁ q
  · exact Or.inl hw
  refine Or.inr fun ε₁ hε₁ => ?_
  have hthr : ∀ t ≤ t₁, M.Through (Icc 0 t) q v y := fun t ht =>
    coma_through_mono hq (Icc_subset_Icc_right ht)
  have hst : s₀ < t₁ := by
    rcases hall y hy hy0 hyκ t₁ ht₁ q v hq with h | ⟨t₀, h, -⟩
    · exact absurd h hw
    · exact h.1.trans_le h.2
  set A : Set ℝ := {t | t ∈ Ioc 0 t₁ ∧ WallCompanion φ x₁ ρ (2 * φ y / r) t q} with hA
  have hsA : s₀ ∈ A := by
    refine ⟨⟨hs₀, hst.le⟩, ?_⟩
    rcases hall y hy hy0 hyκ s₀ hs₀ q v (hthr s₀ hst.le) with h | ⟨t₀, h, -⟩
    · exact h
    · exact absurd h.1 (not_lt.2 h.2)
  have hbdd : BddAbove A := ⟨t₁, fun t ht => ht.1.2⟩
  have h1 : s₀ ≤ sSup A := le_csSup hbdd hsA
  have h2 : sSup A ≤ t₁ := csSup_le ⟨s₀, hsA⟩ fun t ht => ht.1.2
  -- a horizon without a companion on the wall, shortly after the supremum
  obtain ⟨t₂, h3, h4, h5, h6⟩ : ∃ t₂, 0 < t₂ ∧ t₂ ≤ t₁ ∧ t₂ < sSup A + ε₁ ∧
      ¬ WallCompanion φ x₁ ρ (2 * φ y / r) t₂ q := by
    rcases h2.eq_or_lt with h | h
    · exact ⟨t₁, ht₁, le_rfl, by linarith [hε₁.1], hw⟩
    · obtain ⟨t₂, h3, h4⟩ := exists_between (lt_min h (lt_add_of_pos_right (sSup A) hε₁.1))
      have h5 : 0 < t₂ := (hs₀.trans_le h1).trans h3
      have h6 : t₂ ≤ t₁ := h4.le.trans (min_le_left _ _)
      exact ⟨t₂, h5, h6, h4.trans_le (min_le_right _ _), fun h7 =>
        absurd (le_csSup hbdd ⟨⟨h5, h6⟩, h7⟩) (not_le.2 h3)⟩
  rcases hall y hy hy0 hyκ t₂ h3 q v (hthr t₂ h4) with h | ⟨t₀, ht₀, h7⟩
  · exact absurd h h6
  obtain ⟨t, htA, ht⟩ := exists_lt_of_lt_csSup ⟨s₀, hsA⟩
    (show t₀ - ε₁ < sSup A by linarith [ht₀.2])
  exact ⟨t₀, ⟨ht₀.1, ht₀.2.trans h4⟩, h7, coma_wall_mono htA.2 ht.le fun u _ => rfl⟩

end Coma

alias wall_or_singular := Coma.wall_or_singular
alias singular_and_wall := Coma.singular_and_wall

end Model

end HardBallsBox
