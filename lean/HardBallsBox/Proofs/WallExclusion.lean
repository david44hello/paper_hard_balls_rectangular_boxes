-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.WallBase
public import HardBallsBox.Proofs.WallTube
public import HardBallsBox.Proofs.Components
public import HardBallsBox.Proofs.WallReturn

/-!
# Theorem 7.3: a wall with a negative quadratic form does not exist

The return to a thin layer over the wall is used twice. The first return, for the given wall, carries a
point of the wall along a very long regular segment back to the wall. The transported wall there
has a conormal with a very large rate `-Q(n)/‖w‖`. The second return, for the transported wall, gives an
orbit in a layer of height `δ` together with a companion on the wall at a distance which is a small
multiple of `δ`. Along the first segment both are carried back to the original wall. There the function
of the wall is Lipschitz with a fixed constant, is larger than `δ / 2` at the first state and vanishes at
the second, which is impossible.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Excl

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Regular trajectories that agree at one time -/

/-- Two trajectories that are regular at `t` agree at `t` if and only if they agree at the times
near `t`. -/
theorem excl_agree_nhds {q v q' v' : ℝ → Conf ι ν} {t : ℝ} (h : M.RegularAt q v t)
    (h' : M.RegularAt q' v' t) :
    ∀ᶠ u in 𝓝 t, ((q t = q' t ∧ v t = v' t) ↔ (q u = q' u ∧ v u = v' u)) := by
  obtain ⟨vm, ε, hε, hl, hr, hc⟩ := h
  obtain ⟨vm', ε', hε', hl', hr', hc'⟩ := h'
  have hboth : q t = q' t → (v t = v' t ↔ vm = vm') := by
    intro h1
    rcases hc with ⟨h3, h4⟩ | ⟨c, h3, h4, h5⟩
    · rcases hc' with ⟨h3', h4'⟩ | ⟨c', h3', -, -⟩
      · rw [h3, h3']
      · rw [h1] at h4
        exact absurd h3'.1 (h4 c').ne'
    · rcases hc' with ⟨h3', h4'⟩ | ⟨c', h3', h4', h5'⟩
      · rw [← h1] at h4'
        exact absurd h3.1 (h4' c).ne'
      · have hcc : c' = c := by
          by_contra hne
          have h6 := h3.2 c' hne
          rw [h1] at h6
          exact absurd h3'.1 h6.ne'
        subst hcc
        rw [h5, h5', ← h1]
        constructor
        · intro h6
          rw [← out_out c' (q t) vm h3.1, h6, out_out c' (q t) vm' h3.1]
        · intro h6
          rw [h6]
  filter_upwards [Ioo_mem_nhds (sub_lt_self t hε) (lt_add_of_pos_right t hε),
    Ioo_mem_nhds (sub_lt_self t hε') (lt_add_of_pos_right t hε')] with u hu hu'
  rcases lt_or_ge u t with hut | hut
  · obtain ⟨g1, g2⟩ := hl u ⟨hu.1, hut⟩
    obtain ⟨g1', g2'⟩ := hl' u ⟨hu'.1, hut⟩
    constructor
    · rintro ⟨h1, h2⟩
      have h3 := (hboth h1).1 h2
      exact ⟨by rw [g2, g2', h1, h3], by rw [g1, g1', h3]⟩
    · rintro ⟨h1, h2⟩
      have h3 : vm = vm' := by rw [← g1, ← g1', h2]
      have h4 : q t = q' t := by
        rw [g2, g2', h3] at h1
        exact add_right_cancel h1
      exact ⟨h4, (hboth h4).2 h3⟩
  · obtain ⟨g1, g2⟩ := hr u ⟨hut, hu.2⟩
    obtain ⟨g1', g2'⟩ := hr' u ⟨hut, hu'.2⟩
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨by rw [g2, g2', h1, h2], by rw [g1, g1', h2]⟩
    · rintro ⟨h1, h2⟩
      have h3 : v t = v' t := by rw [← g1, ← g1', h2]
      refine ⟨?_, h3⟩
      rw [g2, g2', h3] at h1
      exact add_right_cancel h1

/-- Uniqueness in both directions of time: two trajectories that are regular over an interval and agree
at one time of it agree at all of them. -/
theorem excl_agree {I : Set ℝ} (hI : IsPreconnected I) {q v q' v' : ℝ → Conf ι ν}
    (h : ∀ t ∈ I, M.RegularAt q v t) (h' : ∀ t ∈ I, M.RegularAt q' v' t) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) (hq : q a = q' a) (hv : v a = v' a) : q b = q' b ∧ v b = v' b :=
  (hI.induction₂ (fun x y => (q x = q' x ∧ v x = v' x) ↔ (q y = q' y ∧ v y = v' y))
    (fun t ht => eventually_nhdsWithin_of_eventually_nhds (excl_agree_nhds (h t ht) (h' t ht)))
    (fun _ _ _ _ _ _ => Iff.trans) (fun _ _ _ _ => Iff.symm) ha hb).1 ⟨hq, hv⟩

/-- A free flight is a regular trajectory. -/
theorem excl_regular_line {p V : Conf ι ν} {a t : ℝ} (h : M.UStrict (p + (t - a) • V)) :
    M.RegularAt (fun u => p + (u - a) • V) (fun _ => V) t :=
  ⟨V, 1, one_pos, fun u _ => ⟨rfl, by module⟩, fun u _ => ⟨rfl, by module⟩, Or.inl ⟨rfl, h⟩⟩

/-- A regular trajectory that touches nothing over an interval flies freely there. -/
theorem excl_free {q v : ℝ → Conf ι ν} {I : Set ℝ} (hI : IsPreconnected I)
    (h : ∀ t ∈ I, M.RegularAt q v t) (hs : ∀ t ∈ I, M.UStrict (q t)) {t b : ℝ} (ht : t ∈ I)
    (hb : b ∈ I) : v t = v b ∧ q t = q b + (t - b) • v b := by
  refine hI.induction₂ (fun x y => v x = v y ∧ q x = q y + (x - y) • v y) (fun x hx => ?_)
    (fun x y z _ _ _ h1 h2 => ?_) (fun x y _ _ h1 => ?_) ht hb
  · refine eventually_nhdsWithin_of_eventually_nhds ?_
    obtain ⟨vm, ε, hε, hl, hr, hc⟩ := h x hx
    have hvm : v x = vm := by
      rcases hc with h1 | ⟨c, h1, -⟩
      · exact h1.1
      · exact absurd h1.1 (hs x hx c).ne'
    filter_upwards [Ioo_mem_nhds (sub_lt_self x hε) (lt_add_of_pos_right x hε)] with u hu
    have h1 : v u = v x ∧ q u = q x + (u - x) • v x := by
      rcases lt_or_ge u x with hux | hux
      · rw [hvm]; exact hl u ⟨hu.1, hux⟩
      · exact hr u ⟨hux, hu.2⟩
    refine ⟨h1.1.symm, ?_⟩
    rw [h1.1, h1.2]
    module
  · refine ⟨h1.1.trans h2.1, ?_⟩
    rw [h1.2, h1.1.symm.trans (h1.1.trans h2.1), h2.2]
    module
  · refine ⟨h1.1.symm, ?_⟩
    rw [h1.2, h1.1]
    module

/-! ### Norms -/

/-- The mass norm controls the norm of a configuration. -/
theorem excl_norm (M : Model ι ν) : ∃ C > 0, ∀ x : Conf ι ν, ‖x‖ ≤ C * M.massNorm x := by
  obtain ⟨C, hC, hCx⟩ := stab_norm_sq_le M
  refine ⟨√C, Real.sqrt_pos.2 hC, fun x => ?_⟩
  rw [massNorm, ← Real.sqrt_mul hC.le]
  exact Real.le_sqrt_of_sq_le (hCx x)

theorem excl_dist {x y : M.LState} {a b : ℝ} (h1 : ‖x.1 - y.1‖ ≤ a) (h2 : ‖x.2.1 - y.2.1‖ ≤ b)
    (ha : 0 ≤ a) (hb : 0 ≤ b) : dist x y ≤ a + b := by
  rw [Prod.dist_eq, dist_eq_norm, dist_eq_norm]
  refine max_le (h1.trans (by linarith)) (le_trans ?_ (h2.trans (by linarith)))
  exact le_of_eq rfl

/-! ### States near a given one -/

/-- Near an interior state all states fly freely for a fixed short time in both directions, even after
a small change of the position. -/
theorem excl_free_ball {x₁ : M.LState} (hx : M.UStrict x₁.1) :
    ∃ s₀ > (0 : ℝ), ∃ η₀ > (0 : ℝ), ∀ y ∈ Metric.ball x₁ η₀, ∀ u : ℝ, |u| ≤ s₀ → ∀ p : Conf ι ν,
      ‖p - (y.1 + u • y.2.1)‖ < η₀ → M.UStrict p := by
  have hc : Continuous fun a : M.LState × ℝ × Conf ι ν => a.1.1 + a.2.1 • a.1.2.1 + a.2.2 := by
    fun_prop
  have h1 : ∀ᶠ a in 𝓝 ((x₁, (0 : ℝ), (0 : Conf ι ν)) : M.LState × ℝ × Conf ι ν),
      M.UStrict (a.1.1 + a.2.1 • a.1.2.1 + a.2.2) := by
    refine hc.continuousAt.eventually_mem (Comp.comp_isOpen_strict.mem_nhds ?_)
    simpa using hx
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  refine ⟨η / 2, by positivity, η, hη, fun y hy u hu p hp => ?_⟩
  have h3 := h2 (y, u, p - (y.1 + u • y.2.1)) (by
    rw [Metric.mem_ball, Prod.dist_eq, Prod.dist_eq]
    refine max_lt hy (max_lt ?_ ?_)
    · simp only [dist_zero_right, Real.norm_eq_abs]
      linarith
    · simpa only [dist_zero_right] using hp)
  simpa using h3

/-- If the positions of two regular orbits stay within the distance `η` during a time interval of length
`s₀` before `a`, and the first one is at the time `a`, up to a translation, in a state `y` near
`x₁`, then both fly freely during this interval, and their states at the time `a` are near each
other. -/
theorem excl_state_near {x₁ : M.LState} {s₀ η₀ : ℝ} (hs₀ : 0 < s₀)
    (hF : ∀ y ∈ Metric.ball x₁ η₀, ∀ u : ℝ, |u| ≤ s₀ → ∀ p : Conf ι ν,
      ‖p - (y.1 + u • y.2.1)‖ < η₀ → M.UStrict p)
    {q v q' v' : ℝ → Conf ι ν} {a : ℝ} (h : ∀ t ∈ Icc (a - s₀) a, M.RegularAt q v t)
    (h' : ∀ t ∈ Icc (a - s₀) a, M.RegularAt q' v' t) {k : Conf ι ν} (hk : k ∈ M.utranslations)
    {y : M.LState} (hy : y ∈ Metric.ball x₁ η₀) (hy1 : y.1 = q a + k) (hy2 : y.2.1 = v a) {η : ℝ}
    (hη : η < η₀) (hd : ∀ t ∈ Icc (a - s₀) a, ‖q' t - q t‖ ≤ η) :
    M.UStrict (q' a) ∧ ‖q' a + k - y.1‖ ≤ η ∧ ‖v' a - y.2.1‖ ≤ 2 * η / s₀ := by
  have ha : a ∈ Icc (a - s₀) a := ⟨by linarith, le_rfl⟩
  have ha' : a - s₀ ∈ Icc (a - s₀) a := ⟨le_rfl, by linarith⟩
  have hη0 : 0 < η₀ := ((norm_nonneg _).trans (hd a ha)).trans_lt hη
  have habs : ∀ t ∈ Icc (a - s₀) a, |t - a| ≤ s₀ := fun t ht => by
    rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
  have hline : ∀ t ∈ Icc (a - s₀) a, q t + k = y.1 + (t - a) • y.2.1 := by
    intro t ht
    refine (excl_agree isPreconnected_Icc (q := fun u => q u + k) (v := v)
      (q' := fun u => y.1 + (u - a) • y.2.1) (v' := fun _ => y.2.1)
      (fun u hu => Letr.letr_regularAt_translation hk (h u hu))
      (fun u hu => excl_regular_line (hF y hy _ (habs u hu) _ (by simpa using hη0))) ha ht ?_
      hy2.symm).1
    simp [hy1]
  have hdiff : ∀ t ∈ Icc (a - s₀) a, q' t + k - (y.1 + (t - a) • y.2.1) = q' t - q t := by
    intro t ht
    rw [← hline t ht]; abel
  have hst : ∀ t ∈ Icc (a - s₀) a, M.UStrict (q' t + k) := by
    intro t ht
    refine hF y hy _ (habs t ht) _ ?_
    rw [hdiff t ht]
    exact (hd t ht).trans_lt hη
  have hfr := (excl_free isPreconnected_Icc (q := fun u => q' u + k)
    (fun u hu => Letr.letr_regularAt_translation hk (h' u hu)) hst ha' ha).2
  refine ⟨?_, ?_, ?_⟩
  · have h1 := Letr.letr_ustrict_translation (neg_mem hk) (hst a ha)
    simpa using h1
  · rw [hy1, add_sub_add_right_eq_sub]
    exact hd a ha
  · have h1 := hdiff a ha
    have h2 := hdiff _ ha'
    have h3 : s₀ • (v' a - y.2.1) = (q' a - q a) - (q' (a - s₀) - q (a - s₀)) := by
      rw [← h1, ← h2, hfr]
      module
    rw [le_div_iff₀ hs₀]
    calc ‖v' a - y.2.1‖ * s₀ = ‖s₀ • (v' a - y.2.1)‖ := by
          rw [norm_smul, Real.norm_of_nonneg hs₀.le, mul_comm]
      _ ≤ ‖q' a - q a‖ + ‖q' (a - s₀) - q (a - s₀)‖ := by rw [h3]; exact norm_sub_le _ _
      _ ≤ 2 * η := by linarith [hd a ha, hd _ ha']

/-! ### Conormals and rates -/

theorem excl_conormal_pos {n : Conf ι ν × Conf ι ν} (hn : n ≠ 0) :
    0 < M.massInner n.1 n.1 + M.massInner n.2 n.2 := by
  have h1 := mInner_self_nonneg (M := M) n.1
  have h2 := mInner_self_nonneg (M := M) n.2
  refine lt_of_le_of_ne (add_nonneg h1 h2) fun h => hn ?_
  exact Prod.ext (mInner_self_eq_zero.1 (by linarith)) (mInner_self_eq_zero.1 (by linarith))

/-- The conormals of a wall are bounded away from zero near a point of the wall. -/
theorem excl_conormal_lower {T : ℝ → M.UPhase → M.UPhase} {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {x₁ : M.LState} (hx : x₁ ∈ W)
    (h0 : φ x₁ = 0) : ∃ ν₀ > (0 : ℝ), ∀ᶠ x in 𝓝 x₁, x ∈ W → φ x = 0 →
      ν₀ ≤ M.massInner (n x).1 (n x).1 + M.massInner (n x).2 (n x).2 := by
  obtain ⟨hn0, hz, hwv, -, -, hd⟩ := hw.conormal x₁ hx h0
  have hN := excl_conormal_pos (M := M) hn0
  set N := M.massInner (n x₁).1 (n x₁).1 + M.massInner (n x₁).2 (n x₁).2 with hNdef
  let ξ : M.LState := ((n x₁).1, ⟨(n x₁).2, hwv⟩)
  have hC1 : ContDiffAt ℝ 1 φ x₁ :=
    ((hw.smooth.contDiffAt (hw.isOpen.mem_nhds hx)).of_le (by exact_mod_cast le_top))
  have hcont : ContinuousAt (fun x => fderiv ℝ φ x ξ) x₁ :=
    (hC1.continuousAt_fderiv one_ne_zero).clm_apply continuousAt_const
  have hval : fderiv ℝ φ x₁ ξ = N := hd ξ
  have h1 : ∀ᶠ x in 𝓝 x₁, N / 2 < fderiv ℝ φ x ξ := by
    refine hcont.eventually_const_lt ?_
    change N / 2 < fderiv ℝ φ x₁ ξ
    rw [hval]; linarith
  refine ⟨N / 4, by positivity, ?_⟩
  filter_upwards [h1] with x h2 hxW hx0
  rw [(hw.conormal x hxW hx0).2.2.2.2.2 ξ] at h2
  have key : ∀ a b : Conf ι ν, 4 * M.massInner a b ≤ 4 * M.massInner a a + M.massInner b b := by
    intro a b
    have h3 := mInner_self_nonneg (M := M) ((2 : ℝ) • a - b)
    simp only [mInner_sub_left, mInner_sub_right, mInner_smul_left, mInner_smul_right] at h3
    rw [mInner_comm b a] at h3
    linarith
  have h4 := key (n x).1 (n x₁).1
  have h5 := key (n x).2 (n x₁).2
  change N / 2 < M.massInner (n x).1 (n x₁).1 + M.massInner (n x).2 (n x₁).2 at h2
  linarith

/-- The rate of a wall near a point where its conormal has the rate. -/
theorem excl_wall_rate {T : ℝ → M.UPhase → M.UPhase} {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {x₁ : M.LState} (hx : x₁ ∈ W)
    (h0 : φ x₁ = 0) (hw0 : (n x₁).2 ≠ 0) {r : ℝ} (hr : 0 < r)
    (hrate : r * M.massNorm (n x₁).2 < -M.massInner (n x₁).1 (n x₁).2) :
    ∀ᶠ x in 𝓝 x₁, HasRate φ r x := by
  obtain ⟨-, hz, hwv, -, -, hd⟩ := hw.conormal x₁ hx h0
  exact eventually_hasRate (hw.subset hx)
    ((hw.smooth.contDiffAt (hw.isOpen.mem_nhds hx)).of_le (by exact_mod_cast le_top)) hz hwv hw0 hd
    hr hrate

/-- The velocity at the end of a segment stays in `𝒵`. -/
theorem excl_endState_mem {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) (hV : V ∈ M.velSpace) : (endState q V s l).2 ∈ M.velSpace := by
  rw [← (Letr.letr_endMap_follows l q V s hF).1]
  exact Letr.letr_endMap_mem _ _ hV

/-- The word of a regular trajectory that starts and ends in the interior. -/
theorem excl_word {x : M.LState} (hx : M.UStrict x.1) {t : ℝ} (ht : 0 < t) {q v : ℝ → Conf ι ν}
    (h : M.Through (Icc 0 t) q v x) (h1 : M.UStrict (q t)) :
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2.1 s l ∧ totalTime s l = t ∧
      endState x.1 x.2.1 s l = (q t, v t) := by
  obtain ⟨hreg, hq, hv⟩ := h
  obtain ⟨s, l, -, hF, hT, hE, -⟩ := exists_follows_of_regular ht hreg
    ((ustrict_iff _).1 (by rw [hq]; exact hx)).2 ((ustrict_iff _).1 h1).2
  rw [hq, hv] at hF hE
  exact ⟨s, l, hF, hT, hE⟩

/-! ### The two returns -/

theorem excl_small {K r ρ κ : ℝ} (hK : 0 < K) (hr : 0 < r) (hρ : 0 < ρ) (hκ : 0 < κ) :
    ∃ ε > 0, ε ≤ κ ∧ K * ε / r < ρ := by
  refine ⟨min κ (r * ρ / (2 * K)), by positivity, min_le_left _ _, ?_⟩
  calc K * min κ (r * ρ / (2 * K)) / r ≤ K * (r * ρ / (2 * K)) / r := by
        gcongr; exact min_le_right _ _
    _ = ρ / 2 := by field_simp
    _ < ρ := half_lt_self hρ

/-- The first return: some point of the wall near `x₁` is carried by a long regular segment to a point at
which the transported wall has a rate larger than the given number `r₂`. -/
theorem excl_first (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) (hA : M.Ansatz) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    (hloc : LocalErgodicity T) {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {c₁ : ℝ} (hc₁ : 0 < c₁)
    (hQ : ∀ x ∈ W, φ x = 0 → M.massInner (n x).1 (n x).2 ≤
      -c₁ * (M.massInner (n x).1 (n x).1 + M.massInner (n x).2 (n x).2))
    {x₁ : M.LState} (hx : x₁ ∈ W) (h0 : φ x₁ = 0) {s₀ ρ : ℝ} (hs₀ : 0 < s₀) (hρ : 0 < ρ)
    (hρW : Metric.ball x₁ ρ ⊆ W)
    (hF : ∀ y ∈ Metric.ball x₁ ρ, ∀ u : ℝ, |u| ≤ s₀ → ∀ p : Conf ι ν,
      ‖p - (y.1 + u • y.2.1)‖ < ρ → M.UStrict p) {r₂ : ℝ} (hr₂ : 0 < r₂) :
    ∃ x ∈ Metric.ball x₁ (ρ / 2), ∃ R ≥ s₀, ∃ W₂ φ₂ n₂, IsWall T W₂ φ₂ n₂ ∧ ∃ x₂ ∈ W₂, φ₂ x₂ = 0 ∧
      (∀ᶠ y in 𝓝 x₂, HasRate φ₂ r₂ y) ∧
      ∀ O ∈ 𝓝 x, ∀ᶠ y in 𝓝 x₂, ∃ x' ∈ O, φ x' = φ₂ y ∧ ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)),
        Follows x'.1 x'.2.1 s' l' ∧ totalTime s' l' = R ∧
        endState x'.1 x'.2.1 s' l' = (y.1, y.2.1) := by
  obtain ⟨C, hC, hCx⟩ := excl_norm M
  have hν1 : 1 ≤ ν := by omega
  have hneg : 0 < -M.massInner (n x₁).1 (n x₁).2 := by
    have h1 := mul_pos hc₁ (excl_conormal_pos (M := M) (hw.conormal x₁ hx h0).1)
    have h2 := hQ x₁ hx h0
    linarith
  have hw0 : (n x₁).2 ≠ 0 := by
    intro h
    rw [h, mInner_zero_right] at hneg
    linarith
  have hwn := Comp.comp_massNorm_pos (M := M) hw0
  obtain ⟨r₁, hr₁, hr₁'⟩ : ∃ r₁ > 0,
      r₁ * M.massNorm (n x₁).2 < -M.massInner (n x₁).1 (n x₁).2 := by
    refine ⟨-M.massInner (n x₁).1 (n x₁).2 / (2 * M.massNorm (n x₁).2), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith [mul_pos hneg hwn]
  have hrate := excl_wall_rate hw hx h0 hw0 hr₁ hr₁'
  obtain ⟨ν₀, hν₀, hlow⟩ := excl_conormal_lower hw hx h0
  obtain ⟨κ, hκ, hκ'⟩ := Metric.eventually_nhds_iff_ball.1 hlow
  have hK₀ : 0 < 2 * C * (1 + 2 / s₀) := by positivity
  obtain ⟨ε, hε, hε1, hε2⟩ := excl_small hK₀ hr₁ (half_pos hρ) (lt_min (half_pos hρ) hκ)
  obtain ⟨δ, hδ, y, -, -, -, q, v, hq, R, hR, h, hh, y', hy', hy1, hy2, -, -, x, hxb, hx0, q', v', hq',
    hd'⟩ := exists_return_with_companion hν hN hM hin hA hε₀ hcoll hT hloc hw hx h0 hr₁
      (hrate.mono fun _ h _ => h) (max s₀ ((r₂ / c₁) ^ 2 / (2 * c₁ * ν₀))) hε
  have hRs : s₀ < R := (le_max_left _ _).trans_lt hR
  have hRr : (r₂ / c₁) ^ 2 / (2 * c₁ * ν₀) < R := (le_max_right _ _).trans_lt hR
  have hR0 : 0 < R := hs₀.trans hRs
  have hδ0 : 0 < δ := hδ.1
  have hxρ : x ∈ Metric.ball x₁ (ρ / 2) :=
    Metric.ball_subset_ball (hε1.trans (min_le_left _ _)) hxb
  have hyρ : y' ∈ Metric.ball x₁ (ρ / 2) :=
    Metric.ball_subset_ball (hε1.trans (min_le_left _ _)) hy'
  have hhalf : Metric.ball x₁ (ρ / 2) ⊆ Metric.ball x₁ ρ := Metric.ball_subset_ball (by linarith)
  have hxW : x ∈ W := hρW (hhalf hxρ)
  have hsum : C * (2 * δ / r₁) + 2 * (C * (2 * δ / r₁)) / s₀ < ρ / 2 := by
    refine lt_of_eq_of_lt ?_ (lt_of_le_of_lt ?_ hε2) (b := 2 * C * (1 + 2 / s₀) * δ / r₁)
    · field_simp
    · have := hδ.2.le
      gcongr
  have hη0 : 0 ≤ C * (2 * δ / r₁) := by positivity
  have hη1 : 0 ≤ 2 * (C * (2 * δ / r₁)) / s₀ := by positivity
  obtain ⟨hst, hd1, hd2⟩ := excl_state_near hs₀ hF
    (fun t _ => (regularOn_iff _ _ _).1 hq.1 t (mem_univ t))
    (fun t ht => (regularOn_iff _ _ _).1 hq'.1 t ⟨by linarith [ht.1], ht.2⟩) hh (hhalf hyρ) hy1 hy2
    (η := C * (2 * δ / r₁)) (by linarith)
    (fun t ht => (hCx _).trans
      (mul_le_mul_of_nonneg_left (hd' t ⟨by linarith [ht.1], ht.2⟩) hC.le))
  obtain ⟨s, l, hFol, hTot, hEnd⟩ := excl_word (hw.subset hxW).1 hR0 hq' hst
  obtain ⟨W₂, φ₂, n₂, hw₂, x₂, hx₂, h0₂, hend, hn, hO⟩ :=
    Letr.IsWall.transport_strong hT hν1 hN hw hxW hx0 hFol
  have hE2 := hend.trans hEnd
  have hx21 : x₂.1 = q' R := congrArg Prod.fst hE2
  have hx22 : x₂.2.1 = v' R := congrArg Prod.snd hE2
  have hret : ((x₂.1 + h, x₂.2) : M.LState) ∈ W := by
    refine hρW ?_
    have h1 : dist ((x₂.1 + h, x₂.2) : M.LState) y' ≤ _ :=
      excl_dist (by rw [hx21]; exact hd1) (by rw [hx22]; exact hd2) hη0 hη1
    have h2 := Metric.mem_ball.1 hyρ
    rw [Metric.mem_ball]
    exact (dist_triangle _ y' _).trans_lt (by linarith)
  obtain ⟨hw2, hr2⟩ :=
    Letr.return_rate hT hν1 hN hw hw₂ hc₁ hQ hxW hx0 hx₂ h0₂ hFol hend hn hh hret
  have hwn2 := Comp.comp_massNorm_pos (M := M) hw2
  refine ⟨x, hxρ, R, hRs.le, W₂, φ₂, n₂, hw₂, x₂, hx₂, h0₂, ?_, ?_⟩
  · refine excl_wall_rate hw₂ hx₂ h0₂ hw2 hr₂ (lt_of_lt_of_le ?_ hr2)
    refine mul_lt_mul_of_pos_right ?_ hwn2
    rw [mul_comm, ← div_lt_iff₀ hc₁, Real.lt_sqrt (by positivity), hTot]
    rw [div_lt_iff₀ (by positivity)] at hRr
    have h1 := hκ' x (Metric.ball_subset_ball (hε1.trans (min_le_right _ _)) hxb) hxW hx0
    calc (r₂ / c₁) ^ 2 < R * (2 * c₁ * ν₀) := hRr
      _ = 2 * R * c₁ * ν₀ := by ring
      _ ≤ _ := by gcongr
  · rw [hTot] at hO
    exact hO

/-- The second return: the wall at the end of the segment cannot have a rate that is large compared
with the Lipschitz constant of the function of the first wall. -/
theorem excl_second (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) (hA : M.Ansatz) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    (hloc : LocalErgodicity T) {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {x₁ : M.LState} {s₀ ρ : ℝ}
    (hs₀ : 0 < s₀) (hρ : 0 < ρ) (hρW : Metric.ball x₁ ρ ⊆ W)
    (hF : ∀ y ∈ Metric.ball x₁ ρ, ∀ u : ℝ, |u| ≤ s₀ → ∀ p : Conf ι ν,
      ‖p - (y.1 + u • y.2.1)‖ < ρ → M.UStrict p) {C : ℝ} (hC : 0 < C)
    (hCx : ∀ x : Conf ι ν, ‖x‖ ≤ C * M.massNorm x) {K : ℝ≥0}
    (hK : LipschitzOnWith K φ (Metric.ball x₁ ρ)) {x : M.LState}
    (hx : x ∈ Metric.ball x₁ (ρ / 2)) {R : ℝ} (hR : s₀ ≤ R) {W₂ : Set M.LState}
    {φ₂ : M.LState → ℝ} {n₂ : M.LState → Conf ι ν × Conf ι ν} (hw₂ : IsWall T W₂ φ₂ n₂)
    {x₂ : M.LState} (hx₂ : x₂ ∈ W₂) (h0₂ : φ₂ x₂ = 0) {r₂ : ℝ} (hr₂ : 0 < r₂)
    (hKr : 2 * (K * (2 * C * (1 + 2 / s₀))) < r₂) (hrate : ∀ᶠ y in 𝓝 x₂, HasRate φ₂ r₂ y)
    (hO : ∀ O ∈ 𝓝 x, ∀ᶠ y in 𝓝 x₂, ∃ x' ∈ O, φ x' = φ₂ y ∧
      ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x'.1 x'.2.1 s' l' ∧ totalTime s' l' = R ∧
        endState x'.1 x'.2.1 s' l' = (y.1, y.2.1)) : False := by
  have hν1 : 1 ≤ ν := by omega
  have hR0 : 0 < R := hs₀.trans_le hR
  obtain ⟨κ, hκ, hκ1⟩ := Metric.eventually_nhds_iff_ball.1
    (hO (Metric.ball x₁ (ρ / 2)) (Metric.isOpen_ball.mem_nhds hx))
  obtain ⟨κ', hκ', hκ2⟩ := Metric.isOpen_iff.1 hw₂.isOpen x₂ hx₂
  have hK₀ : 0 < 2 * C * (1 + 2 / s₀) := by positivity
  obtain ⟨ε, hε, hε1, hε2⟩ := excl_small hK₀ hr₂ (half_pos hρ) (lt_min hκ hκ')
  obtain ⟨δ, hδ, y₂, -, -, -, q, v, hq, R₂, hR₂, h, hh, y', hy', hy1, hy2, hlow, -, x₃, hx₃, h0₃, q',
    v', hq', hd'⟩ := exists_return_with_companion hν hN hM hin hA hε₀ hcoll hT hloc hw₂ hx₂ h0₂ hr₂
      (hrate.mono fun _ h _ => h) (R + s₀) hε
  obtain ⟨y₄, hy₄, hφ, s, l, hFol, hTot, hEnd⟩ :=
    hκ1 y' (Metric.ball_subset_ball (hε1.trans (min_le_left _ _)) hy')
  have hδ0 : 0 < δ := hδ.1
  have hhalf : Metric.ball x₁ (ρ / 2) ⊆ Metric.ball x₁ ρ := Metric.ball_subset_ball (by linarith)
  have hy₄W : y₄ ∈ W := hρW (hhalf hy₄)
  have hx₃W : x₃ ∈ W₂ := hκ2 (Metric.ball_subset_ball (hε1.trans (min_le_right _ _)) hx₃)
  obtain ⟨a, ha⟩ : ∃ a, a = R₂ - R := ⟨_, rfl⟩
  have has : s₀ < a := by linarith
  have haR : a ≤ R₂ := by linarith
  -- the state `y₄` lies on the translated orbit, at the time `a`
  obtain ⟨p, w, hreg, hp0, hw0, hpe⟩ := exists_trajectory_of_follows (hw.subset hy₄W).1 hFol
  rw [hTot] at hreg hpe
  rw [hEnd] at hpe
  have hqa : q a + h = y₄.1 ∧ v a = y₄.2.1 := by
    have h1 := excl_agree isPreconnected_Icc (I := Icc 0 R)
      (q := fun u => q (1 * u + a) + h) (v := fun u => (1 : ℝ) • v (1 * u + a)) (q' := p) (v' := w)
      (fun t _ => Letr.letr_regularAt_translation hh (Letr.letr_regularAt_affine one_pos
        ((regularOn_iff _ _ _).1 hq.1 _ (mem_univ _))))
      ((regularOn_iff _ _ _).1 hreg) (right_mem_Icc.2 hR0.le) (left_mem_Icc.2 hR0.le)
      (by
        have h2 : 1 * R + a = R₂ := by rw [ha]; ring
        simp only [h2]
        rw [← hy1]
        exact (congrArg Prod.fst hpe).symm)
      (by
        have h2 : 1 * R + a = R₂ := by rw [ha]; ring
        simp only [h2, one_smul]
        rw [← hy2]
        exact (congrArg Prod.snd hpe).symm)
    simpa [hp0, hw0] using h1
  have hsum : C * (2 * δ / r₂) + 2 * (C * (2 * δ / r₂)) / s₀ = 2 * C * (1 + 2 / s₀) * δ / r₂ := by
    field_simp
  have hsum' : 2 * C * (1 + 2 / s₀) * δ / r₂ < ρ / 2 := by
    refine lt_of_le_of_lt ?_ hε2
    have := hδ.2.le
    gcongr
  have hη0 : 0 ≤ C * (2 * δ / r₂) := by positivity
  have hη1 : 0 ≤ 2 * (C * (2 * δ / r₂)) / s₀ := by positivity
  obtain ⟨hst, hd1, hd2⟩ := excl_state_near hs₀ hF (a := a)
    (fun t _ => (regularOn_iff _ _ _).1 hq.1 t (mem_univ t))
    (fun t ht => (regularOn_iff _ _ _).1 hq'.1 t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hh
    (hhalf hy₄) hqa.1.symm hqa.2.symm (η := C * (2 * δ / r₂)) (by linarith)
    (fun t ht => (hCx _).trans
      (mul_le_mul_of_nonneg_left (hd' t ⟨by linarith [ht.1], by linarith [ht.2]⟩) hC.le))
  -- the companion is not locally ergodic, and this is carried to the time `a`
  obtain ⟨s', l', hFol', hTot', hEnd'⟩ := excl_word (hw₂.subset hx₃W).1 (hs₀.trans has)
    ⟨fun t ht => hq'.1 t ⟨ht.1, ht.2.trans haR⟩, hq'.2⟩ hst
  have hmem : v' a ∈ M.velSpace := by
    have h1 := excl_endState_mem hFol' x₃.2.2
    rwa [hEnd'] at h1
  obtain ⟨x₅, hx₅⟩ : ∃ x₅ : M.LState, x₅ = (q' a + h, ⟨v' a, hmem⟩) := ⟨_, rfl⟩
  have hdist : dist x₅ y₄ ≤ 2 * C * (1 + 2 / s₀) * δ / r₂ := by
    rw [← hsum]
    exact excl_dist (by rw [hx₅]; exact hd1) (by rw [hx₅]; exact hd2) hη0 hη1
  have hx₅b : x₅ ∈ Metric.ball x₁ ρ := by
    have h2 := Metric.mem_ball.1 hy₄
    rw [Metric.mem_ball]
    exact (dist_triangle _ y₄ _).trans_lt (by linarith)
  have h05 : φ x₅ = 0 := by
    by_contra hne
    have h1 := (Letr.IsWall.locallyErgodic_iff hw (hρW hx₅b)).2 hne
    have h2 := (locallyErgodic_invariant hT hν1 hN h1).2.2 (-h) (neg_mem hh)
    have h3 : ((x₅.1 + -h, x₅.2) : M.LState) = (q' a, ⟨v' a, hmem⟩) := by
      rw [hx₅]; simp
    rw [h3] at h2
    have h4 :=
      (Letr.locallyErgodic_transport hν1 hN hT (hw₂.subset hx₃W) hFol' hEnd'.symm).2 h2
    exact (Letr.IsWall.locallyErgodic_iff hw₂ hx₃W).1 h4 h0₃
  -- the function of the first wall changes too much
  have h1 := hK.dist_le_mul y₄ (hhalf hy₄) x₅ hx₅b
  rw [h05, dist_zero_right, hφ, dist_comm] at h1
  have h2 : δ / 2 < K * (2 * C * (1 + 2 / s₀) * δ / r₂) :=
    calc δ / 2 < φ₂ y' := hlow
      _ ≤ ‖φ₂ y'‖ := Real.le_norm_self _
      _ ≤ _ := h1.trans (mul_le_mul_of_nonneg_left hdist K.2)
  have h3 : K * (2 * C * (1 + 2 / s₀) * δ / r₂) = K * (2 * C * (1 + 2 / s₀)) * δ / r₂ := by ring
  rw [h3, lt_div_iff₀ hr₂] at h2
  nlinarith [mul_lt_mul_of_pos_right hKr hδ0]

/-- Theorem 7.3. -/
theorem wall_exclusion (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) (hA : M.Ansatz) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    (hloc : LocalErgodicity T) : WallExclusion T := by
  rintro ⟨W, φ, n, hw, c₁, hc₁, hQ⟩
  obtain ⟨x₁, hx, h0⟩ := hw.nonempty
  obtain ⟨C, hC, hCx⟩ := excl_norm M
  obtain ⟨s₀, hs₀, η₀, hη₀, hF⟩ := excl_free_ball (hw.subset hx).1
  have hC1 : ContDiffAt ℝ 1 φ x₁ :=
    (hw.smooth.contDiffAt (hw.isOpen.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  obtain ⟨K, t, ht, hK⟩ := hC1.exists_lipschitzOnWith
  obtain ⟨ρ₁, hρ₁, hρt⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem ht (hw.isOpen.mem_nhds hx))
  have hρ : 0 < min ρ₁ η₀ := lt_min hρ₁ hη₀
  have hsub : Metric.ball x₁ (min ρ₁ η₀) ⊆ t ∩ W :=
    (Metric.ball_subset_ball (min_le_left _ _)).trans hρt
  have hF' : ∀ y ∈ Metric.ball x₁ (min ρ₁ η₀), ∀ u : ℝ, |u| ≤ s₀ → ∀ p : Conf ι ν,
      ‖p - (y.1 + u • y.2.1)‖ < min ρ₁ η₀ → M.UStrict p := fun y hy u hu p hp =>
    hF y (Metric.ball_subset_ball (min_le_right _ _) hy) u hu p (hp.trans_le (min_le_right _ _))
  have hr₂ : 0 < 2 * (K * (2 * C * (1 + 2 / s₀))) + 1 := by positivity
  obtain ⟨x, hxb, R, hR, W₂, φ₂, n₂, hw₂, x₂, hx₂, h0₂, hrate, hO⟩ :=
    excl_first hν hN hM hin hA hε₀ hcoll hT hloc hw hc₁ hQ hx h0 hs₀ hρ
      (hsub.trans inter_subset_right) hF' hr₂
  exact excl_second hν hN hM hin hA hε₀ hcoll hT hloc hw hs₀ hρ (hsub.trans inter_subset_right) hF'
    hC hCx (hK.mono (hsub.trans inter_subset_left)) hxb hR hw₂ hx₂ h0₂ hr₂ (lt_add_one _) hrate hO

end Excl

alias wall_exclusion := Excl.wall_exclusion

end Model

end HardBallsBox
