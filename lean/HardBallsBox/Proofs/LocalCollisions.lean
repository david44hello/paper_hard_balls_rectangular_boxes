-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.System
public import HardBallsBox.Definitions
public import Mathlib
public import HardBallsBox.Proofs.WallMetric
public import HardBallsBox.Proofs.UnfoldedNormals
public import HardBallsBox.Proofs.Liouville
public import HardBallsBox.Proofs.VirtualKernel
public import HardBallsBox.Proofs.CollisionBound
import all HardBallsBox.Proofs.Nondegenerate

/-!
# The uniform collision bound of the physical system

In lifted coordinates and in the mass metric the walls of the container and the pairs of balls are
convex walls in a Euclidean space. At each configuration of a non-degenerate system some velocity points
strictly out of all walls that are touched, so these walls satisfy the metric condition of Burago,
Ferleger and Kononenko near this configuration, and their theorem bounds the number of collisions in a
neighbourhood. The configuration space is compact modulo translations, and this makes the bound uniform.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators

/-! ### Two derivatives in general spaces -/

section General

variable {F G : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

theorem loco_line [NormedAddCommGroup G] [NormedSpace ℝ G] (A : F →L[ℝ] G) (x : ℝ) (y w : F)
    (s : Set ℝ) : HasDerivWithinAt (fun u : ℝ => A (y + (u - x) • w)) (A w) s x := by
  have h1 : HasDerivAt (fun u : ℝ => y + (u - x) • w) w x := by
    have h2 := (((hasDerivAt_id x).sub_const x).smul_const w).const_add y
    simpa using h2
  exact (A.hasFDerivAt.comp_hasDerivAt x h1).hasDerivWithinAt

/-- A path that agrees with a line near `x` in `s` has the derivative of the line. -/
theorem loco_glue [NormedAddCommGroup G] [NormedSpace ℝ G] (A : F →L[ℝ] G) {q : ℝ → F} {x : ℝ} {w : F}
    {s J : Set ℝ} (hJ : J ∈ 𝓝[s] x) (h : ∀ u ∈ J, q u = q x + (u - x) • w) :
    HasDerivWithinAt (fun u => A (q u)) (A w) s x := by
  refine (loco_line A x (q x) w s).congr_of_eventuallyEq ?_ (by simp)
  filter_upwards [hJ] with u hu
  rw [h u hu]

/-- A path of flights whose images have at most unit speed moves at most by the elapsed time. -/
theorem loco_path_dist [NormedAddCommGroup G] [NormedSpace ℝ G] (A : F →L[ℝ] G) {q v : ℝ → F}
    {a b : ℝ} (h : ∀ x ∈ Icc a b, ∃ (vm : F) (ε : ℝ), 0 < ε ∧
      (∀ u ∈ Ioo (x - ε) x, q u = q x + (u - x) • vm) ∧
      ∀ u ∈ Ico x (x + ε), q u = q x + (u - x) • v x)
    (hv : ∀ x ∈ Icc a b, ‖A (v x)‖ ≤ 1) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖A (q t) - A (q a)‖ ≤ t - a := by
  have hright : ∀ x ∈ Icc a b, HasDerivWithinAt (fun u => A (q u)) (A (v x)) (Ici x) x := by
    intro x hx
    obtain ⟨vm, ε, hε, -, h3⟩ := h x hx
    exact loco_glue A (Ico_mem_nhdsGE (lt_add_of_pos_right x hε)) h3
  have hcont : ContinuousOn (fun u => A (q u)) (Icc a b) := by
    intro x hx
    obtain ⟨vm, ε, hε, h2, -⟩ := h x hx
    have h4 := loco_glue A (Ioo_mem_nhdsLT (sub_lt_self x hε)) h2
    exact ContinuousAt.continuousWithinAt (continuousAt_iff_continuous_left'_right'.2
      ⟨h4.continuousWithinAt, (hright x hx).continuousWithinAt.mono Ioi_subset_Ici_self⟩)
  have h1 := norm_image_sub_le_of_norm_deriv_right_le_segment hcont
    (fun x hx => hright x ⟨hx.1, hx.2.le⟩) (fun x hx => hv x ⟨hx.1, hx.2.le⟩) t ht
  rwa [one_mul] at h1

theorem loco_hasGradientAt [NormedAddCommGroup G] [InnerProductSpace ℝ G] [CompleteSpace G]
    (A : G →L[ℝ] F) {f : F → ℝ} {L : F →L[ℝ] ℝ} {x g : G} (h : HasFDerivAt f L (A x))
    (hg : ∀ z, L (A z) = inner ℝ g z) : HasGradientAt (fun x => f (A x)) g x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  refine (h.comp x A.hasFDerivAt).congr_fderiv ?_
  ext z
  exact hg z

end General

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The functions of the constraints -/

variable (M) in
/-- The convex function whose sublevel set is the wall of a constraint. -/
@[expose] noncomputable def locoVal (q : Conf ι ν) : Constraint ι ν → ℝ
  | .lowerWall i s => q i s
  | .upperWall i s => M.width s - q i s
  | .pair i j n => (‖M.rel q i j n‖ ^ 2 - (2 * M.radius) ^ 2) / 2

variable (M) in
/-- The constraints of the system. -/
@[expose] def LocoValid : Constraint ι ν → Prop
  | .lowerWall _ s => s ∈ M.box
  | .upperWall _ s => s ∈ M.box
  | .pair i j n => i < j ∧ M.IsShift n

theorem loco_active_iff (q : Conf ι ν) (c : Constraint ι ν) :
    M.Active q c ↔ M.LocoValid c ∧ M.locoVal q c = 0 := by
  have hr := M.radius_pos
  rcases c with ⟨i, s⟩ | ⟨i, s⟩ | ⟨i, j, n⟩
  · exact Iff.rfl
  · exact and_congr_right fun _ => ⟨fun h => sub_eq_zero.2 h.symm, fun h => (sub_eq_zero.1 h).symm⟩
  · change (i < j ∧ M.IsShift n ∧ ‖M.rel q i j n‖ = 2 * M.radius) ↔
      (i < j ∧ M.IsShift n) ∧ (‖M.rel q i j n‖ ^ 2 - (2 * M.radius) ^ 2) / 2 = 0
    rw [and_assoc, div_eq_zero_iff, sub_eq_zero]
    refine and_congr_right fun _ => and_congr_right fun _ => ⟨fun h => Or.inl (by rw [h]), fun h => ?_⟩
    exact (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1
      (h.resolve_right two_ne_zero)

theorem loco_nonneg {q : Conf ι ν} (hq : M.Admissible q) {c : Constraint ι ν} (hc : M.LocoValid c) :
    0 ≤ M.locoVal q c := by
  have hr := M.radius_pos
  rcases c with ⟨i, s⟩ | ⟨i, s⟩ | ⟨i, j, n⟩
  · exact (hq.1 i s hc).1
  · exact sub_nonneg.2 (hq.1 i s hc).2
  · have h := hq.2 i j hc.1.ne n hc.2
    have h2 := pow_le_pow_left₀ (by positivity) h 2
    exact div_nonneg (sub_nonneg.2 h2) two_pos.le

/-- The relative position as an affine function. -/
noncomputable def locoRel (i j : ι) : Conf ι ν →L[ℝ] EuclideanSpace ℝ (Fin ν) :=
  ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => EuclideanSpace ℝ (Fin ν)) i -
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => EuclideanSpace ℝ (Fin ν)) j

variable (M) in
theorem loco_rel (q : Conf ι ν) (i j : ι) (n : Fin ν → ℤ) :
    M.rel q i j n = locoRel i j q - WithLp.toLp 2 fun s => n s * M.len s := by
  ext s
  rfl

variable (M) in
theorem loco_hasFDerivAt (q : Conf ι ν) (c : Constraint ι ν) :
    ∃ L : Conf ι ν →L[ℝ] ℝ, HasFDerivAt (fun q => M.locoVal q c) L q ∧
      ∀ w, L w = M.massInner (M.grad q c) w := by
  have hcoord : ∀ (i : ι) (s : Fin ν), ∃ L : Conf ι ν →L[ℝ] ℝ, ∀ w, L w = w i s := fun i s =>
    ⟨(EuclideanSpace.proj s).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => EuclideanSpace ℝ (Fin ν)) i), fun w => rfl⟩
  rcases c with ⟨i, s⟩ | ⟨i, s⟩ | ⟨i, j, n⟩
  · obtain ⟨L, hL⟩ := hcoord i s
    refine ⟨L, ?_, fun w => ?_⟩
    · have : (fun q : Conf ι ν => M.locoVal q (.lowerWall i s)) = L := funext fun w => (hL w).symm
      rw [this]
      exact L.hasFDerivAt
    · rw [massInner_grad, hL]
      rfl
  · obtain ⟨L, hL⟩ := hcoord i s
    refine ⟨-L, ?_, fun w => ?_⟩
    · have : (fun q : Conf ι ν => M.locoVal q (.upperWall i s)) = fun q => M.width s - L q :=
        funext fun w => by rw [hL]; rfl
      rw [this]
      exact L.hasFDerivAt.const_sub _
    · rw [massInner_grad]
      change -(L w) = -(w i s)
      rw [hL]
  · have h1 : HasFDerivAt (fun q => M.rel q i j n) (locoRel i j) q := by
      have : (fun q : Conf ι ν => M.rel q i j n) =
          fun q => locoRel i j q - WithLp.toLp 2 fun s => n s * M.len s :=
        funext fun q => M.loco_rel q i j n
      rw [this]
      exact (locoRel i j).hasFDerivAt.sub_const _
    have h2 := (h1.norm_sq.sub_const ((2 * M.radius) ^ 2)).mul_const (1 / 2 : ℝ)
    refine ⟨_, h2.congr_of_eventuallyEq (Eventually.of_forall fun q => ?_), fun w => ?_⟩
    · change (‖M.rel q i j n‖ ^ 2 - (2 * M.radius) ^ 2) / 2 = _
      ring
    · rw [massInner_grad]
      change _ = inner ℝ (M.rel q i j n) (w i - w j)
      simp [locoRel, inner_sub_right]

theorem loco_convex (c : Constraint ι ν) : ConvexOn ℝ univ fun q => M.locoVal q c := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  obtain rfl : b = 1 - a := by linarith
  rcases c with ⟨i, s⟩ | ⟨i, s⟩ | ⟨i, j, n⟩
  · exact le_of_eq rfl
  · refine le_of_eq ?_
    change M.width s - (a * x i s + (1 - a) * y i s) =
      a * (M.width s - x i s) + (1 - a) * (M.width s - y i s)
    ring
  · have h1 : M.rel (a • x + (1 - a) • y) i j n = a • M.rel x i j n + (1 - a) • M.rel y i j n := by
      ext s
      change a * x i s + (1 - a) * y i s - (a * x j s + (1 - a) * y j s) - n s * M.len s =
        a * (x i s - x j s - n s * M.len s) + (1 - a) * (y i s - y j s - n s * M.len s)
      ring
    change (‖M.rel (a • x + (1 - a) • y) i j n‖ ^ 2 - (2 * M.radius) ^ 2) / 2 ≤
      a * ((‖M.rel x i j n‖ ^ 2 - (2 * M.radius) ^ 2) / 2) +
        (1 - a) * ((‖M.rel y i j n‖ ^ 2 - (2 * M.radius) ^ 2) / 2)
    rw [h1, norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left, real_inner_smul_right,
      Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have h2 := norm_sub_sq_real (M.rel x i j n) (M.rel y i j n)
    have h3 : 0 ≤ a * (1 - a) * ‖M.rel x i j n - M.rel y i j n‖ ^ 2 := by positivity
    rw [h2] at h3
    nlinarith

theorem loco_continuous_grad (c : Constraint ι ν) : Continuous fun q => M.grad q c := by
  rcases c with ⟨i, s⟩ | ⟨i, s⟩ | ⟨i, j, n⟩
  · exact continuous_const
  · exact continuous_const
  · have h1 : Continuous fun q : Conf ι ν => M.rel q i j n := by
      simp only [M.loco_rel]
      exact (locoRel i j).continuous.sub continuous_const
    change Continuous fun q : Conf ι ν => (Pi.single i ((M.mass i)⁻¹ • M.rel q i j n) : Conf ι ν)
      - Pi.single j ((M.mass j)⁻¹ • M.rel q i j n)
    have h2 : ∀ (k : ι) (r : ℝ), Continuous fun q : Conf ι ν =>
        (Pi.single k (r • M.rel q i j n) : Conf ι ν) := fun k r =>
      (continuous_single k).comp (h1.const_smul r)
    exact (h2 i _).sub (h2 j _)

theorem loco_grad_ne {q : Conf ι ν} {c : Constraint ι ν} (hc : M.Active q c) : M.grad q c ≠ 0 := by
  intro h0
  have h1 : ∀ w, M.gradPair q w c = 0 := fun w => by
    rw [← massInner_grad, h0]
    simp [massInner]
  rcases c with ⟨i, s⟩ | ⟨i, s⟩ | ⟨i, j, n⟩
  · have h2 := h1 (Pi.single i (EuclideanSpace.single s 1))
    simp [gradPair] at h2
  · have h2 := h1 (Pi.single i (EuclideanSpace.single s 1))
    simp [gradPair] at h2
  · have h2 := h1 (Pi.single i (M.rel q i j n))
    have h3 : (Pi.single i (M.rel q i j n) : Conf ι ν) j = 0 := Pi.single_eq_of_ne hc.1.ne' _
    change inner ℝ (M.rel q i j n) ((Pi.single i (M.rel q i j n) : Conf ι ν) i -
      (Pi.single i (M.rel q i j n) : Conf ι ν) j) = 0 at h2
    rw [h3, Pi.single_eq_same, sub_zero, real_inner_self_eq_norm_sq, hc.2.2] at h2
    have hr := M.radius_pos
    have h4 : (0 : ℝ) < (2 * M.radius) ^ 2 := by positivity
    exact h4.ne' h2

/-! ### The constraints near a configuration -/

variable (M) in
/-- Finitely many constraints are touched near a configuration. -/
theorem loco_finite (p : Conf ι ν) :
    {c | ∃ q ∈ Metric.ball p 1, M.Active q c}.Finite := by
  set R : ℝ := 2 * M.radius + 2 * (‖p‖ + 1) with hR
  let B : Fin ν → ℤ := fun s => ⌈R / M.len s⌉
  have h1 : (Set.range (fun x : ι × Fin ν => (Constraint.lowerWall x.1 x.2 : Constraint ι ν)) ∪
      Set.range (fun x : ι × Fin ν => (Constraint.upperWall x.1 x.2 : Constraint ι ν)) ∪
      (fun x : (ι × ι) × (Fin ν → ℤ) => (Constraint.pair x.1.1 x.1.2 x.2 : Constraint ι ν)) ''
        (univ ×ˢ Set.Icc (-B) B)).Finite :=
    ((Set.finite_range _).union (Set.finite_range _)).union
      ((Set.finite_univ.prod (Set.finite_Icc _ _)).image _)
  refine h1.subset ?_
  rintro c ⟨q, hq, hc⟩
  rcases c with ⟨i, s⟩ | ⟨i, s⟩ | ⟨i, j, n⟩
  · exact Or.inl (Or.inl ⟨(i, s), rfl⟩)
  · exact Or.inl (Or.inr ⟨(i, s), rfl⟩)
  · refine Or.inr ⟨((i, j), n), ⟨mem_univ _, ?_⟩, rfl⟩
    have hn : ‖q‖ ≤ ‖p‖ + 1 := by
      have h2 : ‖q - p‖ < 1 := mem_ball_iff_norm.1 hq
      have h3 := norm_add_le p (q - p)
      rw [add_sub_cancel] at h3
      linarith
    have key : ∀ s, |(n s : ℝ)| ≤ R / M.len s := by
      intro s
      have hL := M.len_pos s
      have h0 : |(n s : ℝ)| * M.len s = |(n s : ℝ) * M.len s| := by rw [abs_mul, abs_of_pos hL]
      rw [le_div_iff₀ hL, h0]
      have h2 : (n s : ℝ) * M.len s = q i s - q j s - M.rel q i j n s := by
        change _ = q i s - q j s - (q i s - q j s - n s * M.len s)
        ring
      have h3 : ∀ k : ι, |q k s| ≤ ‖p‖ + 1 := fun k =>
        ((PiLp.norm_apply_le (q k) s).trans (norm_le_pi_norm q k)).trans hn
      have h4 : |M.rel q i j n s| ≤ 2 * M.radius :=
        (PiLp.norm_apply_le (M.rel q i j n) s).trans hc.2.2.le
      rw [h2]
      have h5 := abs_le.1 (h3 i)
      have h6 := abs_le.1 (h3 j)
      have h7 := abs_le.1 h4
      rw [abs_le]
      constructor <;> linarith [h5.1, h5.2, h6.1, h6.2, h7.1, h7.2]
    refine ⟨fun s => ?_, fun s => ?_⟩
    · have h2 := (abs_le.1 ((key s).trans (Int.le_ceil _))).1
      change -⌈R / M.len s⌉ ≤ n s
      exact_mod_cast h2
    · have h2 := (abs_le.1 ((key s).trans (Int.le_ceil _))).2
      change n s ≤ ⌈R / M.len s⌉
      exact_mod_cast h2

variable (M) in
/-- Near a configuration only the constraints are touched that are touched at this configuration. -/
theorem loco_eventually_active (p : Conf ι ν) : ∀ᶠ q in 𝓝 p, ∀ c, M.Active q c → M.Active p c := by
  have h1 : ∀ᶠ q in 𝓝 p, ∀ c ∈ {c | ∃ q ∈ Metric.ball p 1, M.Active q c}, M.Active q c → M.Active p c := by
    refine (Filter.eventually_all_finite (M.loco_finite p)).2 fun c _ => ?_
    by_cases hc : M.Active p c
    · exact Eventually.of_forall fun _ _ => hc
    · rw [loco_active_iff, not_and] at hc
      by_cases hv : M.LocoValid c
      · obtain ⟨L, hL, -⟩ := M.loco_hasFDerivAt p c
        filter_upwards [hL.continuousAt.eventually_ne (hc hv)] with q hq h
        exact absurd ((loco_active_iff q c).1 h).2 hq
      · exact Eventually.of_forall fun q h => absurd ((loco_active_iff q c).1 h).1 hv
  filter_upwards [h1, Metric.ball_mem_nhds p one_pos] with q hq hq' c hc
  exact hq c ⟨q, hq', hc⟩ hc

/-- At every admissible configuration of a non-degenerate system some velocity points strictly out of all
walls that are touched. -/
theorem loco_exists_inward (hM : M.Nondegenerate) {p : Conf ι ν} (hp : M.Admissible p) :
    ∃ u : Conf ι ν, ∀ c, M.Active p c → 0 < M.massInner (M.grad p c) u := by
  have hF : {c | M.Active p c}.Finite := (M.loco_finite p).subset fun c hc =>
    ⟨p, Metric.mem_ball_self one_pos, hc⟩
  by_cases h : ∃ i j n, M.Active p (.pair i j n)
  · obtain ⟨i, j, n, hc⟩ := h
    obtain ⟨u, hu⟩ := M.exists_inward hM (M.proj_mem_frontier hp hc.1.ne hc.2.1 hc.2.2) hF
      fun c hc => hc
    exact ⟨u, fun c hc => by rw [massInner_grad]; exact hu c hc⟩
  · push Not at h
    refine ⟨fun i => WithLp.toLp 2 fun s => if p i s = 0 then 1 else -1, fun c hc => ?_⟩
    rw [massInner_grad]
    rcases c with ⟨i, s⟩ | ⟨i, s⟩ | ⟨i, j, n⟩
    · change 0 < if p i s = 0 then (1 : ℝ) else -1
      rw [ite_eq_left hc.2]
      exact one_pos
    · change 0 < -(if p i s = 0 then (1 : ℝ) else -1)
      have h1 : p i s ≠ 0 := by
        rw [hc.2]
        have := M.box_len s hc.1
        unfold width
        linarith
      rw [ite_eq_right h1]
      norm_num
    · exact absurd hc (h i j n)

/-! ### Regular trajectories in the mass metric -/

theorem loco_mInner_self (w : Conf ι ν) : M.massInner w w = ‖M.massIso w‖ ^ 2 := by
  rw [← vker_massIso_inner, real_inner_self_eq_norm_sq]

theorem loco_massNorm (w : Conf ι ν) : M.massNorm w = ‖M.massIso w‖ := by
  rw [massNorm, loco_mInner_self, Real.sqrt_sq (norm_nonneg _)]

/-- The reflection in the normal of a constraint, written with its gradient. -/
theorem loco_reflect (q vm : Conf ι ν) (c : Constraint ι ν) :
    M.massIso (M.reflect (M.normal q c) vm) = M.massIso vm -
      (2 * inner ℝ (M.massIso vm) (M.massIso (M.grad q c)) / ‖M.massIso (M.grad q c)‖ ^ 2) •
        M.massIso (M.grad q c) := by
  unfold reflect normal
  rw [map_sub, map_smul, map_smul, ← vker_massIso_inner, map_smul, inner_smul_right, loco_massNorm,
    smul_smul]
  congr 2
  rw [div_eq_mul_inv]
  ring

theorem loco_reflect_norm (q vm : Conf ι ν) (c : Constraint ι ν) :
    ‖M.massIso (M.reflect (M.normal q c) vm)‖ = ‖M.massIso vm‖ := by
  rw [loco_reflect]
  set w := M.massIso vm
  set g := M.massIso (M.grad q c)
  by_cases hg : g = 0
  · simp [hg]
  · have h1 : ‖g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hg)
    refine (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 ?_
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
    field_simp
    ring

/-- The speed of a regular trajectory is constant. -/
theorem loco_speed {q v : ℝ → Conf ι ν} {a b : ℝ} (hreg : M.IsRegularTrajectoryOn (Icc a b) q v)
    {t : ℝ} (ht : t ∈ Icc a b) : ‖M.massIso (v t)‖ = ‖M.massIso (v a)‖ := by
  have key := isPreconnected_Icc.induction₂ (s := Icc a b)
    (fun x y => ‖M.massIso (v x)‖ = ‖M.massIso (v y)‖) (fun x hx => ?_)
    (fun x y z _ _ _ h h' => h.trans h') (fun x y _ _ h => h.symm)
    (left_mem_Icc.2 (ht.1.trans ht.2)) ht
  · exact key.symm
  obtain ⟨-, vm, ε, hε, h2, h3, h4⟩ := hreg x hx
  have h5 : ‖M.massIso (v x)‖ = ‖M.massIso vm‖ := by
    rcases h4 with ⟨h4, -⟩ | ⟨c, -, -, h6⟩
    · rw [h4]
    · rw [h6, loco_reflect_norm]
  refine nhdsWithin_le_nhds ?_
  filter_upwards [Ioo_mem_nhds (sub_lt_self x hε) (lt_add_of_pos_right x hε)] with y hy
  rcases lt_or_ge y x with h6 | h6
  · rw [(h2 y ⟨hy.1, h6⟩).1]; exact h5
  · rw [(h3 y ⟨h6, hy.2⟩).1]

/-- A regular trajectory of unit speed moves at most by the elapsed time. -/
theorem loco_dist {q v : ℝ → Conf ι ν} {a b : ℝ} (hreg : M.IsRegularTrajectoryOn (Icc a b) q v)
    (hv : ‖M.massIso (v a)‖ = 1) {t : ℝ} (ht : t ∈ Icc a b) :
    ‖M.massIso (q t) - M.massIso (q a)‖ ≤ t - a := by
  refine loco_path_dist (F := Conf ι ν) (G := PiLp 2 fun _ : ι => EuclideanSpace ℝ (Fin ν))
    M.massIso.toContinuousLinearMap (v := v) (fun x hx => ?_)
    (fun x hx => ((loco_speed hreg hx).trans hv).le) ht
  obtain ⟨-, vm, ε, hε, h2, h3, -⟩ := hreg x hx
  exact ⟨vm, ε, hε, fun u hu => (h2 u hu).2, fun u hu => (h3 u hu).2⟩

theorem loco_translate {I : Set ℝ} {q v : ℝ → Conf ι ν} (hq : M.IsRegularTrajectoryOn I q v)
    {h : Conf ι ν} (hh : h ∈ M.translations) :
    M.IsRegularTrajectoryOn I (fun t => q t + h) v ∧
      ∀ t, (∃ c, M.Active (q t) c) → ∃ c, M.Active (q t + h) c := by
  obtain ⟨φ, hφ⟩ := M.exists_constraint_equiv hh
  refine ⟨fun t ht => ?_, fun t ⟨c, hc⟩ => ⟨φ.symm c, by rwa [(hφ (q t) _).1, φ.apply_symm_apply]⟩⟩
  obtain ⟨hadm, vm, ε, hε, hl, hr, hcase⟩ := hq t ht
  refine ⟨M.admissible_add_translation hh hadm, vm, ε, hε,
    fun u hu => ⟨(hl u hu).1, ?_⟩, fun u hu => ⟨(hr u hu).1, ?_⟩, ?_⟩
  · change q u + h = q t + h + (u - t) • vm
    rw [(hl u hu).2]; abel
  · change q u + h = q t + h + (u - t) • v t
    rw [(hr u hu).2]; abel
  · rcases hcase with ⟨hv, hno⟩ | ⟨c, hc, hneg, hrefl⟩
    · exact Or.inl ⟨hv, fun c hc => hno (φ c) ((hφ (q t) c).1.1 hc)⟩
    · have hn : M.normal (q t + h) (φ.symm c) = M.normal (q t) c := by
        unfold normal
        rw [(hφ (q t) (φ.symm c)).2, φ.apply_symm_apply]
      refine Or.inr ⟨φ.symm c, fun c' => ?_, ?_, ?_⟩
      · rw [(hφ (q t) c').1, hc, φ.eq_symm_apply]
      · rw [hn]; exact hneg
      · rw [hn]; exact hrefl

/-- Near a configuration a regular trajectory of unit speed is a billiard path among the walls that touch
this configuration. -/
theorem loco_wallPath {n : ℕ} {e : Fin n → Constraint ι ν} (he : Function.Injective e) {p : Conf ι ν}
    (hep : ∀ c, M.Active p c ↔ ∃ k, e k = c) {q v : ℝ → Conf ι ν} {a b : ℝ}
    (hreg : M.IsRegularTrajectoryOn (Icc a b) q v) (hv : ‖M.massIso (v a)‖ = 1)
    (hnear : ∀ t ∈ Icc a b, ∀ c, M.Active (q t) c → M.Active p c) :
    IsWallPath (fun k x => M.locoVal (M.massIso.symm x) (e k))
      (fun k x => M.massIso (M.grad (M.massIso.symm x) (e k))) a b (fun t => M.massIso (q t))
      fun t => M.massIso (v t) := by
  have hvalid : ∀ k, M.LocoValid (e k) := fun k => ((loco_active_iff p _).1 ((hep _).2 ⟨k, rfl⟩)).1
  intro t ht
  obtain ⟨hadm, vm, ε, hε, hl, hr, hcase⟩ := hreg t ht
  simp only [ContinuousLinearEquiv.symm_apply_apply]
  refine ⟨(loco_speed hreg ht).trans hv, fun k => loco_nonneg hadm (hvalid k), M.massIso vm, ε, hε,
    fun u hu => ⟨congrArg _ (hl u hu).1, ?_⟩, fun u hu => ⟨congrArg _ (hr u hu).1, ?_⟩, ?_⟩
  · rw [(hl u hu).2, map_add, map_smul]
  · rw [(hr u hu).2, map_add, map_smul]
  · rcases hcase with ⟨h1, hno⟩ | ⟨c, hc, hneg, hrefl⟩
    · exact Or.inl ⟨congrArg _ h1, fun k h2 => hno (e k) ((loco_active_iff _ _).2 ⟨hvalid k, h2⟩)⟩
    · obtain ⟨k, rfl⟩ := (hep c).1 (hnear t ht c ((hc c).2 rfl))
      refine Or.inr ⟨k, fun j => ⟨fun h2 => ?_, fun h2 => ?_⟩, ?_, ?_⟩
      · exact he ((hc (e j)).1 ((loco_active_iff _ _).2 ⟨hvalid j, h2⟩))
      · rw [h2]
        exact ((loco_active_iff _ _).1 ((hc (e k)).2 rfl)).2
      · rw [vker_massIso_inner]
        by_contra h2
        rw [not_lt] at h2
        have h3 : 0 ≤ M.massInner vm (M.normal (q t) (e k)) := by
          unfold normal
          rw [mInner_smul_right]
          exact mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) h2
        exact absurd hneg (not_lt.2 h3)
      · rw [hrefl, loco_reflect]

/-! ### The local and the uniform bound -/

section Bound

variable {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The number of collisions near one configuration is bounded. -/
theorem loco_local (hloc : LocalCollisionTheorem) (hM : M.Nondegenerate) {p : Conf ι ν}
    (hp : M.Admissible p) : ∃ ρ > (0 : ℝ), ∃ P : ℕ, ∀ (a b : ℝ) (q v : ℝ → Conf ι ν),
      M.IsRegularTrajectoryOn (Icc a b) q v → ‖M.massIso (v a)‖ = 1 →
      (∀ t ∈ Icc a b, q t ∈ Metric.ball p ρ) →
        ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ Icc a b ∧ ∃ c, M.Active (q t) c) → S.card ≤ P := by
  have hF : {c | M.Active p c}.Finite := (M.loco_finite p).subset fun c hc =>
    ⟨p, Metric.mem_ball_self one_pos, hc⟩
  let e : Fin hF.toFinset.card → Constraint ι ν := fun k => (hF.toFinset.equivFin.symm k).1
  have he : Function.Injective e := Subtype.val_injective.comp (Equiv.injective _)
  have hep : ∀ c, M.Active p c ↔ ∃ k, e k = c := fun c =>
    ⟨fun hc => ⟨hF.toFinset.equivFin ⟨c, hF.mem_toFinset.2 hc⟩, by simp [e]⟩, fun ⟨k, hk⟩ =>
      hk ▸ hF.mem_toFinset.1 (hF.toFinset.equivFin.symm k).2⟩
  have hact : ∀ k, M.Active p (e k) := fun k => (hep _).2 ⟨k, rfl⟩
  have hvalid : ∀ k, M.LocoValid (e k) := fun k => ((loco_active_iff p _).1 (hact k)).1
  obtain ⟨u, hu⟩ := loco_exists_inward hM hp
  have hconv : ∀ k, ConvexOn ℝ univ fun x => M.locoVal (M.massIso.symm x) (e k) := fun k =>
    (loco_convex (e k)).comp_linearMap (M.massIso.symm.toLinearEquiv.toLinearMap)
  have hgrad : ∀ k x, HasGradientAt (fun x => M.locoVal (M.massIso.symm x) (e k))
      (M.massIso (M.grad (M.massIso.symm x) (e k))) x := by
    intro k x
    obtain ⟨L, hL, hL'⟩ := M.loco_hasFDerivAt (M.massIso.symm x) (e k)
    refine loco_hasGradientAt M.massIso.symm.toContinuousLinearMap
      (f := fun q => M.locoVal q (e k)) hL fun z => ?_
    change L (M.massIso.symm z) = _
    rw [hL', ← vker_massIso_inner, ContinuousLinearEquiv.apply_symm_apply]
  have hcont : ∀ k, Continuous fun x => M.massIso (M.grad (M.massIso.symm x) (e k)) := fun k =>
    M.massIso.continuous.comp ((loco_continuous_grad (e k)).comp M.massIso.symm.continuous)
  have hne : ∀ k x, M.locoVal (M.massIso.symm x) (e k) = 0 →
      M.massIso (M.grad (M.massIso.symm x) (e k)) ≠ 0 := fun k x hx h0 =>
    loco_grad_ne ((loco_active_iff _ _).2 ⟨hvalid k, hx⟩) (M.massIso.map_eq_zero_iff.1 h0)
  obtain ⟨U, C, hU, hpU, hC, hnd⟩ := locm_nondegenerate hconv hgrad hcont (x := M.massIso p)
    (u := M.massIso u)
    (fun k => by
      rw [ContinuousLinearEquiv.symm_apply_apply]
      exact ((loco_active_iff _ _).1 (hact k)).2)
    (fun k => by
      rw [ContinuousLinearEquiv.symm_apply_apply, vker_massIso_inner]
      exact hu _ (hact k))
  obtain ⟨V, hV, P, hP⟩ := hloc _ _ _ _ hconv hgrad hcont hne U C (M.massIso p) hU hpU hC hnd
  obtain ⟨ρ, hρ, hball⟩ := Metric.mem_nhds_iff.1
    (Filter.inter_mem (M.massIso.continuous.continuousAt.preimage_mem_nhds hV)
      (M.loco_eventually_active p))
  refine ⟨ρ, hρ, P, fun a b q v hreg hv hq S hS => ?_⟩
  refine hP a b _ _ (loco_wallPath he hep hreg hv fun t ht => (hball (hq t ht)).2)
    (fun t ht => (hball (hq t ht)).1) S fun t ht => ⟨(hS t ht).1, ?_⟩
  obtain ⟨c, hc⟩ := (hS t ht).2
  obtain ⟨k, rfl⟩ := (hep c).1 ((hball (hq t (hS t ht).1)).2 c hc)
  refine ⟨k, ?_⟩
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact ((loco_active_iff _ _).1 hc).2

/-- The uniform collision bound of a non-degenerate physical system, from the published local bound. -/
theorem physicalCollisionBound_of_local (hloc : LocalCollisionTheorem) (hM : M.Nondegenerate) :
    ∃ (N₀ : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ M.PhysicalCollisionBound N₀ ε₀ := by
  set K : Set (Conf ι ν) := {q | M.Admissible q} ∩ {q | ∀ i s, q i s ∈ Icc 0 (M.len s)} with hK
  have hKc : IsCompact K := by
    have hbox : IsClosed {q : Conf ι ν | ∀ i s, q i s ∈ Icc 0 (M.len s)} := by
      simp only [ofPred_forall]
      exact isClosed_iInter fun i => isClosed_iInter fun s =>
        isClosed_Icc.preimage (continuous_ball_coord i s)
    have hB : IsCompact (Set.pi univ fun _ : ι => Set.pi univ fun s => Icc 0 (M.len s)) :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
    have hc : Continuous fun x : ι → Fin ν → ℝ => (fun i => WithLp.toLp 2 (x i) : Conf ι ν) := by
      fun_prop
    refine (hB.image hc).of_isClosed_subset (M.isClosed_admissible.inter hbox) fun q hq => ?_
    exact ⟨fun i s => q i s, fun i _ s _ => hq.2 i s, rfl⟩
  choose ρ hρ P hP using fun p : K => loco_local hloc hM p.2.1
  obtain ⟨T, hT⟩ := hKc.elim_finite_subcover (fun p : K => Metric.ball p.1 (ρ p))
    (fun _ => Metric.isOpen_ball) fun p hp => mem_iUnion.2 ⟨⟨p, hp⟩, Metric.mem_ball_self (hρ _)⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (ι := T)
    (c := fun i : T => Metric.ball i.1.1 (ρ i.1)) hKc (fun _ => Metric.isOpen_ball) fun p hp => by
      obtain ⟨i, hi, hpi⟩ := mem_iUnion₂.1 (hT hp)
      exact mem_iUnion.2 ⟨⟨i, hi⟩, hpi⟩
  obtain ⟨κ, hκ, hκ'⟩ := M.massIso.symm.toContinuousLinearMap.bound
  set N : ℕ := T.sup P with hN
  have hden : 0 < κ * (N + 1) := by positivity
  refine ⟨N + 1, δ / (κ * (N + 1)), div_pos hδ hden, ?_⟩
  intro q v a b hreg hZ hE τ hτ hgap
  by_contra hcon
  push Not at hcon
  have hmono : ∀ j, j < N + 1 → ∀ i < j, τ i < τ j := by
    intro j
    induction j with
    | zero => exact fun _ i hi => absurd hi (Nat.not_lt_zero i)
    | succ j ih =>
      intro hj i hi
      have h1 := (hgap j hj).1
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h2 | h2
      · exact (ih (by omega) i h2).trans h1
      · rw [h2]; exact h1
  have hlen : ∀ j, j < N + 1 → τ j - τ 0 ≤ j * (δ / (κ * (N + 1))) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hcon j hj
      have h2 := ih (by omega)
      push_cast
      linarith
  have h0 : τ 0 ∈ Icc a b := (hτ 0 (Nat.succ_pos N)).1
  have hNb : τ N ∈ Icc a b := (hτ N (Nat.lt_succ_self N)).1
  have hsub : Icc (τ 0) (τ N) ⊆ Icc a b := Icc_subset_Icc h0.1 hNb.2
  have hreg' : M.IsRegularTrajectoryOn (Icc (τ 0) (τ N)) q v := fun t ht => hreg t (hsub ht)
  have hva : ‖M.massIso (v a)‖ = 1 := by
    have h1 : M.massInner (v a) (v a) = 1 := by
      unfold kinetic at hE
      linarith
    rw [loco_mInner_self] at h1
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 h1
  have hv0 : ‖M.massIso (v (τ 0))‖ = 1 := (loco_speed hreg h0).trans hva
  obtain ⟨p, hp, hpbox, hproj⟩ := M.exists_bounded_representative (hreg _ h0).1
  have hh : -q (τ 0) + p ∈ M.translations := QuotientAddGroup.eq.1 hproj.symm
  obtain ⟨hregT, hactT⟩ := loco_translate hreg' hh
  obtain ⟨i, hi⟩ := hleb p ⟨hp, hpbox⟩
  have hnear : ∀ t ∈ Icc (τ 0) (τ N), q t + (-q (τ 0) + p) ∈ Metric.ball i.1.1 (ρ i.1) := by
    intro t ht
    refine hi (mem_ball_iff_norm.2 ?_)
    have h1 : q t + (-q (τ 0) + p) - p = M.massIso.symm (M.massIso (q t) - M.massIso (q (τ 0))) := by
      rw [← map_sub, ContinuousLinearEquiv.symm_apply_apply]
      abel
    rw [h1]
    refine (hκ' _).trans_lt ?_
    have h2 := loco_dist hreg' hv0 ht
    have h3 := hlen N (Nat.lt_succ_self N)
    have h4 : (N : ℝ) * (δ / (κ * (N + 1))) < δ / κ := by
      rw [mul_div_assoc', div_lt_div_iff₀ hden hκ]
      nlinarith [mul_pos hδ hκ]
    calc κ * ‖M.massIso (q t) - M.massIso (q (τ 0))‖ ≤ κ * (τ N - τ 0) :=
          mul_le_mul_of_nonneg_left (h2.trans (sub_le_sub_right ht.2 _)) hκ.le
      _ < κ * (δ / κ) := mul_lt_mul_of_pos_left (h3.trans_lt h4) hκ
      _ = δ := mul_div_cancel₀ _ hκ.ne'
  have hinj : Set.InjOn τ (Finset.range (N + 1) : Set ℕ) := by
    intro j hj j' hj' h1
    simp only [Finset.coe_range, mem_Iio] at hj hj'
    rcases lt_trichotomy j j' with h2 | h2 | h2
    · exact absurd h1 (hmono j' hj' j h2).ne
    · exact h2
    · exact absurd h1.symm (hmono j hj j' h2).ne
  have hcard := hP i.1 (τ 0) (τ N) _ v hregT hv0 hnear ((Finset.range (N + 1)).image τ) (by
    intro t ht
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 ht
    have hj' := Finset.mem_range.1 hj
    refine ⟨⟨?_, ?_⟩, hactT _ (hτ j hj').2⟩
    · rcases Nat.eq_zero_or_pos j with h1 | h1
      · rw [h1]
      · exact (hmono j hj' 0 h1).le
    · rcases (Nat.lt_succ_iff.1 hj').eq_or_lt with h1 | h1
      · rw [h1]
      · exact (hmono N (Nat.lt_succ_self N) j h1).le)
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at hcard
  have := Finset.le_sup (f := P) i.2
  omega

end Bound

end Model

end HardBallsBox
