-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Components
public import HardBallsBox.Proofs.BaireWall
public import HardBallsBox.Proofs.WallTransport
public import HardBallsBox.Proofs.WallConormal
public import HardBallsBox.Proofs.SingularChart
public import HardBallsBox.Proofs.Conormal
public import HardBallsBox.Proofs.Trajectory

/-!
# The exceptional family of the simple singularities

A state whose trajectory has a simple singularity follows, forward or backward in time, a finite
word up to a rational time shortly before the singularity, and then flies freely into a tangency or
a double contact. For a fixed word, a fixed rational time and fixed contacts the state at this time
is an analytic function of the initial state, whose derivative is the tangent map of the word, and
the singular states are zeros of an analytic function of it: the tangency polynomial, or the
difference of two hit times. The derivative at a zero is the pairing with `(a, σ a)`, where `a ≠ 0`
and `σ > 0` is the time that is left. Pulled back through the word the quadratic form of this
conormal does not decrease, hence it stays positive.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators ContDiff

namespace Model

namespace Sfam

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- There are countably many contacts. -/
theorem countable_contact : Countable M.Contact := by
  have h : Function.Injective fun c : M.Contact => (c.e.i, c.e.j, c.e.ε, c.n) := by
    rintro ⟨⟨i, j, ε, h1, h2⟩, n, h3⟩ ⟨⟨i', j', ε', h1', h2'⟩, n', h3'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  exact h.countable

/-! ### Lines that enter a cylinder -/

/-- The states whose line of flight enters the cylinder of `c` transversally. -/
@[expose] def enterDom (c : M.Contact) : Set (Conf ι ν × Conf ι ν) :=
  {z | c.e.relVel z.2 ≠ 0 ∧ 0 < inner ℝ (c.rel z.1) (c.e.relVel z.2) ^ 2 -
    ‖c.e.relVel z.2‖ ^ 2 * (‖c.rel z.1‖ ^ 2 - (2 * M.radius) ^ 2)}

theorem mem_enterDom (c : M.Contact) {z : Conf ι ν × Conf ι ν} {s : ℝ}
    (h : ‖c.rel (z.1 + s • z.2)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (z.1 + s • z.2)) (c.e.relVel z.2) < 0) :
    z ∈ enterDom c ∧ c.hitTime z = s := by
  refine ⟨⟨fun h0 => ?_, ?_⟩, c.hitTime_eq h h'⟩
  · rw [h0, inner_zero_right] at h'; exact lt_irrefl _ h'
  · rw [c.disc_eq h]; have := h'.ne; positivity

theorem enterDom_spec {c : M.Contact} {z : Conf ι ν × Conf ι ν} (hz : z ∈ enterDom c) :
    ‖c.rel (z.1 + c.hitTime z • z.2)‖ = 2 * M.radius ∧
      inner ℝ (c.rel (z.1 + c.hitTime z • z.2)) (c.e.relVel z.2) < 0 :=
  c.hitTime_spec hz.1 hz.2

theorem isOpen_enterDom (c : M.Contact) : IsOpen (enterDom c) := by
  have h1 := (c.sing_contDiff_rel (N := 0)).continuous
  have h2 := (c.sing_contDiff_relVel (N := 0)).continuous
  exact (isOpen_ne_fun h2 continuous_const).inter (isOpen_lt continuous_const
    (((h1.inner h2).pow 2).sub ((h2.norm.pow 2).mul ((h1.norm.pow 2).sub continuous_const))))

theorem contDiffAt_enterTime {c : M.Contact} {z : Conf ι ν × Conf ι ν} (hz : z ∈ enterDom c) :
    ContDiffAt ℝ ω c.hitTime z := c.sing_contDiffAt_hitTime hz.1 hz.2

theorem contDiffAt_enterPos {c : M.Contact} {z : Conf ι ν × Conf ι ν} (hz : z ∈ enterDom c) :
    ContDiffAt ℝ ω (fun y : Conf ι ν × Conf ι ν => y.1 + c.hitTime y • y.2) z :=
  contDiffAt_fst.add ((contDiffAt_enterTime hz).smul contDiffAt_snd)

theorem contDiffAt_enterLift {c : M.Contact} {z : Conf ι ν × Conf ι ν} (hz : z ∈ enterDom c) :
    ContDiffAt ℝ ω (fun y : Conf ι ν × Conf ι ν => c.e.lift (c.rel (y.1 + c.hitTime y • y.2))) z :=
  (liftL c.e).contDiff.contDiffAt.comp z
    (((relL c.e).contDiff.contDiffAt.comp z (contDiffAt_enterPos hz)).sub contDiffAt_const)

theorem contDiffAt_enterState {c : M.Contact} {z : Conf ι ν × Conf ι ν} (hz : z ∈ enterDom c) :
    ContDiffAt ℝ ω c.hitState z := by
  have h1 : ContDiffAt ℝ ω (fun y : Conf ι ν × Conf ι ν => c.rel (y.1 + c.hitTime y • y.2)) z :=
    ((relL c.e).contDiff.contDiffAt.comp z (contDiffAt_enterPos hz)).sub contDiffAt_const
  have h2 := (contDiffAt_const (c := 2 / (2 * M.radius) ^ 2)).mul
    (h1.inner ℝ (c.sing_contDiff_relVel (N := ω)).contDiffAt)
  refine (contDiffAt_enterPos hz).prodMk ?_
  refine (contDiffAt_snd.sub (h2.smul (contDiffAt_enterLift hz))).congr_of_eventuallyEq
    (Eventually.of_forall fun y => ?_)
  exact c.out_eq _ _

/-- The derivative of the hit time as a pairing with a multiple of the lifted normal. -/
theorem fderiv_enterTime {c : M.Contact} {z : Conf ι ν × Conf ι ν} (hz : z ∈ enterDom c)
    (ξ : Conf ι ν × Conf ι ν) :
    fderiv ℝ c.hitTime z ξ = M.massInner
      ((-(c.e.redMass * inner ℝ (c.rel (z.1 + c.hitTime z • z.2)) (c.e.relVel z.2))⁻¹) •
        c.e.lift (c.rel (z.1 + c.hitTime z • z.2))) (ξ.1 + c.hitTime z • ξ.2) := by
  obtain ⟨h1, h2⟩ := enterDom_spec hz
  obtain ⟨L, hL, hL'⟩ := c.hasFDerivAt_hitTime h1 h2
  have h3 : HasFDerivAt c.hitTime L z := hL
  rw [h3.fderiv, sing_mInner_smul_lift]
  change L (ξ.1, ξ.2) = _
  rw [hL', c.hitVar_apply]
  have h4 := (redMass_pos c.e).ne'
  have h5 := h2.ne
  field_simp

/-! ### The state at a fixed time -/

/-- The state at the time `T` after successive hits of the given contacts. -/
@[expose] noncomputable def run : List M.Contact → ℝ → Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν
  | [], T, x => (x.1 + T • x.2, x.2)
  | c :: cs, T, x => run cs (T - c.hitTime x) (c.hitState x)

theorem run_eq (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    run (l.map Prod.fst) (totalTime s l) (q, V) = endState q V s l := by
  induction l with
  | nil => intro q V s _; simp [run, endState, totalTime]
  | cons a l ih =>
    rintro q V s ⟨_, _, h1, h2, h3⟩
    have h4 : a.1.hitTime (q, V) = s := a.1.hitTime_eq h1.1 h2
    have h5 : a.1.hitState (q, V) = (q + s • V, a.1.out (q + s • V) V) := by
      rw [Contact.hitState, h4]
    rw [List.map_cons, run, h4, h5, totalTime_cons, add_sub_cancel_left, ih _ _ _ h3]
    rfl

theorem contDiffAt_run_joint (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ContDiffAt ℝ ω
      (fun p : ℝ × (Conf ι ν × Conf ι ν) => run (l.map Prod.fst) p.1 p.2)
      (totalTime s l, (q, V)) := by
  induction l with
  | nil =>
    intro q V s _
    have h1 : ContDiff ℝ ω fun p : ℝ × (Conf ι ν × Conf ι ν) => (p.2.1 + p.1 • p.2.2, p.2.2) :=
      ((contDiff_fst.comp contDiff_snd).add
        (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))).prodMk
        (contDiff_snd.comp contDiff_snd)
    exact h1.contDiffAt
  | cons a l ih =>
    rintro q V s ⟨_, _, h1, h2, h3⟩
    obtain ⟨hz, h4⟩ := mem_enterDom a.1 (z := (q, V)) h1.1 h2
    have h5 : a.1.hitState (q, V) = (q + s • V, a.1.out (q + s • V) V) := by
      rw [Contact.hitState, h4]
    set K : ℝ × (Conf ι ν × Conf ι ν) → ℝ × (Conf ι ν × Conf ι ν) :=
      fun p => (p.1 - a.1.hitTime p.2, a.1.hitState p.2) with hK
    have hK0 : K (totalTime s (a :: l), (q, V)) =
        (totalTime a.2 l, (q + s • V, a.1.out (q + s • V) V)) := by
      simp only [hK]
      rw [h4, h5, totalTime_cons, add_sub_cancel_left]
    have h6 : ContDiffAt ℝ ω K (totalTime s (a :: l), (q, V)) :=
      (contDiffAt_fst.sub (ContDiffAt.comp (g := a.1.hitTime) _ (contDiffAt_enterTime hz)
        contDiffAt_snd)).prodMk
        (ContDiffAt.comp (g := a.1.hitState) _ (contDiffAt_enterState hz) contDiffAt_snd)
    have h7 := ih _ _ _ h3
    rw [← hK0] at h7
    exact ContDiffAt.comp (totalTime s (a :: l), (q, V)) h7 h6

/-- The states in the interior that follow the given contacts and fly freely at the time `T`. -/
@[expose] def runDom (cs : List M.Contact) (T : ℝ) : Set (Conf ι ν × Conf ι ν) :=
  {x | M.UStrict x.1 ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), l.map Prod.fst = cs ∧
    Follows x.1 x.2 s l ∧ totalTime s l = T}

theorem isOpen_runDom (cs : List M.Contact) (T : ℝ) : IsOpen (runDom cs T) := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨q, V⟩ ⟨h0, s, l, hl, hF, hT⟩
  obtain ⟨F, _, _, h1⟩ := follows_persist_strict hF h0
  filter_upwards [h1] with z hz
  obtain ⟨h2, s', l', h3, h4, h5, _⟩ := hz
  exact ⟨h2, s', l', h3.trans hl, h4, h5.trans hT⟩

theorem contDiffAt_run {cs : List M.Contact} {T : ℝ} {x : Conf ι ν × Conf ι ν}
    (hx : x ∈ runDom cs T) : ContDiffAt ℝ ω (run cs T) x := by
  obtain ⟨_, s, l, rfl, hF, rfl⟩ := hx
  have h1 := contDiffAt_run_joint l x.1 x.2 s hF
  exact ContDiffAt.comp (g := fun p : ℝ × (Conf ι ν × Conf ι ν) => run (l.map Prod.fst) p.1 p.2)
    (f := fun y : Conf ι ν × Conf ι ν => (totalTime s l, y)) x h1
    (contDiffAt_const.prodMk contDiffAt_id)

/-- The derivative of the state at a fixed time is the tangent map of the word. -/
theorem hasFDerivAt_run {x : Conf ι ν × Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (h0 : M.UStrict x.1) (hF : Follows x.1 x.2 s l) :
    HasFDerivAt (run (l.map Prod.fst) (totalTime s l))
      (LinearMap.toContinuousLinearMap (tangentMap x.1 x.2 s l)) x := by
  obtain ⟨F, h1, _, h2⟩ := follows_persist_strict hF h0
  refine HasFDerivAt.congr_of_eventuallyEq h1 ?_
  filter_upwards [h2] with z hz
  obtain ⟨_, s', l', h3, h4, h5, h6⟩ := hz
  rw [← h6, ← run_eq l' z.1 z.2 s' h4, h3, h5]

/-! ### Conormals pulled back through a word -/

/-- Every conormal in `𝒵 × 𝒵` after a word is the transport of a conormal in `𝒵 × 𝒵` before it,
whose quadratic form is at least as large. -/
theorem exists_pullback (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ n' : Conf ι ν × Conf ι ν, n'.1 ∈ M.velSpace → n'.2 ∈ M.velSpace →
    ∃ n : Conf ι ν × Conf ι ν, n.1 ∈ M.velSpace ∧ n.2 ∈ M.velSpace ∧
      (∀ ξ, M.pair n' (tangentMap q V s l ξ) = M.pair n ξ) ∧ M.quadQ n' ≤ M.quadQ n := by
  have hfree : ∀ (s : ℝ), 0 < s → ∀ n' : Conf ι ν × Conf ι ν, n'.1 ∈ M.velSpace →
      n'.2 ∈ M.velSpace → ∃ n : Conf ι ν × Conf ι ν, n.1 ∈ M.velSpace ∧ n.2 ∈ M.velSpace ∧
        (∀ ξ, M.pair n' (freeMap ι ν s ξ) = M.pair n ξ) ∧ M.quadQ n' ≤ M.quadQ n := by
    rintro s hs ⟨z, w⟩ hz hw
    obtain ⟨h1, h2⟩ := conormal_free (M := M) s z (w + s • z)
    rw [add_sub_cancel_right] at h1 h2
    refine ⟨(z, w + s • z), hz, M.velSpace.add_mem hw (M.velSpace.smul_mem _ hz), h1, ?_⟩
    rw [h2]
    have := mul_nonneg hs.le (mInner_self_nonneg (M := M) z)
    linarith
  induction l with
  | nil => intro q V s hF n' h1 h2; exact hfree s hF.1 n' h1 h2
  | cons a l ih =>
    rintro q V s ⟨hs, _, h1, h2, h3⟩ n' hz' hw'
    obtain ⟨⟨z₁, w₁⟩, hz₁, hw₁, h4, h5⟩ := ih _ _ _ h3 n' hz' hw'
    simp only at hz₁ hw₁
    -- the collision
    set p := q + s • V with hp
    have hθ : a.1.theta p V w₁ ∈ M.velSpace := by rw [theta_apply]; exact kick_mem _ _ _ _
    obtain ⟨h6, h7, _, h8⟩ := conormal_collision a.1 p V (a.1.out p (z₁ + a.1.theta p V w₁))
      (a.1.out p w₁) h1.1 h2
    rw [out_out _ _ _ h1.1, out_out _ _ _ h1.1, add_sub_cancel_right] at h6 h7
    obtain ⟨n, hz, hw, h9, h10⟩ := hfree s hs
      (a.1.out p (z₁ + a.1.theta p V w₁), a.1.out p w₁)
      (out_mem _ _ (M.velSpace.add_mem hz₁ hθ)) (out_mem _ _ hw₁)
    refine ⟨n, hz, hw, fun ξ => ?_, ?_⟩
    · change M.pair n' (tangentMap p (a.1.out p V) a.2 l
        (a.1.tangent p V (freeMap ι ν s ξ))) = _
      rw [h4, h6, h9]
    · have := h8 w₁
      linarith

/-! ### The analytic tests of the two kinds of singularities -/

variable (M) in
/-- An analytic function on an open set of states, whose derivative at every zero is the pairing
with `(a, σ a)`, where `a ≠ 0` lies in `𝒵` and `σ > 0`. -/
@[expose] def IsTest (U : Set (Conf ι ν × Conf ι ν)) (φ : Conf ι ν × Conf ι ν → ℝ) : Prop :=
  IsOpen U ∧ (∀ z ∈ U, ContDiffAt ℝ ω φ z) ∧
    ∀ z ∈ U, φ z = 0 → ∃ σ > (0 : ℝ), ∃ a ∈ M.velSpace, a ≠ 0 ∧
      ∀ ξ, fderiv ℝ φ z ξ = M.massInner a (ξ.1 + σ • ξ.2)

/-- The states with the closest approach to the cylinder of `c` in the future. -/
@[expose] def tanDom (c : M.Contact) : Set (Conf ι ν × Conf ι ν) :=
  {z | c.e.relVel z.2 ≠ 0 ∧ inner ℝ (c.rel z.1) (c.e.relVel z.2) < 0}

theorem isTest_tan (c : M.Contact) : IsTest M (tanDom c) c.singPoly := by
  have hr := M.radius_pos
  have c1 := (c.sing_contDiff_rel (N := 0)).continuous
  have c2 := (c.sing_contDiff_relVel (N := 0)).continuous
  have h1 : IsOpen {z : Conf ι ν × Conf ι ν | c.e.relVel z.2 ≠ 0} :=
    isOpen_ne_fun c2 continuous_const
  have h2 : IsOpen {z : Conf ι ν × Conf ι ν | inner ℝ (c.rel z.1) (c.e.relVel z.2) < 0} :=
    isOpen_lt (c1.inner c2) continuous_const
  refine ⟨h1.inter h2,
    fun z _ => (c.contDiff_singPoly (N := ω)).contDiffAt, ?_⟩
  rintro z ⟨hU, hin⟩ h0
  have h1 := c.singTime_mul hU
  have h2 : 0 < ‖c.e.relVel z.2‖ ^ 2 := by positivity
  have hneg : c.singTime z < 0 := by
    by_contra h
    have := mul_nonneg (not_lt.1 h) h2.le
    linarith
  have hn := (c.singPoly_eq_zero_iff hU).1 h0
  have hμ := redMass_pos c.e
  refine ⟨-c.singTime z, by linarith, (2 * ‖c.e.relVel z.2‖ ^ 2 / c.e.redMass) •
    c.e.lift (c.rel (z.1 - c.singTime z • z.2)),
    M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)), fun h3 => ?_, fun ξ => ?_⟩
  · have h4 := (smul_eq_zero.1 h3).resolve_left (by positivity)
    have h5 := relVel_lift c.e (c.rel (z.1 - c.singTime z • z.2))
    rw [h4, map_zero] at h5
    rw [← h5, norm_zero] at hn
    linarith
  · rw [c.fderiv_singPoly hU h0, sing_mInner_smul_lift, neg_smul, ← sub_eq_add_neg]
    field_simp

/-- The states whose line enters the cylinders of `c₁` and `c₂` in the future, with linearly
independent normals. -/
@[expose] def dblDom (c₁ c₂ : M.Contact) : Set (Conf ι ν × Conf ι ν) :=
  {z | z ∈ enterDom c₁ ∧ z ∈ enterDom c₂ ∧ 0 < c₁.hitTime z ∧
    LinearIndependent ℝ ![c₁.e.lift (c₁.rel (z.1 + c₁.hitTime z • z.2)),
      c₂.e.lift (c₂.rel (z.1 + c₂.hitTime z • z.2))]}

theorem isTest_dbl (c₁ c₂ : M.Contact) :
    IsTest M (dblDom c₁ c₂) fun z => c₁.hitTime z - c₂.hitTime z := by
  refine ⟨?_, fun z hz => (contDiffAt_enterTime hz.1).sub (contDiffAt_enterTime hz.2.1), ?_⟩
  · rw [isOpen_iff_mem_nhds]
    rintro z ⟨h1, h2, h3, h4⟩
    have hc : ContinuousAt (fun y : Conf ι ν × Conf ι ν =>
        ![c₁.e.lift (c₁.rel (y.1 + c₁.hitTime y • y.2)),
          c₂.e.lift (c₂.rel (y.1 + c₂.hitTime y • y.2))]) z := by
      rw [continuousAt_pi]
      intro i
      fin_cases i
      · exact (contDiffAt_enterLift h1).continuousAt
      · exact (contDiffAt_enterLift h2).continuousAt
    have h5 := hc.eventually (isOpen_setOfPred_linearIndependent.mem_nhds h4)
    filter_upwards [(isOpen_enterDom c₁).mem_nhds h1, (isOpen_enterDom c₂).mem_nhds h2,
      (contDiffAt_enterTime h1).continuousAt.eventually (lt_mem_nhds h3), h5] with y y1 y2 y3 y4
    exact ⟨y1, y2, y3, y4⟩
  · rintro z ⟨h1, h2, h3, h4⟩ h0
    have h12 : c₂.hitTime z = c₁.hitTime z := (sub_eq_zero.1 h0).symm
    have d₁ := fderiv_enterTime h1
    have d₂ := fderiv_enterTime h2
    have i₁ := (enterDom_spec h1).2.ne
    have hμ := (redMass_pos c₁.e).ne'
    rw [h12] at h4 d₂
    refine ⟨c₁.hitTime z, h3,
      (-(c₁.e.redMass * inner ℝ (c₁.rel (z.1 + c₁.hitTime z • z.2)) (c₁.e.relVel z.2))⁻¹) •
          c₁.e.lift (c₁.rel (z.1 + c₁.hitTime z • z.2)) -
        (-(c₂.e.redMass * inner ℝ (c₂.rel (z.1 + c₁.hitTime z • z.2)) (c₂.e.relVel z.2))⁻¹) •
          c₂.e.lift (c₂.rel (z.1 + c₁.hitTime z • z.2)),
      M.velSpace.sub_mem (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _)))
        (M.velSpace.smul_mem _ (normalSpace_le _ (lift_mem _ _))), fun h5 => ?_, fun ξ => ?_⟩
    rotate_left 1
    · have h6 := ((contDiffAt_enterTime h1).differentiableAt (by simp)).hasFDerivAt.sub
        ((contDiffAt_enterTime h2).differentiableAt (by simp)).hasFDerivAt
      have h7 : fderiv ℝ (fun z => c₁.hitTime z - c₂.hitTime z) z = _ := HasFDerivAt.fderiv h6
      rw [h7, mInner_sub_left, ← d₁ ξ, ← d₂ ξ]
      rfl
    · rw [sub_eq_add_neg, ← neg_smul] at h5
      have h6 := (LinearIndependent.pair_iff.1 h4 _ _ h5).1
      exact neg_ne_zero.2 (inv_ne_zero (mul_ne_zero hμ i₁)) h6

/-! ### The exceptional functions -/

variable (M) in
/-- The lifted state with the velocity multiplied by `δ`, as a pair of vectors. -/
@[expose] noncomputable def scaleL (δ : ℝ) : M.LState →L[ℝ] (Conf ι ν × Conf ι ν) :=
  (ContinuousLinearMap.fst ℝ (Conf ι ν) M.velSpace).prod
    (δ • M.velSpace.subtypeL.comp (ContinuousLinearMap.snd ℝ (Conf ι ν) M.velSpace))

theorem scaleL_apply (δ : ℝ) (x : M.LState) : scaleL M δ x = (x.1, δ • x.2.1) := rfl

theorem isOpen_interiorStates : IsOpen M.interiorStates := by
  have h1 : IsOpen {q : Conf ι ν | M.UStrict q} := by
    have h2 := isOpen_avoid (M := M) (∅ : Set M.Contact)
    simp only [Set.mem_empty_iff_false, not_false_eq_true, true_imp_iff] at h2
    exact h2
  exact (h1.preimage continuous_fst).inter (isOpen_ne_fun continuous_snd continuous_const)

/-- The interior states that follow the word up to the time `T` and are then in the set `U`. -/
@[expose] def famDom (U : Set (Conf ι ν × Conf ι ν)) (cs : List M.Contact) (T δ : ℝ) :
    Set M.LState :=
  {x | x ∈ M.interiorStates ∧ scaleL M δ x ∈ runDom cs T ∧ run cs T (scaleL M δ x) ∈ U}

/-- The test function at the state at the time `T`. -/
@[expose] noncomputable def famFun (φ : Conf ι ν × Conf ι ν → ℝ) (cs : List M.Contact)
    (T δ : ℝ) (x : M.LState) : ℝ := φ (run cs T (scaleL M δ x))

theorem isOpen_famDom {U : Set (Conf ι ν × Conf ι ν)} (hU : IsOpen U) (cs : List M.Contact)
    (T δ : ℝ) : IsOpen (famDom U cs T δ) := by
  have h1 : ContinuousOn (run cs T) (runDom cs T) := fun x hx =>
    (contDiffAt_run hx).continuousAt.continuousWithinAt
  exact isOpen_interiorStates.inter
    ((h1.isOpen_inter_preimage (isOpen_runDom cs T) hU).preimage (scaleL M δ).continuous)

/-- The conormal of a test function, pulled back through the word. -/
theorem famFun_conormal {U : Set (Conf ι ν × Conf ι ν)} {φ : Conf ι ν × Conf ι ν → ℝ}
    (h : IsTest M U φ) {cs : List M.Contact} {T δ : ℝ} (hδ : δ ≠ 0) {x : M.LState}
    (hx : x ∈ famDom U cs T δ) (h0 : famFun φ cs T δ x = 0) :
    ∃ z ∈ M.velSpace, ∃ w ∈ M.velSpace, M.massInner z w ≠ 0 ∧
      ∀ ξ : M.LState, fderiv ℝ (famFun φ cs T δ) x ξ =
        M.massInner z ξ.1 + M.massInner w ξ.2.1 := by
  obtain ⟨_, hU, hd⟩ := h
  obtain ⟨_, ⟨hs, s, l, rfl, hF, rfl⟩, h3⟩ := hx
  obtain ⟨σ, hσ, a, ha, ha0, hφ⟩ := hd _ h3 h0
  obtain ⟨n, hn1, hn2, hn3, hn4⟩ := exists_pullback l _ _ s hF (a, σ • a) ha
    (M.velSpace.smul_mem _ ha)
  have hQ : 0 < M.quadQ n := by
    refine lt_of_lt_of_le ?_ hn4
    change 0 < M.massInner a (σ • a)
    rw [mInner_smul_right]
    exact mul_pos hσ (mInner_self_pos ha0)
  refine ⟨n.1, hn1, δ • n.2, M.velSpace.smul_mem _ hn2, ?_, fun ξ => ?_⟩
  · rw [mInner_smul_right]
    exact mul_ne_zero hδ hQ.ne'
  · have h4 := ((hU _ h3).differentiableAt (by simp)).hasFDerivAt
    have h5 : HasFDerivAt (famFun φ (l.map Prod.fst) (totalTime s l) δ) _ x :=
      (h4.comp (scaleL M δ x) (hasFDerivAt_run hs hF)).comp x (scaleL M δ).hasFDerivAt
    rw [h5.fderiv]
    change fderiv ℝ φ _ (tangentMap _ _ s l (scaleL M δ ξ)) = _
    have h6 := hn3 (scaleL M δ ξ)
    rw [hφ, mInner_add_right, mInner_smul_right]
    simp only [pair, mInner_smul_left] at h6
    rw [h6, scaleL_apply]
    simp only [mInner_smul_right, mInner_smul_left]

theorem isExceptional_fam {U : Set (Conf ι ν × Conf ι ν)} {φ : Conf ι ν × Conf ι ν → ℝ}
    (h : IsTest M U φ) (cs : List M.Contact) (T : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    IsExceptional (famDom U cs T δ) (famFun φ cs T δ) := by
  have hcd : ∀ x ∈ famDom U cs T δ, ContDiffAt ℝ ω (famFun φ cs T δ) x := by
    rintro x ⟨_, h2, h3⟩
    exact ((h.2.1 _ h3).comp (scaleL M δ x) (contDiffAt_run h2)).comp x
      (scaleL M δ).contDiff.contDiffAt
  refine ⟨isOpen_famDom h.1 cs T δ, fun x hx => hx.1, fun x hx => (hcd x hx).analyticAt,
    fun x hx => ?_, Or.inr (Or.inr fun x hx h0 => famFun_conormal h hδ hx h0)⟩
  by_cases h0 : famFun φ cs T δ x = 0
  · obtain ⟨z, _, w, _, hzw, hd⟩ := famFun_conormal h hδ hx h0
    intro hcon
    have h1 : famFun φ cs T δ =ᶠ[𝓝 x] fun _ => (0 : ℝ) := by
      filter_upwards [hcon] with y hy
      exact not_not.1 hy
    have h2 := hd (z, 0)
    rw [h1.fderiv_eq] at h2
    have hz : z ≠ 0 := by
      rintro rfl
      apply hzw
      simpa only [zero_smul, zero_mul] using mInner_smul_left (M := M) 0 (0 : Conf ι ν) w
    have h3 := mInner_self_pos (M := M) hz
    have h4 : M.massInner w (((0 : M.velSpace) : Conf ι ν)) = 0 := by
      have h5 := mInner_smul_right (M := M) 0 w (0 : Conf ι ν)
      rwa [zero_smul, zero_mul] at h5
    simp only [fderiv_fun_const, zero_apply] at h2
    rw [h4] at h2
    linarith
  · exact ((hcd x hx).continuousAt.eventually_ne h0).frequently

theorem isExceptional_empty (g : M.LState → ℝ) : IsExceptional (∅ : Set M.LState) g :=
  ⟨isOpen_empty, empty_subset _, fun _ hx => absurd hx (notMem_empty _),
    fun _ hx => absurd hx (notMem_empty _),
    Or.inr (Or.inr fun _ hx => absurd hx (notMem_empty _))⟩

/-! ### Reversal of a trajectory -/

theorem left_unique {v : ℝ → Conf ι ν} {t a b : ℝ} {w w' : Conf ι ν} (ha : a < t)
    (hb : b < t) (h : ∀ u ∈ Ioo a t, v u = w) (h' : ∀ u ∈ Ioo b t, v u = w') : w = w' := by
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt ha hb)
  rw [← h u ⟨(le_max_left _ _).trans_lt hu1, hu2⟩, h' u ⟨(le_max_right _ _).trans_lt hu1, hu2⟩]

/-- The reversal of a trajectory that is regular after the time `t₀`. -/
theorem exists_reversed {q v : ℝ → Conf ι ν} {t₀ : ℝ}
    (h : M.IsURegularTrajectoryOn (Ioi t₀) q v) :
    ∃ w : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Iio (-t₀)) (fun u => q (-u)) w ∧
      ∀ t < -t₀, M.UStrict (q (-t)) → w t = -v (-t) := by
  have h' : ∀ t, t₀ < t → ∃ vm : Conf ι ν, ∃ ε : ℝ, (0 < ε ∧ ε ≤ t - t₀) ∧
      (∀ u ∈ Ioo (t - ε) t, v u = vm ∧ q u = q t + (u - t) • vm) ∧
      (∀ u ∈ Ico t (t + ε), v u = v t ∧ q u = q t + (u - t) • v t) ∧
      ((v t = vm ∧ M.UStrict (q t)) ∨ ∃ c : M.Contact, c.Only (q t) ∧
        inner ℝ (c.rel (q t)) (c.e.relVel vm) < 0 ∧ v t = c.out (q t) vm) := by
    intro t ht
    obtain ⟨vm, ε, hε, hl, hr, hc⟩ := (regularOn_iff _ _ _).1 h t ht
    refine ⟨vm, min ε (t - t₀), ⟨lt_min hε (sub_pos.2 ht), min_le_right _ _⟩, fun u hu => ?_,
      fun u hu => ?_, hc⟩
    · exact hl u ⟨by linarith [hu.1, min_le_left ε (t - t₀)], hu.2⟩
    · exact hr u ⟨hu.1, by linarith [hu.2, min_le_left ε (t - t₀)]⟩
  choose! vm ε hε hl hr hcase using h'
  have hleft : ∀ t, t₀ < t → ∀ u ∈ Ioo (t - ε t) t, vm u = vm t := by
    intro t ht u hu
    have hu0 : t₀ < u := by linarith [hu.1, (hε t ht).2]
    exact left_unique (v := v) (sub_lt_self u (hε u hu0).1) hu.1
      (fun z hz => (hl u hu0 z hz).1) fun z hz => (hl t ht z ⟨hz.1, hz.2.trans hu.2⟩).1
  have hright : ∀ t, t₀ < t → ∀ u ∈ Ioo t (t + ε t), vm u = v t := by
    intro t ht u hu
    have hu0 : t₀ < u := ht.trans hu.1
    exact left_unique (v := v) (sub_lt_self u (hε u hu0).1) hu.1
      (fun z hz => (hl u hu0 z hz).1) fun z hz => (hr t ht z ⟨hz.1.le, hz.2.trans hu.2⟩).1
  refine ⟨fun t => -vm (-t), (regularOn_iff _ _ _).2 fun t ht => ?_, fun t ht hs => ?_⟩
  · have ht' : t₀ < -t := by linarith [mem_Iio.1 ht]
    refine ⟨-v (-t), ε (-t), (hε (-t) ht').1, fun u hu => ?_, fun u hu => ?_, ?_⟩
    · have hu' : -u ∈ Ioo (-t) (-t + ε (-t)) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      refine ⟨by simp only [hright (-t) ht' (-u) hu'], ?_⟩
      simp only
      rw [(hr (-t) ht' (-u) ⟨hu'.1.le, hu'.2⟩).2]; module
    · rcases hu.1.eq_or_lt with rfl | hu1
      · simp
      have hu' : -u ∈ Ioo (-t - ε (-t)) (-t) := ⟨by linarith [hu.2], by linarith⟩
      refine ⟨by simp only [hleft (-t) ht' (-u) hu'], ?_⟩
      simp only
      rw [(hl (-t) ht' (-u) hu').2]; module
    · rcases hcase (-t) ht' with ⟨h1, h2⟩ | ⟨c, h1, h2, h3⟩
      · exact Or.inl ⟨by simp only [h1], h2⟩
      · refine Or.inr ⟨c, h1, ?_, ?_⟩
        · rw [map_neg, inner_neg_right, h3, c.inner_rel_out _ _ h1.1]
          linarith
        · have h4 : c.out (q (-t)) (-v (-t)) = -c.out (q (-t)) (v (-t)) := map_neg _ _
          simp only
          rw [h4, h3, out_out c _ _ h1.1]
  · have ht' : t₀ < -t := by linarith
    rcases hcase (-t) ht' with ⟨h1, -⟩ | ⟨c, h1, -, -⟩
    · simp only [h1]
    · exact absurd h1.1 (hs c).ne'

/-! ### The covering -/

/-- A regular trajectory between two free times follows a word. -/
theorem exists_run {q v : ℝ → Conf ι ν} {T : ℝ} (hT : 0 < T)
    (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v) (h0 : M.UStrict (q 0))
    (h1 : M.UStrict (q T)) :
    ∃ cs : List M.Contact, (q 0, v 0) ∈ runDom cs T ∧ run cs T (q 0, v 0) = (q T, v T) := by
  obtain ⟨s, l, h2, h3, h4, h5, _⟩ := exists_follows_of_regular hT hreg ((ustrict_iff _).1 h0).2
    ((ustrict_iff _).1 h1).2
  refine ⟨l.map Prod.fst, ⟨h2, s, l, rfl, h3, h4⟩, ?_⟩
  rw [← h5, ← run_eq l _ _ s h3, h4]

/-- A simple singularity is not in the interior. -/
theorem not_strict_of_singular {q V : Conf ι ν} (h : M.SimpleSingular q V) : ¬ M.UStrict q := by
  intro hs
  rcases h with ⟨c, h1, _⟩ | ⟨c, _, _, h1, _⟩
  · exact (hs c).ne' h1.1
  · exact (hs c).ne' h1

/-- A state whose trajectory has a simple singularity follows, in one direction of time, a word up to
a rational time, and flies then freely into the singularity. -/
theorem exists_run_to_singular {x : M.LState} (hx : x ∈ M.interiorStates) {q v : ℝ → Conf ι ν}
    {t₀ : ℝ} (h : M.IsSingularTrajectory q v t₀) (h0 : (q 0, v 0) = (x.1, x.2.1)) :
    ∃ (b : Bool) (T : ℚ) (cs : List M.Contact) (y V : Conf ι ν) (σ : ℝ),
      scaleL M (if b then 1 else -1) x ∈ runDom cs T ∧
      run cs T (scaleL M (if b then 1 else -1) x) = (y, V) ∧ 0 < σ ∧
      M.SimpleSingular (y + σ • V) (-V) := by
  obtain ⟨hpast, hfut, V, ε, hε, hl, hr, hb1, hb2, _⟩ := h
  obtain ⟨hq0, hv0⟩ := Prod.mk.inj h0
  have hs0 : M.UStrict (q 0) := by rw [hq0]; exact hx.1
  rcases lt_trichotomy t₀ 0 with ht | ht | ht
  · -- the singularity lies in the past
    obtain ⟨w, hw, hw'⟩ := exists_reversed hfut
    obtain ⟨T, hT1, hT2⟩ := exists_rat_btwn
      (max_lt (neg_pos.2 ht) (sub_lt_self (-t₀) hε) : max 0 (-t₀ - ε) < -t₀)
    have hT0 : (0 : ℝ) < T := (le_max_left _ _).trans_lt hT1
    have hTε : -t₀ - ε < T := (le_max_right _ _).trans_lt hT1
    obtain ⟨h1, h2⟩ := hr (-T) ⟨by linarith, by linarith⟩
    have hsT : M.UStrict (q (-T)) := by
      refine ((regularOn_iff _ _ _).1 hfut (-T) (mem_Ioi.2 (by linarith))).strict (a := t₀)
        (by linarith) fun u hu => ?_
      rw [h1, (hr u ⟨hu.1.le, by linarith [hu.2]⟩).1]
    obtain ⟨cs, h3, h4⟩ := exists_run (q := fun u => q (-u)) (v := w) hT0
      (fun t ht' => hw t (mem_Iio.2 (by linarith [ht'.2]))) (by simpa using hs0) hsT
    have hw0 : w 0 = -v 0 := by
      have := hw' 0 (by linarith) (by simpa using hs0)
      simpa using this
    have hx' : scaleL M (if false then 1 else -1) x = (q (-0), w 0) := by
      rw [scaleL_apply, hw0, neg_zero, hq0, hv0]
      simp
    refine ⟨false, T, cs, q (-T), w T, -T - t₀, by rw [hx']; exact h3, by rw [hx']; exact h4,
      by linarith, ?_⟩
    rw [hw' T hT2 hsT, h1, h2, neg_neg]
    convert hb1 using 1
    module
  · -- the present state is not singular
    subst ht
    exact absurd hs0 (not_strict_of_singular hb1)
  · -- the singularity lies in the future
    obtain ⟨T, hT1, hT2⟩ := exists_rat_btwn (max_lt ht (sub_lt_self t₀ hε))
    have hT0 : (0 : ℝ) < T := (le_max_left _ _).trans_lt hT1
    have hTε : t₀ - ε < T := (le_max_right _ _).trans_lt hT1
    obtain ⟨h1, h2⟩ := hl T ⟨hTε, hT2⟩
    have hsT : M.UStrict (q T) := by
      refine ((regularOn_iff _ _ _).1 hpast T hT2).strict hTε fun u hu => ?_
      rw [h1, (hl u ⟨hu.1, hu.2.trans hT2⟩).1]
    obtain ⟨cs, h3, h4⟩ := exists_run hT0
      (fun t ht' => hpast t (mem_Iio.2 (ht'.2.trans_lt hT2))) hs0 hsT
    have hx' : scaleL M (if true then 1 else -1) x = (q 0, v 0) := by
      rw [scaleL_apply, h0]
      simp
    refine ⟨true, T, cs, q T, v T, t₀ - T, by rw [hx']; exact h3, by rw [hx']; exact h4,
      by linarith, ?_⟩
    rw [h1, h2]
    convert hb2 using 1
    module

/-- The test set of a tangency or of a double contact. -/
@[expose] def testDom : M.Contact ⊕ M.Contact × M.Contact → Set (Conf ι ν × Conf ι ν)
  | .inl c => tanDom c
  | .inr c => dblDom c.1 c.2

/-- The test function of a tangency or of a double contact. -/
@[expose] noncomputable def testFun :
    M.Contact ⊕ M.Contact × M.Contact → Conf ι ν × Conf ι ν → ℝ
  | .inl c => c.singPoly
  | .inr c => fun z => c.1.hitTime z - c.2.hitTime z

theorem isTest_test (k : M.Contact ⊕ M.Contact × M.Contact) : IsTest M (testDom k) (testFun k) := by
  rcases k with c | c
  · exact isTest_tan c
  · exact isTest_dbl c.1 c.2

/-- A state that flies into a simple singularity is a zero of one of the tests. -/
theorem exists_test {y V : Conf ι ν} {σ : ℝ} (hσ : 0 < σ)
    (h : M.SimpleSingular (y + σ • V) (-V)) :
    ∃ k : M.Contact ⊕ M.Contact × M.Contact, (y, V) ∈ testDom k ∧ testFun k (y, V) = 0 := by
  rcases h with ⟨c, h1, h2, h3⟩ | ⟨c₁, c₂, _, h1, h2, _, h3, h4, h5⟩
  · have hU : c.e.relVel V ≠ 0 := by
      intro h; rw [map_neg, h, neg_zero] at h3; exact h3 rfl
    have h4 : inner ℝ (c.rel (y + σ • V)) (c.e.relVel V) = 0 := by
      rwa [map_neg, inner_neg_right, neg_eq_zero] at h2
    have h5 : c.singTime (y, V) = -σ := by
      refine c.singTime_eq (x := (y, V)) hU ?_
      rw [neg_smul, sub_neg_eq_add]; exact h4
    have h6 : 0 < ‖c.e.relVel V‖ ^ 2 := by positivity
    refine ⟨.inl c, ⟨hU, ?_⟩, ?_⟩
    · have h7 := c.singTime_mul (x := (y, V)) hU
      rw [h5] at h7
      rw [← h7]
      have := mul_pos hσ h6
      simp only
      linarith
    · refine (c.singPoly_eq_zero_iff (x := (y, V)) hU).2 ?_
      rw [h5, neg_smul, sub_neg_eq_add]
      exact h1.1
  · rw [map_neg, inner_neg_right, neg_pos] at h4 h5
    obtain ⟨a1, a2⟩ := mem_enterDom c₁ (z := (y, V)) h1 h4
    obtain ⟨b1, b2⟩ := mem_enterDom c₂ (z := (y, V)) h2 h5
    refine ⟨.inr (c₁, c₂), ⟨a1, b1, ?_, ?_⟩, ?_⟩
    · simp only [a2]; exact hσ
    · simp only [a2, b2]; exact h3
    · change c₁.hitTime (y, V) - c₂.hitTime (y, V) = 0
      rw [a2, b2, sub_self]

/-- The states whose trajectory has a simple singularity, with a regular trajectory between it and the
present, are covered by countably many exceptional zero sets. -/
theorem exists_singular_family :
    ∃ (O : ℕ → Set M.LState) (g : ℕ → M.LState → ℝ), (∀ j, IsExceptional (O j) (g j)) ∧
      ∀ x ∈ M.interiorStates, (∃ q v t₀, M.IsSingularTrajectory q v t₀ ∧
        (q 0, v 0) = (x.1, x.2.1)) → ∃ j, x ∈ O j ∧ g j x = 0 := by
  have hc := countable_contact (M := M)
  obtain ⟨f, hf⟩ := exists_surjective_nat
    (Option (Bool × ℚ × List M.Contact × (M.Contact ⊕ M.Contact × M.Contact)))
  refine ⟨fun j => (f j).elim ∅ fun k =>
      famDom (testDom k.2.2.2) k.2.2.1 k.2.1 (if k.1 then 1 else -1),
    fun j => (f j).elim (fun _ => 0) fun k =>
      famFun (testFun k.2.2.2) k.2.2.1 k.2.1 (if k.1 then 1 else -1), fun j => ?_, ?_⟩
  · beta_reduce
    rcases f j with _ | k
    · exact isExceptional_empty _
    · have hδ : (if k.1 then (1 : ℝ) else -1) ≠ 0 := by split_ifs <;> norm_num
      exact isExceptional_fam (isTest_test k.2.2.2) _ _ hδ
  · rintro x hx ⟨q, v, t₀, h1, h2⟩
    obtain ⟨b, T, cs, y, V, σ, h3, h4, hσ, h5⟩ := exists_run_to_singular hx h1 h2
    obtain ⟨k, h6, h7⟩ := exists_test hσ h5
    obtain ⟨j, hj⟩ := hf (some (b, T, cs, k))
    refine ⟨j, ?_⟩
    simp only [hj, Option.elim_some]
    exact ⟨⟨hx, h3, by rw [h4]; exact h6⟩, by rw [famFun, h4]; exact h7⟩

end Sfam

alias exists_singular_family := Sfam.exists_singular_family

end Model

end HardBallsBox
