-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.System
public import HardBallsBox.Proofs.Conormal
public import HardBallsBox.Proofs.Trajectory
public import HardBallsBox.Proofs.Persistence
public import HardBallsBox.Proofs.Liouville

/-!
# Simple transverse wall crossings of almost every trajectory

For almost every state no ball coordinate is on a fold at a collision, at most one coordinate is on
a fold at any time, and it crosses the fold with nonzero speed.

A flight between two collisions is written as `u ↦ q + u V` with the clock of the whole trajectory,
so that a collision is a map `crossBounce` of the pairs `(q, V)`. Followed by the reversal of the velocity
it is an involution of an open set, hence preimages of null sets are null. In one flight the
exceptional states form a set that meets every line in a suitable fixed direction in at most two
points. The exceptional sets are invariant under the change of speed and under the common
translations along the periodic axes, and pass to the unfolded phase space by Fubini's theorem.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

/-! ### Two general facts on null sets -/

/-- A measurable set that meets every line in a fixed direction in a countable set is null. -/
theorem crossing_null_of_lines {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]
    {N : Set E} (hN : MeasurableSet N) (e : E) (h : ∀ x, {a : ℝ | x + a • e ∈ N}.Countable) :
    μ N = 0 := by
  have h1 : ∀ᵐ y ∂μ, y ∈ Nᶜ := by
    refine ae_mem_of_ae_add_linearMap_mem (LinearMap.toSpanSingleton ℝ E e) (volume : Measure ℝ) μ
      hN.compl fun x => ?_
    have h2 : (volume : Measure ℝ) {a : ℝ | x + a • e ∈ N} = 0 := (h x).measure_zero _
    rw [ae_iff]
    convert h2 using 2
    ext a
    simp
  rw [ae_iff] at h1
  simpa using h1

/-- A measurable set of a quotient group is null when its preimage is null. -/
theorem crossing_null_quotient {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    (H : AddSubgroup G) [MeasurableSpace (G ⧸ H)] [BorelSpace (G ⧸ H)] (μ : Measure G) [SFinite μ]
    [μ.IsAddRightInvariant] (hμ : μ ≠ 0) (m : Measure (G ⧸ H)) [SFinite m] [m.IsAddLeftInvariant]
    {A : Set (G ⧸ H)} (hA : MeasurableSet A) (h : μ {g : G | (g : G ⧸ H) ∈ A} = 0) : m A = 0 := by
  have hc : Continuous fun z : G × (G ⧸ H) => (z.1 : G ⧸ H) + z.2 :=
    (QuotientAddGroup.continuous_mk.comp continuous_fst).add continuous_snd
  have hB : MeasurableSet {z : G × (G ⧸ H) | (z.1 : G ⧸ H) + z.2 ∈ A} := hc.measurable hA
  have h1 : (μ.prod m) {z : G × (G ⧸ H) | (z.1 : G ⧸ H) + z.2 ∈ A} = 0 := by
    rw [Measure.prod_apply_symm hB, lintegral_eq_zero_of_ae_eq_zero]
    refine Eventually.of_forall fun y => ?_
    obtain ⟨g₀, rfl⟩ := QuotientAddGroup.mk_surjective y
    change μ ((fun g => g + g₀) ⁻¹' {g : G | (g : G ⧸ H) ∈ A}) = 0
    rw [measure_preimage_add_right, h]
  have h2 := Measure.measure_ae_null_of_prod_null h1
  have h3 : ∀ᵐ g ∂μ, m A = 0 := by
    filter_upwards [h2] with g hg
    have : Prod.mk g ⁻¹' {z : G × (G ⧸ H) | (z.1 : G ⧸ H) + z.2 ∈ A} =
        (fun x => (g : G ⧸ H) + x) ⁻¹' A := rfl
    rw [this, measure_preimage_add] at hg
    exact hg
  have : (ae μ).NeBot := ae_neBot.2 hμ
  exact h3.exists.choose_spec

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### One collision with the clock of the whole trajectory -/

/-- The flight after the collision with `c`, for the flight `u ↦ x.1 + u • x.2` before it. -/
noncomputable def Contact.crossBounce (c : M.Contact) (x : Conf ι ν × Conf ι ν) : Conf ι ν × Conf ι ν :=
  (x.1 + c.hitTime x • x.2 - c.hitTime x • c.out (x.1 + c.hitTime x • x.2) x.2,
    c.out (x.1 + c.hitTime x • x.2) x.2)

/-- The flights that enter the cylinder of `c` transversally. -/
def Contact.crossDom (c : M.Contact) : Set (Conf ι ν × Conf ι ν) :=
  {x | c.e.relVel x.2 ≠ 0 ∧ 0 < inner ℝ (c.rel x.1) (c.e.relVel x.2) ^ 2 -
    ‖c.e.relVel x.2‖ ^ 2 * (‖c.rel x.1‖ ^ 2 - (2 * M.radius) ^ 2)}

theorem Contact.crossDom_spec {c : M.Contact} {x : Conf ι ν × Conf ι ν} (hx : x ∈ c.crossDom) :
    ‖c.rel (x.1 + c.hitTime x • x.2)‖ = 2 * M.radius ∧
      inner ℝ (c.rel (x.1 + c.hitTime x • x.2)) (c.e.relVel x.2) < 0 :=
  c.hitTime_spec hx.1 hx.2

theorem Contact.mem_crossDom {c : M.Contact} {x : Conf ι ν × Conf ι ν} {s : ℝ}
    (h : ‖c.rel (x.1 + s • x.2)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (x.1 + s • x.2)) (c.e.relVel x.2) < 0) :
    x ∈ c.crossDom ∧ c.hitTime x = s := by
  refine ⟨⟨fun h0 => ?_, ?_⟩, c.hitTime_eq h h'⟩
  · rw [h0, inner_zero_right] at h'; exact lt_irrefl _ h'
  · rw [c.disc_eq h]; have := h'.ne; positivity

theorem Contact.cross_out_congr (c : M.Contact) {p p' : Conf ι ν} (h : c.rel p = c.rel p')
    (V : Conf ι ν) : c.out p V = c.out p' V := by
  rw [c.out_eq, c.out_eq, h]

theorem Contact.cross_out_smul (c : M.Contact) (p V : Conf ι ν) (a : ℝ) :
    c.out p (a • V) = a • c.out p V := by
  unfold Contact.out; rw [map_smul]

/-- The reversal of the velocity. -/
def crossFlip (x : Conf ι ν × Conf ι ν) : Conf ι ν × Conf ι ν := (x.1, -x.2)

/-- The collision followed by the reversal of the velocity is an involution. -/
theorem Contact.crossBounce_flip {c : M.Contact} {x : Conf ι ν × Conf ι ν} (hx : x ∈ c.crossDom) :
    crossFlip (c.crossBounce x) ∈ c.crossDom ∧ c.crossBounce (crossFlip (c.crossBounce x)) = crossFlip x := by
  obtain ⟨h1, h2⟩ := c.crossDom_spec hx
  set τ := c.hitTime x with hτ
  set p := x.1 + τ • x.2 with hp
  set V' := c.out p x.2 with hV'
  have hb : crossFlip (c.crossBounce x) = (p - τ • V', -V') := rfl
  have hpos : (crossFlip (c.crossBounce x)).1 + (-τ) • (crossFlip (c.crossBounce x)).2 = p := by
    rw [hb]; module
  have hrev : c.e.relVel (crossFlip (c.crossBounce x)).2 = -c.e.relVel V' := by rw [hb]; simp
  have h3 : inner ℝ (c.rel p) (c.e.relVel (crossFlip (c.crossBounce x)).2) < 0 := by
    rw [hrev, inner_neg_right, hV', c.inner_rel_out p x.2 h1]
    linarith
  obtain ⟨h4, h5⟩ := c.mem_crossDom (x := crossFlip (c.crossBounce x)) (s := -τ) (by rw [hpos, h1])
    (by rw [hpos]; exact h3)
  refine ⟨h4, ?_⟩
  have h6 : c.out p (crossFlip (c.crossBounce x)).2 = -x.2 := by
    have h7 : (crossFlip (c.crossBounce x)).2 = (-1 : ℝ) • V' := by rw [hb]; simp
    rw [h7, c.cross_out_smul, hV', out_out c p x.2 h1]; simp
  have h7 : ∀ y : Conf ι ν × Conf ι ν, c.crossBounce y =
      (y.1 + c.hitTime y • y.2 - c.hitTime y • c.out (y.1 + c.hitTime y • y.2) y.2,
        c.out (y.1 + c.hitTime y • y.2) y.2) := fun _ => rfl
  rw [h7 (crossFlip (c.crossBounce x)), h5]
  rw [hpos, h6]
  refine Prod.ext ?_ rfl
  change p - (-τ) • (-x.2) = x.1
  rw [hp]; module

/-! ### Changes of speed and common translations -/

/-- A change of speed together with a translation. -/
def crossShift (h : Conf ι ν) (a : ℝ) (x : Conf ι ν × Conf ι ν) : Conf ι ν × Conf ι ν :=
  (x.1 + h, a • x.2)

theorem Contact.crossBounce_shift {c : M.Contact} {h : Conf ι ν} (hh : c.e.relVel h = 0) {a : ℝ}
    (ha : 0 < a) {x : Conf ι ν × Conf ι ν} (hx : x ∈ c.crossDom) :
    crossShift h a x ∈ c.crossDom ∧ c.hitTime (crossShift h a x) = a⁻¹ * c.hitTime x ∧
      c.crossBounce (crossShift h a x) = crossShift h a (c.crossBounce x) := by
  obtain ⟨h1, h2⟩ := c.crossDom_spec hx
  set τ := c.hitTime x with hτ
  set p := x.1 + τ • x.2 with hp
  have hpos : (crossShift h a x).1 + (a⁻¹ * τ) • (crossShift h a x).2 = p + h := by
    change x.1 + h + (a⁻¹ * τ) • (a • x.2) = p + h
    rw [smul_smul, mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul, hp]; abel
  have hrel : c.rel (p + h) = c.rel p := by
    simp only [Contact.rel, map_add, hh, add_zero]
  obtain ⟨h4, h5⟩ := c.mem_crossDom (x := crossShift h a x) (s := a⁻¹ * τ)
    (by rw [hpos, hrel, h1]) (by
      rw [hpos, hrel]
      change inner ℝ (c.rel p) (c.e.relVel (a • x.2)) < 0
      rw [map_smul, real_inner_smul_right]
      exact mul_neg_of_pos_of_neg ha h2)
  refine ⟨h4, h5, ?_⟩
  have h6 : c.out (p + h) (crossShift h a x).2 = a • c.out p x.2 := by
    rw [c.cross_out_congr hrel]; exact c.cross_out_smul p x.2 a
  unfold Contact.crossBounce
  rw [h5, hpos, h6]
  refine Prod.ext ?_ rfl
  change p + h - (a⁻¹ * τ) • a • c.out p x.2 = p - τ • c.out p x.2 + h
  rw [smul_smul, mul_right_comm, inv_mul_cancel₀ ha.ne', one_mul]; abel

/-! ### Measurability and differentiability -/

theorem Contact.crossing_measurable_rel (c : M.Contact) : Measurable c.rel :=
  c.continuous_rel.measurable

theorem crossing_measurable_relVel (e : M.Symbol) :
    Measurable fun w : Conf ι ν => e.relVel w := (relL e).continuous.measurable

theorem Contact.cross_measurable_hitTime (c : M.Contact) : Measurable c.hitTime := by
  have h1 : Measurable fun z : Conf ι ν × Conf ι ν => c.rel z.1 :=
    c.crossing_measurable_rel.comp measurable_fst
  have h2 : Measurable fun z : Conf ι ν × Conf ι ν => c.e.relVel z.2 :=
    (crossing_measurable_relVel c.e).comp measurable_snd
  have h3 : Measurable fun z : Conf ι ν × Conf ι ν => inner ℝ (c.rel z.1) (c.e.relVel z.2) :=
    h1.inner h2
  rw [funext c.hitTime_def]
  exact (h3.neg.sub ((h3.pow_const 2).sub ((h2.norm.pow_const 2).mul
    ((h1.norm.pow_const 2).sub_const _))).sqrt).div (h2.norm.pow_const 2)

theorem Contact.measurableSet_crossDom (c : M.Contact) : MeasurableSet c.crossDom := by
  have h1 : Measurable fun z : Conf ι ν × Conf ι ν => c.rel z.1 :=
    c.crossing_measurable_rel.comp measurable_fst
  have h2 : Measurable fun z : Conf ι ν × Conf ι ν => c.e.relVel z.2 :=
    (crossing_measurable_relVel c.e).comp measurable_snd
  have h3 : Measurable fun z : Conf ι ν × Conf ι ν => inner ℝ (c.rel z.1) (c.e.relVel z.2) :=
    h1.inner h2
  exact (h2 (measurableSet_singleton 0).compl).inter (measurableSet_lt measurable_const
    ((h3.pow_const 2).sub ((h2.norm.pow_const 2).mul ((h1.norm.pow_const 2).sub_const _))))

theorem crossing_measurable_smul {T : Type*} [MeasurableSpace T] {f : T → ℝ} {g : T → Conf ι ν}
    (hf : Measurable f) (hg : Measurable g) : Measurable fun t => f t • g t :=
  (continuous_smul (M := ℝ) (X := Conf ι ν)).measurable.comp (hf.prodMk hg)

theorem Contact.measurable_crossBounce (c : M.Contact) : Measurable c.crossBounce := by
  have h0 := c.cross_measurable_hitTime
  have h1 : Measurable fun x : Conf ι ν × Conf ι ν => x.1 + c.hitTime x • x.2 :=
    measurable_fst.add (crossing_measurable_smul h0 measurable_snd)
  have h2 : Measurable fun x : Conf ι ν × Conf ι ν => c.rel (x.1 + c.hitTime x • x.2) :=
    c.crossing_measurable_rel.comp h1
  have h3 : Measurable fun z : Conf ι ν × Conf ι ν => c.e.relVel z.2 :=
    (crossing_measurable_relVel c.e).comp measurable_snd
  have h4 : Measurable fun x : Conf ι ν × Conf ι ν => c.e.lift (c.rel (x.1 + c.hitTime x • x.2)) :=
    (liftL c.e).continuous.measurable.comp h2
  have h5 : Measurable fun x : Conf ι ν × Conf ι ν => c.out (x.1 + c.hitTime x • x.2) x.2 := by
    simp only [c.out_eq]
    exact measurable_snd.sub (crossing_measurable_smul ((h2.inner h3).const_mul _) h4)
  exact (h1.sub (crossing_measurable_smul h0 h5)).prodMk h5

theorem Contact.differentiableAt_crossBounce {c : M.Contact} {x : Conf ι ν × Conf ι ν}
    (hx : x ∈ c.crossDom) : DifferentiableAt ℝ c.crossBounce x := by
  obtain ⟨h1, h2⟩ := c.crossDom_spec hx
  obtain ⟨Lσ, LH, hσ, hH, -⟩ := c.hasFDerivAt_hitState (q := x.1) (V := x.2) h1 h2
  have h3 : DifferentiableAt ℝ (fun z : Conf ι ν × Conf ι ν => c.out (z.1 + c.hitTime z • z.2) z.2)
      x := hH.differentiableAt.snd
  exact (hH.differentiableAt.fst.sub (hσ.differentiableAt.smul h3)).prodMk h3

/-! ### Null sets of flights -/

instance cross_countable_contact : Countable M.Contact :=
  Function.Injective.countable (f := fun c : M.Contact => (c.e.i, c.e.j, c.e.ε, c.n)) (by
    rintro ⟨⟨i, j, ε, _, _⟩, n, _⟩ ⟨⟨i', j', ε', _, _⟩, n', _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl)

variable (M) in
/-- Lebesgue measure on the flights with velocity in `𝒵`. -/
noncomputable def crossMeasure : Measure (Conf ι ν × M.velSpace) :=
  (Measure.addHaar : Measure (Conf ι ν)).prod (Measure.addHaar : Measure M.velSpace)

instance cross_isAddHaarMeasure : (M.crossMeasure).IsAddHaarMeasure := by unfold crossMeasure; infer_instance

variable (M) in
/-- The inclusion of the flights with velocity in `𝒵`. -/
def crossIncl (x : Conf ι ν × M.velSpace) : Conf ι ν × Conf ι ν := (x.1, x.2.1)

theorem continuous_crossIncl : Continuous M.crossIncl :=
  continuous_fst.prodMk (continuous_subtypeVal.comp continuous_snd)

theorem measurable_crossIncl : Measurable M.crossIncl := continuous_crossIncl.measurable

variable (M) in
/-- Null sets of flights. -/
def CrossNull (N : Set (Conf ι ν × Conf ι ν)) : Prop := M.crossMeasure (M.crossIncl ⁻¹' N) = 0

theorem CrossNull.iUnion {κ : Sort*} [Countable κ] {N : κ → Set (Conf ι ν × Conf ι ν)}
    (h : ∀ k, M.CrossNull (N k)) : M.CrossNull (⋃ k, N k) := by
  unfold CrossNull
  rw [preimage_iUnion]
  exact measure_iUnion_null h

theorem CrossNull.mono {N N' : Set (Conf ι ν × Conf ι ν)} (h : M.CrossNull N) (h' : N' ⊆ N) :
    M.CrossNull N' := measure_mono_null (preimage_mono h') h

/-- Preimages of null sets under a collision are null. -/
theorem CrossNull.crossBounce {N : Set (Conf ι ν × Conf ι ν)} (hN : M.CrossNull N) (c : M.Contact) :
    M.CrossNull {x | x ∈ c.crossDom ∧ c.crossBounce x ∈ N} := by
  obtain ⟨P, hP⟩ := M.velSpace.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 M.velSpace.injective_subtype)
  have hP' : ∀ w : M.velSpace, P w.1 = w := fun w => LinearMap.congr_fun hP w
  set PL : Conf ι ν →L[ℝ] M.velSpace := LinearMap.toContinuousLinearMap P with hPL
  set F : Conf ι ν × M.velSpace → Conf ι ν × Conf ι ν := fun y => crossFlip (M.crossIncl y) with hF
  have hFd : Differentiable ℝ F := by
    have h1 : Differentiable ℝ fun y : Conf ι ν × M.velSpace => (y.2.1 : Conf ι ν) :=
      M.velSpace.subtypeL.differentiable.comp differentiable_snd
    exact differentiable_fst.prodMk h1.neg
  set g : Conf ι ν × M.velSpace → Conf ι ν × M.velSpace :=
    fun y => ((c.crossBounce (F y)).1, -PL (c.crossBounce (F y)).2) with hg
  set B : Set (Conf ι ν × M.velSpace) := M.crossIncl ⁻¹' N ∩ F ⁻¹' c.crossDom with hB
  have hgd : DifferentiableOn ℝ g B := by
    intro y hy
    have h1 : DifferentiableAt ℝ (fun y => c.crossBounce (F y)) y :=
      (c.differentiableAt_crossBounce hy.2).comp y (hFd y)
    exact (h1.fst.prodMk (PL.differentiableAt.comp y h1.snd).neg).differentiableWithinAt
  have h0 : M.crossMeasure (g '' B) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ hgd
      (measure_mono_null inter_subset_left hN)
  refine measure_mono_null ?_ h0
  rintro x ⟨hx, hxN⟩
  obtain ⟨h1, h2⟩ := c.crossBounce_flip hx
  have hmem : (c.crossBounce (M.crossIncl x)).2 ∈ M.velSpace := out_mem c _ x.2.2
  refine ⟨((c.crossBounce (M.crossIncl x)).1, ⟨_, hmem⟩), ⟨hxN, h1⟩, ?_⟩
  have h3 : F ((c.crossBounce (M.crossIncl x)).1, ⟨_, hmem⟩) = crossFlip (c.crossBounce (M.crossIncl x)) := rfl
  simp only [hg]
  rw [h3, h2]
  refine Prod.ext rfl ?_
  change -P (-x.2.1) = x.2
  rw [map_neg, neg_neg, hP']

/-! ### Words of collisions -/

/-- The flight after the collisions of a list; the last collision is the head of the list. -/
noncomputable def crossRun : List M.Contact → Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν
  | [], x => x
  | c :: l, x => c.crossBounce (crossRun l x)

/-- All collisions of the list take place transversally. -/
def CrossChain : List M.Contact → Conf ι ν × Conf ι ν → Prop
  | [], _ => True
  | c :: l, x => CrossChain l x ∧ crossRun l x ∈ c.crossDom

theorem measurable_crossRun (l : List M.Contact) : Measurable (crossRun l) := by
  induction l with
  | nil => exact measurable_id
  | cons c l ih => exact c.measurable_crossBounce.comp ih

theorem measurableSet_crossChain (l : List M.Contact) :
    MeasurableSet {x : Conf ι ν × Conf ι ν | CrossChain l x} := by
  induction l with
  | nil => exact MeasurableSet.univ
  | cons c l ih => exact ih.inter (measurable_crossRun l c.measurableSet_crossDom)

theorem CrossNull.run (l : List M.Contact) : ∀ {N : Set (Conf ι ν × Conf ι ν)}, M.CrossNull N →
    M.CrossNull {x | CrossChain l x ∧ crossRun l x ∈ N} := by
  induction l with
  | nil => intro N hN; exact hN.mono fun x hx => hx.2
  | cons c l ih =>
    intro N hN
    exact (ih (hN.crossBounce c)).mono fun x hx => ⟨hx.1.1, hx.1.2, hx.2⟩

theorem crossRun_shift {h : Conf ι ν} (hh : ∀ e : M.Symbol, e.relVel h = 0) {a : ℝ}
    (ha : 0 < a) {x : Conf ι ν × Conf ι ν} (l : List M.Contact) (hx : CrossChain l x) :
    CrossChain l (crossShift h a x) ∧ crossRun l (crossShift h a x) =
      crossShift h a (crossRun l x) := by
  induction l with
  | nil => exact ⟨trivial, rfl⟩
  | cons c l ih =>
    obtain ⟨h1, h2⟩ := ih hx.1
    obtain ⟨h3, -, h4⟩ := c.crossBounce_shift (hh c.e) ha hx.2
    refine ⟨⟨h1, by rw [h2]; exact h3⟩, ?_⟩
    change c.crossBounce (crossRun l (crossShift h a x)) = _
    rw [h2, h4]; rfl

/-! ### The exceptional flights -/

variable (M) in
/-- The exceptional flights: a coordinate with zero velocity, two coordinates that are on folds at
the same time, a coordinate on a fold at the next collision, or a contact at the time zero. -/
def crossBad : Set (Conf ι ν × Conf ι ν) :=
  {x | (∃ i, ∃ s ∈ M.box, x.2 i s = 0) ∨
    (∃ (i : ι) (s : Fin ν) (i' : ι) (s' : Fin ν) (k k' : ℤ), ¬ (i' = i ∧ s' = s) ∧ x.2 i s ≠ 0 ∧
      (k * M.width s - x.1 i s) * x.2 i' s' = (k' * M.width s' - x.1 i' s') * x.2 i s ∧
      s ∈ M.box ∧ s' ∈ M.box) ∨
    (∃ (c : M.Contact) (i : ι) (s : Fin ν) (k : ℤ), x ∈ c.crossDom ∧
      x.1 i s + c.hitTime x * x.2 i s = k * M.width s ∧ s ∈ M.box) ∨
    ∃ c : M.Contact, ‖c.rel x.1‖ = 2 * M.radius}

theorem crossing_measurable_fst (i : ι) (s : Fin ν) :
    Measurable fun x : Conf ι ν × Conf ι ν => x.1 i s := by
  have : Continuous fun x : Conf ι ν × Conf ι ν => x.1 i s := by fun_prop
  exact this.measurable

theorem crossing_measurable_snd (i : ι) (s : Fin ν) :
    Measurable fun x : Conf ι ν × Conf ι ν => x.2 i s := by
  have : Continuous fun x : Conf ι ν × Conf ι ν => x.2 i s := by fun_prop
  exact this.measurable

theorem measurableSet_crossTwoFolds (i : ι) (s : Fin ν) (i' : ι) (s' : Fin ν) (k k' : ℤ) :
    MeasurableSet {x : Conf ι ν × Conf ι ν | x.2 i s ≠ 0 ∧
      (k * M.width s - x.1 i s) * x.2 i' s' = (k' * M.width s' - x.1 i' s') * x.2 i s} :=
  ((crossing_measurable_snd i s) (measurableSet_singleton 0).compl).inter
    (measurableSet_eq_fun
      ((measurable_const.sub (crossing_measurable_fst i s)).mul (crossing_measurable_snd i' s'))
      ((measurable_const.sub (crossing_measurable_fst i' s')).mul (crossing_measurable_snd i s)))

theorem measurableSet_crossFoldHit (c : M.Contact) (i : ι) (s : Fin ν) (k : ℤ) :
    MeasurableSet {x : Conf ι ν × Conf ι ν | x ∈ c.crossDom ∧
      x.1 i s + c.hitTime x * x.2 i s = k * M.width s} :=
  c.measurableSet_crossDom.inter (measurableSet_eq_fun
    ((crossing_measurable_fst i s).add (c.cross_measurable_hitTime.mul (crossing_measurable_snd i s)))
    measurable_const)

theorem measurableSet_crossContactZero (c : M.Contact) :
    MeasurableSet {x : Conf ι ν × Conf ι ν | ‖c.rel x.1‖ = 2 * M.radius} :=
  measurableSet_eq_fun (c.crossing_measurable_rel.comp measurable_fst).norm measurable_const

theorem measurableSet_crossBad : MeasurableSet M.crossBad := by
  have e : M.crossBad = (⋃ i, ⋃ s, ⋃ _ : s ∈ M.box, {x : Conf ι ν × Conf ι ν | x.2 i s = 0}) ∪
      ((⋃ i, ⋃ s, ⋃ i', ⋃ s', ⋃ k : ℤ, ⋃ k' : ℤ, ⋃ _ : ¬ (i' = i ∧ s' = s) ∧ s ∈ M.box ∧ s' ∈ M.box,
        {x : Conf ι ν × Conf ι ν | x.2 i s ≠ 0 ∧
          (k * M.width s - x.1 i s) * x.2 i' s' = (k' * M.width s' - x.1 i' s') * x.2 i s}) ∪
      ((⋃ c : M.Contact, ⋃ i, ⋃ s, ⋃ k : ℤ, ⋃ _ : s ∈ M.box, {x : Conf ι ν × Conf ι ν |
        x ∈ c.crossDom ∧ x.1 i s + c.hitTime x * x.2 i s = k * M.width s}) ∪
      ⋃ c : M.Contact, {x : Conf ι ν × Conf ι ν | ‖c.rel x.1‖ = 2 * M.radius})) := by
    ext x
    simp only [crossBad, mem_union, mem_iUnion, mem_ofPred_eq, exists_prop]
    refine or_congr Iff.rfl (or_congr ?_ (or_congr ?_ Iff.rfl))
    · refine exists_congr fun i => exists_congr fun s => exists_congr fun i' => exists_congr fun s' =>
        exists_congr fun k => exists_congr fun k' => ?_
      tauto
    · refine exists_congr fun c => exists_congr fun i => exists_congr fun s => exists_congr fun k => ?_
      tauto
  rw [e]
  refine MeasurableSet.union ?_ (MeasurableSet.union ?_ (MeasurableSet.union ?_ ?_))
  · exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun _ =>
      crossing_measurable_snd i s (measurableSet_singleton 0)
  · exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun s => MeasurableSet.iUnion fun i' =>
      MeasurableSet.iUnion fun s' => MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun k' =>
        MeasurableSet.iUnion fun _ => measurableSet_crossTwoFolds i s i' s' k k'
  · exact MeasurableSet.iUnion fun c => MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun s =>
      MeasurableSet.iUnion fun k => MeasurableSet.iUnion fun _ => measurableSet_crossFoldHit c i s k
  · exact MeasurableSet.iUnion fun c => measurableSet_crossContactZero c

/-- The criterion for null sets of flights: lines in a fixed direction. -/
theorem crossNull_of_lines {N : Set (Conf ι ν × Conf ι ν)} (hN : MeasurableSet N) (h : Conf ι ν)
    {w : Conf ι ν} (hw : w ∈ M.velSpace)
    (hc : ∀ q V : Conf ι ν, {a : ℝ | (q + a • h, V + a • w) ∈ N}.Countable) : M.CrossNull N :=
  crossing_null_of_lines M.crossMeasure (measurable_crossIncl hN) (h, ⟨w, hw⟩) fun x =>
    hc x.1 x.2.1

theorem crossNull_zeroVelocity (i : ι) {s : Fin ν} (hs : s ∈ M.box) :
    M.CrossNull {x : Conf ι ν × Conf ι ν | x.2 i s = 0} := by
  have hw : (Pi.single i (EuclideanSpace.single s (1 : ℝ)) : Conf ι ν) ∈ M.velSpace := by
    intro t ht
    have hts : t ≠ s := fun h => ht (h ▸ hs)
    refine Finset.sum_eq_zero fun j _ => ?_
    by_cases hj : j = i
    · subst hj; simp [hts]
    · simp [hj]
  refine crossNull_of_lines (crossing_measurable_snd i s (measurableSet_singleton 0)) 0 hw
    fun q V => Set.Subsingleton.countable ?_
  intro a ha b hb
  simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, PiLp.add_apply,
    PiLp.smul_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one] at ha hb
  linarith

theorem crossNull_twoFolds {i : ι} {s : Fin ν} {i' : ι} {s' : Fin ν} (h : ¬ (i' = i ∧ s' = s))
    (k k' : ℤ) : M.CrossNull {x : Conf ι ν × Conf ι ν | x.2 i s ≠ 0 ∧
      (k * M.width s - x.1 i s) * x.2 i' s' = (k' * M.width s' - x.1 i' s') * x.2 i s} := by
  refine crossNull_of_lines (measurableSet_crossTwoFolds i s i' s' k k')
    (Pi.single i' (EuclideanSpace.single s' (1 : ℝ))) M.velSpace.zero_mem
    fun q V => Set.Subsingleton.countable ?_
  have h0 : (Pi.single i' (EuclideanSpace.single s' (1 : ℝ)) : Conf ι ν) i s = 0 := by
    by_cases hi : i = i'
    · subst hi
      have : s ≠ s' := fun hs => h ⟨rfl, hs.symm⟩
      simp [this]
    · simp [hi]
  have h1 : (Pi.single i' (EuclideanSpace.single s' (1 : ℝ)) : Conf ι ν) i' s' = 1 := by simp
  rintro a ⟨ha0, ha⟩ b ⟨-, hb⟩
  simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, h0, h1, smul_eq_mul,
    mul_zero, mul_one, add_zero, smul_zero] at ha0 ha hb
  refine mul_right_cancel₀ ha0 ?_
  linarith

/-- For every symbol there is a direction along the axis `s` in which all balls move and the relative
position of the symbol does not change. -/
theorem Symbol.cross_exists_direction (e : M.Symbol) (s : Fin ν) :
    ∃ h : Conf ι ν, e.relVel h = 0 ∧ ∀ i, h i s ≠ 0 := by
  refine ⟨fun a => (if a = e.j then ((e.ε s : ℤ) : ℝ) else 1) • EuclideanSpace.single s (1 : ℝ),
    ?_, fun i => ?_⟩
  · ext t
    have h1 : e.i ≠ e.j := e.ne
    rw [relVel_apply]
    simp only [h1, ite_true, ite_false, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, one_mul,
      PiLp.zero_apply]
    by_cases ht : t = s
    · subst ht
      have := sign_sq e t
      simp only [ite_true, mul_one]
      linarith
    · simp [ht]
  · by_cases hi : i = e.j
    · simp only [hi, ite_true, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul, mul_one]
      exact sign_ne e s
    · simp [hi]

theorem Contact.cross_hitTime_congr (c : M.Contact) {q q' : Conf ι ν} (h : c.rel q = c.rel q')
    (V : Conf ι ν) : c.hitTime (q, V) = c.hitTime (q', V) := by
  rw [c.hitTime_def, c.hitTime_def]; simp only [h]

theorem crossNull_foldHit (c : M.Contact) (i : ι) (s : Fin ν) (k : ℤ) :
    M.CrossNull {x : Conf ι ν × Conf ι ν | x ∈ c.crossDom ∧
      x.1 i s + c.hitTime x * x.2 i s = k * M.width s} := by
  obtain ⟨h, hh, hi⟩ := c.e.cross_exists_direction s
  refine crossNull_of_lines (measurableSet_crossFoldHit c i s k) h M.velSpace.zero_mem
    fun q V => Set.Subsingleton.countable ?_
  have hrel : ∀ a : ℝ, c.rel (q + a • h) = c.rel q := fun a => by
    rw [c.rel_add_smul, hh, smul_zero, add_zero]
  rintro a ⟨-, ha⟩ b ⟨-, hb⟩
  simp only [smul_zero, add_zero] at ha hb
  rw [c.cross_hitTime_congr (hrel a)] at ha
  rw [c.cross_hitTime_congr (hrel b)] at hb
  simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at ha hb
  refine mul_right_cancel₀ (hi i) ?_
  linarith

theorem crossNull_contactZero (c : M.Contact) :
    M.CrossNull {x : Conf ι ν × Conf ι ν | ‖c.rel x.1‖ = 2 * M.radius} := by
  have hr := M.radius_pos
  rcases isEmpty_or_nonempty (Fin ν) with hν | ⟨⟨s⟩⟩
  · have h0 : {x : Conf ι ν × Conf ι ν | ‖c.rel x.1‖ = 2 * M.radius} = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      intro x hx
      have h1 : c.rel x.1 = 0 := by ext t; exact hν.elim t
      rw [mem_ofPred_eq, h1, norm_zero] at hx
      linarith
    rw [h0]; simp [CrossNull]
  set u : EuclideanSpace ℝ (Fin ν) := EuclideanSpace.single s (1 : ℝ) with hu
  have hun : ‖u‖ = 1 := by simp [hu]
  refine crossNull_of_lines (measurableSet_crossContactZero c) (c.e.lift u) M.velSpace.zero_mem
    fun q V => ?_
  have hrel : ∀ a : ℝ, c.rel (q + a • c.e.lift u) = c.rel q + a • u := fun a => by
    rw [c.rel_add_smul, relVel_lift]
  rcases Set.eq_empty_or_nonempty {a : ℝ | (q + a • c.e.lift u, V + a • (0 : Conf ι ν)) ∈
    {x : Conf ι ν × Conf ι ν | ‖c.rel x.1‖ = 2 * M.radius}} with h0 | ⟨a₀, ha₀⟩
  · rw [h0]; exact countable_empty
  refine Set.Countable.mono (s₂ := {a₀, -(2 * inner ℝ (c.rel q) u) - a₀}) ?_
    (Set.to_countable _)
  intro a ha
  simp only [mem_ofPred_eq, hrel] at ha ha₀
  have h1 := norm_add_smul_sq (c.rel q) u a
  have h2 := norm_add_smul_sq (c.rel q) u a₀
  rw [ha, hun] at h1
  rw [ha₀, hun] at h2
  have h3 : (a - a₀) * (a - (-(2 * inner ℝ (c.rel q) u) - a₀)) = 0 := by linear_combination h2 - h1
  rcases mul_eq_zero.1 h3 with h | h
  · exact Or.inl (sub_eq_zero.1 h)
  · exact Or.inr (sub_eq_zero.1 h)

theorem CrossNull.union {N N' : Set (Conf ι ν × Conf ι ν)} (h : M.CrossNull N)
    (h' : M.CrossNull N') : M.CrossNull (N ∪ N') := measure_union_null h h'

theorem crossNull_crossBad : M.CrossNull M.crossBad := by
  have h1 : M.CrossNull (⋃ p : ι × M.box, {x : Conf ι ν × Conf ι ν | x.2 p.1 p.2.1 = 0}) :=
    CrossNull.iUnion fun p => crossNull_zeroVelocity p.1 p.2.2
  have h2 : M.CrossNull (⋃ p : {p : (ι × Fin ν) × (ι × Fin ν) × ℤ × ℤ //
      ¬ (p.2.1.1 = p.1.1 ∧ p.2.1.2 = p.1.2)}, {x : Conf ι ν × Conf ι ν | x.2 p.1.1.1 p.1.1.2 ≠ 0 ∧
        (p.1.2.2.1 * M.width p.1.1.2 - x.1 p.1.1.1 p.1.1.2) * x.2 p.1.2.1.1 p.1.2.1.2 =
          (p.1.2.2.2 * M.width p.1.2.1.2 - x.1 p.1.2.1.1 p.1.2.1.2) * x.2 p.1.1.1 p.1.1.2}) :=
    CrossNull.iUnion fun p => crossNull_twoFolds p.2 _ _
  have h3 : M.CrossNull (⋃ p : M.Contact × ι × Fin ν × ℤ, {x : Conf ι ν × Conf ι ν |
      x ∈ p.1.crossDom ∧ x.1 p.2.1 p.2.2.1 + p.1.hitTime x * x.2 p.2.1 p.2.2.1 =
        p.2.2.2 * M.width p.2.2.1}) :=
    CrossNull.iUnion fun p => crossNull_foldHit p.1 p.2.1 p.2.2.1 p.2.2.2
  have h4 : M.CrossNull (⋃ c : M.Contact, {x : Conf ι ν × Conf ι ν | ‖c.rel x.1‖ = 2 * M.radius}) :=
    CrossNull.iUnion crossNull_contactZero
  refine (h1.union (h2.union (h3.union h4))).mono ?_
  rintro x (⟨i, s, hs, h⟩ | ⟨i, s, i', s', k, k', hne, hV, h, -, -⟩ | ⟨c, i, s, k, hx, h, -⟩ | ⟨c, h⟩)
  · exact Or.inl (mem_iUnion.2 ⟨(i, ⟨s, hs⟩), h⟩)
  · exact Or.inr (Or.inl (mem_iUnion.2 ⟨⟨((i, s), (i', s'), k, k'), hne⟩, hV, h⟩))
  · exact Or.inr (Or.inr (Or.inl (mem_iUnion.2 ⟨(c, i, s, k), hx, h⟩)))
  · exact Or.inr (Or.inr (Or.inr (mem_iUnion.2 ⟨c, h⟩)))

theorem crossBad_shift {h : Conf ι ν} (hh : ∀ e : M.Symbol, e.relVel h = 0)
    (hb : ∀ s ∈ M.box, ∀ i, h i s = 0) {a : ℝ} (ha : 0 < a) {x : Conf ι ν × Conf ι ν}
    (hx : x ∈ M.crossBad) : crossShift h a x ∈ M.crossBad := by
  have e1 : ∀ i, ∀ s ∈ M.box, (crossShift h a x).1 i s = x.1 i s := fun i s hs => by
    change x.1 i s + h i s = x.1 i s
    rw [hb s hs i, add_zero]
  have e2 : ∀ i s, (crossShift h a x).2 i s = a * x.2 i s := fun i s => rfl
  rcases hx with ⟨i, s, hs, h1⟩ | ⟨i, s, i', s', k, k', hne, hV, h1, hs, hs'⟩ |
    ⟨c, i, s, k, hx, h1, hs⟩ | ⟨c, h1⟩
  · exact Or.inl ⟨i, s, hs, by rw [e2, h1, mul_zero]⟩
  · refine Or.inr (Or.inl ⟨i, s, i', s', k, k', hne, ?_, ?_, hs, hs'⟩)
    · rw [e2]; exact mul_ne_zero ha.ne' hV
    · rw [e2, e2, e1 i s hs, e1 i' s' hs']
      linear_combination a * h1
  · obtain ⟨h2, h3, -⟩ := c.crossBounce_shift (hh c.e) ha hx
    refine Or.inr (Or.inr (Or.inl ⟨c, i, s, k, h2, ?_, hs⟩))
    rw [h3, e2, e1 i s hs, ← h1]
    field_simp
  · refine Or.inr (Or.inr (Or.inr ⟨c, ?_⟩))
    have h2 : c.rel (crossShift h a x).1 = c.rel x.1 := by
      change c.rel (x.1 + h) = c.rel x.1
      simp only [Contact.rel, map_add, hh c.e, add_zero]
    rw [h2, h1]

/-! ### The exceptional initial states -/

variable (M) in
/-- The states whose forward trajectory has an exceptional flight. -/
def crossFwd : Set (Conf ι ν × Conf ι ν) :=
  {x | ∃ l : List M.Contact, CrossChain l x ∧ crossRun l x ∈ M.crossBad}

variable (M) in
/-- The states whose trajectory has an exceptional flight. -/
def crossAll : Set (Conf ι ν × Conf ι ν) := {x | x ∈ M.crossFwd ∨ crossFlip x ∈ M.crossFwd}

theorem crossFwd_eq : M.crossFwd = ⋃ l : List M.Contact,
    {x | CrossChain l x ∧ crossRun l x ∈ M.crossBad} := by
  ext x; simp [crossFwd]

theorem measurableSet_crossFwd : MeasurableSet M.crossFwd := by
  rw [crossFwd_eq]
  exact MeasurableSet.iUnion fun l =>
    (measurableSet_crossChain l).inter (measurable_crossRun l measurableSet_crossBad)

theorem crossNull_crossFwd : M.CrossNull M.crossFwd := by
  rw [crossFwd_eq]
  exact CrossNull.iUnion fun l => crossNull_crossBad.run l

theorem measurable_crossFlip : Measurable (crossFlip : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν) :=
  measurable_fst.prodMk measurable_snd.neg

theorem measurableSet_crossAll : MeasurableSet M.crossAll :=
  measurableSet_crossFwd.union (measurable_crossFlip measurableSet_crossFwd)

theorem CrossNull.flip {N : Set (Conf ι ν × Conf ι ν)} (hN : M.CrossNull N) :
    M.CrossNull (crossFlip ⁻¹' N) := by
  have hd : DifferentiableOn ℝ (fun y : Conf ι ν × M.velSpace => (y.1, -y.2))
      (M.crossIncl ⁻¹' N) := (differentiable_fst.prodMk differentiable_snd.neg).differentiableOn
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    M.crossMeasure hd hN)
  intro x hx
  exact ⟨(x.1, -x.2), hx, by simp⟩

theorem crossNull_crossAll : M.CrossNull M.crossAll :=
  crossNull_crossFwd.union crossNull_crossFwd.flip

theorem crossFwd_shift {h : Conf ι ν} (hh : ∀ e : M.Symbol, e.relVel h = 0)
    (hb : ∀ s ∈ M.box, ∀ i, h i s = 0) {a : ℝ} (ha : 0 < a) {x : Conf ι ν × Conf ι ν}
    (hx : x ∈ M.crossFwd) : crossShift h a x ∈ M.crossFwd := by
  obtain ⟨l, h1, h2⟩ := hx
  obtain ⟨h3, h4⟩ := crossRun_shift hh ha l h1
  exact ⟨l, h3, by rw [h4]; exact crossBad_shift hh hb ha h2⟩

theorem crossAll_shift {h : Conf ι ν} (hh : ∀ e : M.Symbol, e.relVel h = 0)
    (hb : ∀ s ∈ M.box, ∀ i, h i s = 0) {a : ℝ} (ha : 0 < a) {x : Conf ι ν × Conf ι ν}
    (hx : x ∈ M.crossAll) : crossShift h a x ∈ M.crossAll := by
  refine hx.imp (crossFwd_shift hh hb ha) fun h1 => ?_
  have h2 : crossFlip (crossShift h a x) = crossShift h a (crossFlip x) :=
    Prod.ext rfl (smul_neg a x.2).symm
  rw [h2]
  exact crossFwd_shift hh hb ha h1

/-! ### Trajectories -/

/-- The left limit of the velocity is unique. -/
theorem crossing_left_unique {v : ℝ → Conf ι ν} {t a b : ℝ} {w w' : Conf ι ν} (ha : a < t)
    (hb : b < t) (h : ∀ u ∈ Ioo a t, v u = w) (h' : ∀ u ∈ Ioo b t, v u = w') : w = w' := by
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt ha hb)
  rw [← h u ⟨(le_max_left _ _).trans_lt hu1, hu2⟩, h' u ⟨(le_max_right _ _).trans_lt hu1, hu2⟩]

/-- The reversed trajectory is regular. -/
theorem exists_crossReversed {q v : ℝ → Conf ι ν} (h : ∀ t, M.RegularAt q v t) :
    ∃ w : ℝ → Conf ι ν, (∀ t, M.RegularAt (fun u => q (-u)) w t) ∧
      ∀ t, M.UStrict (q (-t)) → w t = -v (-t) := by
  choose vm ε hε hl hr hcase using h
  have hleft : ∀ t : ℝ, ∀ u ∈ Ioo (t - ε t) t, vm u = vm t := by
    intro t u hu
    exact crossing_left_unique (v := v) (sub_lt_self u (hε u)) hu.1 (fun z hz => (hl u z hz).1)
      fun z hz => (hl t z ⟨hz.1, hz.2.trans hu.2⟩).1
  have hright : ∀ t : ℝ, ∀ u ∈ Ioo t (t + ε t), vm u = v t := by
    intro t u hu
    exact crossing_left_unique (v := v) (sub_lt_self u (hε u)) hu.1 (fun z hz => (hl u z hz).1)
      fun z hz => (hr t z ⟨hz.1.le, hz.2.trans hu.2⟩).1
  refine ⟨fun t => -vm (-t), fun t => ?_, fun t ht => ?_⟩
  · refine ⟨-v (-t), ε (-t), hε (-t), fun u hu => ?_, fun u hu => ?_, ?_⟩
    · have hu' : -u ∈ Ioo (-t) (-t + ε (-t)) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
      refine ⟨by simp only [hright (-t) (-u) hu'], ?_⟩
      simp only
      rw [(hr (-t) (-u) ⟨hu'.1.le, hu'.2⟩).2]; module
    · rcases hu.1.eq_or_lt with rfl | hu1
      · simp
      have hu' : -u ∈ Ioo (-t - ε (-t)) (-t) := ⟨by linarith [hu.2], by linarith⟩
      refine ⟨by simp only [hleft (-t) (-u) hu'], ?_⟩
      simp only
      rw [(hl (-t) (-u) hu').2]; module
    · rcases hcase (-t) with ⟨h1, h2⟩ | ⟨c, h1, h2, h3⟩
      · exact Or.inl ⟨by simp only [h1], h2⟩
      · refine Or.inr ⟨c, h1, ?_, ?_⟩
        · rw [map_neg, inner_neg_right, h3, c.inner_rel_out _ _ h1.1]
          linarith
        · have h4 : -v (-t) = (-1 : ℝ) • v (-t) := by simp
          simp only
          rw [h4, c.cross_out_smul, h3, out_out c _ _ h1.1]; simp
  · rcases hcase (-t) with ⟨h1, -⟩ | ⟨c, h1, -, -⟩
    · simp only [h1]
    · exact absurd h1.1 (ht c).ne'

/-- On the right of the time `t` the trajectory is the flight after some word of collisions. -/
def CrossRight (M : Model ι ν) (q v : ℝ → Conf ι ν) (t : ℝ) : Prop :=
  ∃ l : List M.Contact, CrossChain l (q 0, v 0) ∧ ∃ ε > 0, ∀ u ∈ Ico t (t + ε),
    q u = (crossRun l (q 0, v 0)).1 + u • (crossRun l (q 0, v 0)).2 ∧
      v u = (crossRun l (q 0, v 0)).2

/-- The flight that arrives at the time `t`. -/
theorem exists_crossLeft {q v : ℝ → Conf ι ν} {t : ℝ} (ht : 0 < t)
    (hJ : ∀ u ∈ Ico 0 t, CrossRight M q v u) {vm : Conf ι ν} {ε : ℝ} (hε : 0 < ε)
    (hl : ∀ u ∈ Ioo (t - ε) t, v u = vm ∧ q u = q t + (u - t) • vm) :
    ∃ l : List M.Contact, CrossChain l (q 0, v 0) ∧
      q t = (crossRun l (q 0, v 0)).1 + t • (crossRun l (q 0, v 0)).2 ∧
      vm = (crossRun l (q 0, v 0)).2 := by
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt ht (sub_lt_self t hε))
  obtain ⟨l, h1, δ, hδ, h2⟩ := hJ u ⟨((le_max_left _ _).trans_lt hu1).le, hu2⟩
  obtain ⟨h3, h4⟩ := h2 u ⟨le_rfl, by linarith⟩
  obtain ⟨h5, h6⟩ := hl u ⟨(le_max_right _ _).trans_lt hu1, hu2⟩
  have h7 : vm = (crossRun l (q 0, v 0)).2 := by rw [← h5, h4]
  refine ⟨l, h1, ?_, h7⟩
  have h8 : q t = q u - (u - t) • vm := by rw [h6]; module
  rw [h8, h3, h7]; module

theorem crossRight_all {q v : ℝ → Conf ι ν} (hreg : ∀ t, M.RegularAt q v t) {t : ℝ} (ht : 0 ≤ t) :
    CrossRight M q v t := by
  by_contra hnot
  set S : Set ℝ := {t | 0 ≤ t ∧ ¬ CrossRight M q v t} with hS
  have hne : S.Nonempty := ⟨t, ht, hnot⟩
  have hbdd : BddBelow S := ⟨0, fun u hu => hu.1⟩
  set m := sInf S with hm
  have hm0 : 0 ≤ m := le_csInf hne fun u hu => hu.1
  have hbelow : ∀ u ∈ Ico 0 m, CrossRight M q v u := by
    intro u hu
    by_contra h
    exact notMem_of_lt_csInf hu.2 hbdd ⟨hu.1, h⟩
  have hJm : CrossRight M q v m := by
    obtain ⟨vm, ε, hε, hl, hr, hcase⟩ := hreg m
    rcases hm0.eq_or_lt with h0 | h0
    · rw [← h0] at hr ⊢
      refine ⟨[], trivial, ε, hε, fun u hu => ?_⟩
      obtain ⟨h1, h2⟩ := hr u hu
      exact ⟨by rw [h2, sub_zero]; rfl, h1⟩
    obtain ⟨l, h1, h2, h3⟩ := exists_crossLeft h0 hbelow hε hl
    rcases hcase with ⟨h4, -⟩ | ⟨c, h4, h5, h6⟩
    · refine ⟨l, h1, ε, hε, fun u hu => ?_⟩
      obtain ⟨h7, h8⟩ := hr u hu
      rw [h4, h3] at h7 h8
      exact ⟨by rw [h8, h2]; module, h7⟩
    · rw [h2] at h4
      rw [h2, h3] at h5
      obtain ⟨h7, h8⟩ := c.mem_crossDom (x := crossRun l (q 0, v 0)) (s := m) h4.1 h5
      have h9 : crossRun (c :: l) (q 0, v 0) = (q m - m • v m, v m) := by
        change c.crossBounce (crossRun l (q 0, v 0)) = _
        unfold Contact.crossBounce
        rw [h8, ← h2, ← h3, ← h6]
      refine ⟨c :: l, ⟨h1, h7⟩, ε, hε, fun u hu => ?_⟩
      obtain ⟨h10, h11⟩ := hr u hu
      rw [h9]
      exact ⟨by rw [h11]; module, h10⟩
  obtain ⟨l, h1, ε, hε, h2⟩ := hJm
  obtain ⟨u, hu, hu'⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right m hε)
  refine hu.2 ⟨l, h1, m + ε - u, sub_pos.2 hu', fun z hz => h2 z ⟨?_, ?_⟩⟩
  · exact (csInf_le hbdd hu).trans hz.1
  · linarith [hz.2]

/-- Forward in time all wall crossings are simple and transverse. -/
theorem crossing_forward {q v : ℝ → Conf ι ν} (hreg : ∀ t, M.RegularAt q v t)
    (h0 : (q 0, v 0) ∉ M.crossFwd) {t : ℝ} (ht : 0 ≤ t) (i : ι) {s : Fin ν} (hs : s ∈ M.box)
    (hk : ∃ k : ℤ, q t i s = k * M.width s) :
    M.UStrict (q t) ∧ v t i s ≠ 0 ∧
      ∀ i', ∀ s' ∈ M.box, (∃ k : ℤ, q t i' s' = k * M.width s') → i' = i ∧ s' = s := by
  have hgood : ∀ l : List M.Contact, CrossChain l (q 0, v 0) →
      crossRun l (q 0, v 0) ∉ M.crossBad := fun l hl hb => h0 ⟨l, hl, hb⟩
  obtain ⟨k, hk⟩ := hk
  have key : M.UStrict (q t) ∧ ∃ l : List M.Contact, CrossChain l (q 0, v 0) ∧
      q t = (crossRun l (q 0, v 0)).1 + t • (crossRun l (q 0, v 0)).2 ∧
      v t = (crossRun l (q 0, v 0)).2 := by
    obtain ⟨vm, ε, hε, hl, hr, hcase⟩ := hreg t
    rcases ht.eq_or_lt with h1 | h1
    · subst h1
      refine ⟨?_, [], trivial, by simp [crossRun], rfl⟩
      rcases hcase with ⟨-, h2⟩ | ⟨c, h2, -, -⟩
      · exact h2
      · exact absurd (Or.inr (Or.inr (Or.inr ⟨c, h2.1⟩))) (hgood [] trivial)
    obtain ⟨l, h2, h3, h4⟩ :=
      exists_crossLeft h1 (fun u hu => crossRight_all hreg hu.1) hε hl
    rcases hcase with ⟨h5, h6⟩ | ⟨c, h5, h6, -⟩
    · exact ⟨h6, l, h2, h3, by rw [h5, h4]⟩
    · exfalso
      rw [h3] at h5
      rw [h3, h4] at h6
      obtain ⟨h7, h8⟩ := c.mem_crossDom (x := crossRun l (q 0, v 0)) (s := t) h5.1 h6
      refine hgood l h2 (Or.inr (Or.inr (Or.inl ⟨c, i, s, k, h7, ?_, hs⟩)))
      rw [h8, ← hk, h3]; rfl
  obtain ⟨h1, l, h2, h3, h4⟩ := key
  have h5 : ∀ i s, q t i s = (crossRun l (q 0, v 0)).1 i s + t * v t i s := fun i s => by
    rw [h4]; exact congrArg (fun p : Conf ι ν => p i s) h3
  have h6 : v t i s ≠ 0 := by
    rw [h4]
    exact fun h => hgood l h2 (Or.inl ⟨i, s, hs, h⟩)
  refine ⟨h1, h6, ?_⟩
  rintro i' s' hs' ⟨k', hk'⟩
  by_contra hne
  refine hgood l h2 (Or.inr (Or.inl ⟨i, s, i', s', k, k', hne, ?_, ?_, hs, hs'⟩))
  · rw [← h4]; exact h6
  · rw [← hk, ← hk', h5 i s, h5 i' s', ← h4]; ring

theorem crossing_all {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v)
    (h0 : (q 0, v 0) ∉ M.crossAll) (t : ℝ) (i : ι) {s : Fin ν} (hs : s ∈ M.box)
    (hk : ∃ k : ℤ, q t i s = k * M.width s) :
    M.IsFree q t ∧ v t i s ≠ 0 ∧
      ∀ i', ∀ s' ∈ M.box, (∃ k : ℤ, q t i' s' = k * M.width s') → i' = i ∧ s' = s := by
  have hreg' : ∀ t, M.RegularAt q v t := fun t => (regularOn_iff _ _ _).1 hreg t trivial
  have h1 : (q 0, v 0) ∉ M.crossFwd := fun h => h0 (Or.inl h)
  have h2 : crossFlip (q 0, v 0) ∉ M.crossFwd := fun h => h0 (Or.inr h)
  have hstrict0 : M.UStrict (q 0) := by
    obtain ⟨vm, ε, hε, hl, hr, ⟨-, h⟩ | ⟨c, h, -, -⟩⟩ := hreg' 0
    · exact h
    · exact absurd ⟨[], trivial, Or.inr (Or.inr (Or.inr ⟨c, h.1⟩))⟩ h1
  rcases le_total 0 t with ht | ht
  · obtain ⟨h3, h4⟩ := crossing_forward hreg' h1 ht i hs hk
    exact ⟨((ustrict_iff _).1 h3).2, h4⟩
  · obtain ⟨w, hw, hw'⟩ := exists_crossReversed hreg'
    have h3 : w 0 = -v 0 := by
      have := hw' 0 (by rw [neg_zero]; exact hstrict0)
      rwa [neg_zero] at this
    have h4 : ((fun u => q (-u)) 0, w 0) = crossFlip (q 0, v 0) := by
      rw [h3]; simp [crossFlip]
    obtain ⟨h5, h6, h7⟩ := crossing_forward hw (by rw [h4]; exact h2) (neg_nonneg.2 ht) i hs
      (by simpa using hk)
    simp only [neg_neg] at h5 h7
    refine ⟨((ustrict_iff _).1 h5).2, fun h8 => h6 ?_, h7⟩
    rw [hw' (-t) (by rw [neg_neg]; exact h5), neg_neg]
    change -(v t i s) = 0
    rw [h8, neg_zero]

/-! ### The unfolded phase space -/

variable (M) in
/-- The lattice vector with the given integer coordinates. -/
noncomputable def crossLattice (d : ι → Fin ν → ℤ) : Conf ι ν := fun i => M.shiftVec (d i)

theorem crossLattice_apply (d : ι → Fin ν → ℤ) (i : ι) (s : Fin ν) :
    M.crossLattice d i s = d i s * M.period s := by rfl

/-- A translation of the unfolded torus is a lattice vector plus a common translation along the
periodic axes. -/
theorem exists_crossLattice {h : Conf ι ν} (hh : h ∈ M.utranslations) :
    ∃ d : ι → Fin ν → ℤ, (∀ e : M.Symbol, e.relVel (h - M.crossLattice d) = 0) ∧
      ∀ s ∈ M.box, ∀ i, (h - M.crossLattice d) i s = 0 := by
  have h1 : ∀ s, ∃ c : ℝ, (s ∈ M.box → c = 0) ∧ ∀ i, ∃ n : ℤ, h i s = c + n * M.period s := by
    intro s
    by_cases hs : s ∈ M.box
    · refine ⟨0, fun _ => rfl, fun i => ?_⟩
      obtain ⟨n, hn⟩ := hh.1 s hs i
      exact ⟨n, by rw [hn, zero_add]; simp [period, hs]⟩
    · obtain ⟨c, hc⟩ := hh.2 s hs
      refine ⟨c, fun h => absurd h hs, fun i => ?_⟩
      obtain ⟨n, hn⟩ := hc i
      exact ⟨n, by rw [hn]; simp [period, hs]⟩
  choose c hc n hn using h1
  have h2 : ∀ i s, (h - M.crossLattice fun i s => n s i) i s = c s := by
    intro i s
    change h i s - n s i * M.period s = c s
    rw [hn s i]; ring
  refine ⟨fun i s => n s i, fun e => ?_, fun s hs i => by rw [h2, hc s hs]⟩
  ext s
  rw [relVel_apply, h2, h2]
  by_cases hs : s ∈ M.box
  · simp [hc s hs]
  · simp [e.parity s hs]

variable (M) in
/-- The exceptional states, saturated by the lattice. -/
def crossSat : Set (Conf ι ν × Conf ι ν) :=
  {x | ∃ d : ι → Fin ν → ℤ, (x.1 + M.crossLattice d, x.2) ∈ M.crossAll}

theorem crossSat_eq : M.crossSat = ⋃ d : ι → Fin ν → ℤ,
    (fun x : Conf ι ν × Conf ι ν => (x.1 + M.crossLattice d, x.2)) ⁻¹' M.crossAll := by
  ext x; simp [crossSat]

theorem measurableSet_crossSat : MeasurableSet M.crossSat := by
  rw [crossSat_eq]
  exact MeasurableSet.iUnion fun d =>
    ((measurable_fst.add_const _).prodMk measurable_snd) measurableSet_crossAll

theorem crossNull_crossSat : M.CrossNull M.crossSat := by
  rw [crossSat_eq]
  refine CrossNull.iUnion fun d => ?_
  have hd : DifferentiableOn ℝ (fun y : Conf ι ν × M.velSpace => (y.1 - M.crossLattice d, y.2))
      (M.crossIncl ⁻¹' M.crossAll) :=
    ((differentiable_fst.sub_const _).prodMk differentiable_snd).differentiableOn
  refine measure_mono_null ?_ (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero
    M.crossMeasure hd crossNull_crossAll)
  intro x hx
  exact ⟨(x.1 + M.crossLattice d, x.2), hx, by simp⟩

theorem crossLattice_sub (d d' : ι → Fin ν → ℤ) :
    M.crossLattice (d - d') = M.crossLattice d - M.crossLattice d' := by
  ext i s
  change (((d i s - d' i s : ℤ)) : ℝ) * M.period s = d i s * M.period s - d' i s * M.period s
  push_cast; ring

/-- The saturated set is invariant under all translations and under changes of the speed. -/
theorem crossSat_invariant {h : Conf ι ν} (hh : h ∈ M.utranslations) {a : ℝ} (ha : 0 < a)
    {q V : Conf ι ν} (hx : (q, V) ∈ M.crossSat) : (q + h, a • V) ∈ M.crossSat := by
  obtain ⟨d, hd⟩ := hx
  obtain ⟨d', h1, h2⟩ := exists_crossLattice hh
  refine ⟨d - d', ?_⟩
  have h3 := crossAll_shift h1 h2 ha hd
  convert h3 using 1
  refine Prod.ext ?_ rfl
  change q + h + M.crossLattice (d - d') = q + M.crossLattice d + (h - M.crossLattice d')
  rw [crossLattice_sub]; abel

theorem cross_isClosed_utranslations : IsClosed (M.utranslations : Set (Conf ι ν)) := by
  have h : (M.utranslations : Set (Conf ι ν)) =
      (⋂ s, ⋂ _ : s ∈ M.box, ⋂ i,
        {h : Conf ι ν | h i s / (2 * M.width s) ∈ range ((↑) : ℤ → ℝ)}) ∩
      ⋂ s, ⋂ _ : s ∉ M.box, ⋂ i, ⋂ j,
        {h : Conf ι ν | (h i s - h j s) / M.len s ∈ range ((↑) : ℤ → ℝ)} := by
    ext h
    simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, mem_range, SetLike.mem_coe]
    have hw : ∀ s ∈ M.box, 2 * M.width s ≠ 0 := fun s hs => by
      have := M.box_len s hs; unfold width; intro h; linarith
    constructor
    · rintro ⟨h0, h1⟩
      refine ⟨fun s hs i => ?_, fun s hs i j => ?_⟩
      · obtain ⟨n, hn⟩ := h0 s hs i
        exact ⟨n, by rw [hn, mul_div_cancel_right₀ _ (hw s hs)]⟩
      obtain ⟨c, hc⟩ := h1 s hs
      obtain ⟨a, ha⟩ := hc i
      obtain ⟨b, hb⟩ := hc j
      refine ⟨a - b, ?_⟩
      rw [ha, hb, eq_div_iff (M.len_pos s).ne']
      push_cast
      ring
    · rintro ⟨h0, h1⟩
      refine ⟨fun s hs i => ?_, fun s hs => ?_⟩
      · obtain ⟨n, hn⟩ := h0 s hs i
        exact ⟨n, ((eq_div_iff (hw s hs)).1 hn).symm⟩
      rcases isEmpty_or_nonempty ι with hι | ⟨⟨i₀⟩⟩
      · exact ⟨0, fun i => (hι.false i).elim⟩
      · refine ⟨h i₀ s, fun i => ?_⟩
        obtain ⟨n, hn⟩ := h1 s hs i i₀
        refine ⟨n, ?_⟩
        rw [eq_div_iff (M.len_pos s).ne'] at hn
        linarith
  rw [h]
  refine IsClosed.inter
    (isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun i => ?_)
    (isClosed_iInter fun s => isClosed_iInter fun _ => isClosed_iInter fun i =>
      isClosed_iInter fun j => ?_)
  · exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage
      ((continuous_ball_coord i s).div_const _)
  · exact Int.isClosedEmbedding_coe_real.isClosed_range.preimage
      (((continuous_ball_coord i s).sub (continuous_ball_coord j s)).div_const _)

variable (M) in
/-- The exceptional set in the unfolded phase space. -/
def crossPhase : Set M.UPhase := {y | ∃ q, M.uproj q = y.1 ∧ (q, y.2.1) ∈ M.crossSat}

theorem mem_crossPhase_iff (q : Conf ι ν) (V : M.velSpace) :
    ((M.uproj q, V) : M.UPhase) ∈ M.crossPhase ↔ (q, V.1) ∈ M.crossSat := by
  refine ⟨?_, fun h => ⟨q, rfl, h⟩⟩
  rintro ⟨p, hp, h⟩
  have h1 := crossSat_invariant (QuotientAddGroup.eq.1 hp) one_pos h
  simpa using h1

theorem crossPhase_smul {y : M.UReduced} {V : M.velSpace} {a : ℝ} (ha : 0 < a)
    (h : ((y, V) : M.UPhase) ∈ M.crossPhase) : ((y, a • V) : M.UPhase) ∈ M.crossPhase := by
  obtain ⟨q, hq, h1⟩ := h
  refine ⟨q, hq, ?_⟩
  have h2 := crossSat_invariant M.utranslations.zero_mem ha h1
  rwa [add_zero] at h2

theorem measurableSet_crossPhase : MeasurableSet M.crossPhase := by
  have hcl := cross_isClosed_utranslations (M := M)
  have hc : Continuous fun x : Conf ι ν × M.velSpace => ((M.uproj x.1, x.2) : M.UPhase) :=
    (QuotientAddGroup.continuous_mk.comp continuous_fst).prodMk continuous_snd
  have hs : Function.Surjective fun x : Conf ι ν × M.velSpace => ((M.uproj x.1, x.2) : M.UPhase) := by
    rintro ⟨y, V⟩
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨(q, V), rfl⟩
  have hp : PolishSpace M.velSpace := (Submodule.isClosed_of_finiteDimensional M.velSpace).polishSpace
  have hst : StandardBorelSpace (Conf ι ν × M.velSpace) := inferInstance
  rw [← hc.measurable.measurableSet_preimage_iff_of_surjective hs]
  have h : (fun x : Conf ι ν × M.velSpace => ((M.uproj x.1, x.2) : M.UPhase)) ⁻¹' M.crossPhase =
      M.crossIncl ⁻¹' M.crossSat := by
    ext x; exact mem_crossPhase_iff x.1 x.2
  rw [h]
  exact measurable_crossIncl measurableSet_crossSat

/-- For almost every velocity the exceptional positions are null in the unfolded reduced torus. -/
theorem cross_ae_velocity_null : ∀ᵐ V ∂(Measure.addHaar : Measure M.velSpace),
    (Measure.addHaar : Measure M.UReduced) {y | ((y, V) : M.UPhase) ∈ M.crossPhase} = 0 := by
  have hcl := cross_isClosed_utranslations (M := M)
  have h1 : ((Measure.addHaar : Measure M.velSpace).prod (Measure.addHaar : Measure (Conf ι ν)))
      (Prod.swap ⁻¹' (M.crossIncl ⁻¹' M.crossSat)) = 0 := by
    have h2 := crossNull_crossSat (M := M)
    unfold CrossNull crossMeasure at h2
    rw [← Measure.prod_swap, Measure.map_apply measurable_swap
      (measurable_crossIncl measurableSet_crossSat)] at h2
    exact h2
  filter_upwards [Measure.measure_ae_null_of_prod_null h1] with V hV
  refine crossing_null_quotient M.utranslations (Measure.addHaar : Measure (Conf ι ν))
    (NeZero.ne _) _ (measurable_prodMk_right measurableSet_crossPhase) ?_
  refine measure_mono_null ?_ hV
  intro q hq
  exact (mem_crossPhase_iff q V).1 hq

theorem uliouville_crossPhase : M.uliouville M.crossPhase = 0 := by
  have hcl := cross_isClosed_utranslations (M := M)
  have hm := measurableSet_crossPhase (M := M)
  have h1 : ∀ᵐ V ∂M.sphereMeasure,
      (Measure.addHaar : Measure M.UReduced) {y | ((y, V) : M.UPhase) ∈ M.crossPhase} = 0 := by
    have hms : MeasurableSet {V : M.velSpace |
        (Measure.addHaar : Measure M.UReduced) {y | ((y, V) : M.UPhase) ∈ M.crossPhase} = 0} :=
      (measurable_measure_prodMk_right hm) (measurableSet_singleton 0)
    rw [sphereMeasure, ae_map_iff M.measurable_toUnitSpeed.aemeasurable hms,
      ae_restrict_iff' M.measurableSet_shell]
    filter_upwards [cross_ae_velocity_null (M := M)] with V hV hVs
    refine measure_mono_null (fun y hy => ?_) hV
    have h0 : V.1 ≠ 0 := by
      intro h
      have := hVs.1
      rw [h] at this
      simp [kinetic, massInner] at this
    have hn : 0 < M.massNorm V.1 := Real.sqrt_pos.2 (mInner_self_pos h0)
    have h2 := crossPhase_smul hn hy
    have h3 : M.massNorm V.1 • M.toUnitSpeed V = V := by
      unfold toUnitSpeed; rw [smul_smul, mul_inv_cancel₀ hn.ne', one_smul]
    rwa [h3] at h2
  have h2 : ((Measure.addHaar : Measure M.UReduced).prod M.sphereMeasure) M.crossPhase = 0 := by
    rw [Measure.prod_apply_symm hm]
    exact (lintegral_eq_zero_of_ae_eq_zero h1)
  have h3 : M.uliouville₀ M.crossPhase = 0 :=
    (Measure.absolutelyContinuous_of_le Measure.restrict_le_self).prod
      (Measure.AbsolutelyContinuous.refl _) h2
  unfold uliouville
  rw [smul_apply, h3, smul_zero]

variable (M)

/-- For almost every state of a flow the regular trajectory has only simple transverse wall crossings,
apart from its collisions. -/
theorem ae_simple_crossings {S : ℝ → M.UPhase → M.UPhase} (hS : M.IsUBilliardFlow S) :
    ∀ᵐ x ∂M.uliouville, ∀ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn univ q v →
      M.uproj (q 0) = x.1 → v 0 = x.2.1 →
      ∀ t, ∀ i, ∀ s ∈ M.box, (∃ k : ℤ, q t i s = k * M.width s) →
        M.IsFree q t ∧ v t i s ≠ 0 ∧
          ∀ i', ∀ s' ∈ M.box, (∃ k : ℤ, q t i' s' = k * M.width s') → i' = i ∧ s' = s := by
  have h : ∀ᵐ x ∂M.uliouville, x ∉ M.crossPhase := by
    rw [ae_iff]; simpa using uliouville_crossPhase (M := M)
  filter_upwards [h] with x hx q v hreg hq hv t i s hs hk
  refine crossing_all hreg (fun h0 => hx ⟨q 0, hq, 0, ?_⟩) t i hs hk
  have h1 : M.crossLattice 0 = 0 := by
    ext i s
    rw [crossLattice_apply]; simp
  rw [h1, add_zero, ← hv]
  exact h0

end Model

end HardBallsBox
