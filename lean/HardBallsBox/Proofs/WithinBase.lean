-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.AvoidingNull
public import HardBallsBox.Proofs.OutgoingSufficient
public import HardBallsBox.Proofs.WallReturn
public import HardBallsBox.Proofs.TwoPoint
public import HardBallsBox.Proofs.OutgoingRegular
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Orbits that use only given symbols

The interior states whose forward orbit uses only given symbols are those that follow, for every
`n`, a word with these symbols of a total time larger than `n`. Each of these conditions is open, so
the states form a measurable set. When the orbit uses only the given symbols from some time on, then
the state at a later free rational time belongs to this set. The passage to that time is an analytic
local diffeomorphism that carries conormals with a negative quadratic form to such conormals, so
thinness is inherited.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

namespace Wmea

/-! ### Words with given symbols -/

/-- The interior states that follow a word with symbols in `P` of a total time of at least `T`. -/
@[expose] def wordSet (M : Model ι ν) (P : Set M.Symbol) (T : ℝ) : Set (Conf ι ν × Conf ι ν) :=
  {x | M.UStrict x.1 ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧
    T ≤ totalTime s l ∧ ∀ a ∈ l, a.1.e ∈ P}

theorem isOpen_wordSet (P : Set M.Symbol) (T : ℝ) : IsOpen (wordSet M P T) := by
  rw [isOpen_iff_mem_nhds]
  rintro x ⟨hx, s, l, hF, hT, hP⟩
  obtain ⟨F, -, -, hev⟩ := follows_persist_strict hF hx
  refine hev.mono ?_
  rintro y ⟨hy, s', l', hl, hF', hT', -⟩
  refine ⟨hy, s', l', hF', hT'.symm ▸ hT, fun a ha => ?_⟩
  have h1 : a.1 ∈ l.map Prod.fst := hl ▸ List.mem_map_of_mem ha
  obtain ⟨b, hb, hba⟩ := List.mem_map.1 h1
  rw [← hba]
  exact hP b hb

/-- Words with a total time that tends to infinity define a regular forward orbit of an interior
state. -/
theorem exists_orbit_of_words {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1)
    (h : ∀ T : ℝ, ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ T ≤ totalTime s l) :
    ∃ q v, M.OrbitOf (Ici 0) q v x := by
  have h0 : ∃ δ > (0 : ℝ), ∀ u ∈ Ioc 0 δ, M.UStrict (x.1 + u • x.2) := by
    obtain ⟨s, l, hF, -⟩ := h 0
    refine ⟨s / 2, half_pos hF.pos, fun u hu => ?_⟩
    have hus : u < s := hu.2.trans_lt (half_lt_self hF.pos)
    cases l with
    | nil => exact hF.2 u ⟨hu.1, hus.le⟩
    | cons a l => exact hF.2.1 u ⟨hu.1, hus⟩
  obtain ⟨Q, W, hQ0, ⟨ε, hε, hfree⟩, hreg⟩ := Outr.outr_glue h0 h
  have hQ : Q 0 = x.1 := congrArg Prod.fst hQ0
  have hW : W 0 = x.2 := congrArg Prod.snd hQ0
  refine ⟨fun u => if u < 0 then x.1 + u • x.2 else Q u, fun u => if u < 0 then x.2 else W u,
    ?_, ?_⟩
  · rw [regularOn_iff]
    intro t ht
    rcases (show (0 : ℝ) ≤ t from ht).eq_or_lt with rfl | ht0
    · refine ⟨x.2, ε, hε, fun u hu => ?_, fun u hu => ?_, Or.inl ⟨?_, ?_⟩⟩
      · simp only [hu.2, ite_true, lt_irrefl, ite_false, sub_zero, hQ, and_self]
      · have h1 := hfree u ⟨hu.1, by simpa using hu.2⟩
        simp only [not_lt.2 hu.1, lt_irrefl, ite_false, sub_zero]
        exact h1
      · simp only [lt_irrefl, ite_false, hW]
      · simp only [lt_irrefl, ite_false, hQ]
        exact hx
    · obtain ⟨vm, δ, hδ, h1, h2, h3⟩ := (regularOn_iff _ _ _).1 hreg t ht0
      refine ⟨vm, min δ t, lt_min hδ ht0, fun u hu => ?_, fun u hu => ?_, ?_⟩
      · have hu0 : 0 < u := by linarith [hu.1, min_le_right δ t]
        have hu1 : t - δ < u := by linarith [hu.1, min_le_left δ t]
        simp only [not_lt.2 hu0.le, not_lt.2 ht0.le, ite_false]
        exact h1 u ⟨hu1, hu.2⟩
      · have hu1 : u < t + δ := by linarith [hu.2, min_le_left δ t]
        simp only [not_lt.2 (ht0.le.trans hu.1), not_lt.2 ht0.le, ite_false]
        exact h2 u ⟨hu.1, hu1⟩
      · simp only [not_lt.2 ht0.le, ite_false]
        exact h3
  · simp only [lt_irrefl, ite_false]
    exact hQ0

/-- The symbols of a word are those of the collisions of the orbit up to its total time. -/
theorem word_symbols {q v : ℝ → Conf ι ν} {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1)
    (hq : M.OrbitOf (Ici 0) q v x) {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l)
    (e : M.Symbol) : e ∈ M.symbolsOn (Ioc 0 (totalTime s l)) q v ↔ ∃ a ∈ l, a.1.e = e := by
  obtain ⟨hreg, rfl⟩ := hq
  have hreg' : M.IsURegularTrajectoryOn (Icc 0 (totalTime s l)) q v := fun τ hτ => hreg τ hτ.1
  have hend := hF.stab_endState_eq hreg' hx
  have hfree := hF.stab_strict_end
  rw [hend] at hfree
  obtain ⟨s', l', -, hF', hT, -, hsym⟩ := exists_follows_of_regular hF.totalTime_pos hreg'
    ((ustrict_iff _).1 hx).2 ((ustrict_iff _).1 hfree).2
  obtain ⟨-, rfl⟩ := hF'.stab_unique _ _ _ _ _ _ hF hT
  exact hsym e

/-- An orbit follows a word up to each free time. -/
theorem exists_word {q v : ℝ → Conf ι ν} {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1)
    (hq : M.OrbitOf (Ici 0) q v x) {t : ℝ} (ht : 0 < t) (hfree : M.IsFree q t) :
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ totalTime s l = t ∧
      endState x.1 x.2 s l = (q t, v t) := by
  obtain ⟨hreg, rfl⟩ := hq
  obtain ⟨s, l, -, hF, hT, hE, -⟩ := exists_follows_of_regular ht (fun τ hτ => hreg τ hτ.1)
    ((ustrict_iff _).1 hx).2 hfree
  exact ⟨s, l, hF, hT, hE⟩

theorem within_eq (P : Set M.Symbol) : M.Within P = ⋂ n : ℕ, wordSet M P n := by
  ext x
  rw [mem_iInter]
  constructor
  · rintro ⟨hx, q, v, hq, hP⟩ n
    obtain ⟨t, ht, hfree⟩ := stab_exists_free_between hq.1 n.cast_nonneg (lt_add_one (n : ℝ))
    have ht0 : 0 < t := n.cast_nonneg.trans_lt ht.1
    obtain ⟨s, l, hF, hT, -⟩ := exists_word hx hq ht0 hfree
    refine ⟨hx, s, l, hF, hT.symm ▸ ht.1.le, fun a ha => ?_⟩
    obtain ⟨τ, hτ, h1⟩ := (word_symbols hx hq hF a.1.e).2 ⟨a, ha, rfl⟩
    exact hP ⟨τ, hτ.1, h1⟩
  · intro h
    have hx := (h 0).1
    obtain ⟨q, v, hq⟩ := exists_orbit_of_words hx fun T => by
      obtain ⟨n, hn⟩ := exists_nat_ge T
      obtain ⟨-, s, l, hF, hT, -⟩ := h n
      exact ⟨s, l, hF, hn.trans hT⟩
    refine ⟨hx, q, v, hq, ?_⟩
    rintro e ⟨τ, hτ, h1⟩
    obtain ⟨n, hn⟩ := exists_nat_ge τ
    obtain ⟨-, s, l, hF, hT, hP⟩ := h n
    obtain ⟨a, ha, rfl⟩ := (word_symbols hx hq hF e).1 ⟨τ, ⟨hτ, hn.trans hT⟩, h1⟩
    exact hP a ha

/-- The states whose forward orbit uses only given symbols form a measurable set. -/
theorem measurableSet_within (P : Set M.Symbol) : MeasurableSet (M.Within P) := by
  rw [within_eq]
  exact MeasurableSet.iInter fun n => (isOpen_wordSet P n).measurableSet

/-! ### Passage to a later time -/

/-- A state whose orbit uses only given symbols from some time on follows a word of a rational total
time whose end state has an orbit that uses only these symbols. -/
theorem exists_rat_within {P : Set M.Symbol} {x : Conf ι ν × Conf ι ν} (hx : x ∈ M.FinallyWithin P) :
    ∃ (r : ℚ) (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ totalTime s l = r ∧
      endState x.1 x.2 s l ∈ M.Within P := by
  obtain ⟨hxs, q, v, hq, a, ha⟩ := hx
  obtain ⟨ε, hε, hfree⟩ := stab_free_right hq.1 (le_max_right a 0)
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (lt_add_of_pos_right (max a 0) hε)
  have hr0 : (0 : ℝ) < r := (le_max_right a 0).trans_lt hr1
  have hra : a < r := (le_max_left a 0).trans_lt hr1
  have hfr := hfree r ⟨hr1, hr2⟩
  obtain ⟨s, l, hF, hT, hE⟩ := exists_word hxs hq hr0 hfr
  refine ⟨r, s, l, hF, hT, ?_⟩
  rw [hE]
  have hreg := hq.1.stab_shift hr0.le
  refine ⟨hfr.stab_strict hq.1 hr0.le, shift q r, shift v r,
    ⟨hreg, by rw [stab_shift_zero, stab_shift_zero]⟩, fun e he => ha ?_⟩
  obtain ⟨τ, hτ, c, hc, hcτ⟩ := (mem_symbolsOn_iff hreg Ioi_subset_Ici_self e).1 he
  refine (mem_symbolsOn_iff hq.1 (J := Ioi (r : ℝ)) (fun u hu => hr0.le.trans (le_of_lt hu)) e).2
    ⟨r + τ, lt_add_of_pos_right _ hτ, c, hc, hcτ⟩ |> fun h => ?_
  obtain ⟨τ', hτ', h1⟩ := h
  exact ⟨τ', hra.trans hτ', h1⟩

/-- The state at a fixed time is an analytic function of the initial state. -/
theorem analytic_endFun [Nonempty ι] (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ T : ℝ, ContDiffAt ℝ ω (Twop.endFun (l.map Prod.fst)) ((q, V), T) := by
  induction l with
  | nil =>
    intro q V s _ T
    have : ContDiff ℝ ω fun y : (Conf ι ν × Conf ι ν) × ℝ => (y.1.1 + y.2 • y.1.2, y.1.2) := by
      fun_prop
    exact this.contDiffAt
  | cons a l ih =>
    intro q V s hF T
    obtain ⟨-, -, h1, h2, h3⟩ := hF
    have ht := a.1.hitTime_eq h1.1 h2
    have h1' : ‖a.1.rel ((q, V).1 + a.1.hitTime (q, V) • (q, V).2)‖ = 2 * M.radius := by
      rw [ht]; exact h1.1
    have h2' : inner ℝ (a.1.rel ((q, V).1 + a.1.hitTime (q, V) • (q, V).2))
        (a.1.e.relVel (q, V).2) < 0 := by
      rw [ht]; exact h2
    have h4 : ContDiffAt ℝ ω a.1.hitState (q, V) := Phys.contDiffAt_hitState a.1 h1' h2'
    have h5 : ContDiffAt ℝ ω a.1.hitTime (q, V) := Phys.contDiffAt_hitTime a.1 h1' h2'
    have h6 : ContDiffAt ℝ ω (fun y : (Conf ι ν × Conf ι ν) × ℝ =>
        (a.1.hitState y.1, y.2 - a.1.hitTime y.1)) ((q, V), T) :=
      (ContDiffAt.comp ((q, V), T) (g := a.1.hitState) h4 contDiffAt_fst).prodMk
        (contDiffAt_snd.sub (ContDiffAt.comp ((q, V), T) (g := a.1.hitTime) h5 contDiffAt_fst))
    have h7 := ih _ _ _ h3 (T - s)
    have h8 : (fun y : (Conf ι ν × Conf ι ν) × ℝ => (a.1.hitState y.1, y.2 - a.1.hitTime y.1))
        ((q, V), T) = ((q + s • V, a.1.out (q + s • V) V), T - s) := by
      simp only
      rw [Phys.hitState_eq h1.1 h2, ht]
    rw [← h8] at h7
    exact ContDiffAt.comp ((q, V), T) h7 h6

/-- A conormal is carried along a word to a conormal whose quadratic form is not larger. -/
theorem transport_conormal (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ z w : Conf ι ν, ∃ z' w' : Conf ι ν,
      (∀ ξ, M.massInner z' (tangentMap q V s l ξ).1 + M.massInner w' (tangentMap q V s l ξ).2 =
        M.massInner z ξ.1 + M.massInner w ξ.2) ∧ M.massInner z' w' ≤ M.massInner z w := by
  induction l with
  | nil =>
    intro q V s hF z w
    obtain ⟨h1, h2⟩ := conormal_free (M := M) s z w
    refine ⟨z, w - s • z, fun ξ => h1 ξ, ?_⟩
    have h3 : M.massInner z (w - s • z) = M.massInner z w - s * M.massInner z z := h2
    rw [h3]
    have := mul_nonneg hF.1.le (mInner_self_nonneg (M := M) z)
    linarith
  | cons a l ih =>
    intro q V s hF z w
    obtain ⟨hs, -, h1, h2, h3⟩ := hF
    obtain ⟨h4, h5⟩ := conormal_free (M := M) s z w
    obtain ⟨h6, h7, -, h8⟩ := conormal_collision a.1 (q + s • V) V z (w - s • z) h1.1 h2
    obtain ⟨z', w', h9, h10⟩ := ih _ _ _ h3
      (a.1.out (q + s • V) z - a.1.theta (q + s • V) V (a.1.out (q + s • V) (w - s • z)))
      (a.1.out (q + s • V) (w - s • z))
    refine ⟨z', w', fun ξ => ?_, h10.trans ?_⟩
    · have h11 := h9 (a.1.tangent (q + s • V) V (freeMap ι ν s ξ))
      exact h11.trans ((h6 _).trans (h4 ξ))
    · have h11 := h8 (a.1.out (q + s • V) (w - s • z))
      have h12 := mul_nonneg hs.le (mInner_self_nonneg (M := M) z)
      have h13 : M.massInner (a.1.out (q + s • V) z -
          a.1.theta (q + s • V) V (a.1.out (q + s • V) (w - s • z)))
          (a.1.out (q + s • V) (w - s • z)) = M.massInner z (w - s • z) -
            M.massInner (a.1.theta (q + s • V) V (a.1.out (q + s • V) (w - s • z)))
              (a.1.out (q + s • V) (w - s • z)) := h7
      have h14 : M.massInner z (w - s • z) = M.massInner z w - s * M.massInner z z := h5
      linarith

/-- Near a state that follows a word the states follow the same contacts for the same total time, and
the end state is the analytic function, whose derivative is the tangent map. -/
theorem eventually_end [Nonempty ι] {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) :
    ∀ᶠ y in 𝓝 x, M.UStrict y.1 ∧ ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' ∧
      totalTime s' l' = totalTime s l ∧
      endState y.1 y.2 s' l' = Twop.endFun (l.map Prod.fst) (y, totalTime s l) ∧
      HasFDerivAt (fun y => Twop.endFun (l.map Prod.fst) (y, totalTime s l))
        (LinearMap.toContinuousLinearMap (tangentMap y.1 y.2 s' l')) y := by
  obtain ⟨F, -, -, hev⟩ := follows_persist_strict hF hx
  filter_upwards [hev] with y ⟨hy, s', l', hl, hF', hT, _⟩
  refine ⟨hy, s', l', hF', hT, ?_, ?_⟩
  · rw [← Twop.endFun_eq l' _ _ _ hF', hl, hT]
  · obtain ⟨F', hd', -, hev'⟩ := follows_persist_strict hF' hy
    refine hd'.congr_of_eventuallyEq ?_
    filter_upwards [hev'] with y' ⟨_, s'', l'', hl', hF'', hT', hE'⟩
    rw [← hE', ← Twop.endFun_eq l'' _ _ _ hF'', hl', hT', hl, hT]

/-- The dimension of the space of states is positive when there is a negative form. -/
theorem dim_nonneg {L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ} (h : M.NegForm L) :
    (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
  obtain ⟨z, w, hzw, -⟩ := h
  have hz : z ≠ 0 := by
    rintro rfl
    rw [mInner_zero_left] at hzw
    exact lt_irrefl _ hzw
  have : Nontrivial (Conf ι ν × Conf ι ν) := ⟨(z, 0), 0, fun h => hz (congrArg Prod.fst h)⟩
  have h2 : (1 : ℝ) ≤ Module.finrank ℝ (Conf ι ν × Conf ι ν) := by
    exact_mod_cast (Module.finrank_pos (R := ℝ) (M := Conf ι ν × Conf ι ν))
  linarith

/-- Near a state that follows a word, the states of an analytic hypersurface with negative conormals
whose end states lie in a thin set are null. -/
theorem local_null [Nonempty ι] {B : Set (Conf ι ν × Conf ι ν)} (hB : M.Thin B)
    {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W) {φ : Conf ι ν × Conf ι ν → ℝ}
    (hφ : AnalyticOnNhd ℝ φ W) (hd : ∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x))
    {x₁ : Conf ι ν × Conf ι ν} (hx₁W : x₁ ∈ W) (hx₁0 : φ x₁ = 0) (hx₁s : M.UStrict x₁.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF₁ : Follows x₁.1 x₁.2 s l) :
    ∃ U ∈ 𝓝 x₁, μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x ∈ U | φ x = 0 ∧ ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' ∧
        totalTime s' l' = totalTime s l ∧ endState x.1 x.2 s' l' ∈ B} = 0 := by
  set E : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν :=
    fun y => Twop.endFun (l.map Prod.fst) (y, totalTime s l) with hEdef
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hEs : ContDiffAt ℝ ω E x₁ :=
    ContDiffAt.comp x₁ (g := Twop.endFun (l.map Prod.fst))
      (f := fun y : Conf ι ν × Conf ι ν => (y, totalTime s l))
      (analytic_endFun l _ _ _ hF₁ _) (contDiffAt_id.prodMk contDiffAt_const)
  have hev := eventually_end hx₁s hF₁
  -- the derivative is invertible
  obtain ⟨-, s₁, l₁, hF₁', hT₁, hE₁, hD₁⟩ := hev.self_of_nhds
  obtain ⟨rfl, rfl⟩ := hF₁'.stab_unique _ _ _ _ _ _ hF₁ hT₁
  let e' : (Conf ι ν × Conf ι ν) ≃L[ℝ] (Conf ι ν × Conf ι ν) :=
    (LinearEquiv.ofInjectiveEndo _ (tangentMap_injective hF₁)).toContinuousLinearEquiv
  have he' : (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) =
      LinearMap.toContinuousLinearMap (tangentMap x₁.1 x₁.2 s₁ l₁) :=
    ContinuousLinearMap.ext fun y => rfl
  have hGd : HasFDerivAt E (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) x₁ := by
    rw [he']
    exact hD₁
  let e := hEs.toOpenPartialHomeomorph E hGd hω
  have hx₁e : x₁ ∈ e.source := hEs.mem_toOpenPartialHomeomorph_source hGd hω
  have hsymm : ContDiffAt ℝ ω e.symm (E x₁) := hEs.to_localInverse hGd hω
  set x₀ := E x₁ with hx₀
  have hex₀ : e.symm x₀ = x₁ := e.left_inv hx₁e
  have hxt : x₀ ∈ e.target := e.map_source hx₁e
  have hx₀s : M.UStrict x₀.1 := by
    have h1 := hF₁.stab_strict_end
    rwa [hE₁] at h1
  -- a neighbourhood of the new state
  set Good : Set (Conf ι ν × Conf ι ν) := {y | M.UStrict y.1 ∧ ∃ (s' : ℝ)
    (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' ∧ totalTime s' l' = totalTime s₁ l₁ ∧
      endState y.1 y.2 s' l' = E y ∧
      HasFDerivAt E (LinearMap.toContinuousLinearMap (tangentMap y.1 y.2 s' l')) y} with hGood
  have hGoodn : Good ∈ 𝓝 x₁ := hev
  have hnear : ∀ᶠ y in 𝓝 x₀, y ∈ e.target ∧ e.symm y ∈ W ∧ e.symm y ∈ Good ∧
      AnalyticAt ℝ e.symm y := by
    have h1 : Tendsto e.symm (𝓝 x₀) (𝓝 x₁) := by
      have := hsymm.continuousAt.tendsto
      rwa [hex₀] at this
    exact (show ∀ᶠ y in 𝓝 x₀, y ∈ e.target from e.open_target.mem_nhds hxt).and
      ((show ∀ᶠ y in 𝓝 x₀, e.symm y ∈ W from h1.eventually (hW.mem_nhds hx₁W)).and
        ((show ∀ᶠ y in 𝓝 x₀, e.symm y ∈ Good from h1.eventually hGoodn).and
          hsymm.analyticAt.eventually_analyticAt))
  obtain ⟨W', hW'sub, hW', hx₀W'⟩ := mem_nhds_iff.1 hnear
  have hW's : ∀ y ∈ W', M.UStrict y.1 := by
    intro y hy
    obtain ⟨hyt, -, ⟨-, s', l', hF', -, hE', -⟩, -⟩ := hW'sub hy
    have h1 := hF'.stab_strict_end
    rw [hE'] at h1
    have h2 : E (e.symm y) = y := e.right_inv hyt
    rwa [h2] at h1
  have hφ' : AnalyticOnNhd ℝ (fun y => φ (e.symm y)) W' := fun y hy =>
    AnalyticAt.comp (g := φ) (f := e.symm) (hφ _ (hW'sub hy).2.1) (hW'sub hy).2.2.2
  have hd' : ∀ y ∈ W', φ (e.symm y) = 0 → M.NegForm (fderiv ℝ (fun y => φ (e.symm y)) y) := by
    intro y hy hy0
    obtain ⟨hyt, hyW, ⟨-, s', l', hF', hT', -, hD'⟩, hys⟩ := hW'sub hy
    obtain ⟨z, w, hzw, hzd⟩ := hd _ hyW hy0
    obtain ⟨z', w', h1, h2⟩ := transport_conormal l' _ _ _ hF' z w
    refine ⟨z', w', h2.trans_lt hzw, fun ξ => ?_⟩
    have hsd := hys.differentiableAt.hasFDerivAt
    have h3 : HasFDerivAt (fun y => φ (e.symm y)) _ y :=
      (hφ _ hyW).differentiableAt.hasFDerivAt.comp y hsd
    rw [h3.fderiv]
    set η := fderiv ℝ e.symm y ξ with hη
    change fderiv ℝ φ (e.symm y) η = _
    rw [hzd]
    -- the inverse of the derivative
    have h4 : HasFDerivAt (fun y => E (e.symm y)) _ y := hD'.comp y hsd
    have h5 : (fun y => E (e.symm y)) =ᶠ[𝓝 y] id := by
      filter_upwards [e.open_target.mem_nhds hyt] with y' hy'
      exact e.right_inv hy'
    have h6 := h4.unique ((hasFDerivAt_id y).congr_of_eventuallyEq h5)
    have h7 : tangentMap (e.symm y).1 (e.symm y).2 s' l' η = ξ :=
      congrArg (fun L : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) => L ξ) h6
    rw [← h1 η, h7]
  have hnull := hB W' (fun y => φ (e.symm y)) hW' hW's hφ' hd'
  obtain ⟨K, t, ht, hlip⟩ := (hsymm.of_le (m := 1) le_top).exists_lipschitzOnWith
  -- the states near `x₁` are images of states near `x₀`
  have hGc : ContinuousAt E x₁ := hEs.continuousAt
  have hU : ∀ᶠ x in 𝓝 x₁, x ∈ Good ∧ x ∈ e.source ∧ E x ∈ t ∧ E x ∈ W' :=
    (show ∀ᶠ x in 𝓝 x₁, x ∈ Good from hGoodn).and
      ((show ∀ᶠ x in 𝓝 x₁, x ∈ e.source from e.open_source.mem_nhds hx₁e).and
        ((hGc.eventually ht).and (hGc.eventually (hW'.mem_nhds hx₀W'))))
  refine ⟨{x | x ∈ Good ∧ x ∈ e.source ∧ E x ∈ t ∧ E x ∈ W'}, hU, ?_⟩
  refine measure_mono_null (t := e.symm '' ({y ∈ W' | φ (e.symm y) = 0 ∧ y ∈ B} ∩ t)) ?_ ?_
  · rintro x ⟨⟨⟨-, s', l', hF', hT', hE', -⟩, hxe, hxt', hxW'⟩, hx0, s'', l'', hF'', hT'', hxB⟩
    have hinv : e.symm (E x) = x := e.left_inv hxe
    obtain ⟨rfl, rfl⟩ := hF'.stab_unique _ _ _ _ _ _ hF'' (hT'.trans hT''.symm)
    rw [hE'] at hxB
    exact ⟨E x, ⟨⟨hxW', by rw [hinv]; exact hx0, hxB⟩, hxt'⟩, hinv⟩
  · have h1 := (hlip.mono (inter_subset_right
      (s := {y ∈ W' | φ (e.symm y) = 0 ∧ y ∈ B}))).hausdorffMeasure_image_le
        (dim_nonneg (hd x₁ hx₁W hx₁0))
    rw [measure_mono_null inter_subset_left hnull, mul_zero] at h1
    exact nonpos_iff_eq_zero.1 h1

/-- Thinness passes from the end states of words with a given total time to the initial states. -/
theorem thin_of_later {B : Set (Conf ι ν × Conf ι ν)} (hB : M.Thin B) (r : ℝ) :
    M.Thin {x | ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ totalTime s l = r ∧
      endState x.1 x.2 s l ∈ B} := by
  intro W φ hW hWs hφ hd
  refine measure_null_of_locally_null _ ?_
  rintro x ⟨hxW, hx0, s, l, hF, rfl, -⟩
  have : Nonempty ι := by
    by_contra hι
    rw [not_nonempty_iff] at hι
    obtain ⟨z, w, hzw, -⟩ := hd x hxW hx0
    rw [Subsingleton.elim z 0, mInner_zero_left] at hzw
    exact lt_irrefl _ hzw
  obtain ⟨U, hU, hnull⟩ := local_null hB hW hφ hd hxW hx0 (hWs x hxW) hF
  refine ⟨_, inter_mem_nhdsWithin _ hU, measure_mono_null ?_ hnull⟩
  rintro y ⟨⟨-, hy0, h⟩, hyU⟩
  exact ⟨hyU, hy0, h⟩

/-- Thinness passes from the orbits that use only given symbols to those that do it from some time
on. -/
theorem thin_finallyWithin {P : Set M.Symbol} (h : M.Thin (M.Within P)) :
    M.Thin (M.FinallyWithin P) := by
  intro W φ hW hWs hφ hd
  refine measure_mono_null ?_ (measure_iUnion_null fun r : ℚ =>
    thin_of_later h (r : ℝ) W φ hW hWs hφ hd)
  rintro x ⟨hxW, hx0, hx⟩
  obtain ⟨r, hr⟩ := exists_rat_within hx
  exact mem_iUnion.2 ⟨r, hxW, hx0, hr⟩

end Wmea

alias measurableSet_within := Wmea.measurableSet_within
alias thin_finallyWithin := Wmea.thin_finallyWithin

end Model

end HardBallsBox
