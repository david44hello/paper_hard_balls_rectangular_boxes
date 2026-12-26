-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.GenericSingular
public import HardBallsBox.Proofs.BalancedNeutral
public import HardBallsBox.Proofs.PastSingularCover
public import HardBallsBox.Proofs.WithinBase
public import HardBallsBox.Proofs.RankFamily
public import HardBallsBox.Proofs.OutgoingSufficient
public import HardBallsBox.Proofs.CutVolume

/-!
# The collisions before a balanced tail

Let the forward orbit of a state be balanced on the axes in `S` from the time `a` on, and rich in the
smaller system. Near the state after the time `a` there are states with a word whose neutral space lies
in the span of the velocity and of the common translations on the axes in `S`. The flow up to the time
`a` is open, so there are states `x'` near the given state whose orbit reaches such states. When the
given state has no sufficient window, the neutral space of the whole word has at least two dimensions,
and by genericity this holds at `x'` too. So some neutral vector of `x'` is transported by the
collisions before the time `a` to a nonzero common translation `W` on the axes in `S`.

An axis `t` outside `S` shows that the collisions before the time `a` do not change `W`: at a hit the
relative projection of the transported vector is a multiple of the relative velocity, whose
coordinate `t` is not zero outside a null set, while the coordinate `t` of `W` vanishes. So the
relative projection of `W` vanishes at each hit, and the symbols before the time `a` are balanced on
every axis on which `W` does not vanish.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology Module
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Pref

open Rfam

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Transport of a common translation through a word -/

/-- After every hit of the word the relative velocity of the symbol of the hit has a nonzero
coordinate on the axis `t`. -/
@[expose] def Off (t : Fin ν) : M.Word → Conf ι ν → Prop
  | [], _ => True
  | a :: w, V => a.1.relVel (a.1.refl a.2 V) t ≠ 0 ∧ Off t w (a.1.refl a.2 V)

/-- The neutral space of two consecutive words. -/
theorem pref_neutral_append (w w' : M.Word) : ∀ V u : Conf ι ν, u ∈ Word.neutral (w ++ w') V ↔
    u ∈ Word.neutral w V ∧ Word.map w u ∈ Word.neutral w' (Word.map w V) := by
  induction w with
  | nil => intro V u; exact ⟨fun h => ⟨Word.neutral_le _ _ h, h⟩, fun h => h.2⟩
  | cons a w ih =>
    intro V u
    rw [List.cons_append, Word.mem_neutral_cons, Word.mem_neutral_cons, ih]
    constructor
    · rintro ⟨h1, h2, h3, h4⟩; exact ⟨⟨h1, h2, h3⟩, h4⟩
    · rintro ⟨⟨h1, h2, h3⟩, h4⟩; exact ⟨h1, h2, h3, h4⟩

/-- When a neutral vector is transported by a word to a vector `W` all of whose relative projections
vanish on the axis `t`, and the relative velocities after the hits do not vanish there, then the hits
do not change the vector, and its relative projections at the hits are zero. -/
theorem pref_transport {t : Fin ν} {W : Conf ι ν} (hW : ∀ e : M.Symbol, e.relVel W t = 0)
    (w : M.Word) : ∀ V u : Conf ι ν, Off t w V → u ∈ Word.neutral w V → Word.map w u = W →
      u = W ∧ ∀ a ∈ w, a.1.relVel W = 0 := by
  induction w with
  | nil => intro V u _ _ h; exact ⟨h, fun a ha => absurd ha List.not_mem_nil⟩
  | cons a w ih =>
    intro V u hoff hu hmap
    obtain ⟨h1, h2⟩ := hoff
    obtain ⟨-, h3, h4⟩ := Word.mem_neutral_cons.1 hu
    obtain ⟨h5, h6⟩ := ih _ _ h2 h4 hmap
    obtain ⟨k, hk⟩ := Submodule.mem_span_singleton.1 h3
    have h7 : a.1.relVel W = k • a.1.relVel (a.1.refl a.2 V) := by
      rw [← h5, relVel_refl, relVel_refl, ← hk, map_smul]
    have h8 : k = 0 := by
      have := hW a.1
      rw [h7, PiLp.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_right h1
    have h9 : a.1.relVel u = 0 := by rw [← hk, h8, zero_smul]
    have h10 : a.1.refl a.2 u = u := by
      rw [refl_apply, h9, inner_zero_right, mul_zero, zero_smul, sub_zero]
    have h11 : u = W := h10.symm.trans h5
    refine ⟨h11, fun b hb => ?_⟩
    rcases List.mem_cons.1 hb with rfl | hb
    · rw [← h11]; exact h9
    · exact h6 b hb

theorem pref_relVel_shift (e : M.Symbol) (S : Finset (Fin ν)) (σ : Fin ν → ι → ℤˣ) (c : Fin ν → ℝ)
    (t : Fin ν) : e.relVel (signedShift S σ c) t =
      if t ∈ S then (((σ t e.i : ℤ) : ℝ) - ((e.ε t : ℤ) : ℝ) * ((σ t e.j : ℤ) : ℝ)) * c t else 0 := by
  change (if t ∈ S then ((σ t e.i : ℤ) : ℝ) * c t else 0) -
    ((e.ε t : ℤ) : ℝ) * (if t ∈ S then ((σ t e.j : ℤ) : ℝ) * c t else 0) = _
  split_ifs <;> ring

/-- A symbol for which the relative projection of a common translation vanishes is balanced on the axes
on which the translation does not vanish. -/
theorem pref_balanced {e : M.Symbol} {S : Finset (Fin ν)} {σ : Fin ν → ι → ℤˣ} {c : Fin ν → ℝ}
    (h : e.relVel (signedShift S σ c) = 0) {t : Fin ν} (ht : t ∈ S) (hc : c t ≠ 0) :
    e ∈ M.balancedSymbols {t} σ := by
  have h1 : e.relVel (signedShift S σ c) t = 0 := by rw [h]; rfl
  rw [pref_relVel_shift, ite_eq_left ht] at h1
  have h2 := (mul_eq_zero.1 h1).resolve_right hc
  intro t' ht'
  rw [Finset.mem_singleton.1 ht']
  rcases Int.units_eq_one_or (σ t e.i) with h3 | h3 <;>
    rcases Int.units_eq_one_or (σ t e.j) with h4 | h4 <;>
      rcases Int.units_eq_one_or (e.ε t) with h5 | h5 <;>
        rw [h3, h4, h5] at h2 ⊢ <;> first | rfl | (exfalso; norm_num at h2)

/-- A space of at least two dimensions that is mapped by an injective map into the sum of a line and a
space `R` contains a vector with a nonzero image in `R`. -/
theorem pref_exists_image {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {N R : Submodule ℝ E} {G : E →ₗ[ℝ] E} (hG : Function.Injective G) (hN : 2 ≤ finrank ℝ N) {I : E}
    (h : ∀ u ∈ N, G u ∈ Submodule.span ℝ {I} ⊔ R) : ∃ u ∈ N, G u ∈ R ∧ G u ≠ 0 := by
  by_contra! hcon
  have h1 : N.map G ⊓ R = ⊥ := by
    rw [Submodule.eq_bot_iff]
    rintro _ ⟨⟨u, hu, rfl⟩, h2⟩
    exact hcon u hu h2
  have h2 := Submodule.finrank_sup_add_finrank_inf_eq (N.map G) R
  rw [h1, finrank_bot, add_zero, ← (Submodule.equivMapOfInjective G hG N).finrank_eq] at h2
  have h3 : N.map G ⊔ R ≤ Submodule.span ℝ {I} ⊔ R := by
    refine sup_le ?_ le_sup_right
    rintro _ ⟨u, hu, rfl⟩
    exact h u hu
  have h4 := Submodule.finrank_mono h3
  have h5 := Submodule.finrank_add_le_finrank_add_finrank (Submodule.span ℝ {I}) R
  have h6 : finrank ℝ (Submodule.span ℝ {I}) ≤ 1 := by
    rcases eq_or_ne I 0 with rfl | hI
    · rw [Submodule.span_zero_singleton, finrank_bot]; exact zero_le_one
    · exact (finrank_span_singleton hI).le
  omega

/-- The symbols of the first word are balanced on one axis in `S`, when the neutral space of the second
word lies in the span of one vector and of the common translations on the axes in `S`, and the
neutral space of both words has at least two dimensions. -/
theorem pref_core {S : Finset (Fin ν)} {σ : Fin ν → ι → ℤˣ} {t : Fin ν} (ht : t ∉ S)
    {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    (hoff : Off t (wordOf q V s l) V) {w₂ : M.Word}
    (hdim : 2 ≤ finrank ℝ (Word.neutral (wordOf q V s l ++ w₂) V)) {I : Conf ι ν}
    (hK : Word.neutral w₂ (endState q V s l).2 ≤
      Submodule.span ℝ {I} ⊔ LinearMap.range (signedShift S σ)) :
    ∃ s' ∈ S, ∀ c ∈ l.map Prod.fst, c.e ∈ M.balancedSymbols {s'} σ := by
  have hU := isUnit_wordOf l q V s hF
  rw [endState_snd] at hK
  have hG : Function.Injective (Word.map (wordOf q V s l)) := fun a b h => by
    rw [← map_reverse _ hU a, h, map_reverse _ hU b]
  obtain ⟨u, hu, ⟨c, hc⟩, hne⟩ := pref_exists_image hG hdim
    fun u hu => hK ((pref_neutral_append _ _ _ _).1 hu).2
  obtain ⟨-, h1⟩ := pref_transport (t := t) (W := signedShift S σ c)
    (fun e => by rw [pref_relVel_shift, ite_eq_right ht]) _ V u hoff
    ((pref_neutral_append _ _ _ _).1 hu).1 hc.symm
  obtain ⟨s', hs', hcs⟩ : ∃ s' ∈ S, c s' ≠ 0 := by
    by_contra! h
    refine hne (hc ▸ ?_)
    ext i s'
    change (if s' ∈ S then ((σ s' i : ℤ) : ℝ) * c s' else 0) = 0
    split_ifs with h2
    · rw [h s' h2, mul_zero]
    · rfl
  refine ⟨s', hs', fun c' hc' => ?_⟩
  have h2 : c'.e ∈ List.map Prod.fst (wordOf q V s l) := by
    rw [wordOf_symbols]; exact List.mem_map_of_mem hc'
  obtain ⟨a, ha, hae⟩ := List.mem_map.1 h2
  exact pref_balanced (hae ▸ h1 a ha) hs' hcs

/-! ### Relative velocities with a vanishing coordinate -/

/-- The coordinate on the axis `t` of the relative velocity, as a form on the states. -/
noncomputable def axisForm (e : M.Symbol) (t : Fin ν) : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    (((EuclideanSpace.proj t : EuclideanSpace ℝ (Fin ν) →L[ℝ] ℝ).toLinearMap ∘ₗ e.relVel) ∘ₗ
      LinearMap.snd ℝ (Conf ι ν) (Conf ι ν))

theorem axisForm_apply (e : M.Symbol) (t : Fin ν) (y : Conf ι ν × Conf ι ν) :
    axisForm e t y = e.relVel y.2 t := by
  unfold axisForm; rfl

/-- The states whose relative velocity for a given symbol vanishes on a given axis form a thin set: a
conormal of this set has no spatial part. -/
theorem pref_thin_axis (e : M.Symbol) (t : Fin ν) :
    M.Thin {y : Conf ι ν × Conf ι ν | e.relVel y.2 t = 0} := by
  intro W φ hW _ hφ hd
  refine measure_null_of_locally_null _ ?_
  rintro x ⟨hxW, hx0, hxt⟩
  obtain ⟨z, w, hzw, hL⟩ := hd x hxW hx0
  have hz : z ≠ 0 := by
    rintro rfl
    rw [mInner_zero_left] at hzw
    exact lt_irrefl _ hzw
  have hzz := mInner_self_pos (M := M) hz
  have hφx : ContDiffAt ℝ ω φ x := (hφ x hxW).contDiffAt
  have hst := hφx.hasStrictFDerivAt_fderiv (by simp)
  have hpair := hst.prodMk (axisForm e t).hasStrictFDerivAt
  have hsurj2 : Function.Surjective ((fderiv ℝ φ x).prod (axisForm e t)) := by
    rintro ⟨r₁, r₂⟩
    set η : Conf ι ν := e.lift (r₂ • EuclideanSpace.single t (1 : ℝ)) with hη
    refine ⟨(((r₁ - M.massInner w η) / M.massInner z z) • z, η), Prod.ext ?_ ?_⟩
    · change fderiv ℝ φ x _ = r₁
      rw [hL]
      simp only [mInner_smul_right]
      rw [div_mul_cancel₀ _ hzz.ne']
      ring
    · change axisForm e t _ = r₂
      rw [axisForm_apply, hη, relVel_lift']
      simp
  have hopen := hpair.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj2)
  have hne : ∃ᶠ y in 𝓝 x, φ y = 0 ∧ axisForm e t y ≠ 0 := by
    intro hev
    have h1 : ∀ᶠ p in 𝓝 ((0 : ℝ), (0 : ℝ)), ¬ (p.1 = 0 ∧ p.2 ≠ 0) := by
      have h0 : (φ x, axisForm e t x) = ((0 : ℝ), (0 : ℝ)) :=
        Prod.ext hx0 ((axisForm_apply e t x).trans hxt)
      rw [← h0, ← hopen]
      exact hev
    have h2 : Tendsto (fun r : ℝ => ((0 : ℝ), r)) (𝓝 0) (𝓝 ((0 : ℝ), (0 : ℝ))) :=
      (continuous_const.prodMk continuous_id).tendsto 0
    obtain ⟨r, hr, hr0⟩ := (((h2.eventually h1).filter_mono
      (nhdsWithin_le_nhds (s := {(0 : ℝ)}ᶜ))).and self_mem_nhdsWithin).exists
    exact hr ⟨rfl, hr0⟩
  obtain ⟨O, hO, hnull⟩ := Outs.outs_null_section (F := ℝ) hφx hx0
    (fun r => by
      obtain ⟨ξ, hξ⟩ := hsurj2 (r, 0)
      exact ⟨ξ, congrArg Prod.fst hξ⟩) (axisForm e t).contDiff.contDiffAt hne
    (d := (finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1) (by rw [finrank_self, Nat.cast_one])
  refine ⟨_, inter_mem_nhdsWithin _ hO, measure_mono_null ?_ hnull⟩
  rintro y ⟨⟨-, hy0, hyt⟩, hyO⟩
  exact ⟨hyO, hy0, (axisForm_apply e t y).trans hyt⟩

/-- The states that have at some rational time a relative velocity that vanishes on the axis `t` form a
thin set. -/
theorem pref_thin_slow (t : Fin ν) : M.Thin {x : Conf ι ν × Conf ι ν | ∃ (r : ℚ) (c : M.Contact)
    (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ totalTime s l = r ∧
      c.e.relVel (endState x.1 x.2 s l).2 t = 0} := by
  intro W φ hW hWs hφ hd
  have : Countable M.Contact := countable_contacts
  refine measure_mono_null ?_ (measure_iUnion_null fun r : ℚ => measure_iUnion_null
    fun c : M.Contact => Wmea.thin_of_later (pref_thin_axis c.e t) (r : ℝ) W φ hW hWs hφ hd)
  rintro x ⟨hxW, hx0, r, c, s, l, h1, h2, h3⟩
  exact mem_iUnion₂.2 ⟨r, c, hxW, hx0, s, l, h1, h2, h3⟩

/-- When the relative velocities at rational times do not vanish on the axis `t`, they do not vanish
there after the hits. -/
theorem pref_off {t : Fin ν} (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s t₀ : ℝ),
    Follows q V s l → (∀ (s₁ : ℝ) (l₁ : List (M.Contact × ℝ)), Follows q V s₁ l₁ →
      (∃ r : ℚ, t₀ + totalTime s₁ l₁ = r) →
        ∀ c : M.Contact, c.e.relVel (endState q V s₁ l₁).2 t ≠ 0) →
    Off t (wordOf q V s l) V := by
  induction l with
  | nil => intro q V s t₀ _ _; trivial
  | cons a l ih =>
    intro q V s t₀ hF h
    obtain ⟨hs, h1, h2, h3, h4⟩ := hF
    refine ⟨?_, ih _ _ a.2 (t₀ + s) h4 ?_⟩
    · obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn (show t₀ + s < t₀ + s + a.2 by linarith [h4.pos])
      have h5 := follows_free h4
      exact h s [(a.1, r - (t₀ + s))] ⟨hs, h1, h2, h3, by simp only; linarith,
        fun u hu => h5 u ⟨hu.1, by have := hu.2; simp only at this; linarith⟩⟩
        ⟨r, by simp only [totalTime, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]; ring⟩ a.1
    · rintro s₁ l₁ hF₁ ⟨r, hr⟩ c
      exact h s ((a.1, s₁) :: l₁) ⟨hs, h1, h2, h3, hF₁⟩
        ⟨r, by rw [totalTime_cons, ← hr]; ring⟩ c

/-- Relative velocities after the hits that do not vanish on the axis `t` do not vanish there for the
states nearby that follow the same contacts. -/
theorem pref_off_persist {t : Fin ν} (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → Off t (wordOf q V s l) V →
    ∀ᶠ y : Conf ι ν × Conf ι ν in 𝓝 (q, V), ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)),
      Follows y.1 y.2 s' l' → l'.map Prod.fst = l.map Prod.fst →
      Off t (wordOf y.1 y.2 s' l') y.2 := by
  induction l with
  | nil =>
    intro q V s _ _
    refine Eventually.of_forall fun y s' l' _ hl => ?_
    rw [List.map_nil, List.map_eq_nil_iff] at hl
    subst hl
    trivial
  | cons a l ih =>
    intro q V s hF hoff
    obtain ⟨-, -, h1, h2, h3⟩ := hF
    obtain ⟨h4, h5⟩ := hoff
    have ht := a.1.hitTime_eq h1.1 h2
    have hc : ContinuousAt a.1.hitState (q, V) :=
      (Phys.contDiffAt_hitState a.1 (by rw [ht]; exact h1.1) (by rw [ht]; exact h2)).continuousAt
    have he := Phys.hitState_eq h1.1 h2
    have h6 := ih _ _ _ h3 h5
    rw [← he] at h6
    have h7 : ContinuousAt (fun y => axisForm a.1.e t (a.1.hitState y)) (q, V) :=
      ContinuousAt.comp (g := axisForm a.1.e t) (axisForm a.1.e t).continuous.continuousAt hc
    have h8 := h7.eventually_ne (y := 0) (by rw [axisForm_apply, he]; exact h4)
    filter_upwards [hc.eventually h6, h8] with y hy1 hy2 s' l' hF' hl
    cases l' with
    | nil => simp at hl
    | cons b l' =>
      obtain ⟨b, r⟩ := b
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨rfl, hl⟩ := hl
      obtain ⟨-, -, h1', h2', h3'⟩ := hF'
      have he' : a.1.hitState y = _ := Phys.hitState_eq h1'.1 h2'
      rw [axisForm_apply, he'] at hy2
      rw [he'] at hy1
      exact ⟨hy2, hy1 _ _ h3' hl⟩

/-! ### Orbits -/

/-- The symbols of an orbit that starts later. -/
theorem pref_symbolsOn_shift (J : Set ℝ) (q v : ℝ → Conf ι ν) (a : ℝ) :
    M.symbolsOn J (shift q a) (shift v a) = M.symbolsOn ((fun u => a + u) '' J) q v := by
  ext e
  constructor
  · rintro ⟨τ, hτ, vm, ⟨ε, hε, h1⟩, h2⟩
    refine ⟨a + τ, ⟨τ, hτ, rfl⟩, vm, ⟨ε, hε, fun u hu => ?_⟩, h2⟩
    have h3 := h1 (u - a) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    unfold shift at h3
    rwa [add_sub_cancel] at h3
  · rintro ⟨_, ⟨τ, hτ, rfl⟩, vm, ⟨ε, hε, h1⟩, h2⟩
    exact ⟨τ, hτ, vm, ⟨ε, hε, fun u hu =>
      h1 (a + u) ⟨by simp only; linarith [hu.1], by simp only; linarith [hu.2]⟩⟩, h2⟩

theorem pref_rich_shift {q v : ℝ → Conf ι ν} (h : M.RichForward q v) (a : ℝ) :
    M.RichForward (shift q a) (shift v a) := by
  intro b
  obtain ⟨c, hc, h1⟩ := h (a + b)
  refine ⟨c - a, by linarith, ?_⟩
  rw [pref_symbolsOn_shift, image_const_add_Ioc, add_sub_cancel]
  exact h1

/-- When a state on a past singular flow-out has no sufficient window later on, the neutral spaces of
its words have at least two dimensions. -/
theorem pref_two_le [Nonempty ι] {x : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν}
    (hq : M.OrbitOf (Ici 0) q v x) (hxs : M.UStrict x.1) (hP : M.PastSingular x)
    (hW : ¬ M.WindowLater x) {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) :
    2 ≤ finrank ℝ (Word.neutral (wordOf x.1 x.2 s l) x.2) := by
  have hI0 : M.internalFun x.2 ≠ 0 := by
    intro h0
    have h1 : ∀ e : M.Symbol, e.relVel x.2 = 0 := fun e => by
      rw [← Cuts.cut_relVel_internalFun, h0, map_zero]
    obtain ⟨τ, -, -, ⟨c, -, -, h2⟩ | ⟨c, _, -, -, -, -, -, h2, -⟩⟩ := hP
    · exact h2 (h1 _)
    · rw [h1, inner_zero_right] at h2
      exact lt_irrefl _ h2
  have hmem : M.internalFun x.2 ∈ Word.neutral (wordOf x.1 x.2 s l) x.2 := by
    rw [neutral_congr _ x.2 (M.internalFun x.2) fun e => (Cuts.cut_relVel_internalFun e _).symm]
    exact Word.self_mem_neutral _ (M.internal x.2).2
  have hne : Submodule.span ℝ {M.internalFun x.2} ≠ Word.neutral (wordOf x.1 x.2 s l) x.2 := by
    intro heq
    have hs := hF.pos
    obtain ⟨h1, -, h3⟩ := follows_advance (half_pos hs) (half_lt_self hs) hF
    have hq' := hq
    obtain ⟨hreg, rfl⟩ := hq
    have hF' : Follows (q 0) (v 0) (s / 2) ([] : List (M.Contact × ℝ)) :=
      ⟨half_pos hs, fun u hu => follows_free hF u ⟨hu.1, hu.2.trans_lt (half_lt_self hs)⟩⟩
    have hend := hF'.stab_endState_eq (fun τ hτ => hreg τ hτ.1) hxs
    rw [stab_totalTime_nil] at hend
    have hstr := hF'.stab_strict_end
    refine hW ⟨q, v, hq', s / 2, half_pos hs, ?_, ?_⟩
    · rw [hend] at hstr
      exact ((ustrict_iff _).1 hstr).2
    · rw [← hend]
      exact ⟨s - s / 2, l, h1, by
        change Word.neutral (wordOf (q 0 + (s / 2) • v 0) (v 0) (s - s / 2) l) (v 0) = _
        rw [h3]; exact heq.symm⟩
  have hlt := lt_of_le_of_ne ((Submodule.span_singleton_le_iff_mem _ _).2 hmem) hne
  have h1 := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_span_singleton hI0] at h1
  omega

/-- The passage to the state after a word is an open map near the initial state. -/
theorem pref_map_nhds [Nonempty ι] {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) :
    ∃ E : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν, map E (𝓝 x) = 𝓝 (endState x.1 x.2 s l) ∧
      ∀ᶠ y in 𝓝 x, ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), l'.map Prod.fst = l.map Prod.fst ∧
        Follows y.1 y.2 s' l' ∧ endState y.1 y.2 s' l' = E y := by
  set E : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν :=
    fun y => Twop.endFun (l.map Prod.fst) (y, totalTime s l) with hE
  have hω : (ω : WithTop ℕ∞) ≠ 0 := by simp
  have hEs : ContDiffAt ℝ ω E x :=
    ContDiffAt.comp x (g := Twop.endFun (l.map Prod.fst))
      (f := fun y : Conf ι ν × Conf ι ν => (y, totalTime s l))
      (Wmea.analytic_endFun l _ _ _ hF _) (contDiffAt_id.prodMk contDiffAt_const)
  have hev := Wmea.eventually_end hx hF
  obtain ⟨-, s₁, l₁, hF₁, hT₁, hE₁, hD₁⟩ := hev.self_of_nhds
  obtain ⟨rfl, rfl⟩ := hF₁.stab_unique _ _ _ _ _ _ hF hT₁
  have hsurj : Function.Surjective
      (LinearMap.toContinuousLinearMap (tangentMap x.1 x.2 s₁ l₁)) :=
    LinearMap.injective_iff_surjective.1 (tangentMap_injective hF₁)
  have h1 := (hEs.hasStrictFDerivAt hD₁ hω).map_nhds_eq_of_surj (LinearMap.range_eq_top.2 hsurj)
  refine ⟨E, by rw [hE₁]; exact h1, ?_⟩
  obtain ⟨F, -, -, hev'⟩ := follows_persist_strict hF₁ hx
  filter_upwards [hev, hev'] with y ⟨_, s', l', hF', hT', hE', _⟩ ⟨_, s'', l'', hl, hF'', hT'', _⟩
  obtain ⟨rfl, rfl⟩ := hF'.stab_unique _ _ _ _ _ _ hF'' (hT'.trans hT''.symm)
  exact ⟨s', l', hl, hF', hE'⟩

/-- A state with a finally balanced orbit, rich in the smaller system, without a sufficient window,
whose neutral dimensions are generic and whose relative velocities do not vanish on an axis outside
`S`: the whole orbit is balanced on one axis in `S`. -/
theorem pref_state (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {S : Finset (Fin ν)} (hS : S ⊆ M.box)
    {t : Fin ν} (ht : t ∉ S) (hrich : (M.sub Finset.univ S hS).RichWordsTheorem)
    {σ : Fin ν → ι → ℤˣ} {x : Conf ι ν × Conf ι ν} (hP : M.PastSingular x)
    (hW : ¬ M.WindowLater x)
    (hgen : ∀ (n : ℕ) (cs : Fin n → M.Contact), FollowsWord cs x →
      ∀ᶠ y in 𝓝 x, neutralDim cs x ≤ neutralDim cs y)
    (hslow : ∀ (r : ℚ) (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l →
      totalTime s l = r → ∀ c : M.Contact, c.e.relVel (endState x.1 x.2 s l).2 t ≠ 0)
    {q v : ℝ → Conf ι ν} (hq : M.OrbitOf (Ici 0) q v x) {a₀ : ℝ}
    (ha₀ : M.symbolsOn (Ioi a₀) q v ⊆ M.balancedSymbols S σ)
    (hr : (M.sub Finset.univ S hS).RichForward (fun u => signFlips S σ (q u))
      (fun u => signFlips S σ (v u))) :
    ∃ s ∈ S, x ∈ M.Within (M.balancedSymbols {s} σ) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hxs : M.UStrict x.1 := by
    obtain ⟨τ, hτ, h, -⟩ := hP
    simpa using h 0 ⟨le_rfl, hτ⟩
  -- a free time after which the symbols are balanced
  obtain ⟨a, ⟨ha, -⟩, hfree⟩ :=
    stab_exists_free_between hq.1 (le_max_right a₀ 0) (lt_add_one (max a₀ 0))
  have ha0 : 0 < a := (le_max_right _ _).trans_lt ha
  have haa : a₀ < a := (le_max_left _ _).trans_lt ha
  obtain ⟨s₁, l₁, hF₁, hT₁, hE₁⟩ := Wmea.exists_word hxs hq ha0 hfree
  have hy : M.OrbitOf (Ici 0) (shift q a) (shift v a) (q a, v a) :=
    ⟨hq.1.stab_shift ha0.le, by rw [stab_shift_zero, stab_shift_zero]⟩
  have hsym : M.symbolsOn (Ioi 0) (shift q a) (shift v a) ⊆ M.balancedSymbols S σ := by
    rw [pref_symbolsOn_shift, image_const_add_Ioi, add_zero]
    rintro e ⟨τ, hτ, h⟩
    exact ha₀ ⟨τ, haa.trans hτ, h⟩
  obtain ⟨n, cs, hcs, hfr⟩ := balanced_neutral hν hN hS hrich (σ := σ) (x := (q a, v a))
    (hfree.stab_strict hq.1 ha0.le) hy hsym (pref_rich_shift hr a)
  -- the whole word of the given state
  obtain ⟨-, s₂, l₂, hF₂, hl₂⟩ := hcs
  obtain ⟨r, k, hFk, -, hLk, -, -⟩ := follows_append l₁ x.1 x.2 s₁ s₂ l₂ hF₁
    (by rw [hE₁]; exact hF₂)
  rw [hl₂] at hLk
  set L := l₁.map Prod.fst ++ List.ofFn cs with hL
  have hofn : L = List.ofFn (fun i : Fin L.length => L[i]) := List.ofFn_getElem.symm
  have hw : FollowsWord (fun i : Fin L.length => L[i]) x := ⟨hxs, r, k, hFk, hLk.trans hofn⟩
  have hdim : 2 ≤ neutralDim (fun i : Fin L.length => L[i]) x := by
    rw [neutralDim_eq hw hFk (hLk.trans hofn)]
    exact pref_two_le hq hxs hP hW hFk
  -- a state nearby
  have hoff : Off t (wordOf x.1 x.2 s₁ l₁) x.2 :=
    pref_off l₁ _ _ _ 0 hF₁ fun s l hF ⟨r, hr⟩ => hslow r s l hF ((zero_add _).symm.trans hr)
  obtain ⟨E, hE, hev⟩ := pref_map_nhds hxs hF₁
  rw [hE₁] at hE
  have hcs' : ∀ᶠ y in 𝓝 (q a, v a), FollowsWord cs y :=
    (Phys.isOpen_followsWord cs).mem_nhds ⟨hfree.stab_strict hq.1 ha0.le, s₂, l₂, hF₂, hl₂⟩
  have hwL : ∀ᶠ y in 𝓝 x, FollowsWord (fun i : Fin L.length => L[i]) y :=
    (Phys.isOpen_followsWord _).mem_nhds hw
  have hfr' := hfr.and_eventually hcs'
  rw [← hE, frequently_map] at hfr'
  obtain ⟨y, ⟨hK, hyw⟩, ⟨s', l', hl', hF', hE'⟩, hyL, hyd, hyo⟩ := (hfr'.and_eventually
    (hev.and (hwL.and ((hgen _ _ hw).and (pref_off_persist l₁ x.1 x.2 s₁ hF₁ hoff))))).exists
  rw [← hE'] at hK hyw
  obtain ⟨-, s'', l'', hF'', hl''⟩ := id hyw
  obtain ⟨r', k', hFk', -, hLk', -, hWk'⟩ := follows_append l' y.1 y.2 s' s'' l'' hF' hF''
  rw [vneutral_pmap cs hyw hF'' hl''] at hK
  have hdim' : 2 ≤ finrank ℝ (Word.neutral (wordOf y.1 y.2 s' l' ++
      wordOf (endState y.1 y.2 s' l').1 (endState y.1 y.2 s' l').2 s'' l'') y.2) := by
    rw [← hWk', ← neutralDim_eq hyL hFk' (by rw [hLk', hl', hl'']; exact hofn)]
    exact hdim.trans hyd
  obtain ⟨s, hs, hbal⟩ := pref_core ht hF' (hyo s' l' hF' hl') hdim' hK
  rw [hl'] at hbal
  -- the symbols before and after the time `a`
  refine ⟨s, hs, hxs, q, v, hq, ?_⟩
  rintro e ⟨τ, hτ, h⟩
  rcases le_or_gt τ a with h1 | h1
  · obtain ⟨b, hb, rfl⟩ := (Wmea.word_symbols hxs hq hF₁ e).1 ⟨τ, ⟨hτ, hT₁.symm ▸ h1⟩, h⟩
    exact hbal b.1 (List.mem_map_of_mem hb)
  · intro s₀ hs₀
    rw [Finset.mem_singleton.1 hs₀]
    exact ha₀ ⟨τ, haa.trans h1, h⟩ s hs

/-! ### The result -/

/-- For almost every state on the past singular flow-outs without a sufficient window, whose orbit is
finally balanced on the axes in `S`, not all axes, and rich in the smaller system, the whole
forward orbit is balanced on one of these axes. -/
theorem pastSingular_prefix_balanced (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {S : Finset (Fin ν)}
    (hS : S ⊆ M.box) (hS' : S ≠ Finset.univ)
    (hrich : (M.sub Finset.univ S hS).RichWordsTheorem) (σ : Fin ν → ι → ℤˣ) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x | M.PastSingular x ∧ ¬ M.WindowLater x ∧ (∃ q v, M.OrbitOf (Ici 0) q v x ∧
          (∃ a : ℝ, M.symbolsOn (Ioi a) q v ⊆ M.balancedSymbols S σ) ∧
          (M.sub Finset.univ S hS).RichForward (fun t => signFlips S σ (q t))
            (fun t => signFlips S σ (v t))) ∧
        ∀ s ∈ S, x ∉ M.Within (M.balancedSymbols {s} σ)} = 0 := by
  obtain ⟨t, ht⟩ : ∃ t, t ∉ S := by
    by_contra! h
    exact hS' (Finset.eq_univ_iff_forall.2 h)
  refine measure_mono_null ?_ (measure_union_null (pastSingular_generic_ae (M := M))
    (pastSingular_null_of_thin (pref_thin_slow (M := M) t)))
  rintro x ⟨hP, hW, ⟨q, v, hq, ⟨a₀, ha₀⟩, hr⟩, hno⟩
  by_contra hx
  rw [mem_union, not_or] at hx
  obtain ⟨hx1, hx2⟩ := hx
  obtain ⟨s, hs, h⟩ := pref_state hν hN hS ht hrich hP hW
    (fun n cs hcs => by
      by_contra h
      exact hx1 ⟨hP, n, cs, hcs, by simpa only [Filter.Frequently, not_lt] using h⟩)
    (fun r s l hF hT c h => hx2 ⟨hP, r, c, s, l, hF, hT, h⟩) hq ha₀ hr
  exact hno s hs h

end Pref

alias pastSingular_prefix_balanced := Pref.pastSingular_prefix_balanced

end Model

end HardBallsBox
