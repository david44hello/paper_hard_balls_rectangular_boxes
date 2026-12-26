-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.FinalBase
public import HardBallsBox.Proofs.NongenericCover
public import HardBallsBox.Proofs.LocalCodim
public import HardBallsBox.Proofs.ExactMode
public import HardBallsBox.Proofs.GenericWindows
public import HardBallsBox.Proofs.LocalNonseparation

/-!
# The states with two non-rich tails and generic ranks

An orbit that is rich in no direction of time has a finest type of its future, from some time on,
and one of its past. We look at the orbit at a rational time `T` after which the future has exactly
its finest type. Near the state at this time the states with these two types of tails lie in a
closed set that is null and does not separate small neighbourhoods. This set does not see common
translations and common drifts, so its trace on the states with velocities in `𝒵` has the same
properties, by the open linear map that removes the drift. Its closed pieces are closed null sets of
codimension two. There are only countably many types, times and words, and the covers are carried
back along the flow from the time `T` to the time zero.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Gncv

open Sg19 Ngcv

/-! ### Translations of the time -/

section Shift

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {ν : ℕ} {N : Model κ ν}

theorem gncv_symbolsOn_shift (q v : ℝ → Conf κ ν) (I : Set ℝ) (b : ℝ) :
    N.symbolsOn I (fun u => q (u + b)) (fun u => v (u + b)) =
      N.symbolsOn {u | u - b ∈ I} q v := by
  ext e
  constructor
  · rintro ⟨t, ht, vm, ⟨ε, hε, h1⟩, h2⟩
    refine ⟨t + b, by simpa using ht, vm, ⟨ε, hε, fun u hu => ?_⟩, h2⟩
    simpa using h1 (u - b) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  · rintro ⟨t, ht, vm, ⟨ε, hε, h1⟩, h2⟩
    refine ⟨t - b, ht, vm, ⟨ε, hε, fun u hu =>
      h1 (u + b) ⟨by linarith [hu.1], by linarith [hu.2]⟩⟩, ?_⟩
    unfold UCollision at h2 ⊢
    simpa only [sub_add_cancel] using h2

theorem gncv_symbolsOn_mono {I J : Set ℝ} (h : I ⊆ J) (q v : ℝ → Conf κ ν) :
    N.symbolsOn I q v ⊆ N.symbolsOn J q v := fun _ ⟨t, ht, h'⟩ => ⟨t, h ht, h'⟩

theorem gncv_rich_shift {q v : ℝ → Conf κ ν} (h : N.RichForward q v) (b : ℝ) :
    N.RichForward (fun u => q (u + b)) (fun u => v (u + b)) := by
  intro a
  obtain ⟨c, hc, hr⟩ := h (a + b)
  refine ⟨c - b, by linarith, ?_⟩
  rw [gncv_symbolsOn_shift]
  have h1 : {u : ℝ | u - b ∈ Ioc a (c - b)} = Ioc (a + b) c := by
    ext u
    simp only [mem_ofPred_eq, mem_Ioc]
    exact ⟨fun h => ⟨by linarith [h.1], by linarith [h.2]⟩,
      fun h => ⟨by linarith [h.1], by linarith [h.2]⟩⟩
  rwa [h1]

end Shift

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- A tail that has exactly the type `m` after the time `a` has it after every later time. -/
theorem gncv_exact_shift {m : TailMode M} {q v : ℝ → Conf ι ν} {a b : ℝ} (h : m.Exact q v a)
    (hab : a ≤ b) : m.Exact (fun u => q (u + b)) (fun u => v (u + b)) 0 := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, fun V hV hc ha => gncv_rich_shift (h2 V hV hc ha) b, fun V hV c a' => ?_⟩
  · rw [gncv_symbolsOn_shift]
    refine (gncv_symbolsOn_mono (fun u hu => ?_) q v).trans h1
    have h4 : 0 < u - b := hu
    exact mem_Ioi.2 (by linarith)
  · obtain ⟨e, he, h4⟩ := h3 V hV c (a' + b)
    refine ⟨e, ?_, h4⟩
    rw [gncv_symbolsOn_shift]
    refine gncv_symbolsOn_mono (fun u hu => ?_) q v he
    have h5 : a' + b < u := hu
    exact mem_Ioi.2 (by linarith)

/-- After every time there is a rational time at which nothing is touched, in the same free flight. -/
theorem gncv_exists_rat {q v : ℝ → Conf ι ν} (H : ∀ t, M.RegularAt q v t) (c : ℝ) :
    ∃ T : ℚ, c < T ∧ M.UStrict (q T) ∧ v T = v c := by
  obtain ⟨vm, ε, hε, -, hr, -⟩ := H c
  obtain ⟨T, h1, h2⟩ := exists_rat_btwn (lt_add_of_pos_right c hε)
  have h3 := (hr T ⟨h1.le, h2⟩).1
  refine ⟨T, h1, (H T).strict h1 fun u hu => ?_, h3⟩
  rw [h3, (hr u ⟨hu.1.le, hu.2.trans h2⟩).1]

/-! ### The types of tails are finitely many -/

theorem gncv_finite_tailMode : Finite (TailMode M) := by
  refine Finite.of_injective (β := Finset (Finset ι) × (Finset ι → Finset (Fin ν)) ×
    (Fin ν → ι → ℤˣ) × Finset (Finset ι) × (Finset ι → Fin ν → ℤˣ))
    (fun m => (m.parts, m.bal, m.sign, m.anti, m.par)) ?_
  rintro ⟨⟩ ⟨⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-! ### The closed set of the two tails does not see common translations -/

theorem gncv_tailClosure_congr {P : Set M.Symbol} {x y : Conf ι ν × Conf ι ν}
    (h₁ : Rfam.SameRel M x.1 y.1) (h₂ : Rfam.SameRel M x.2 y.2) (hx : x ∈ M.tailClosure P) :
    y ∈ M.tailClosure P := by
  intro j
  have hc : Continuous fun z : Conf ι ν × Conf ι ν => z + (y - x) := by fun_prop
  have h3 := map_mem_closure hc (hx j) (t := {y : Conf ι ν × Conf ι ν | M.UStrict y.1 ∧
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows y.1 y.2 s l ∧ (j : ℝ) ≤ totalTime s l ∧
      ∀ a ∈ l, a.1.e ∈ P}) ?_
  · simpa using h3
  rintro z ⟨hz, s, l, hF, hT, hP⟩
  have e1 : Rfam.SameRel M z.1 (z + (y - x)).1 := fun e => by
    change e.relVel z.1 = e.relVel (z.1 + (y.1 - x.1))
    rw [map_add, map_sub, h₁ e, sub_self, add_zero]
  have e2 : Rfam.SameRel M z.2 (z + (y - x)).2 := fun e => by
    change e.relVel z.2 = e.relVel (z.2 + (y.2 - x.2))
    rw [map_add, map_sub, h₂ e, sub_self, add_zero]
  exact ⟨e1.ustrict hz, s, l, (Rfam.follows_congr l _ _ _ _ s e1 e2 hF).1, hT, hP⟩

variable (M) in
/-- The states whose future belongs to the closed set for `P`, and whose past belongs, after the word
`cs` in the time `t`, to the closed set for `P'`. -/
@[expose] def gncvTails (P P' : Set M.Symbol) (cs : List M.Contact) (t : ℝ) :
    Set (Conf ι ν × Conf ι ν) :=
  {x | x ∈ M.tailClosure P ∧ (x.1, -x.2) ∈ prefixSet cs t (M.tailClosure P')}

theorem gncvTails_congr {P P' : Set M.Symbol} {cs : List M.Contact} {t : ℝ}
    {x y : Conf ι ν × Conf ι ν} (h₁ : Rfam.SameRel M x.1 y.1) (h₂ : Rfam.SameRel M x.2 y.2)
    (hx : x ∈ gncvTails M P P' cs t) : y ∈ gncvTails M P P' cs t := by
  refine ⟨gncv_tailClosure_congr h₁ h₂ hx.1, ?_⟩
  rintro _ ⟨s, l, hF, hl, hT, rfl⟩
  have h₃ : Rfam.SameRel M (-x.2) (-y.2) := fun e => by rw [map_neg, map_neg, h₂ e]
  have hF' := (Rfam.follows_congr l _ _ _ _ s (fun e => (h₁ e).symm) (fun e => (h₃ e).symm) hF).1
  obtain ⟨g1, g2⟩ := slim_end_sameRel l x.1 (-x.2) y.1 (-y.2) s h₁ h₃
  exact gncv_tailClosure_congr g1 g2 (hx.2 _ ⟨s, l, hF', hl, hT, rfl⟩)

/-- Orbits that use only symbols of `P` belong to the closed set. -/
theorem gncv_mem_tailClosure {P : Set M.Symbol} {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1)
    {q v : ℝ → Conf ι ν} (hq : M.OrbitOf (Ici 0) q v x) (h : M.symbolsOn (Ioi 0) q v ⊆ P) :
    x ∈ M.tailClosure P := by
  intro j
  obtain ⟨t, ht, hfree⟩ := stab_exists_free_between hq.1 j.cast_nonneg (lt_add_one (j : ℝ))
  have ht0 : 0 < t := j.cast_nonneg.trans_lt ht.1
  obtain ⟨s, l, hF, hT, -⟩ := Wmea.exists_word hx hq ht0 hfree
  refine subset_closure ⟨hx, s, l, hF, hT.symm ▸ ht.1.le, fun a ha => ?_⟩
  obtain ⟨τ, hτ, h1⟩ := (Wmea.word_symbols hx hq hF a.1.e).2 ⟨a, ha, rfl⟩
  exact h ⟨τ, hτ.1, h1⟩

/-! ### From all states to the states with velocities in `𝒵` -/

/-- A set of states that does not see common translations, and that is null and does not separate near a
state with velocity in `𝒵`, has a closed trace of codimension two on the states with velocities in
`𝒵` near this state. -/
theorem gncv_trace [Nonempty ι] {S : Set (Conf ι ν × Conf ι ν)}
    (hS : ∀ x y : Conf ι ν × Conf ι ν, Rfam.SameRel M x.1 y.1 → Rfam.SameRel M x.2 y.2 →
      x ∈ S → y ∈ S) {y₀ : M.LState} {ρ : ℝ} (hρ : 0 < ρ)
    (h1 : IsOpen (Metric.ball ((y₀.1, y₀.2.1) : Conf ι ν × Conf ι ν) ρ \ S))
    (h2 : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
      (Metric.ball ((y₀.1, y₀.2.1) : Conf ι ν × Conf ι ν) ρ ∩ S) = 0)
    (h3 : ∀ x ∈ Metric.ball ((y₀.1, y₀.2.1) : Conf ι ν × Conf ι ν) ρ, ∀ O ∈ 𝓝 x,
      ∃ G ⊆ O, IsOpen G ∧ x ∈ G ∧ IsPreconnected (G \ S)) :
    ∃ r > (0 : ℝ), M.CodimTwo {y ∈ Metric.closedBall y₀ r |
        ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∈ S} ∧
      (Measure.addHaar : Measure M.LState) {y ∈ Metric.closedBall y₀ r |
        ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∈ S} = 0 := by
  set B := Metric.ball ((y₀.1, y₀.2.1) : Conf ι ν × Conf ι ν) ρ with hB
  set J : M.LState →L[ℝ] (Conf ι ν × Conf ι ν) := Outs.outsIncl M with hJ
  set R : (Conf ι ν × Conf ι ν) →L[ℝ] M.LState :=
    LinearMap.toContinuousLinearMap (Avoi.restLin M) with hR
  have hRJ : ∀ y, R (J y) = y := fun y => Prod.ext rfl (ngcvInt_of_mem y.2)
  -- the removal of the drift is invisible
  have hrel₁ : ∀ x, Rfam.SameRel M x.1 (J (R x)).1 := fun x e => rfl
  have hrel₂ : ∀ x, Rfam.SameRel M x.2 (J (R x)).2 := fun x => ngcv_sameRel x.2
  have hSR : ∀ x, J (R x) ∈ S ↔ x ∈ S := fun x =>
    ⟨hS _ _ (fun e => (hrel₁ x e).symm) (fun e => (hrel₂ x e).symm), hS _ _ (hrel₁ x) (hrel₂ x)⟩
  have hRo : IsOpenMap R := (Avoi.restLin M).isOpenMap_of_finiteDimensional Avoi.restLin_surjective
  have hUo : IsOpen (J ⁻¹' B) := Metric.isOpen_ball.preimage J.continuous
  have hUS : IsOpen (J ⁻¹' B \ J ⁻¹' S) := h1.preimage J.continuous
  obtain ⟨r, hr, hrU⟩ := Metric.nhds_basis_closedBall.mem_iff.1
    (hUo.mem_nhds (show y₀ ∈ J ⁻¹' B from Metric.mem_ball_self hρ))
  refine ⟨r, hr, codimTwo_of_local (U := J ⁻¹' B) (S := J ⁻¹' S) hUo hUS ?_ ?_ ?_
    fun y hy => ⟨hrU hy.1, hy.2⟩⟩
  · -- small neighbourhoods
    rintro y ⟨hyB, -⟩ O hO
    have hO' : R ⁻¹' O ∈ 𝓝 (J y) :=
      R.continuous.continuousAt.preimage_mem_nhds (by rwa [hRJ])
    obtain ⟨G, hGO, hG, hyG, hGS⟩ := h3 (J y) hyB _ hO'
    refine ⟨R '' G, image_subset_iff.2 hGO, hRo G hG, ⟨J y, hyG, hRJ y⟩, ?_⟩
    have h4 : R '' G \ J ⁻¹' S = R '' (G \ S) := by
      ext z
      constructor
      · rintro ⟨⟨x, hx, rfl⟩, hz⟩
        exact ⟨x, ⟨hx, fun hxS => hz ((hSR x).2 hxS)⟩, rfl⟩
      · rintro ⟨x, ⟨hx, hxS⟩, rfl⟩
        exact ⟨⟨x, hx, rfl⟩, fun hz => hxS ((hSR x).1 hz)⟩
    rw [h4]
    exact hGS.image _ R.continuous.continuousOn
  · -- the trace is null
    have hm : MeasurableSet (J ⁻¹' B ∩ J ⁻¹' S)ᶜ := by
      rw [← sdiff_sdiff_right_self]
      exact (hUo.measurableSet.diff hUS.measurableSet).compl
    refine measure_eq_zero_iff_ae_notMem.2 ((MeasureTheory.ae_comp_linearMap_mem_iff
      (Avoi.restLin M) (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) Measure.addHaar
      Avoi.restLin_surjective hm).1 ?_)
    refine (measure_eq_zero_iff_ae_notMem (s := R ⁻¹' (J ⁻¹' B ∩ J ⁻¹' S))).1 ?_
    refine measure_null_of_locally_null _ fun x hx => ?_
    set d := J (R x) - x with hd
    have hcont : Continuous fun x' : Conf ι ν × Conf ι ν => x' + d := by fun_prop
    have hN : (fun x' : Conf ι ν × Conf ι ν => x' + d) ⁻¹' B ∈ 𝓝 x := by
      refine hcont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds ?_)
      rw [hd, add_sub_cancel]
      exact hx.1
    refine ⟨_, inter_mem_nhdsWithin _ hN, measure_mono_null
      (t := (fun x' : Conf ι ν × Conf ι ν => x' + d) ⁻¹' (B ∩ S)) ?_ ?_⟩
    · rintro x' ⟨⟨-, hx'⟩, hx'B⟩
      refine ⟨hx'B, hS x' _ (fun e => ?_) (fun e => ?_) ((hSR x').1 hx')⟩
      · change e.relVel x'.1 = e.relVel (x'.1 + ((J (R x)).1 - x.1))
        rw [map_add, map_sub, ← hrel₁ x e, sub_self, add_zero]
      · change e.relVel x'.2 = e.relVel (x'.2 + ((J (R x)).2 - x.2))
        rw [map_add, map_sub, ← hrel₂ x e, sub_self, add_zero]
    · rw [measure_preimage_add_right]
      exact h2
  · have h4 : {y ∈ Metric.closedBall y₀ r | ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∈ S} =
        Metric.closedBall y₀ r \ (J ⁻¹' B \ J ⁻¹' S) := by
      ext y
      constructor
      · rintro ⟨h5, h6⟩
        exact ⟨h5, fun h7 => h7.2 h6⟩
      · rintro ⟨h5, h6⟩
        exact ⟨h5, by_contra fun h7 => h6 ⟨hrU h5, h7⟩⟩
    rw [h4]
    exact Metric.isClosed_closedBall.sdiff hUS

/-! ### The states at the time after which the future has its finest type -/

variable (M) in
/-- The states whose orbit has generic ranks, exactly the type `m₁` in the future and, after the word
`cs` in the time `t` backward, exactly the type `m₂` in the past. -/
@[expose] def gncvSet (W : Set (Conf ι ν)) (m₁ m₂ : TailMode M) (t : ℝ) (cs : List M.Contact) :
    Set M.LState :=
  {y | (m₁.Proper ∧ m₂.Proper ∧ 0 < t) ∧ M.UStrict y.1 ∧ (∀ w ∈ W, M.massInner w y.2.1 ≠ 0) ∧
    ∃ q v q₂ v₂ : ℝ → Conf ι ν, (∀ u, M.RegularAt q v u) ∧ (q 0, v 0) = (y.1, y.2.1) ∧
      M.GenericOrbit q v ∧ m₁.Exact q v 0 ∧ M.UStrict (q (-t)) ∧
      M.OrbitOf (Ici 0) q₂ v₂ (q (-t), -v (-t)) ∧ m₂.Exact q₂ v₂ 0 ∧
      AlongWord cs t (y.1, -y.2.1) (q (-t), -v (-t))}

theorem gncvSet_subset {W : Set (Conf ι ν)} {m₁ m₂ : TailMode M} {t : ℝ} {cs : List M.Contact}
    {y : M.LState} (hy : y ∈ gncvSet M W m₁ m₂ t cs) :
    ((y.1, y.2.1) : Conf ι ν × Conf ι ν) ∈ gncvTails M m₁.symbols m₂.symbols cs t := by
  obtain ⟨-, hs, -, q, v, q₂, v₂, H, h0, -, h₁, hsb, hq₂, h₂, s, l, hF, hl, hT, hE⟩ := hy
  refine ⟨gncv_mem_tailClosure hs ⟨(regularOn_iff _ _ _).2 fun u _ => H u, h0⟩ h₁.1, ?_⟩
  rintro _ ⟨s', l', hF', hl', hT', rfl⟩
  obtain ⟨rfl, rfl⟩ := hF.stab_unique _ _ _ _ _ _ hF' (hT.trans hT'.symm)
  rw [hE]
  exact gncv_mem_tailClosure hsb hq₂ h₂.1

/-- These states have a countable cover by closed null sets of codimension two. -/
theorem gncv_cover_set (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) (hin : SemialgebraicGraphs)
    (hs : M.SmallerSettled)
    (hrich : ∀ (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box),
      (M.sub V S hS).RichWordsTheorem) {W : Set (Conf ι ν)}
    (hW : ∀ m : TailMode M, m.Proper → ∀ x₀ : Conf ι ν × Conf ι ν, M.UStrict x₀.1 →
      m.HasWindows x₀ → (∀ w ∈ W, M.massInner w x₀.2 ≠ 0) →
        ∃ ρ > (0 : ℝ), M.RotationEscapes (M.tailClosure m.symbols) m.flat x₀ ρ)
    (m₁ m₂ : TailMode M) (t : ℝ) (cs : List M.Contact) : SlimCov M (gncvSet M W m₁ m₂ t cs) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  refine slimCov_of_local fun y₀ hy₀ => ?_
  obtain ⟨⟨hp₁, hp₂, ht⟩, hys, hyW, q, v, q₂, v₂, H, h0, hgen, h₁, hsb, hq₂, h₂, hw⟩ := hy₀
  have hreg : M.IsURegularTrajectoryOn univ q v := (regularOn_iff _ _ _).2 fun u _ => H u
  obtain ⟨hq0, hv0⟩ := Prod.ext_iff.1 h0
  simp only at hq0 hv0
  have hs0 : M.UStrict (q 0) := by rw [hq0]; exact hys
  have hwin := (windows_of_generic hν hrich (x := (q 0, v 0)) hs0
    ⟨(regularOn_iff _ _ _).2 fun u _ => H u, rfl⟩ h₁ (hgen 0 hs0).1).1
  have hesc := hW m₁ hp₁ (q 0, v 0) hs0 hwin (by rw [hv0]; exact hyW)
  have htt : (0 : ℝ) - -t = t := by ring
  obtain ⟨ρ, hρ, g1, g2, g3⟩ := local_nonseparation hν hN hM hε₀ hcoll hin hs hrich hreg hgen hp₁
    hp₂ (a := 0) (b := -t) (by linarith) hs0 hsb h₁ hq₂ h₂ (cs := cs)
    (by rw [htt, hq0, hv0]; exact hw) hesc (S := gncvTails M m₁.symbols m₂.symbols cs t)
    (by rw [htt]; rfl)
  rw [h0] at g1 g2 g3
  obtain ⟨r, hr, k1, k2⟩ := gncv_trace (y₀ := y₀) (fun _ _ => gncvTails_congr) hρ g1 g2 g3
  refine ⟨Metric.closedBall y₀ r, Metric.closedBall_mem_nhds _ hr, (slimCov_one k1 k2).mono ?_⟩
  rintro y ⟨hy, hyr⟩
  exact ⟨hyr, gncvSet_subset hy⟩

/-- A state with two non-rich tails, generic ranks and no resonance at late times leads, in a rational
time, to one of these sets. -/
theorem gncv_member {W : Set (Conf ι ν)} {x : M.LState} {q v : ℝ → Conf ι ν}
    (hx : M.NonrichOrbit q v x) (hgen : M.GenericOrbit q v)
    (hres : ∀ a₀ : ℝ, ∃ a > a₀, M.UStrict (q a) ∧ ∀ w ∈ W, M.massInner w (v a) ≠ 0) :
    ∃ (m₁ m₂ : TailMode M) (t T : ℚ) (cs : List M.Contact), ∃ y ∈ gncvSet M W m₁ m₂ (t : ℝ) cs,
      SlimLeads M (T : ℝ) (x.1, x.2.1) (y.1, y.2.1) := by
  obtain ⟨hreg, h0, hf, hb, hinf, hinf'⟩ := hx
  have H : ∀ t, M.RegularAt q v t := fun t => (regularOn_iff _ _ _).1 hreg t (mem_univ t)
  obtain ⟨w, H', hw⟩ := Tran.exists_reversed H
  have hreg' : M.IsURegularTrajectoryOn univ (fun u => q (-u)) w :=
    (regularOn_iff _ _ _).2 fun t _ => H' t
  obtain ⟨hq0, hv0⟩ := Prod.ext_iff.1 h0
  simp only at hq0 hv0
  -- the finest types of the two tails
  obtain ⟨m₁, a₀, ha₀, hp₁, h₁⟩ := exists_exact_mode
    ((regularOn_iff _ _ _).2 fun t _ => H t) hf hinf
  have hinfw : ∀ a : ℝ, (M.symbolsOn (Ioi a) (fun u => q (-u)) w).Nonempty := by
    intro a
    obtain ⟨e, he⟩ := hinf' (-a)
    refine ⟨e, ngcv_symbols_sub H H' (fun t ht => ⟨-t, ?_, by simp only [neg_neg]⟩) he⟩
    have h1 : t < -a := ht
    exact mem_Ioi.2 (by linarith)
  have hfw : ¬ M.RichForward (fun u => q (-u)) w := fun h1 =>
    hb (ngcv_rich_reverse H H' (fun _ => rfl) h1)
  obtain ⟨m₂, b₀, hb₀, hp₂, h₂⟩ := exists_exact_mode
    ((regularOn_iff (Ioi 0) (fun u => q (-u)) w).2 fun t _ => H' t) hfw hinfw
  -- rational times
  obtain ⟨a₁, ha₁, -, hW₁⟩ := hres a₀
  obtain ⟨T, hT, hTs, hTv⟩ := gncv_exists_rat H a₁
  obtain ⟨B, hB, hBs, -⟩ := gncv_exists_rat H' b₀
  have hT0 : (0 : ℝ) < T := ha₀.trans (ha₁.trans hT)
  have hB0 : (0 : ℝ) < B := hb₀.trans hB
  have hTB : ((B + T : ℚ) : ℝ) = (B : ℝ) + (T : ℝ) := by push_cast; ring
  have hneg : -((B + T : ℚ) : ℝ) + (T : ℝ) = -(B : ℝ) := by rw [hTB]; ring
  have hwB : w B = -v (-B) := hw _ hBs
  have hwT : w (-T) = -v T := by
    rw [hw _ (by rw [neg_neg]; exact hTs), neg_neg]
  -- the words between these times
  obtain ⟨s, l, hF, hTT, hE, -⟩ := Rfam.exists_piece hreg hT0 hTs
  obtain ⟨s', l', hF', hTT', hE', -⟩ := Rfam.exists_piece hreg'
    (show -(T : ℝ) < B by linarith) hBs
  rw [sub_zero] at hTT
  simp only [neg_neg, hwT, hwB] at hF' hE'
  have hmem : v T ∈ M.velSpace := by
    have h1 := Rfam.endState_snd l (q 0) (v 0) s
    rw [hE] at h1
    simp only at h1
    rw [h1]
    exact Word.map_mem_velSpace _ (by rw [hv0]; exact x.2.2)
  rw [hq0, hv0] at hF hE
  refine ⟨m₁, m₂, B + T, T, l'.map Prod.fst, (q T, ⟨v T, hmem⟩), ?_, s, l, hF, hTT, hE⟩
  refine ⟨⟨hp₁, hp₂, by rw [hTB]; linarith⟩, hTs, fun w' hw' => ?_, fun u => q (u + T),
    fun u => v (u + T), fun u => q (-(u + B)), fun u => w (u + B), ngcv_regular_shift H T, ?_, ?_,
    gncv_exact_shift h₁ (ha₁.trans hT).le, ?_, ⟨?_, ?_⟩, ?_, ?_⟩
  · change M.massInner w' (v T) ≠ 0
    rw [hTv]
    exact hW₁ w' hw'
  · simp only [zero_add]
  · exact fun t ht => hgen (t + T) ht
  · simp only [hneg]
    exact hBs
  · exact (regularOn_iff _ _ _).2 fun t _ => ngcv_regular_shift H' B t
  · simp only [zero_add, hneg, hwB]
  · exact gncv_exact_shift (q := fun u => q (-u)) h₂ hB.le
  · simp only [hneg]
    exact ⟨s', l', hF', rfl, by rw [hTT', hTB]; ring, hE'⟩

/-! ### The cover -/

/-- The states with two non-rich tails and generic ranks, whose velocity has no resonance at some
arbitrarily late times, are covered by countably many closed null sets of topological
codimension at least two. -/
theorem generic_nonrich_cover (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) (hin : SemialgebraicGraphs)
    (hs : M.SmallerSettled)
    (hrich : ∀ (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box),
      (M.sub V S hS).RichWordsTheorem) {W : Set (Conf ι ν)}
    (hW : ∀ m : TailMode M, m.Proper → ∀ x₀ : Conf ι ν × Conf ι ν, M.UStrict x₀.1 →
      m.HasWindows x₀ → (∀ w ∈ W, M.massInner w x₀.2 ≠ 0) →
        ∃ ρ > (0 : ℝ), M.RotationEscapes (M.tailClosure m.symbols) m.flat x₀ ρ) :
    M.SlimCovered {x ∈ M.interiorStates | ∃ q v, M.NonrichOrbit q v x ∧ M.GenericOrbit q v ∧
      ∀ a₀ : ℝ, ∃ a > a₀, M.UStrict (q a) ∧ ∀ w ∈ W, M.massInner w (v a) ≠ 0} := by
  have hc₁ : Countable M.Contact := Brid.countable_contact M
  have hc₂ : Finite (TailMode M) := gncv_finite_tailMode
  have hcov := slimCov_iUnion fun i : TailMode M × TailMode M × ℚ × ℚ × List M.Contact =>
    ngcv_cover_flow (gncv_cover_set hν hN hM hε₀ hcoll hin hs hrich hW i.1 i.2.1 (i.2.2.1 : ℝ)
      i.2.2.2.2) (i.2.2.2.1 : ℝ)
  refine hcov.mono ?_
  rintro x ⟨hxi, q, v, hx, hgen, hres⟩
  obtain ⟨m₁, m₂, t, T, cs, h1⟩ := gncv_member hx hgen hres
  exact mem_iUnion.2 ⟨(m₁, m₂, t, T, cs), hxi.1, h1⟩

end Gncv

alias generic_nonrich_cover := Gncv.generic_nonrich_cover

end Model

end HardBallsBox
