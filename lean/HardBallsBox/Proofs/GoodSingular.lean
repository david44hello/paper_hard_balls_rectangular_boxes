-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.WallBase
public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Components

/-!
# Good singular states are locally ergodic

A free flight that lasts forever and leaves a contact would, by recurrence of the translations of
the compact torus, also be admissible shortly before the contact, which is impossible. Hence a
regular half-orbit with one collision has infinitely many. Two trajectories that are regular on an
interval and agree at one of its times agree on the interval, in both directions of time. Hence a
state that runs into a good singular state has exactly the trajectories that consist of the backward
orbit of the singular state and of the forward orbit of one of the branches, and all of them are
sufficient, with infinitely many collisions in both directions of time.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Good

/-! ### Recurrence of free flights -/

/-- The multiples of an element of a compact group return to every neighbourhood of zero. -/
theorem good_nsmul {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] (x : G) {U : Set G} (hU : U ∈ 𝓝 (0 : G)) (N : ℕ) : ∃ n ≥ N, n • x ∈ U := by
  obtain ⟨y, hy⟩ := exists_clusterPt_of_compactSpace (map (fun n : ℕ => n • x) atTop)
  obtain ⟨W, hW, hWU⟩ := exists_nhds_half_neg hU
  have hfr : ∃ᶠ n : ℕ in atTop, n • x - y ∈ W := by
    have h1 : MapClusterPt y atTop (fun n : ℕ => n • x) := hy
    refine h1.frequently (p := fun g => g - y ∈ W) ?_
    have hc : ContinuousAt (fun g : G => g - y) y := by fun_prop
    exact hc.eventually (by simpa using hW)
  rw [frequently_atTop] at hfr
  obtain ⟨n₁, -, h1⟩ := hfr 0
  obtain ⟨n₂, hn, h2⟩ := hfr (n₁ + N)
  refine ⟨n₂ - n₁, by omega, ?_⟩
  have h3 := hWU _ h2 _ h1
  rw [sub_sub_sub_cancel_right] at h3
  rwa [sub_nsmul x (by omega : n₁ ≤ n₂), ← sub_eq_add_neg]

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem good_isClosed_uAdmissible : IsClosed {q : Conf ι ν | M.UAdmissible q} := by
  have h : {q : Conf ι ν | M.UAdmissible q} = ⋂ c : M.Contact, {q | 2 * M.radius ≤ ‖c.rel q‖} := by
    ext q
    simp only [mem_iInter, mem_ofPred_eq, uadmissible_iff]
  rw [h]
  exact isClosed_iInter fun c => isClosed_le continuous_const c.continuous_rel.norm

/-- A free flight that is not admissible at the start is not admissible at arbitrarily late times. -/
theorem good_recur {q V : Conf ι ν} (hq : ¬ M.UAdmissible q) (T : ℝ) :
    ∃ t ≥ T, ¬ M.UAdmissible (q + t • V) := by
  have := Brid.compactSpace_uReduced M
  set O : Set (Conf ι ν) := {w | ¬ M.UAdmissible (q + w)} with hO
  have hOo : IsOpen O := by
    have h1 : Continuous fun w : Conf ι ν => q + w := by fun_prop
    exact (good_isClosed_uAdmissible (M := M)).isOpen_compl.preimage h1
  have hU : M.uproj '' O ∈ 𝓝 (0 : M.UReduced) := by
    refine (QuotientAddGroup.isOpenMap_coe _ hOo).mem_nhds ⟨0, ?_, rfl⟩
    rw [hO, mem_ofPred_eq, add_zero]
    exact hq
  obtain ⟨N, hN⟩ := exists_nat_ge T
  obtain ⟨n, hn, w, hw, hwn⟩ := good_nsmul (M.uproj V) hU N
  refine ⟨n, hN.trans (Nat.cast_le.2 hn), fun h => hw ?_⟩
  rw [← uproj_mem_uconfSpace] at h ⊢
  have h1 : M.uproj (q + (n : ℝ) • V) = M.uproj (q + w) := by
    change M.uproj q + M.uproj ((n : ℝ) • V) = M.uproj q + M.uproj w
    rw [hwn, Nat.cast_smul_eq_nsmul]
    rfl
  rwa [h1] at h

/-- A flight into an active contact violates it. -/
theorem good_violate {c : M.Contact} {q W : Conf ι ν} (h : ‖c.rel q‖ = 2 * M.radius)
    (hW : inner ℝ (c.rel q) (c.e.relVel W) < 0) : ∃ u > (0 : ℝ), ¬ M.UAdmissible (q + u • W) := by
  set x := inner ℝ (c.rel q) (c.e.relVel W) with hx
  set b := ‖c.e.relVel W‖ ^ 2 with hb
  have hb0 : 0 ≤ b := by positivity
  have hu : 0 < -x / (b + 1) := div_pos (neg_pos.2 hW) (by linarith)
  refine ⟨-x / (b + 1), hu, fun hA => ?_⟩
  have h1 := (uadmissible_iff _).1 hA c
  have h2 : (2 * M.radius) ^ 2 ≤ ‖c.rel (q + (-x / (b + 1)) • W)‖ ^ 2 :=
    pow_le_pow_left₀ (by have := M.radius_pos; positivity) h1 2
  set u := -x / (b + 1) with hu'
  have h0 : ‖u • c.e.relVel W‖ ^ 2 = u ^ 2 * b := by
    rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [c.rel_add_smul, norm_add_sq_real, h, real_inner_smul_right, h0, ← hx] at h2
  have h3 : u * (b + 1) = -x := by rw [hu']; field_simp
  have h4 : u * (x - u) < 0 := mul_neg_of_pos_of_neg hu (by linarith)
  have h5 : u ^ 2 * b = u * (-x) - u ^ 2 := by rw [← h3]; ring
  nlinarith

/-- A free flight that leaves an active contact is not admissible forever. -/
theorem good_escape {c : M.Contact} {q V : Conf ι ν} (h : ‖c.rel q‖ = 2 * M.radius)
    (hV : 0 < inner ℝ (c.rel q) (c.e.relVel V)) (hA : ∀ u ≥ (0 : ℝ), M.UAdmissible (q + u • V)) :
    False := by
  obtain ⟨u, hu, h1⟩ := good_violate (W := -V) h (by rw [map_neg, inner_neg_right]; linarith)
  obtain ⟨t, ht, h2⟩ := good_recur (V := V) h1 u
  refine h2 ?_
  have h3 : q + u • -V + t • V = q + (t - u) • V := by module
  rw [h3]
  exact hA _ (by linarith)

/-! ### Regular times -/

/-- Regularity at a time depends only on the trajectory near this time. -/
theorem good_congr {q v q' v' : ℝ → Conf ι ν} {t ρ : ℝ} (h : M.RegularAt q v t) (hρ : 0 < ρ)
    (he : ∀ u ∈ Ioo (t - ρ) (t + ρ), q' u = q u ∧ v' u = v u) : M.RegularAt q' v' t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := h
  obtain ⟨hq, hv⟩ := he t ⟨by linarith, by linarith⟩
  refine ⟨vm, min ε ρ, lt_min hε hρ, fun u hu => ?_, fun u hu => ?_, by rwa [hq, hv]⟩
  · have a1 := min_le_left ε ρ
    have a2 := min_le_right ε ρ
    obtain ⟨g1, g2⟩ := he u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [g1, g2, hq]
    exact h1 u ⟨by linarith [hu.1], hu.2⟩
  · have a1 := min_le_left ε ρ
    have a2 := min_le_right ε ρ
    obtain ⟨g1, g2⟩ := he u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [g1, g2, hq, hv]
    exact h2 u ⟨hu.1, by linarith [hu.2]⟩

/-- A trajectory with a delay. -/
theorem good_shift {q v : ℝ → Conf ι ν} {t σ : ℝ} (h : M.RegularAt q v (t - σ)) :
    M.RegularAt (fun u => q (u - σ)) (fun u => v (u - σ)) t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := h
  refine ⟨vm, ε, hε, fun u hu => ?_, fun u hu => ?_, h3⟩
  · obtain ⟨g1, g2⟩ := h1 (u - σ) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨g1, g2.trans (by rw [sub_sub_sub_cancel_right])⟩
  · obtain ⟨g1, g2⟩ := h2 (u - σ) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨g1, g2.trans (by rw [sub_sub_sub_cancel_right])⟩

theorem good_strict_iff {q v : ℝ → Conf ι ν} {t : ℝ} (h : M.RegularAt q v t) :
    M.UStrict (q t) ↔ ¬ M.IsHit q t := by
  have hA : M.UAdmissible (q t) := by
    obtain ⟨vm, ε, hε, -, -, h1 | ⟨c, h1, -⟩⟩ := h
    · exact ((ustrict_iff _).1 h1.2).1
    · exact ((c.only_iff _).1 h1).1
  rw [ustrict_iff]
  simp only [hA, true_and, IsHit, not_exists]

theorem good_admissible {q v : ℝ → Conf ι ν} {t : ℝ} (h : M.RegularAt q v t) :
    M.UAdmissible (q t) := by
  obtain ⟨vm, ε, hε, -, -, h1 | ⟨c, h1, -⟩⟩ := h
  · exact ((ustrict_iff _).1 h1.2).1
  · exact ((c.only_iff _).1 h1).1

/-- Two trajectories that are regular on an interval and agree at one of its times agree at all of its
times, before and after. -/
theorem good_unique {q v q' v' : ℝ → Conf ι ν} {I : Set ℝ} (hI : IsPreconnected I)
    (h : ∀ t ∈ I, M.RegularAt q v t) (h' : ∀ t ∈ I, M.RegularAt q' v' t) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) (heq : q a = q' a ∧ v a = v' a) : q b = q' b ∧ v b = v' b := by
  refine (hI.induction₂ (s := I)
    (fun a b => (q a = q' a ∧ v a = v' a) ↔ (q b = q' b ∧ v b = v' b))
    (fun a ha => ?_) (fun a b c _ _ _ => Iff.trans) (fun a b _ _ => Iff.symm) ha hb).1 heq
  obtain ⟨w, ε, hε, h1, h2, h3⟩ := h a ha
  obtain ⟨w', ε', hε', h1', h2', h3'⟩ := h' a ha
  -- the state at the time `a` and the incoming state determine each other
  have key : (q a = q' a ∧ v a = v' a) ↔ (q a = q' a ∧ w = w') := by
    refine and_congr_right fun hq => ?_
    rw [← hq] at h3'
    rcases h3 with ⟨g1, g2⟩ | ⟨c, g1, g2, g3⟩ <;> rcases h3' with ⟨g1', g2'⟩ | ⟨c', g1', g2', g3'⟩
    · rw [g1, g1']
    · exact absurd g2 (stab_not_strict g1')
    · exact absurd g2' (stab_not_strict g1)
    · have hc : c = c' := by
        by_contra hne
        exact (g1'.2 c hne).ne' g1.1
      subst hc
      rw [g3, g3']
      refine ⟨fun g => ?_, fun g => by rw [g]⟩
      rw [← out_out c (q a) w g1.1, g, out_out c (q a) w' g1.1]
  refine eventually_nhdsWithin_of_eventually_nhds ?_
  filter_upwards [Ioo_mem_nhds (sub_lt_self a hε) (lt_add_of_pos_right a hε),
    Ioo_mem_nhds (sub_lt_self a hε') (lt_add_of_pos_right a hε')] with b hb hb'
  rcases lt_or_ge b a with hba | hba
  · obtain ⟨g1, g2⟩ := h1 b ⟨hb.1, hba⟩
    obtain ⟨g1', g2'⟩ := h1' b ⟨hb'.1, hba⟩
    rw [key, g1, g1', g2, g2']
    refine ⟨fun g => ⟨by rw [g.1, g.2], g.2⟩, fun g => ⟨?_, g.2⟩⟩
    have := g.1
    rw [g.2] at this
    exact add_right_cancel this
  · obtain ⟨g1, g2⟩ := h2 b ⟨hba, hb.2⟩
    obtain ⟨g1', g2'⟩ := h2' b ⟨hba, hb'.2⟩
    rw [g1, g1', g2, g2']
    refine ⟨fun g => ⟨by rw [g.1, g.2], g.2⟩, fun g => ⟨?_, g.2⟩⟩
    have := g.1
    rw [g.2] at this
    exact add_right_cancel this

/-- On an interval of regular times without collisions the trajectory flies freely. -/
theorem good_free {q v : ℝ → Conf ι ν} {I : Set ℝ} (hI : IsPreconnected I)
    (h : ∀ t ∈ I, M.RegularAt q v t) (hs : ∀ t ∈ I, ¬ M.IsHit q t) {a b : ℝ} (ha : a ∈ I)
    (hb : b ∈ I) : v b = v a ∧ q b = q a + (b - a) • v a := by
  refine hI.induction₂ (s := I) (fun a b => v b = v a ∧ q b = q a + (b - a) • v a)
    (fun a ha => ?_) (fun a b c _ _ _ h1 h2 => ?_) (fun a b _ _ h1 => ?_) ha hb
  · obtain ⟨w, ε, hε, h1, h2, h3 | ⟨c, h3, -⟩⟩ := h a ha
    · refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [Ioo_mem_nhds (sub_lt_self a hε) (lt_add_of_pos_right a hε)] with b hb
      rcases lt_or_ge b a with hba | hba
      · rw [h3.1]; exact h1 b ⟨hb.1, hba⟩
      · exact h2 b ⟨hba, hb.2⟩
    · exact absurd ((good_strict_iff (h a ha)).2 (hs a ha)) (stab_not_strict h3)
  · refine ⟨h2.1.trans h1.1, ?_⟩
    rw [h2.2, h1.1, h1.2]
    module
  · refine ⟨h1.1.symm, ?_⟩
    rw [h1.1, h1.2]
    module

/-! ### Infinitely many collisions -/

theorem good_hit_gt {q v : ℝ → Conf ι ν} {a : ℝ} (h : ∀ t ∈ Ioi a, M.RegularAt q v t)
    (hhit : ∃ t > a, M.IsHit q t) (t₁ : ℝ) : ∃ t > t₁, M.IsHit q t := by
  by_contra hcon
  push Not at hcon
  set H : Set ℝ := {t | a < t ∧ M.IsHit q t} with hH
  have hne : H.Nonempty := hhit
  have hbdd : BddAbove H := ⟨t₁, fun t ht => not_lt.1 fun h1 => hcon t h1 ht.2⟩
  obtain ⟨t₀, ht₀⟩ := hne
  set τ := sSup H with hτ
  have haτ : a < τ := ht₀.1.trans_le (le_csSup hbdd ht₀)
  have hafter : ∀ t ∈ Ioi τ, ¬ M.IsHit q t := fun t ht h1 =>
    absurd (le_csSup hbdd ⟨haτ.trans ht, h1⟩) (not_le.2 ht)
  have hreg := h τ haτ
  obtain ⟨w, ε, hε, h1, h2, h3⟩ := hreg
  have hτH : M.IsHit q τ := by
    obtain ⟨t, htH, ht⟩ := exists_lt_of_lt_csSup ⟨t₀, ht₀⟩ (sub_lt_self τ hε)
    rcases (le_csSup hbdd htH).eq_or_lt with h4 | h4
    · rw [← hτ] at h4
      rw [← h4]; exact htH.2
    · exfalso
      refine (good_strict_iff (h t htH.1)).1 ((h t htH.1).strict ht fun u hu => ?_) htH.2
      rw [(h1 u ⟨hu.1, hu.2.trans h4⟩).1, (h1 t ⟨ht, h4⟩).1]
  rcases h3 with h3 | ⟨c, h3, h4, h5⟩
  · exact (good_strict_iff (h τ haτ)).1 h3.2 hτH
  refine good_escape (V := v τ) h3.1 (by rw [h5, c.inner_rel_out _ _ h3.1]; linarith) fun u hu => ?_
  rcases hu.eq_or_lt with h6 | h6
  · rw [← h6, zero_smul, add_zero]; exact good_admissible (h τ haτ)
  obtain ⟨g1, g2⟩ := h2 (τ + ε / 2) ⟨by linarith, by linarith⟩
  have g3 := good_free (b := τ + u) isPreconnected_Ioi (fun t ht => h t (haτ.trans ht)) hafter
    (show τ + ε / 2 ∈ Ioi τ from by rw [mem_Ioi]; linarith) (by rw [mem_Ioi]; linarith)
  have g4 : q τ + u • v τ = q (τ + u) := by rw [g3.2, g1, g2]; module
  rw [g4]
  exact good_admissible (h _ (by rw [mem_Ioi]; linarith))

theorem good_hit_lt {q v : ℝ → Conf ι ν} {a : ℝ} (h : ∀ t ∈ Iio a, M.RegularAt q v t)
    (hhit : ∃ t < a, M.IsHit q t) (t₁ : ℝ) : ∃ t < t₁, M.IsHit q t := by
  by_contra hcon
  push Not at hcon
  set H : Set ℝ := {t | t < a ∧ M.IsHit q t} with hH
  have hbdd : BddBelow H := ⟨t₁, fun t ht => not_lt.1 fun h1 => hcon t h1 ht.2⟩
  obtain ⟨t₀, ht₀⟩ : H.Nonempty := hhit
  set τ := sInf H with hτ
  have haτ : τ < a := (csInf_le hbdd ht₀).trans_lt ht₀.1
  have hbefore : ∀ t ∈ Iio τ, ¬ M.IsHit q t := fun t ht h1 =>
    absurd (csInf_le hbdd ⟨lt_trans ht haτ, h1⟩) (not_le.2 ht)
  obtain ⟨w, ε, hε, h1, h2, h3⟩ := h τ haτ
  have hτH : M.IsHit q τ := by
    obtain ⟨t, htH, ht⟩ := exists_lt_of_csInf_lt ⟨t₀, ht₀⟩ (lt_add_of_pos_right τ hε)
    rcases (csInf_le hbdd htH).eq_or_lt with h4 | h4
    · rw [← hτ] at h4
      rw [h4]; exact htH.2
    · exfalso
      refine (good_strict_iff (h t htH.1)).1 ((h t htH.1).strict h4 fun u hu => ?_) htH.2
      rw [(h2 u ⟨hu.1.le, hu.2.trans ht⟩).1, (h2 t ⟨h4.le, ht⟩).1]
  rcases h3 with h3 | ⟨c, h3, h4, h5⟩
  · exact (good_strict_iff (h τ haτ)).1 h3.2 hτH
  refine good_escape (V := -w) h3.1 (by rw [map_neg, inner_neg_right]; linarith) fun u hu => ?_
  rcases hu.eq_or_lt with h6 | h6
  · rw [← h6, zero_smul, add_zero]; exact good_admissible (h τ haτ)
  obtain ⟨g1, g2⟩ := h1 (τ - ε / 2) ⟨by linarith, by linarith⟩
  have g3 := good_free (b := τ - u) isPreconnected_Iio (fun t ht => h t (lt_trans ht haτ)) hbefore
    (show τ - ε / 2 ∈ Iio τ from by rw [mem_Iio]; linarith) (by rw [mem_Iio]; linarith)
  have g4 : q τ + u • -w = q (τ - u) := by rw [g3.2, g1, g2]; module
  rw [g4]
  exact good_admissible (h _ (by rw [mem_Iio]; linarith))

/-- A regular half-orbit with a collision has collisions arbitrarily late. -/
theorem exists_hit_gt_of_hit {q v : ℝ → Conf ι ν} {a : ℝ}
    (h : M.IsURegularTrajectoryOn (Ioi a) q v) (hZ : ∀ t > a, v t ∈ M.velSpace)
    (hhit : ∃ t > a, M.IsHit q t) (t₁ : ℝ) : ∃ t > t₁, M.IsHit q t :=
  good_hit_gt ((regularOn_iff _ _ _).1 h) hhit t₁

/-- A regular half-orbit in the past with a collision has collisions arbitrarily early. -/
theorem exists_hit_lt_of_hit {q v : ℝ → Conf ι ν} {a : ℝ}
    (h : M.IsURegularTrajectoryOn (Iio a) q v) (hZ : ∀ t < a, v t ∈ M.velSpace)
    (hhit : ∃ t < a, M.IsHit q t) (t₁ : ℝ) : ∃ t < t₁, M.IsHit q t :=
  good_hit_lt ((regularOn_iff _ _ _).1 h) hhit t₁

/-- Without a collision the neutral space is the whole space `𝒵`, so there is a collision in every
sufficient interval. -/
theorem good_exists_hit (hr : 1 < Module.rank ℝ M.velSpace) {q v : ℝ → Conf ι ν} {a b : ℝ}
    (h : ∀ t ∈ Icc a b, M.RegularAt q v t) (hs : M.SufficientOn q v a b) :
    ∃ t ∈ Icc a b, M.IsHit q t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hab, hfree, s, l, hF, hT, hN⟩ := hs
  have hflight : ∀ t ∈ Icc a b, v t = v a ∧ q t = q a + (t - a) • v a := fun t ht =>
    good_free isPreconnected_Icc h hcon ⟨le_rfl, hab.le⟩ ht
  have hF' : Follows (q a) (v a) (b - a) ([] : List (M.Contact × ℝ)) := by
    refine ⟨sub_pos.2 hab, fun u hu => ?_⟩
    have ht : a + u ∈ Icc a b := ⟨by linarith [hu.1], by linarith [hu.2]⟩
    have h1 := (hflight _ ht).2
    rw [add_sub_cancel_left] at h1
    rw [← h1]
    exact (good_strict_iff (h _ ht)).2 (hcon _ ht)
  obtain ⟨-, rfl⟩ := hF.stab_unique _ _ _ _ _ _ hF' (by rw [hT, stab_totalTime_nil])
  have h1 : M.velSpace = Submodule.span ℝ {v a} := hN
  rw [h1] at hr
  exact absurd ((rank_span_le _).trans (by rw [Cardinal.mk_singleton])) (not_le.2 hr)

/-! ### Trajectories that run into a singularity -/

/-- A state that runs into a singular hit follows a word up to a time shortly before the hit. -/
theorem good_shorten (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    EndsSingular q V s l → ∀ ε > (0 : ℝ), ∃ δ ∈ Ioo 0 ε, ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)),
      Follows q V s' l' ∧ totalTime s' l' = totalTime s l - δ ∧
      endState q V s' l' = ((endState q V s l).1 - δ • (endState q V s l).2, (endState q V s l).2) := by
  induction l with
  | nil =>
    rintro q V s ⟨hs, hfree, -⟩ ε hε
    have h1 : 0 < min ε s := lt_min hε hs
    refine ⟨min ε s / 2, ⟨by linarith, by linarith [min_le_left ε s]⟩, s - min ε s / 2, [],
      ⟨by linarith [min_le_right ε s], fun u hu => hfree u ⟨hu.1, by linarith [hu.2]⟩⟩, ?_, ?_⟩
    · rw [stab_totalTime_nil, stab_totalTime_nil]
    · refine Prod.ext ?_ rfl
      simp only [endState]
      module
  | cons a l ih =>
    rintro q V s ⟨hs, hfree, h1, h2, h3⟩ ε hε
    obtain ⟨δ, hδ, s', l', h4, h5, h6⟩ := ih _ _ _ h3 ε hε
    refine ⟨δ, hδ, s, (a.1, s') :: l', ⟨hs, hfree, h1, h2, h4⟩, ?_, h6⟩
    rw [totalTime_cons, totalTime_cons, h5]
    ring

theorem good_singularHit (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    EndsSingular q V s l → M.SingularHit (endState q V s l).1 (endState q V s l).2 ∧
      0 < totalTime s l := by
  induction l with
  | nil =>
    rintro q V s ⟨hs, -, h⟩
    exact ⟨h, by rwa [stab_totalTime_nil]⟩
  | cons a l ih =>
    rintro q V s ⟨hs, -, -, -, h⟩
    obtain ⟨h1, h2⟩ := ih _ _ _ h
    exact ⟨h1, by rw [totalTime_cons]; exact add_pos hs h2⟩

/-- A simple incoming singular state is a singular hit. -/
theorem good_hit_of_simple {q V : Conf ι ν} (h : M.SimpleSingular q (-V)) : M.SingularHit q V := by
  rcases h with ⟨c, h1, h2, -⟩ | ⟨c₁, c₂, hne, h1, h2, -⟩
  · refine ⟨⟨c, h1.1⟩, ?_⟩
    rintro ⟨c', h3, h4⟩
    have hc : c = c' := by
      by_contra hne
      exact (h3.2 c hne).ne' h1.1
    subst hc
    rw [map_neg, inner_neg_right, neg_eq_zero] at h2
    exact h4.ne h2
  · refine ⟨⟨c₁, h1⟩, ?_⟩
    rintro ⟨c', h3, -⟩
    have e1 : c₁ = c' := by
      by_contra hc
      exact (h3.2 c₁ hc).ne' h1
    have e2 : c₂ = c' := by
      by_contra hc
      exact (h3.2 c₂ hc).ne' h2
    exact hne (e1.trans e2.symm)

/-- A trajectory is not regular at a singular hit. -/
theorem good_not_regular {q v : ℝ → Conf ι ν} {Z V : Conf ι ν} {σ ε : ℝ} (hZ : M.SingularHit Z V)
    (hε : 0 < ε) (h : ∀ u ∈ Ioo (σ - ε) σ, v u = V ∧ q u = Z + (u - σ) • V)
    (hreg : M.RegularAt q v σ) : False := by
  obtain ⟨w, ε', hε', h1, -, h2⟩ := hreg
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt (sub_lt_self σ hε) (sub_lt_self σ hε'))
  obtain ⟨g1, g2⟩ := h u ⟨(le_max_left _ _).trans_lt hu1, hu2⟩
  obtain ⟨g1', g2'⟩ := h1 u ⟨(le_max_right _ _).trans_lt hu1, hu2⟩
  obtain rfl : w = V := g1'.symm.trans g1
  have hq : q σ = Z := add_right_cancel (g2'.symm.trans g2)
  rw [hq] at h2
  rcases h2 with ⟨-, h2⟩ | ⟨c, h2, h3, -⟩
  · obtain ⟨c, hc⟩ := hZ.1
    exact (h2 c).ne' hc
  · exact hZ.2 ⟨c, h2, h3⟩

/-- The backward orbit of the singular state at the end passes through the state at the start. -/
theorem good_backward {q₀ V₀ : Conf ι ν} (h0 : M.UStrict q₀) {s : ℝ} {l : List (M.Contact × ℝ)}
    (hs : EndsSingular q₀ V₀ s l) {q v : ℝ → Conf ι ν}
    (h : M.IsBackwardOrbit q v (endState q₀ V₀ s l)) :
    q (-totalTime s l) = q₀ ∧ v (-totalTime s l) = V₀ := by
  obtain ⟨h1, ⟨ε, hε, h2⟩, h3⟩ := h
  rw [regularOn_iff] at h3
  obtain ⟨δ, hδ, s', l', h4, h5, h6⟩ := good_shorten l q₀ V₀ s hs ε hε
  obtain ⟨q', v', g1, g2, g3, g4⟩ := exists_trajectory_of_follows h0 h4
  rw [regularOn_iff] at g1
  have hT := h4.totalTime_pos
  set σ := totalTime s l with hσ
  set T := totalTime s' l' with hT'
  obtain ⟨k1, k2⟩ := h2 (T - σ) ⟨by linarith [hδ.2], by linarith [hδ.1]⟩
  have k3 := good_unique (q := fun u => q (u - σ)) (v := fun u => v (u - σ)) (q' := q') (v' := v')
    (I := Icc 0 T) isPreconnected_Icc
    (fun t ht => good_shift (h3 _ (by rw [mem_Iio]; linarith [ht.2, hδ.1]))) g1 (a := T) (b := 0)
    ⟨hT.le, le_rfl⟩ ⟨le_rfl, hT.le⟩ ?_
  · simp only [zero_sub] at k3
    rwa [g2, g3] at k3
  · rw [← Prod.mk.injEq, g4, h6, ← h1]
    refine Prod.ext (k2.trans ?_) k1
    rw [h5]
    module

/-- Sufficiency depends only on the state at the beginning of the interval. -/
theorem good_sufficient_congr {q v q' v' : ℝ → Conf ι ν} {a b σ : ℝ} (h : M.SufficientOn q v a b)
    (hq : q' (a + σ) = q a) (hv : v' (a + σ) = v a) : M.SufficientOn q' v' (a + σ) (b + σ) := by
  obtain ⟨h1, h2, s, l, h3, h4, h5⟩ := h
  refine ⟨by linarith, ?_, s, l, ?_, ?_, ?_⟩
  · unfold IsFree at h2 ⊢; rwa [hq]
  · rwa [hq, hv]
  · rw [h4]; ring
  · rwa [hq, hv]

/-- The trajectories through a state whose backward orbit from the singular state is `(q₁, v₁)`: each of
them has its only singularity at the time `σ` of the singular hit, agrees before `σ` with the
backward orbit, and follows a branch after `σ`. -/
theorem good_through {q₁ v₁ q v : ℝ → Conf ι ν} {z : Conf ι ν × Conf ι ν} {σ : ℝ} (hσ : 0 < σ)
    (hz : M.SingularHit z.1 z.2) (h₁ : M.IsBackwardOrbit q₁ v₁ z) (h0 : M.UStrict (q 0))
    (hx : q₁ (-σ) = q 0 ∧ v₁ (-σ) = v 0)
    (h : M.IsURegularTrajectoryOn univ q v ∨ ∃ t₀, M.IsSingularTrajectory q v t₀) :
    M.IsSingularTrajectory q v σ ∧ (∀ t < σ, q t = q₁ (t - σ) ∧ v t = v₁ (t - σ)) ∧ q σ = z.1 ∧
      M.IsBranch z.1 z.2 (v σ) := by
  obtain ⟨e1, ⟨ε, hε, e2⟩, e3⟩ := h₁
  rw [regularOn_iff] at e3
  have hz1 : q₁ 0 = z.1 := congrArg Prod.fst e1
  have hz2 : v₁ 0 = z.2 := congrArg Prod.snd e1
  have hB : ∀ t ∈ Iio σ, M.RegularAt (fun u => q₁ (u - σ)) (fun u => v₁ (u - σ)) t := fun t ht =>
    good_shift (e3 _ (by rw [mem_Iio] at ht ⊢; linarith))
  have hBσ : ∀ u ∈ Ioo (σ - ε) σ, v₁ (u - σ) = z.2 ∧ q₁ (u - σ) = z.1 + (u - σ) • z.2 := by
    intro u hu
    obtain ⟨k1, k2⟩ := e2 (u - σ) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rw [hz2] at k1 k2
    rw [hz1] at k2
    exact ⟨k1, k2⟩
  -- on every interval around zero of times before `σ` the two trajectories agree
  have hagree : ∀ I : Set ℝ, IsPreconnected I → (0 : ℝ) ∈ I → I ⊆ Iio σ →
      (∀ t ∈ I, M.RegularAt q v t) → ∀ t ∈ I, q t = q₁ (t - σ) ∧ v t = v₁ (t - σ) := by
    intro I hI hI0 hIσ hreg t ht
    refine good_unique (q' := fun u => q₁ (u - σ)) (v' := fun u => v₁ (u - σ)) hI hreg
      (fun t ht => hB t (hIσ ht)) hI0 ht ?_
    simp only [zero_sub]
    exact ⟨hx.1.symm, hx.2.symm⟩
  -- the trajectory is not regular at `σ`
  have hnot : ∀ a < (0 : ℝ), (∀ t ∈ Ioo a σ, M.RegularAt q v t) → M.RegularAt q v σ → False := by
    intro a ha hreg hregσ
    have k := hagree (Ioo a σ) isPreconnected_Ioo ⟨ha, hσ⟩ (fun t ht => ht.2) hreg
    refine good_not_regular (ε := min ε (σ - a)) hz (lt_min hε (by linarith)) (fun u hu => ?_) hregσ
    have k1 := min_le_left ε (σ - a)
    have k2 := min_le_right ε (σ - a)
    obtain ⟨k3, k4⟩ := k u ⟨by linarith [hu.1], hu.2⟩
    rw [k3, k4]
    exact hBσ u ⟨by linarith [hu.1], hu.2⟩
  rcases h with h | ⟨t₀, h⟩
  · rw [regularOn_iff] at h
    exact (hnot (-1) (by norm_num) (fun t _ => h t trivial) (h σ trivial)).elim
  have hsing := h
  obtain ⟨h1, h2, V, ε', hε', h3, h4, h5⟩ := h
  rw [regularOn_iff] at h1 h2
  have hhit := good_hit_of_simple h5.2.1
  have ht₀ : t₀ = σ := by
    rcases lt_trichotomy t₀ σ with hlt | heq | hlt
    · exfalso
      rcases lt_trichotomy t₀ 0 with h0' | h0' | h0'
      · exact hnot t₀ h0' (fun t ht => h2 t ht.1) (h2 σ hlt)
      · obtain ⟨c, hc⟩ := hhit.1
        rw [h0'] at hc
        exact (h0 c).ne' hc
      · have k := hagree (Iio t₀) isPreconnected_Iio h0' (fun t ht => lt_trans ht hlt) h1
        refine good_not_regular (q := fun u => q₁ (u - σ)) (v := fun u => v₁ (u - σ)) hhit hε'
          (fun u hu => ?_) (hB t₀ hlt)
        obtain ⟨k3, k4⟩ := k u hu.2
        simp only [← k3, ← k4]
        exact h3 u hu
    · exact heq
    · exact (hnot (-1) (by norm_num) (fun t ht => h1 t (ht.2.trans hlt)) (h1 σ hlt)).elim
  subst ht₀
  have k := hagree (Iio t₀) isPreconnected_Iio hσ subset_rfl h1
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt (sub_lt_self t₀ hε) (sub_lt_self t₀ hε'))
  obtain ⟨g1, g2⟩ := hBσ u ⟨(le_max_left _ _).trans_lt hu1, hu2⟩
  obtain ⟨g1', g2'⟩ := h3 u ⟨(le_max_right _ _).trans_lt hu1, hu2⟩
  obtain ⟨k1, k2⟩ := k u hu2
  have hV : V = z.2 := by rw [← g1', k2, g1]
  have hq : q t₀ = z.1 := by
    rw [k1, g2, hV] at g2'
    exact (add_right_cancel g2').symm
  exact ⟨hsing, k, hq, by rw [← hq, ← hV]; exact h5⟩

/-- The backward orbit of a singular state and the forward orbit of a branch form a trajectory with one
singularity. -/
theorem good_glue {q₁ v₁ q₂ v₂ : ℝ → Conf ι ν} {z : Conf ι ν × Conf ι ν} {V' : Conf ι ν} {σ : ℝ}
    (h₁ : M.IsBackwardOrbit q₁ v₁ z) (h₂ : M.IsForwardOrbit q₂ v₂ (z.1, V'))
    (hb : M.IsBranch z.1 z.2 V') :
    ∃ q v, M.IsSingularTrajectory q v σ ∧ (∀ t < σ, q t = q₁ (t - σ) ∧ v t = v₁ (t - σ)) ∧
      q σ = z.1 ∧ v σ = V' ∧ ∃ ε > (0 : ℝ), ∀ u ∈ Ioo (σ - ε) σ, v u = z.2 := by
  obtain ⟨e1, ⟨ε, hε, e2⟩, e3⟩ := h₁
  obtain ⟨f1, ⟨ε', hε', f2⟩, f3⟩ := h₂
  rw [regularOn_iff] at e3 f3
  have hz1 : q₁ 0 = z.1 := congrArg Prod.fst e1
  have hz2 : v₁ 0 = z.2 := congrArg Prod.snd e1
  have hw1 : q₂ 0 = z.1 := congrArg Prod.fst f1
  have hw2 : v₂ 0 = V' := congrArg Prod.snd f1
  let q : ℝ → Conf ι ν := fun t => if t < σ then q₁ (t - σ) else q₂ (t - σ)
  let v : ℝ → Conf ι ν := fun t => if t < σ then v₁ (t - σ) else v₂ (t - σ)
  have hl : ∀ t < σ, q t = q₁ (t - σ) ∧ v t = v₁ (t - σ) := fun t ht =>
    ⟨ite_eq_left ht, ite_eq_left ht⟩
  have hr : ∀ t, σ ≤ t → q t = q₂ (t - σ) ∧ v t = v₂ (t - σ) := fun t ht =>
    ⟨ite_eq_right (not_lt.2 ht), ite_eq_right (not_lt.2 ht)⟩
  obtain ⟨hqσ, hvσ⟩ := hr σ le_rfl
  rw [sub_self, hw1] at hqσ
  rw [sub_self, hw2] at hvσ
  have hleft : ∀ u ∈ Ioo (σ - min ε ε') σ, v u = z.2 ∧ q u = z.1 + (u - σ) • z.2 := by
    intro u hu
    obtain ⟨k1, k2⟩ := e2 (u - σ) ⟨by linarith [hu.1, min_le_left ε ε'], by linarith [hu.2]⟩
    rw [hz2] at k1 k2
    rw [hz1] at k2
    rw [(hl u hu.2).1, (hl u hu.2).2]
    exact ⟨k1, k2⟩
  refine ⟨q, v, ⟨(regularOn_iff _ _ _).2 fun t ht => ?_, (regularOn_iff _ _ _).2 fun t ht => ?_,
    z.2, min ε ε', lt_min hε hε', ?_, fun u hu => ?_, ?_⟩, hl, hqσ, hvσ, min ε ε', lt_min hε hε',
    fun u hu => (hleft u hu).1⟩
  · rw [mem_Iio] at ht
    exact good_congr (good_shift (e3 (t - σ) (by rw [mem_Iio]; linarith))) (sub_pos.2 ht)
      fun u hu => hl u (by linarith [hu.2])
  · rw [mem_Ioi] at ht
    exact good_congr (good_shift (f3 (t - σ) (by rw [mem_Ioi]; linarith))) (sub_pos.2 ht)
      fun u hu => hr u (by linarith [hu.1])
  · rw [hqσ]; exact hleft
  · obtain ⟨k1, k2⟩ := f2 (u - σ) ⟨by linarith [hu.1], by linarith [hu.2, min_le_right ε ε']⟩
    rw [hw2] at k1 k2
    rw [hw1] at k2
    rw [(hr u hu.1).1, (hr u hu.1).2, hqσ, hvσ]
    exact ⟨k1, k2⟩
  · rw [hqσ, hvσ]; exact hb

/-- A state that runs into a good incoming singular state is locally ergodic. -/
theorem locallyErgodic_of_good (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {T : ℝ → M.UPhase → M.UPhase} (hloc : LocalErgodicity T) {x : M.LState}
    (hx : x ∈ M.interiorStates) (hE : M.kinetic x.2.1 = 1 / 2) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hs : EndsSingular x.1 x.2.1 s l)
    (hg : M.GoodIncoming (endState x.1 x.2.1 s l)) : LocallyErgodic T x := by
  have hrank : 1 < Module.rank ℝ M.velSpace := Comp.comp_one_lt_rank hν hN
  obtain ⟨hhit, hσ⟩ := good_singularHit l _ _ _ hs
  obtain ⟨-, ⟨q₁, v₁, h₁, a₁, b₁, hb₁, hsuff₁⟩, ⟨V', hV'⟩, hfut, hnit⟩ := hg
  have hback := good_backward hx.1 hs h₁
  set z := endState x.1 x.2.1 s l with hz
  set σ := totalTime s l with hσ'
  have hreg₁ := (regularOn_iff _ _ _).1 h₁.2.2
  -- the trajectory for each branch
  have hglue : ∀ W, M.IsBranch z.1 z.2 W → ∃ q v, M.IsSingularTrajectory q v σ ∧
      (q 0, v 0) = (x.1, x.2.1) ∧ q σ = z.1 ∧ v σ = W ∧
      ∃ ε > (0 : ℝ), ∀ u ∈ Ioo (σ - ε) σ, v u = z.2 := by
    intro W hW
    obtain ⟨q₂, v₂, h₂, -⟩ := hfut W hW
    obtain ⟨q, v, g1, g2, g3, g4, g5⟩ := good_glue (σ := σ) h₁ h₂ hW
    refine ⟨q, v, g1, ?_, g3, g4, g5⟩
    obtain ⟨k1, k2⟩ := g2 0 hσ
    rw [k1, k2, zero_sub, hback.1, hback.2]
  refine hloc x hx (Or.inr ?_) fun q v h0 h => ?_
  · obtain ⟨q, v, g1, g2, g3, g4, ε, hε, g5⟩ := hglue V' hV'
    have hleft : ∀ V, (∃ ε > (0 : ℝ), ∀ u ∈ Ioo (σ - ε) σ, v u = V) → V = z.2 := by
      rintro V ⟨ε', hε', hV⟩
      obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt (sub_lt_self σ hε) (sub_lt_self σ hε'))
      rw [← hV u ⟨(le_max_right _ _).trans_lt hu1, hu2⟩, g5 u ⟨(le_max_left _ _).trans_lt hu1, hu2⟩]
    refine ⟨q, v, σ, g1, g2, fun _ V W hV hW => ?_, fun h => absurd h (not_lt.2 hσ.le),
      fun _ V hV => by rw [g3, hleft V hV]; exact hnit, fun h => absurd h (not_lt.2 hσ.le)⟩
    have hVz : V = z.2 := hleft V hV
    rw [g3, hVz] at hW
    obtain ⟨q', v', k1, k2, -, k3, -⟩ := hglue W hW
    exact ⟨q', v', k1, k2, k3⟩
  · obtain ⟨hq0, hv0⟩ := Prod.mk.inj h0
    obtain ⟨g1, g2, g3, g4⟩ := good_through hσ hhit h₁ (by rw [hq0]; exact hx.1)
      (by rw [hq0, hv0]; exact hback) h
    obtain ⟨q₂, v₂, h₂, a₂, b₂, ha₂, hsuff₂⟩ := hfut _ g4
    have hreg₂ := (regularOn_iff _ _ _).1 h₂.2.2
    have hpast := (regularOn_iff _ _ _).1 g1.1
    have hfuture := (regularOn_iff _ _ _).1 g1.2.1
    -- after `σ` the trajectory is the forward orbit of its branch
    have hafter : ∀ t ∈ Ioi σ, q t = q₂ (t - σ) ∧ v t = v₂ (t - σ) := by
      obtain ⟨V, ε, hε, -, k1, -⟩ := g1.2.2
      obtain ⟨f1, ⟨ε', hε', f2⟩, -⟩ := h₂
      have hw1 : q₂ 0 = z.1 := congrArg Prod.fst f1
      have hw2 : v₂ 0 = v σ := congrArg Prod.snd f1
      obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min hε hε')
      intro t ht
      refine good_unique (q' := fun u => q₂ (u - σ)) (v' := fun u => v₂ (u - σ)) isPreconnected_Ioi
        hfuture (fun t ht => good_shift (hreg₂ _ (by rw [mem_Ioi] at ht ⊢; linarith)))
        (a := σ + u) (by rw [mem_Ioi]; linarith) ht ?_
      obtain ⟨m1, m2⟩ := k1 (σ + u) ⟨by linarith, by linarith [min_le_left ε ε']⟩
      obtain ⟨n1, n2⟩ := f2 u ⟨hu1.le, hu2.trans_le (min_le_right _ _)⟩
      simp only [add_sub_cancel_left] at m2 ⊢
      rw [m1, m2, n1, n2, hw1, hw2, g3]
      exact ⟨rfl, rfl⟩
    refine ⟨Or.inr ⟨σ, g1⟩, good_hit_gt hfuture ?_, good_hit_lt hpast ?_, a₁ + σ, b₁ + σ,
      (regularOn_iff _ _ _).2 fun t ht => hpast t (by rw [mem_Iio]; linarith [ht.2]),
      good_sufficient_congr hsuff₁ ?_ ?_⟩
    · obtain ⟨t, ht, e, n, he⟩ := good_exists_hit hrank
        (fun t ht => hreg₂ t (by rw [mem_Ioi]; linarith [ht.1])) hsuff₂
      have ht' : σ < t + σ := by linarith [ht.1]
      refine ⟨t + σ, ht', e, n, ?_⟩
      rw [(hafter _ ht').1, add_sub_cancel_right]
      exact he
    · obtain ⟨t, ht, e, n, he⟩ := good_exists_hit hrank
        (fun t ht => hreg₁ t (by rw [mem_Iio]; linarith [ht.2])) hsuff₁
      have ht' : t + σ < σ := by linarith [ht.2]
      refine ⟨t + σ, ht', e, n, ?_⟩
      rw [(g2 _ ht').1, add_sub_cancel_right]
      exact he
    · rw [(g2 _ (by linarith [hsuff₁.1])).1, add_sub_cancel_right]
    · rw [(g2 _ (by linarith [hsuff₁.1])).2, add_sub_cancel_right]

end Good

alias exists_hit_gt_of_hit := Good.exists_hit_gt_of_hit
alias exists_hit_lt_of_hit := Good.exists_hit_lt_of_hit
alias locallyErgodic_of_good := Good.locallyErgodic_of_good

end Model

end HardBallsBox
