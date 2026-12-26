-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.GenericCover
public import HardBallsBox.Proofs.NongenericCover
public import HardBallsBox.Proofs.ResonantCover
public import HardBallsBox.Proofs.Resonances
public import HardBallsBox.Proofs.MultipleSingularities
public import HardBallsBox.Proofs.SlimSets
public import HardBallsBox.Proofs.SingularSlim
public import HardBallsBox.Proofs.FreeRays
public import HardBallsBox.Proofs.InductionErgodic
public import HardBallsBox.Proofs.Distortion

/-!
# Two-sided slimness

The excluded velocities are those of the free rays and of the resonances of the drifts. Outside of them
the states with several singularities, those with a singularity and no rich direction, and those
on regular orbits that are rich in no direction are covered by countably many closed null sets of
topological codimension at least two.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem tsls_null {A : Set M.LState} (h : μH[(Module.finrank ℝ M.LState : ℝ) - 1] A = 0) :
    (Measure.addHaar : Measure M.LState) A = 0 := by
  have h1 : μH[(Module.finrank ℝ M.LState : ℝ)] A = 0 :=
    nonpos_iff_eq_zero.1 ((Measure.hausdorffMeasure_mono (by linarith) A).trans h.le)
  exact Measure.absolutelyContinuous_isAddHaarMeasure _ _ h1

theorem tsls_union {A B : Set M.LState} (hA : Sg19.SlimCov M A) (hB : Sg19.SlimCov M B) :
    Sg19.SlimCov M (A ∪ B) := by
  have h := Sg19.slimCov_iUnion (κ := Bool) (Z := fun b => cond b A B) fun b => by
    cases b
    · exact hB
    · exact hA
  refine h.mono ?_
  rintro x (hx | hx)
  · exact mem_iUnion.2 ⟨true, hx⟩
  · exact mem_iUnion.2 ⟨false, hx⟩

/-- An orbit without collisions in the past gives a reversed orbit without collisions in the future. -/
theorem tsls_reverse_empty {q v v' : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v)
    {a : ℝ} (h : M.symbolsOn (Iio a) q v = ∅) :
    M.symbolsOn (Ioi (-a)) (fun t => q (-t)) v' = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  rintro e ⟨t, ht, vm, -, n, hn, -⟩
  have hact : M.UActive (q (-t)) e n := (hn e n).2 ⟨rfl, rfl⟩
  obtain ⟨-, wm, ε, hε, h1, -, h3⟩ := hreg (-t) trivial
  rcases h3 with h3 | ⟨e', h3⟩
  · exact h3.2 e n hact
  · have ht' : -a < t := ht
    have : e' ∈ M.symbolsOn (Iio a) q v :=
      ⟨-t, by simp only [mem_Iio]; linarith, wm, ⟨ε, hε, fun u hu => (h1 u hu).1⟩, h3⟩
    rw [h] at this
    exact this

/-- **Theorem 4.4**, two-sided slimness, from the properties of the smaller systems. -/
theorem twoSidedSlimness_of_smaller (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hM : M.Nondegenerate) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    (hin : SemialgebraicGraphs) (hs : M.SmallerSettled) (hx : M.SmallerExcluded)
    (hrich : ∀ (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box),
      (M.sub V S hS).RichWordsTheorem) : M.LiftedSlimness := by
  obtain ⟨𝓗, hfin, hlt, hray⟩ := M.exists_free_ray_hyperplanes hν hN
  obtain ⟨W, hWf, hW0, hW⟩ := exists_resonances (M := M) hν hs
  obtain ⟨C₁, h₁, hC₁⟩ := exists_multiple_singularity_cover hν hN hM hε₀ hcoll
  obtain ⟨C₂, h₂, hC₂⟩ := exists_singular_cover_of_exclusion hν hN hM hin hε₀ hcoll hs hx
  have h₃ := generic_nonrich_cover hν hN hM hε₀ hcoll hin hs hrich hW
  have h₄ := nongeneric_nonrich_cover hν hN hM hε₀ hcoll hin hs hx
  have h₅ : ∀ w : W, Sg19.SlimCov M {x ∈ M.interiorStates | M.massInner w.1 x.2.1 ≠ 0 ∧
      ∃ q v, M.NonrichOrbit q v x ∧ ∃ a > (0 : ℝ), M.UStrict (q a) ∧ M.massInner w.1 (v a) = 0} :=
    fun w => resonant_nonrich_cover hν hN hM hε₀ hcoll hin hs hx (hW0 w.1 w.2).1 (hW0 w.1 w.2).2.1
  have : Countable W := hWf.countable.to_subtype
  have h₁' : Sg19.SlimCov M (⋃ k, C₁ k) := Sg19.slimCov_iUnion fun k =>
    Sg19.slimCov_one (codimTwo_of_null hν hN (h₁ k).1 (h₁ k).2) (tsls_null (h₁ k).2)
  have h₂' : Sg19.SlimCov M (⋃ k, C₂ k) := Sg19.slimCov_iUnion fun k =>
    Sg19.slimCov_one (h₂ k).1 (h₂ k).2
  obtain ⟨C, hC, hcov⟩ := tsls_union h₁' (tsls_union h₂' (tsls_union h₃ (tsls_union h₄
    (Sg19.slimCov_iUnion h₅))))
  let L : Conf ι ν → Submodule ℝ (Conf ι ν) := fun w => M.velSpace ⊓ LinearMap.ker (M.massForm w)
  refine ⟨𝓗 ∪ L '' W, C, hfin.union (hWf.image L), ?_, hC, ?_⟩
  · rintro H (hH | ⟨w, hw, rfl⟩)
    · exact hlt H hH
    · refine ⟨lt_of_le_of_ne inf_le_left fun h0 => ?_, (hW0 w hw).2.2⟩
      have h1 : w ∈ L w := by rw [h0]; exact (hW0 w hw).1
      have h2 : M.massInner w w = 0 := by
        have := LinearMap.mem_ker.1 h1.2
        rwa [massForm_apply] at this
      exact (hW0 w hw).2.1 (mInner_self_eq_zero.1 h2)
  intro x hxi hP hCx
  have hnot : x ∉ ⋃ k, C k := fun h => by
    obtain ⟨k, hk⟩ := mem_iUnion.1 h
    exact hCx k hk
  have hZ := fun h => hnot (hcov h)
  refine ⟨hC₁ x hxi fun k hk => hZ (Or.inl (mem_iUnion.2 ⟨k, hk⟩)), fun q v h0 hreg => ?_⟩
  have hv0 : v 0 = x.2.1 := congrArg Prod.snd h0
  have hq0 : q 0 = x.1 := congrArg Prod.fst h0
  have hres : ∀ w ∈ W, M.massInner w x.2.1 ≠ 0 := fun w hw h1 =>
    hP (L w) (Or.inr ⟨w, hw, rfl⟩) ⟨x.2.2, by
      change M.massForm w x.2.1 = 0
      rw [massForm_apply]; exact h1⟩
  by_contra hno
  rw [not_or] at hno
  rcases hreg with hreg | ⟨t₀, hsing⟩
  · have hfw : ∀ a : ℝ, (M.symbolsOn (Ioi a) q v).Nonempty := by
      intro a
      by_contra h1
      obtain ⟨H, hH, h2⟩ := hray q v (fun t _ => hreg t trivial) (by rw [hv0]; exact x.2.2) a
        (not_nonempty_iff_eq_empty.1 h1)
      rw [hv0] at h2
      exact hP H (Or.inl hH) h2
    have hbw : ∀ a : ℝ, (M.symbolsOn (Iio a) q v).Nonempty := by
      intro a
      by_contra h1
      obtain ⟨v', hv', hv'0⟩ := Efam.efam_exists_reverse hreg (by rw [hq0]; exact hxi.1)
      obtain ⟨H, hH, h2⟩ := hray _ v' (fun t _ => hv' t trivial)
        (by rw [hv'0, hv0]; exact M.velSpace.neg_mem x.2.2) (-a)
        (tsls_reverse_empty hreg (not_nonempty_iff_eq_empty.1 h1))
      rw [hv'0, hv0] at h2
      exact hP H (Or.inl hH) (by simpa using H.neg_mem h2)
    have hnon : M.NonrichOrbit q v x := ⟨hreg, h0, hno.1, hno.2, hfw, hbw⟩
    by_cases hg : M.GenericOrbit q v
    · by_cases hr : ∀ a₀ : ℝ, ∃ a > a₀, M.UStrict (q a) ∧ ∀ w ∈ W, M.massInner w (v a) ≠ 0
      · exact hZ (Or.inr (Or.inr (Or.inl ⟨hxi, q, v, hnon, hg, hr⟩)))
      · push Not at hr
        obtain ⟨a₀, hr⟩ := hr
        obtain ⟨a, ha, has⟩ := Dist.exists_free_right (M := M) (q := q) (v := v)
          (show max a₀ 0 < max a₀ 0 + 1 by linarith) fun u _ =>
            (regularOn_iff _ _ _).1 hreg u trivial
        obtain ⟨w, hw, hw0⟩ := hr a ((le_max_left _ _).trans_lt ha.1) has
        exact hZ (Or.inr (Or.inr (Or.inr (Or.inr (mem_iUnion.2 ⟨⟨w, hw⟩, hxi, hres w hw, q, v, hnon,
          a, (le_max_right _ _).trans_lt ha.1, has, hw0⟩)))))
    · exact hZ (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxi, q, v, hnon, hg⟩))))
  · exact (hC₂ x hxi (fun k hk => hZ (Or.inr (Or.inl (mem_iUnion.2 ⟨k, hk⟩)))) q v t₀ hsing h0).elim
      hno.1 hno.2

end Model

end HardBallsBox
