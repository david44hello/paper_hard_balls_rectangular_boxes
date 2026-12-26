-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.SlimSets

/-!
# Closed null sets inside sets that do not separate locally

A closed null set `A` has topological codimension at least two when it is contained in a null set
`U ∩ S`, `U` open, such that every point of `U ∩ S` has arbitrarily small open neighbourhoods `G` with
`G \ S` connected. Indeed `G \ S` is dense in `G`, and `G \ S ⊆ G \ A ⊆ closure (G \ S)`, so that
`G \ A` is connected as well; the passage from small neighbourhoods to all connected open sets is
`Slim.isPreconnected_diff_of_local`.
-/

public section

set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology

/-- If `G` is open, `N` has dense complement and `G \ N` is connected, then `G \ A` is connected for every
part `A` of `N`. -/
theorem locd_isPreconnected_diff_of_subset {X : Type*} [TopologicalSpace X] {G N A : Set X}
    (hG : IsOpen G) (hd : Dense Nᶜ) (hAN : A ⊆ N) (h : IsPreconnected (G \ N)) :
    IsPreconnected (G \ A) :=
  h.subset_closure (sdiff_subset_sdiff_right hAN)
    (sdiff_subset.trans (hd.open_subset_closure_inter hG))

/-- Let `N` be a set with dense complement, not necessarily closed. A closed part `A` of `N` does not
disconnect connected open sets when `N` does not separate small neighbourhoods of the points of `A`. -/
theorem locd_isPreconnected_diff {X : Type*} [TopologicalSpace X] [LocallyConnectedSpace X]
    {N A G : Set X} (hd : Dense Nᶜ) (hAN : A ⊆ N) (hA : IsClosed A)
    (hloc : ∀ x ∈ A, ∀ O ∈ 𝓝 x, ∃ B ⊆ O, IsOpen B ∧ x ∈ B ∧ IsPreconnected (B \ N))
    (hG : IsOpen G) (hGc : IsPreconnected G) : IsPreconnected (G \ A) := by
  refine Model.Slim.isPreconnected_diff_of_local (hd.mono (compl_subset_compl.2 hAN)) hGc ?_
  intro p hp
  by_cases hpA : p ∈ A
  · obtain ⟨B, hBG, hB, hpB, hBN⟩ := hloc p hpA G (hG.mem_nhds hp)
    exact ⟨B, hB, hpB, hBG, locd_isPreconnected_diff_of_subset hB hd hAN hBN⟩
  · obtain ⟨B, hBG, hB, hpB, hBc⟩ := locallyConnectedSpace_iff_subsets_isOpen_isConnected.1
      inferInstance p (G \ A) ((hG.sdiff hA).mem_nhds ⟨hp, hpA⟩)
    refine ⟨B, hB, hpB, hBG.trans sdiff_subset, ?_⟩
    rw [sdiff_eq_left.2 (disjoint_left.2 fun x hx => (hBG hx).2)]
    exact hBc.isPreconnected

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- A closed null set has topological codimension at least two when it is contained in a set `S`, closed in an
open set `U`, that does not separate small neighbourhoods of its points. -/
theorem codimTwo_of_local {U S A : Set M.LState} (hU : IsOpen U) (hS : IsOpen (U \ S))
    (hloc : ∀ x ∈ U ∩ S, ∀ O ∈ 𝓝 x, ∃ G ⊆ O, IsOpen G ∧ x ∈ G ∧ IsPreconnected (G \ S))
    (hnull : (Measure.addHaar : Measure M.LState) (U ∩ S) = 0) (hA : IsClosed A) (hAS : A ⊆ U ∩ S) :
    M.CodimTwo A ∧ (Measure.addHaar : Measure M.LState) A = 0 := by
  have hd : Dense (U ∩ S)ᶜ := Measure.dense_of_ae (measure_eq_zero_iff_ae_notMem.1 hnull)
  refine ⟨⟨hA, interior_eq_empty_iff_dense_compl.2 (hd.mono (compl_subset_compl.2 hAS)), ?_⟩,
    measure_mono_null hAS hnull⟩
  intro G hG hGc
  refine locd_isPreconnected_diff hd hAS hA ?_ hG hGc
  intro x hx O hO
  obtain ⟨B, hBO, hB, hxB, hBS⟩ := hloc x (hAS hx) (O ∩ U) (inter_mem hO (hU.mem_nhds (hAS hx).1))
  refine ⟨B, hBO.trans inter_subset_left, hB, hxB, ?_⟩
  have hBeq : B \ (U ∩ S) = B \ S := by
    ext y
    exact ⟨fun hy => ⟨hy.1, fun hyS => hy.2 ⟨(hBO hy.1).2, hyS⟩⟩, fun hy => ⟨hy.1, fun h => hy.2 h.2⟩⟩
  rwa [hBeq]

end Model

end HardBallsBox
