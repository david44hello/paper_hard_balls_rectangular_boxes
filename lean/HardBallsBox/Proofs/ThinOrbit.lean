-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ExclusionBase
public import HardBallsBox.Proofs.BackwardCuts
public import HardBallsBox.Proofs.WithinBase

/-!
# The regular forward orbits of the states on a hypersurface

By the collision bound the collisions of a regular orbit do not accumulate. So an interior state without a
regular forward orbit runs into a singular hit after finitely many regular hits. Such a state is a
zero of a function whose conormal has a positive quadratic form, one function for each finite list of
contacts and each kind of singular hit. On a hypersurface whose conormals have a negative quadratic
form the two conormals are linearly independent, so these states form a null set in the dimension of
the hypersurface.
-/

public section

set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

namespace Thno

open Outr Rfam Cutn

/-- An interior state that moves relative to the common drift and does not run into a singular hit
follows words of arbitrarily long total time. -/
theorem thno_words_of_moving [Nonempty ι] {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) {x : Conf ι ν × Conf ι ν} (h0 : M.UStrict x.1)
    (hx : 0 < M.speed x) (hns : ∀ (s : ℝ) (l : List (M.Contact × ℝ)), ¬ EndsSingular x.1 x.2 s l)
    (T : ℝ) : ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ T ≤ totalTime s l := by
  obtain ⟨k, hk⟩ : ∃ k, k = M.speed x := ⟨_, rfl⟩
  rw [← hk] at hx
  -- the state without the common drift, with speed one
  obtain ⟨W, hW⟩ : ∃ W, W = cutnInt M x.2 := ⟨_, rfl⟩
  have hWk : M.massNorm W = k := by rw [hW, hk, cutn_speed_eq]
  have hW0 : W ≠ 0 := by
    intro h
    rw [h, massNorm, mInner_zero_left, Real.sqrt_zero] at hWk
    exact hx.ne hWk
  obtain ⟨U, hU⟩ : ∃ U, U = k⁻¹ • W := ⟨_, rfl⟩
  have hUE : M.kinetic U = 1 / 2 := by rw [hU, ← hWk]; exact Ssnu.ssnu_kinetic_unit hW0
  have hUZ : U ∈ M.velSpace := by
    rw [hU, hW]; exact M.velSpace.smul_mem _ (cutnInt_mem _)
  have hkU : k • U = W := by rw [hU, smul_smul, mul_inv_cancel₀ hx.ne', one_smul]
  have hrel : SameRel M (k • U) x.2 := by rw [hkU, hW]; exact cutn_sameRel _
  have hrefl : SameRel M x.1 x.1 := fun _ => rfl
  have hns' : ∀ (s : ℝ) (l : List (M.Contact × ℝ)), ¬ EndsSingular x.1 U s l := fun s l h1 =>
    hns _ _ (cutn_endsSingular_congr _ _ _ _ _ _ hrefl hrel (Ssnu.ssnu_scale hx l _ _ _ h1).1)
  have hfree : ∃ δ > (0 : ℝ), ∀ u ∈ Ioc 0 δ, M.UStrict (x.1 + u • U) :=
    outr_free_of ∅ (fun c _ => h0 c) (by simp)
  obtain ⟨s, l, hF, hT⟩ : ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 U s l ∧
      T * k ≤ totalTime s l := by
    obtain ⟨m, hm⟩ := exists_nat_ge (T * k / ε₀)
    obtain ⟨s, l, hF, h1 | h1⟩ := outr_long_word (T * k) (m * N₀ + 1) x.1 U hfree hns'
    · exact ⟨s, l, hF, h1⟩
    · refine ⟨s, l, hF, le_trans ?_ (outr_word_time hcoll hF hUZ hUE (k := m) (by omega))⟩
      rwa [div_le_iff₀ hε₀] at hm
  obtain ⟨hF', hT'⟩ := cutn_follows_scale hx l _ _ _ hF
  exact ⟨_, _, (follows_congr _ _ _ _ _ _ hrefl hrel hF').1, by rwa [hT', le_div_iff₀ hx]⟩

/-- An interior state without a regular forward orbit runs into a singular hit. -/
theorem thno_dichotomy [Nonempty ι] {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) {x : Conf ι ν × Conf ι ν} (h0 : M.UStrict x.1)
    (hn : ¬ ∃ q v, M.OrbitOf (Ici 0) q v x) :
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular x.1 x.2 s l := by
  by_contra hcon
  push Not at hcon
  refine hn (Wmea.exists_orbit_of_words h0 fun T => ?_)
  by_cases hx : 0 < M.speed x
  · exact thno_words_of_moving hε₀ hcoll h0 hx hcon T
  · -- only the common drift: all relative positions are constant
    have hV : cutnInt M x.2 = 0 := by
      by_contra h1
      exact hx (Comp.comp_massNorm_pos h1)
    have hrel : ∀ u : ℝ, SameRel M x.1 (x.1 + u • x.2) := by
      intro u e
      have h1 := cutn_sameRel (M := M) x.2 e
      rw [hV, map_zero] at h1
      rw [map_add, map_smul, ← h1, smul_zero, add_zero]
    refine ⟨max T 1, [], ⟨by positivity, fun u _ => (hrel u).ustrict h0⟩, ?_⟩
    rw [stab_totalTime_nil]
    exact le_max_left _ _

/-- On a hypersurface whose conormals have a negative quadratic form almost no state runs into a
singular hit. -/
theorem thno_singular_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W) {φ : Conf ι ν × Conf ι ν → ℝ}
    (hφ : ContDiffOn ℝ 1 φ W) (hd : ∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x)) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x ∈ W | φ x = 0 ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular x.1 x.2 s l} = 0 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hC := outr_countable_contact M
  refine cutn_null_two (J := EndType M × List M.Contact)
    (f := fun j x => endFun j.1 (runHits j.2 x)) (g := fun _ => φ) (cutn_finrank hν hN) ?_
  rintro y ⟨hy, hy0, s, l, hE⟩
  obtain ⟨j, h1, h2, a, -, a', -, -, haa, hda⟩ := outr_endsSingular l _ _ _ hE
  obtain ⟨z, w, hzw, hdz⟩ := hd y hy hy0
  refine ⟨(j, l.map Prod.fst), h2, (hφ y hy).contDiffAt (hW.mem_nhds hy), h1, hy0,
    fun c d hcd => cutn_independent haa hzw fun ξ => ?_⟩
  have h3 := hcd ξ
  rw [hdz] at h3
  rw [← h3]
  congr 2
  exact (hda ξ).symm

/-- On a hypersurface with a negative quadratic form almost every state has a regular forward orbit. -/
theorem thin_no_orbit (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate) {N₀ : ℕ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) :
    M.Thin {x | M.UStrict x.1 ∧ ¬ ∃ q v, M.OrbitOf (Ici 0) q v x} := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  intro W φ hW _ hφ hd
  refine measure_mono_null ?_ (thno_singular_null (M := M) hν hN hW
    (fun x hx => (hφ x hx).contDiffAt.contDiffWithinAt) hd)
  rintro x ⟨hxW, hx0, hxs, hxn⟩
  exact ⟨hxW, hx0, thno_dichotomy hε₀ hcoll hxs hxn⟩

end Thno

alias thin_no_orbit := Thno.thin_no_orbit

end Model

end HardBallsBox
