-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ViolatesRotation
public import HardBallsBox.Proofs.ViolatesClosure
public import HardBallsBox.Proofs.ModeBase
public import HardBallsBox.Proofs.PhaseNull

/-!
# The resonances of all types of tails

There are finitely many types of tails, so finitely many hyperplanes of velocities suffice for all of
them together.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- There are finitely many types of tails. -/
theorem rsnc_finite (M : Model ι ν) : Finite (TailMode M) := by
  refine Finite.of_injective (β := Finset (Finset ι) × (Finset ι → Finset (Fin ν)) ×
    (Fin ν → ι → ℤˣ) × Finset (Finset ι) × (Finset ι → Fin ν → ℤˣ))
    (fun m => (m.parts, m.bal, m.sign, m.anti, m.par)) ?_
  rintro ⟨p, b, s, a, r, _, _, _, _, _, _⟩ ⟨p', b', s', a', r', _, _, _, _, _, _⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
  rfl

/-- The resonances of all types together: finitely many hyperplanes of velocities, outside of which small
rotations lead out of the closed sets of the tails. -/
theorem exists_resonances (hν : 2 ≤ ν) (hs : M.SmallerSettled) :
    ∃ W : Set (Conf ι ν), W.Finite ∧ (∀ w ∈ W, w ∈ M.velSpace ∧ w ≠ 0 ∧
        M.IsResonance (M.velSpace ⊓ LinearMap.ker (M.massForm w))) ∧
      ∀ m : TailMode M, m.Proper → ∀ x₀ : Conf ι ν × Conf ι ν, M.UStrict x₀.1 → m.HasWindows x₀ →
        (∀ w ∈ W, M.massInner w x₀.2 ≠ 0) →
        ∃ ρ > (0 : ℝ), M.RotationEscapes (M.tailClosure m.symbols) m.flat x₀ ρ := by
  have : Finite (TailMode M) := rsnc_finite M
  choose W hWf hW0 hW using fun m : {m : TailMode M // m.Proper} =>
    violates_rotation (M := M) hν hs m.2 1
  refine ⟨⋃ m, W m, Set.finite_iUnion hWf, fun w hw => ?_, fun m hm x₀ hx hw hres => ?_⟩
  · obtain ⟨m, hm⟩ := mem_iUnion.1 hw
    exact hW0 m w hm
  obtain ⟨ρ, hρ, hrot⟩ := hW ⟨m, hm⟩ x₀ hx hw fun w h => hres w (mem_iUnion.2 ⟨_, h⟩)
  obtain ⟨ρ', hρ', hball⟩ := Metric.isOpen_iff.1
    ((Brid.isOpen_uStrict M).preimage (continuous_fst (X := Conf ι ν) (Y := Conf ι ν))) x₀ hx
  refine ⟨min ρ ρ', lt_min hρ hρ', fun x hx' η hη => ?_⟩
  obtain ⟨η', hη', hs'⟩ := Metric.isOpen_iff.1 (Brid.isOpen_uStrict M) x.1
    (hball (Metric.ball_subset_ball (min_le_right _ _) hx'))
  obtain ⟨q', A, γ, h1, h2, h3, h4, h5, h6⟩ := hrot x
    (Metric.ball_subset_ball (min_le_left _ _) hx') (min η η') (lt_min hη hη')
  exact ⟨q', A, γ, h1.trans_le (min_le_left _ _), h2, h3, h4,
    fun t ht => (h5 t ht).trans_le (min_le_left _ _), violates_notMem (x := (q', γ 1)) one_pos
      (hs' (mem_ball_iff_norm.2 (h1.trans_le (min_le_right _ _)))) h6⟩

end Model

end HardBallsBox
