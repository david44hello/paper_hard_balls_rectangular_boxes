-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.Unfolded

/-!
# Relative lifts, reflections and neutral spaces of a word

The objects of the paper's Section 6.1: reduced mass, the lift `ι_e` of a relative vector, the
reflection `g` of a symbol in a collision normal, virtual words and their neutral spaces.
-/

@[expose] public section

namespace HardBallsBox

open Set
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : ℕ} {M : Model ι ν}

variable (M)

variable {M}

/-- The composition `G = g_n ⋯ g_1` of the reflections of a word. -/
noncomputable def Word.map : M.Word → Conf ι ν →ₗ[ℝ] Conf ι ν
  | [] => LinearMap.id
  | a :: w => Word.map w ∘ₗ a.1.refl a.2

/-- All collision normals of a word are unit vectors. -/
def Word.IsUnit (w : M.Word) : Prop := ∀ a ∈ w, ‖a.2‖ = 1

/-- All relative velocities at the hits of a word are nonzero, when the initial velocity is
`V`. -/
def Word.NonzeroRel : M.Word → Conf ι ν → Prop
  | [], _ => True
  | a :: w, V => a.1.relVel V ≠ 0 ∧ Word.NonzeroRel w (a.1.refl a.2 V)

/-- The subspace `A_e` of `𝒵` of vectors with zero relative projection. -/
noncomputable def Symbol.generator (e : M.Symbol) : Submodule ℝ (Conf ι ν) :=
  M.velSpace ⊓ LinearMap.ker e.relVel

/-- The orthogonal complement in `𝒵` for the mass inner product. -/
noncomputable def massOrtho (M : Model ι ν) (B : Submodule ℝ (Conf ι ν)) :
    Submodule ℝ (Conf ι ν) where
  carrier := {u | u ∈ M.velSpace ∧ ∀ b ∈ B, M.massInner u b = 0}
  zero_mem' := ⟨M.velSpace.zero_mem, fun b _ => by simp [massInner]⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    refine ⟨M.velSpace.add_mem ha hb, fun c hc => ?_⟩
    have h1 := ha' c hc
    have h2 := hb' c hc
    simp only [massInner, Pi.add_apply, inner_add_left, mul_add, Finset.sum_add_distrib] at h1 h2 ⊢
    rw [h1, h2, add_zero]
  smul_mem' := by
    rintro c a ⟨ha, ha'⟩
    refine ⟨M.velSpace.smul_mem c ha, fun b hb => ?_⟩
    have h1 := ha' b hb
    simp only [massInner, Pi.smul_apply, real_inner_smul_left] at h1 ⊢
    have : ∑ i, M.mass i * (c * inner ℝ (a i) (b i)) = c * ∑ i, M.mass i * inner ℝ (a i) (b i) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
    rw [this, h1, mul_zero]

/-- The sum `W = ∑ (G_{→ l-1}^{-1} L_{e_l} ∩ V^⊥)` over the hits of a word, in the initial
frame. -/
noncomputable def Word.dualSum : M.Word → Conf ι ν → Submodule ℝ (Conf ι ν)
  | [], _ => ⊥
  | a :: w, V => (a.1.normalSpace ⊓ M.massOrtho (Submodule.span ℝ {V})) ⊔
      (Word.dualSum w (a.1.refl a.2 V)).map (a.1.refl a.2)

end Model

end HardBallsBox
