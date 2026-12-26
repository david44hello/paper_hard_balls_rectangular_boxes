-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.Words
public import HardBallsBox.Proofs.FlowDerivative
public import HardBallsBox.Proofs.Mass

/-!
# The virtual space of a word and the chart of states that follow given contacts

A virtual point consists of an initial velocity and one collision direction for every hit of the
word; the directions are arbitrary nonzero vectors, and the reflections use the unit vectors. A
physical state that follows the contacts determines a virtual point.
-/

@[expose] public section

namespace HardBallsBox

open Set
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

variable (M) in
/-- The state is in the first free flight after a simple singularity, of any type. -/
def PastSingular (x : Conf ι ν × Conf ι ν) : Prop :=
  ∃ σ > (0 : ℝ), (∀ u ∈ Ico (0 : ℝ) σ, M.UStrict (x.1 - u • x.2)) ∧
    M.SimpleSingular (x.1 - σ • x.2) x.2

variable (M) in
/-- The linear isometry from the mass metric to a Euclidean space, `w ↦ (√m_i w_i)`. -/
noncomputable def massIso : Conf ι ν ≃L[ℝ] PiLp 2 (fun _ : ι => EuclideanSpace ℝ (Fin ν)) :=
  (ContinuousLinearEquiv.piCongrRight fun i => ContinuousLinearEquiv.smulLeft
    (Units.mk0 (√(M.mass i)) (Real.sqrt_pos.2 (M.mass_pos i)).ne')).trans
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : ι => EuclideanSpace ℝ (Fin ν))).symm

variable (M) in
/-- The orthogonal projection to a subspace in the mass metric. -/
noncomputable def massProj (B : Submodule ℝ (Conf ι ν)) : Conf ι ν →L[ℝ] Conf ι ν :=
  M.massIso.symm.toContinuousLinearMap.comp
    ((B.map M.massIso.toLinearEquiv.toLinearMap).starProjection.comp
      M.massIso.toContinuousLinearMap)

section Virtual

variable {n : ℕ} (es : Fin n → M.Symbol)

/-- The inverse of `vframe`. -/
noncomputable def vframeInv (ω : Fin n → EuclideanSpace ℝ (Fin ν)) : ℕ → Conf ι ν →ₗ[ℝ] Conf ι ν
  | 0 => LinearMap.id
  | k + 1 => if h : k < n then vframeInv ω k ∘ₗ (es ⟨k, h⟩).refl (‖ω ⟨k, h⟩‖⁻¹ • ω ⟨k, h⟩)
      else vframeInv ω k

/-- The endpoint pair `E_k = (V_0, V_k)`. -/
noncomputable def vend (z : VPoint ι ν n) (k : ℕ) : Conf ι ν × Conf ι ν := (z.1, vvel es z k)

/-- The neutral space of the first `k` hits, measured after the `k`-th hit. -/
noncomputable def vneutralEnd (z : VPoint ι ν n) (k : ℕ) : Submodule ℝ (Conf ι ν) :=
  (vneutral es z k).map (vframe es z.2 k)

/-- At the first `k` hits the directions are nonzero and the hits are transverse. -/
def VGood (z : VPoint ι ν n) (k : ℕ) : Prop :=
  ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0 ∧ inner ℝ (z.2 i) ((es i).relVel (vvel es z i)) ≠ 0

/-- The space `W_i = G_{0→i}⁻¹ (L_{e_i} ∩ V_i^⊥)` of the velocity variations, in the initial frame,
that the reflection `i` can produce. -/
noncomputable def vspace (z : VPoint ι ν n) (i : Fin n) : Submodule ℝ (Conf ι ν) :=
  ((es i).normalSpace ⊓ LinearMap.ker (M.massForm (vvel es z i))).comap (vframe es z.2 i)

/-- The pair `Ψ_k = (V_k, N_k)`, the neutral space being given by its orthogonal projection. -/
noncomputable def vpair (z : VPoint ι ν n) (k : ℕ) : Conf ι ν × (Conf ι ν →L[ℝ] Conf ι ν) :=
  (vvel es z k, M.massProj (vneutralEnd es z k))

/-- The curvature kick at a hit with relative position `ω` and incoming velocity `V`. -/
noncomputable def Symbol.kickAt (e : M.Symbol) (ω : EuclideanSpace ℝ (Fin ν)) (V : Conf ι ν) :
    Conf ι ν →ₗ[ℝ] Conf ι ν :=
  let Y : Conf ι ν →ₗ[ℝ] EuclideanSpace ℝ (Fin ν) :=
    e.relVel + ((-(inner ℝ ω (e.relVel V))⁻¹) • (innerₛₗ ℝ ω).comp e.relVel).smulRight (e.relVel V)
  (-(2 / (2 * M.radius) ^ 2)) • (((innerₛₗ ℝ (e.relVel V)).comp Y).smulRight (e.lift ω) +
    (inner ℝ ω (e.relVel V)) • e.lift.comp Y)

/-- The curvature operator `Θ_i` of the hit `i` in the initial frame. -/
noncomputable def vtheta (z : VPoint ι ν n) (i : Fin n) : Conf ι ν →ₗ[ℝ] Conf ι ν :=
  vframeInv es z.2 (i + 1) ∘ₗ (es i).kickAt (z.2 i) (vvel es z i) ∘ₗ vframe es z.2 i

/-- The virtual point with the first `h` directions of `z` and the later directions of `ω₀`. -/
def vsplice (h : ℕ) (ω₀ : Fin n → EuclideanSpace ℝ (Fin ν)) (z : VPoint ι ν n) : VPoint ι ν n :=
  (z.1, fun i => if (i : ℕ) < h then z.2 i else ω₀ i)

end Virtual

section Physical

variable {n : ℕ} (cs : Fin n → M.Contact)

/-- The time of the hit `i`. -/
noncomputable def ntime (x : Conf ι ν × Conf ι ν) (i : Fin n) : ℝ :=
  ∑ k ∈ Finset.Iic i, (cs k).hitTime (nstate cs x k)

end Physical

/-! ### Simple past singularities -/

end Model

end HardBallsBox
