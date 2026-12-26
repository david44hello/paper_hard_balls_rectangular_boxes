-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.DistortionDefs

/-!
# Reduction of non-rich tails to smaller systems: definitions

Sets of states that are null on every analytic hypersurface with a negative quadratic form, the
states whose forward orbit uses only given symbols, changes of signs on several balanced axes, and
the properties of the smaller systems that are used.
-/

@[expose] public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-- A linear form on the states whose pair of representing vectors has a negative inner product. -/
def NegForm (L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ) : Prop :=
  ∃ z w : Conf ι ν, M.massInner z w < 0 ∧
    ∀ ξ : Conf ι ν × Conf ι ν, L ξ = M.massInner z ξ.1 + M.massInner w ξ.2

/-- A set of states is thin when it is null on every analytic hypersurface of interior states whose
conormals have a negative quadratic form. -/
def Thin (B : Set (Conf ι ν × Conf ι ν)) : Prop :=
  ∀ (W : Set (Conf ι ν × Conf ι ν)) (φ : Conf ι ν × Conf ι ν → ℝ), IsOpen W →
    (∀ x ∈ W, M.UStrict x.1) → AnalyticOnNhd ℝ φ W →
    (∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x)) →
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1] {x ∈ W | φ x = 0 ∧ x ∈ B} = 0

/-- The interior states with a regular forward orbit all of whose symbols belong to `P`. -/
def Within (P : Set M.Symbol) : Set (Conf ι ν × Conf ι ν) :=
  {x | M.UStrict x.1 ∧ ∃ q v, M.OrbitOf (Ici 0) q v x ∧ M.symbolsOn (Ioi 0) q v ⊆ P}

/-- The interior states with a regular forward orbit whose symbols belong to `P` from some time on. -/
def FinallyWithin (P : Set M.Symbol) : Set (Conf ι ν × Conf ι ν) :=
  {x | M.UStrict x.1 ∧ ∃ q v, M.OrbitOf (Ici 0) q v x ∧ ∃ a : ℝ, M.symbolsOn (Ioi a) q v ⊆ P}

/-- The state has a regular forward orbit with a sufficient window at some positive time. -/
def WindowLater (x : Conf ι ν × Conf ι ν) : Prop :=
  ∃ q v, M.OrbitOf (Ici 0) q v x ∧ ∃ b > (0 : ℝ), M.IsFree q b ∧ M.HasWindow (q b, v b)

/-- The symbols between balls of the same of the two clusters `V` and `Vᶜ`. -/
def clusterSymbols (V : Finset ι) : Set M.Symbol := {e | e.i ∈ V ↔ e.j ∈ V}

/-- The symbols whose parities on the axes in `S` are balanced by the signs `σ`. -/
def balancedSymbols (S : Finset (Fin ν)) (σ : Fin ν → ι → ℤˣ) : Set M.Symbol :=
  {e | ∀ s ∈ S, e.ε s = σ s e.i * σ s e.j}

/-- The symbols with one of two antipodal parities. -/
def antipodalSymbols (ε₀ : Fin ν → ℤˣ) : Set M.Symbol := {e | e.ε = ε₀ ∨ e.ε = -ε₀}

/-- What is known about the smaller systems: the unfolded system is non-degenerate and has a uniform
collision bound, its flow exists and is mixing, the Ansatz holds, and almost every state, with an
arbitrary total momentum, has a sufficient window later on. -/
structure Settled : Prop where
  nondegenerate : M.Nondegenerate
  collision : ∃ (N₀ : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ M.CollisionBound N₀ ε₀
  flow : ∃ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T ∧ MixingFlow M.uliouville T
  ansatz : M.Ansatz
  window : ∀ᵐ x ∂(Measure.addHaar : Measure (Conf ι ν × Conf ι ν)), M.UStrict x.1 → M.WindowLater x

/-- All strictly smaller systems of the inductive family are settled. -/
def SmallerSettled : Prop :=
  ∀ (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box), 2 ≤ V.card →
    (V ≠ Finset.univ ∨ S.Nonempty) → (M.sub V S hS).Settled

end Model

section Signs

variable {ι : Type*} [Fintype ι] {ν : ℕ}

/-- Changes the signs of the coordinates on the axes in `S`. -/
noncomputable def signFlips (S : Finset (Fin ν)) (σ : Fin ν → ι → ℤˣ) (q : Conf ι ν) :
    Conf (Finset.univ : Finset ι) ν := fun i =>
  WithLp.toLp 2 fun s => if s ∈ S then ((σ s i : ℤ) : ℝ) * q i s else q i s

/-- The common translations on the axes in `S`, before the change of the signs. -/
noncomputable def signedShift (S : Finset (Fin ν)) (σ : Fin ν → ι → ℤˣ) :
    (Fin ν → ℝ) →ₗ[ℝ] Conf ι ν where
  toFun c := fun i => WithLp.toLp 2 fun s => if s ∈ S then ((σ s i : ℤ) : ℝ) * c s else 0
  map_add' a b := by
    ext i s
    by_cases hs : s ∈ S <;> simp [hs, mul_add]
  map_smul' k a := by
    ext i s
    by_cases hs : s ∈ S
    · simp [hs]; ring
    · simp [hs]

end Signs

end HardBallsBox
