-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The statements of the main theorems

This file holds every definition that the eight compared theorems use, in the order and in the words
of the library file `HardBallsBox/Definitions.lean`, and then the statements of the theorems with
open proofs. The proofs are in the library `HardBallsBox`.
-/

@[expose] public section

namespace HardBallsBox
open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

/-! ## Systems of hard balls and their billiard flow -/
/-- One vector of `ℝ^ν` for every ball: lifted positions, or velocities. -/
abbrev Conf (ι : Type*) (ν : ℕ) : Type _ := ι → EuclideanSpace ℝ (Fin ν)
/-- The data of a hard-ball system. The balls are labelled by `ι`, with masses `mass i > 0` and the
common radius `radius > 0`. `box` is the set of the axes with two hard walls at distance `len s > 2
* radius`, the other axes are circles of circumference `len s > 0`. -/
structure Model (ι : Type*) (ν : ℕ) where
  mass : ι → ℝ
  radius : ℝ
  box : Finset (Fin ν)
  len : Fin ν → ℝ
  mass_pos : ∀ i, 0 < mass i
  radius_pos : 0 < radius
  len_pos : ∀ s, 0 < len s
  box_len : ∀ s ∈ box, 2 * radius < len s

namespace Model
section
variable {ι : Type*} {ν : ℕ} (M : Model ι ν)
/-- The width `a_s = L_s - 2 r` available to the ball centres between two walls. -/
def width (s : Fin ν) : ℝ := M.len s - 2 * M.radius
/-- A lattice shift: an integer for every axis, zero on the axes with walls. -/
def IsShift (n : Fin ν → ℤ) : Prop := ∀ s ∈ M.box, n s = 0
/-- The difference `q_i - q_j - n L` of a lifted pair for the lattice shift `n`. -/
noncomputable def rel (q : Conf ι ν) (i j : ι) (n : Fin ν → ℤ) : EuclideanSpace ℝ (Fin ν) :=
  WithLp.toLp 2 fun s => q i s - q j s - n s * M.len s
/-- Lifted admissible configurations: the centres lie between the walls and all lifted distances of
different balls are at least `2 r`. There is no separate self-image constraint. -/
def Admissible (q : Conf ι ν) : Prop :=
  (∀ i, ∀ s ∈ M.box, 0 ≤ q i s ∧ q i s ≤ M.width s) ∧
  ∀ i j, i ≠ j → ∀ n, M.IsShift n → 2 * M.radius ≤ ‖M.rel q i j n‖
/-- The translations that are divided out: along an axis with walls nothing, along a periodic axis
one common real translation of all balls and a lattice translation of each ball. -/
def translations : AddSubgroup (Conf ι ν) where
  carrier := {h | (∀ s ∈ M.box, ∀ i, h i s = 0) ∧
    ∀ s ∉ M.box, ∃ c : ℝ, ∀ i, ∃ n : ℤ, h i s = c + n * M.len s}
  zero_mem' := ⟨fun s _ i => by simp, fun s _ => ⟨0, fun i => ⟨0, by simp⟩⟩⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    choose! c n hc using ha'
    choose! d k hd using hb'
    exact ⟨fun s hs i => by simp [ha s hs i, hb s hs i], fun s hs => ⟨c s + d s, fun i =>
      ⟨n s i + k s i, by simp [hc s hs i, hd s hs i]; ring⟩⟩⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    choose! c n hc using ha'
    exact ⟨fun s hs i => by simp [ha s hs i], fun s hs => ⟨-c s, fun i =>
      ⟨-n s i, by simp [hc s hs i]; ring⟩⟩⟩
/-- The ambient space of reduced configurations: lifted configurations modulo `translations`. -/
abbrev Reduced : Type _ := Conf ι ν ⧸ M.translations
/-- The class of a lifted configuration. -/
abbrev proj (q : Conf ι ν) : M.Reduced := QuotientAddGroup.mk q
/-- The reduced configuration space `Q`. -/
def confSpace : Set M.Reduced := M.proj '' {q | M.Admissible q}
/-- The local constraints: the two walls of an axis for one ball, and one constraint for every pair
of balls and every lattice shift. -/
inductive Constraint (ι : Type*) (ν : ℕ) : Type _
  | lowerWall (i : ι) (s : Fin ν)
  | upperWall (i : ι) (s : Fin ν)
  | pair (i j : ι) (n : Fin ν → ℤ)
/-- The constraints that are active at a lifted configuration. Each pair is counted once (`i < j`),
and distinct minimizing lattice lifts of the same pair are counted separately. -/
def Active [LT ι] (q : Conf ι ν) : Constraint ι ν → Prop
  | .lowerWall i s => s ∈ M.box ∧ q i s = 0
  | .upperWall i s => s ∈ M.box ∧ q i s = M.width s
  | .pair i j n => i < j ∧ M.IsShift n ∧ ‖M.rel q i j n‖ = 2 * M.radius
/-- The mass inner product. -/
noncomputable def massInner [Fintype ι] (u v : Conf ι ν) : ℝ := ∑ i, M.mass i * inner ℝ (u i) (v i)
/-- The norm of the mass inner product. -/
noncomputable def massNorm [Fintype ι] (u : Conf ι ν) : ℝ := √(M.massInner u u)
/-- The inward gradient of a constraint in the mass metric. -/
noncomputable def grad [DecidableEq ι] (q : Conf ι ν) : Constraint ι ν → Conf ι ν
  | .lowerWall i s => Pi.single i ((M.mass i)⁻¹ • EuclideanSpace.single s (1 : ℝ))
  | .upperWall i s => Pi.single i (-((M.mass i)⁻¹ • EuclideanSpace.single s (1 : ℝ)))
  | .pair i j n => Pi.single i ((M.mass i)⁻¹ • M.rel q i j n)
      - Pi.single j ((M.mass j)⁻¹ • M.rel q i j n)
/-- The inward unit normal of a constraint in the mass metric. -/
noncomputable def normal [Fintype ι] [DecidableEq ι] (q : Conf ι ν) (c : Constraint ι ν) :
    Conf ι ν :=
  (M.massNorm (M.grad q c))⁻¹ • M.grad q c
/-- Non-degenerate (cusp-free): at every boundary point no nontrivial nonnegative combination of the
active inward unit normals vanishes. -/
def Nondegenerate [Fintype ι] [LinearOrder ι] : Prop :=
  ∀ q : Conf ι ν, M.proj q ∈ frontier M.confSpace →
    ∀ a : Constraint ι ν →₀ ℝ, (∀ c ∈ a.support, M.Active q c) → (∀ c, 0 ≤ a c) →
      (a.sum fun c x => x • M.normal q c) = 0 → a = 0
/-- The member `(V, S)` of the inductive family: only the balls in `V` are kept, and each axis in
`S` is unfolded to a circle of circumference `2 (L_s - 2 r)`. -/
def sub (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box) : Model V ν where
  mass i := M.mass i
  radius := M.radius
  box := M.box \ S
  len s := if s ∈ S then 2 * (M.len s - 2 * M.radius) else M.len s
  mass_pos i := M.mass_pos i
  radius_pos := M.radius_pos
  len_pos s := by
    split_ifs with hs
    exacts [by linarith [M.box_len s (hS hs)], M.len_pos s]
  box_len s hs := by
    rw [Finset.mem_sdiff] at hs
    simpa [hs.2] using M.box_len s hs.1
/-- The standing Hypothesis (H): every system that keeps at least two balls and unfolds any set of
axes with walls is non-degenerate and has a nonempty connected interior. -/
def HypothesisH [LinearOrder ι] : Prop :=
  ∀ (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box), 2 ≤ V.card →
    (M.sub V S hS).Nondegenerate ∧ IsConnected (interior (M.sub V S hS).confSpace)
/-- The space `𝒵` of velocities whose total momentum along each periodic axis is zero. -/
def velSpace [Fintype ι] : Submodule ℝ (Conf ι ν) where
  carrier := {w | ∀ s ∉ M.box, ∑ i, M.mass i * w i s = 0}
  zero_mem' := by intro s _; simp
  add_mem' := fun ha hb s hs => by
    simp [mul_add, Finset.sum_add_distrib, ha s hs, hb s hs]
  smul_mem' := fun c a ha s hs =>
    (Finset.sum_congr rfl fun i _ => mul_left_comm (M.mass i) c (a i s)).trans <|
      (Finset.mul_sum _ _ _).symm.trans <| (congrArg (c * ·) (ha s hs)).trans (mul_zero c)
/-- The kinetic energy. -/
noncomputable def kinetic [Fintype ι] (v : Conf ι ν) : ℝ := (1 / 2) * M.massInner v v
/-- The elastic reflection in the hyperplane orthogonal to a unit vector `e` of the mass metric. -/
noncomputable def reflect [Fintype ι] (e v : Conf ι ν) : Conf ι ν := v - (2 * M.massInner v e) • e
/-- A regular billiard trajectory in lifted coordinates over the set `I` of times, with
right-continuous velocity `v`. Around every time of `I` there is free flight on both sides. Either
no constraint is active and the velocity does not change, or exactly one constraint is active, the
incoming velocity points strictly into it, and the velocity is reflected in its normal. -/
def IsRegularTrajectoryOn [Fintype ι] [LinearOrder ι] (I : Set ℝ) (q v : ℝ → Conf ι ν) : Prop :=
  ∀ t ∈ I, M.Admissible (q t) ∧ ∃ vm : Conf ι ν, ∃ ε > 0,
    (∀ u ∈ Ioo (t - ε) t, v u = vm ∧ q u = q t + (u - t) • vm) ∧
    (∀ u ∈ Ico t (t + ε), v u = v t ∧ q u = q t + (u - t) • v t) ∧
    ((v t = vm ∧ ∀ c, ¬ M.Active (q t) c) ∨
      ∃ c, (∀ c', M.Active (q t) c' ↔ c' = c) ∧ M.massInner vm (M.normal (q t) c) < 0 ∧
        v t = M.reflect (M.normal (q t) c) vm)
/-- A regular billiard trajectory for all times. -/
def IsRegularTrajectory [Fintype ι] [LinearOrder ι] (q v : ℝ → Conf ι ν) : Prop :=
  M.IsRegularTrajectoryOn univ q v
/-- The ambient space of the phase space: reduced positions and velocities in `𝒵`. -/
abbrev Phase [Fintype ι] : Type _ := M.Reduced × M.velSpace
/-- The Borel sets of the reduced configurations. -/
instance : MeasurableSpace M.Reduced := borel _
instance : BorelSpace M.Reduced := ⟨rfl⟩
/-- Rescales a nonzero velocity to energy `1/2`. -/
noncomputable def toUnitSpeed [Fintype ι] (v : M.velSpace) : M.velSpace := (M.massNorm v.1)⁻¹ • v
/-- The uniform measure on the velocity sphere of the mass metric, up to a constant: Lebesgue
measure of the solid unit ball, projected along the rays. -/
noncomputable def sphereMeasure [Fintype ι] : Measure M.velSpace :=
  ((Measure.addHaar : Measure M.velSpace).restrict
    {v | 0 < M.kinetic v.1 ∧ M.kinetic v.1 ≤ 1 / 2}).map M.toUnitSpeed
/-- Volume on `Q` times the uniform measure on the velocity sphere, not yet normalized. -/
noncomputable def liouville₀ [Fintype ι] : Measure M.Phase :=
  ((Measure.addHaar : Measure M.Reduced).restrict M.confSpace).prod M.sphereMeasure
/-- The normalized Liouville measure `μ`. -/
noncomputable def liouville [Fintype ι] : Measure M.Phase := (M.liouville₀ univ)⁻¹ • M.liouville₀
/-- The billiard flow, defined modulo null sets: a jointly measurable family of maps such that the
orbit of almost every phase point is the regular billiard trajectory that starts there. -/
structure IsBilliardFlow [Fintype ι] [LinearOrder ι] (S : ℝ → M.Phase → M.Phase) : Prop where
  measurable : Measurable fun x : ℝ × M.Phase => S x.1 x.2
  trajectory : ∀ᵐ x ∂M.liouville, S 0 x = x ∧ ∃ q v : ℝ → Conf ι ν, M.IsRegularTrajectory q v ∧
    ∀ t, M.proj (q t) = (S t x).1 ∧ v t = (S t x).2.1
/-- `A` is the derivative at time `t`, along the regular trajectory `(q, v)`, of the flow in lifted
coordinates: all states near `(q 0, v 0)`, with positions and velocities varied freely, have a
regular trajectory over the times between `0` and `t`, and its state at time `t` is a function of
the initial state that has the derivative `A`. -/
def IsFlowDerivative [Fintype ι] [LinearOrder ι] (q v : ℝ → Conf ι ν) (t : ℝ)
    (A : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) : Prop :=
  ∃ F : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν, HasFDerivAt F A (q 0, v 0) ∧
    ∀ᶠ y in 𝓝 (q 0, v 0), ∃ q' v' : ℝ → Conf ι ν, M.IsRegularTrajectoryOn (uIcc 0 t) q' v' ∧
      (q' 0, v' 0) = y ∧ (q' t, v' t) = F y
/-- Complete hyperbolicity: for almost every phase point every nonzero tangent vector `(δq, δv)` of
the reduced phase space with `δq` and `δv` orthogonal to the velocity (that is, modulo the flow
direction) has a nonzero Lyapunov exponent. -/
def CompletelyHyperbolic [Fintype ι] [LinearOrder ι] (S : ℝ → M.Phase → M.Phase) : Prop :=
  ∀ᵐ x ∂M.liouville, ∃ q v : ℝ → Conf ι ν, M.IsRegularTrajectory q v ∧
    (∀ t, M.proj (q t) = (S t x).1 ∧ v t = (S t x).2.1) ∧
    ∃ A : ℝ → (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν), ∃ T : Set ℝ,
      (∀ a b, (Tᶜ ∩ Icc a b).Finite) ∧ (∀ t ∈ T, M.IsFlowDerivative q v t (A t)) ∧
      ∀ ξ : Conf ι ν × Conf ι ν, ξ.1 ∈ M.velSpace → ξ.2 ∈ M.velSpace →
        M.massInner ξ.1 (v 0) = 0 → M.massInner ξ.2 (v 0) = 0 → ξ ≠ 0 →
        ∃ χ : ℝ, χ ≠ 0 ∧ Tendsto (fun t => t⁻¹ * Real.log ‖A t ξ‖) (atTop ⊓ 𝓟 T) (𝓝 χ)

/-! ## The unfolded system -/
/-- The periods of the unfolded torus: `2 a_s` on an axis with walls, `L_s` on a periodic axis. -/
def period (s : Fin ν) : ℝ := if s ∈ M.box then 2 * M.width s else M.len s
/-- A parity vector: a sign for every axis, `+1` on the periodic axes. -/
def IsParity (ε : Fin ν → ℤˣ) : Prop := ∀ s ∉ M.box, ε s = 1
/-- The difference `q_i - ε q_j - n P` of a pair in the unfolded torus. -/
noncomputable def urel (q : Conf ι ν) (i j : ι) (ε : Fin ν → ℤˣ) (n : Fin ν → ℤ) :
    EuclideanSpace ℝ (Fin ν) :=
  WithLp.toLp 2 fun s => q i s - ((ε s : ℤ) : ℝ) * q j s - n s * M.period s
/-- The lifted unfolded configurations: all open cylinders `C_{i,j,ε}` are avoided. -/
def UAdmissible (q : Conf ι ν) : Prop :=
  ∀ i j, i ≠ j → ∀ ε, M.IsParity ε → ∀ n, 2 * M.radius ≤ ‖M.urel q i j ε n‖
/-- The translations of the unfolded torus: lattice translations of each ball along every axis, and
common translations along the periodic axes. -/
def utranslations : AddSubgroup (Conf ι ν) where
  carrier := {h | (∀ s ∈ M.box, ∀ i, ∃ n : ℤ, h i s = n * (2 * M.width s)) ∧
    ∀ s ∉ M.box, ∃ c : ℝ, ∀ i, ∃ n : ℤ, h i s = c + n * M.len s}
  zero_mem' := ⟨fun s _ i => ⟨0, by simp⟩, fun s _ => ⟨0, fun i => ⟨0, by simp⟩⟩⟩
  add_mem' := by
    rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
    choose! m hm using ha
    choose! l hl using hb
    choose! c n hc using ha'
    choose! d k hd using hb'
    exact ⟨fun s hs i => ⟨m s i + l s i, by simp [hm s hs i, hl s hs i]; ring⟩, fun s hs =>
      ⟨c s + d s, fun i => ⟨n s i + k s i, by simp [hc s hs i, hd s hs i]; ring⟩⟩⟩
  neg_mem' := by
    rintro a ⟨ha, ha'⟩
    choose! m hm using ha
    choose! c n hc using ha'
    exact ⟨fun s hs i => ⟨-m s i, by simp [hm s hs i]⟩, fun s hs => ⟨-c s, fun i =>
      ⟨-n s i, by simp [hc s hs i]; ring⟩⟩⟩
/-- The unfolded reduced torus. -/
abbrev UReduced : Type _ := Conf ι ν ⧸ M.utranslations
/-- The class of a lifted unfolded configuration. -/
abbrev uproj (q : Conf ι ν) : M.UReduced := QuotientAddGroup.mk q
/-- The unfolded configuration space `Q̃`. -/
def uconfSpace : Set M.UReduced := M.uproj '' {q | M.UAdmissible q}
/-- An unfolded collision symbol `(i, j, ε)`: two balls and the parities. -/
structure Symbol where
  (i j : ι)
  ε : Fin ν → ℤˣ
  ne : i ≠ j
  parity : M.IsParity ε
/-- The collision graph of a set of symbols is connected. -/
def SymbolsConnected (T : Set M.Symbol) : Prop :=
  ∀ a b : ι, Relation.ReflTransGen
    (fun u w => ∃ e ∈ T, (e.i = u ∧ e.j = w) ∨ (e.i = w ∧ e.j = u)) a b
/-- The signed collision graph is parity-balanced in the axis `s`. -/
def ParityBalanced (T : Set M.Symbol) (s : Fin ν) : Prop :=
  ∃ σ : ι → ℤˣ, ∀ e ∈ T, e.ε s = σ e.i * σ e.j
variable {M}
/-- The generator `u_e^{(s)} = e_{i,s} / m_i - ε_s e_{j,s} / m_j`. -/
noncomputable def Symbol.gen [DecidableEq ι] (e : M.Symbol) (s : Fin ν) : Conf ι ν :=
  Pi.single e.i ((M.mass e.i)⁻¹ • EuclideanSpace.single s (1 : ℝ))
    - Pi.single e.j ((((e.ε s : ℤ) : ℝ) * (M.mass e.j)⁻¹) • EuclideanSpace.single s (1 : ℝ))
/-- The normal space `L_e` of the cylinder of a symbol. -/
noncomputable def Symbol.normalSpace [DecidableEq ι] (e : M.Symbol) : Submodule ℝ (Conf ι ν) :=
  Submodule.span ℝ (range e.gen)
/-- The relative velocity `R_e w = w_i - ε w_j`. -/
noncomputable def Symbol.relVel (e : M.Symbol) : Conf ι ν →ₗ[ℝ] EuclideanSpace ℝ (Fin ν) where
  toFun w := WithLp.toLp 2 fun s => w e.i s - ((e.ε s : ℤ) : ℝ) * w e.j s
  map_add' u w := by ext s; simp; ring
  map_smul' c w := by ext s; simp; ring
variable (M)
/-- The orthogonal non-splitting property of the normal spaces of a set of symbols: no splitting of
`𝒵` into two nonzero subspaces, orthogonal in the mass metric, such that each normal space lies in
one of them. -/
def HasONSP [Fintype ι] [DecidableEq ι] (T : Set M.Symbol) : Prop :=
  ¬ ∃ B₁ B₂ : Submodule ℝ (Conf ι ν), B₁ ≠ ⊥ ∧ B₂ ≠ ⊥ ∧ B₁ ⊔ B₂ = M.velSpace ∧
    (∀ u ∈ B₁, ∀ w ∈ B₂, M.massInner u w = 0) ∧
    ∀ e ∈ T, e.normalSpace ≤ B₁ ∨ e.normalSpace ≤ B₂
/-- Box-rich sets of symbols: connected, unbalanced on every axis with walls, and not restricted to
one antipodal pair of parities when there are two balls of equal mass and all axes have walls. -/
def BoxRich [Fintype ι] (T : Set M.Symbol) : Prop :=
  M.SymbolsConnected T ∧ (∀ s ∈ M.box, ¬ M.ParityBalanced T s) ∧
    ¬ (Fintype.card ι = 2 ∧ M.box = Finset.univ ∧ (∀ i j, M.mass i = M.mass j) ∧
      ∃ ε₀ : Fin ν → ℤˣ, ∀ e ∈ T, e.ε = ε₀ ∨ e.ε = -ε₀)
/-- The unit normal, in the mass metric, that points out of the cylinder of a symbol with the shift
`n`. -/
noncomputable def unormal [Fintype ι] [DecidableEq ι] (q : Conf ι ν) (e : M.Symbol)
    (n : Fin ν → ℤ) : Conf ι ν :=
  let g := ∑ s, M.urel q e.i e.j e.ε n s • e.gen s
  (M.massNorm g)⁻¹ • g
/-- The contacts of an unfolded configuration: symbols with `i < j` and shifts at distance `2 r`. -/
def UActive [LT ι] (q : Conf ι ν) (e : M.Symbol) (n : Fin ν → ℤ) : Prop :=
  e.i < e.j ∧ ‖M.urel q e.i e.j e.ε n‖ = 2 * M.radius
/-- At time `t` the orbit `(q, v)` has a simple transverse collision with the symbol `e`, for the
incoming velocity `vm`: exactly one contact is active, it has the symbol `e`, `vm` points strictly
into the cylinder, and `v t` is its reflection. -/
def UCollision [Fintype ι] [LinearOrder ι] (q v : ℝ → Conf ι ν) (t : ℝ) (e : M.Symbol)
    (vm : Conf ι ν) : Prop :=
  ∃ n, (∀ e' n', M.UActive (q t) e' n' ↔ e' = e ∧ n' = n) ∧
    M.massInner vm (M.unormal (q t) e n) < 0 ∧ v t = M.reflect (M.unormal (q t) e n) vm
/-- A regular unfolded trajectory over the times `I`, with right-continuous velocity. -/
def IsURegularTrajectoryOn [Fintype ι] [LinearOrder ι] (I : Set ℝ) (q v : ℝ → Conf ι ν) : Prop :=
  ∀ t ∈ I, M.UAdmissible (q t) ∧ ∃ vm : Conf ι ν, ∃ ε > 0,
    (∀ u ∈ Ioo (t - ε) t, v u = vm ∧ q u = q t + (u - t) • vm) ∧
    (∀ u ∈ Ico t (t + ε), v u = v t ∧ q u = q t + (u - t) • v t) ∧
    ((v t = vm ∧ ∀ e n, ¬ M.UActive (q t) e n) ∨ ∃ e, M.UCollision q v t e vm)
/-- The set of symbols of the collisions during the set `I` of times. -/
def symbolsOn [Fintype ι] [LinearOrder ι] (I : Set ℝ) (q v : ℝ → Conf ι ν) : Set M.Symbol :=
  {e | ∃ t ∈ I, ∃ vm, (∃ ε > 0, ∀ u ∈ Ioo (t - ε) t, v u = vm) ∧ M.UCollision q v t e vm}
end

/-! ## Relative lifts, reflections and neutral spaces -/
section
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : ℕ} {M : Model ι ν}
/-- The reduced mass `m_i m_j / (m_i + m_j)` of a symbol. -/
noncomputable def Symbol.redMass (e : M.Symbol) : ℝ :=
  M.mass e.i * M.mass e.j / (M.mass e.i + M.mass e.j)
/-- The lift `ι_e(z) = μ_e ∑ z^{(s)} u_e^{(s)}` of a relative vector. -/
noncomputable def Symbol.lift (e : M.Symbol) : EuclideanSpace ℝ (Fin ν) →ₗ[ℝ] Conf ι ν where
  toFun z := e.redMass • ∑ s, z s • e.gen s
  map_add' z z' := by
    simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib, smul_add]
  map_smul' c z := by
    simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, RingHom.id_apply]
    rw [← Finset.smul_sum, smul_comm]
/-- The Euclidean reflection `ρ_ω(z) = z - 2 ⟨ω, z⟩ ω`. -/
noncomputable def rho (ω : EuclideanSpace ℝ (Fin ν)) :
    EuclideanSpace ℝ (Fin ν) →ₗ[ℝ] EuclideanSpace ℝ (Fin ν) where
  toFun z := z - (2 * inner ℝ ω z) • ω
  map_add' z z' := by rw [inner_add_right, mul_add, add_smul]; exact add_sub_add_comm _ _ _ _
  map_smul' c z := by
    simp only [inner_smul_right, RingHom.id_apply, smul_sub, smul_smul]
    congr 2; ring
/-- The reflection of the velocities at a collision with symbol `e` and unit normal `ω`. -/
noncomputable def Symbol.refl (e : M.Symbol) (ω : EuclideanSpace ℝ (Fin ν)) :
    Conf ι ν →ₗ[ℝ] Conf ι ν :=
  LinearMap.id + e.lift ∘ₗ (rho ω ∘ₗ e.relVel - e.relVel)
variable (M)
/-- A virtual word: collision symbols with collision normals, in the order of time. -/
abbrev Word : Type _ := List (M.Symbol × EuclideanSpace ℝ (Fin ν))
variable {M}
/-- The virtual neutral space, in the initial frame: the vectors of `𝒵` whose transported relative
projection is at every hit of the word a multiple of the relative velocity. -/
noncomputable def Word.neutral : M.Word → Conf ι ν → Submodule ℝ (Conf ι ν)
  | [], _ => M.velSpace
  | a :: w, V => M.velSpace ⊓ (Submodule.span ℝ {a.1.relVel V}).comap a.1.relVel ⊓
      (Word.neutral w (a.1.refl a.2 V)).comap (a.1.refl a.2)
end

/-! ## Contacts and finite words of collisions -/
section
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)
/-- The lattice vector `n P` of the unfolded torus. -/
noncomputable def shiftVec (n : Fin ν → ℤ) : EuclideanSpace ℝ (Fin ν) :=
  WithLp.toLp 2 fun s => n s * M.period s
/-- A contact label: a collision symbol `e`, with `i < j`, and a lattice shift `n`. -/
structure Contact where
  e : M.Symbol
  n : Fin ν → ℤ
  lt : e.i < e.j
variable {M}
/-- The relative position `q_i - ε q_j - n P` of a contact. -/
noncomputable def Contact.rel (c : M.Contact) (q : Conf ι ν) : EuclideanSpace ℝ (Fin ν) :=
  c.e.relVel q - M.shiftVec c.n
variable (M)
/-- No contact label is touched or violated. -/
def UStrict (q : Conf ι ν) : Prop := ∀ c : M.Contact, 2 * M.radius < ‖c.rel q‖
variable {M}
/-- Exactly the contact `c` is active. -/
def Contact.Only (c : M.Contact) (q : Conf ι ν) : Prop :=
  ‖c.rel q‖ = 2 * M.radius ∧ ∀ c' : M.Contact, c' ≠ c → 2 * M.radius < ‖c'.rel q‖
/-- The outgoing velocity at a contact: the reflection in the direction of the relative position. -/
noncomputable def Contact.out (c : M.Contact) (q V : Conf ι ν) : Conf ι ν :=
  c.e.refl ((2 * M.radius)⁻¹ • c.rel q) V
/-- The state `(q, V)` flies freely for the time `s` and then follows the contacts of the list, each
given with the flight time after it. The last flight ends in the interior. -/
def Follows : Conf ι ν → Conf ι ν → ℝ → List (M.Contact × ℝ) → Prop
  | q, V, s, [] => 0 < s ∧ ∀ u ∈ Ioc 0 s, M.UStrict (q + u • V)
  | q, V, s, a :: l => 0 < s ∧ (∀ u ∈ Ioo 0 s, M.UStrict (q + u • V)) ∧ a.1.Only (q + s • V) ∧
      inner ℝ (a.1.rel (q + s • V)) (a.1.e.relVel V) < 0 ∧
      Follows (q + s • V) (a.1.out (q + s • V) V) a.2 l
/-- The total time. -/
def totalTime (s : ℝ) (l : List (M.Contact × ℝ)) : ℝ := s + (l.map Prod.snd).sum
/-- The tangent map `(p, w) ↦ (p + s w, w)` of a free flight. -/
noncomputable def freeMap (ι : Type*) (ν : ℕ) (s : ℝ) :
    (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν) :=
  (LinearMap.fst ℝ _ _ + s • LinearMap.snd ℝ _ _).prod (LinearMap.snd ℝ _ _)
/-- The variation `-⟨y, R p⟩ / ⟨y, R V⟩` of the hit time for the variation `p` of the position,
where `y` is the relative position at the contact. -/
noncomputable def Contact.hitVar (c : M.Contact) (q V : Conf ι ν) : Conf ι ν →ₗ[ℝ] ℝ :=
  (-(inner ℝ (c.rel q) (c.e.relVel V))⁻¹) • (innerₛₗ ℝ (c.rel q)).comp c.e.relVel
/-- The variation `Y = R p + (δt) R V` of the relative position at the contact. -/
noncomputable def Contact.contactVar (c : M.Contact) (q V : Conf ι ν) :
    Conf ι ν →ₗ[ℝ] EuclideanSpace ℝ (Fin ν) :=
  c.e.relVel + (c.hitVar q V).smulRight (c.e.relVel V)
/-- The curvature kick of the velocity variation, after the reflection. -/
noncomputable def Contact.kick (c : M.Contact) (q V : Conf ι ν) : Conf ι ν →ₗ[ℝ] Conf ι ν :=
  (-(2 / (2 * M.radius) ^ 2)) •
    (((innerₛₗ ℝ (c.e.relVel V)).comp (c.contactVar q V)).smulRight (c.e.lift (c.rel q)) +
      (inner ℝ (c.rel q) (c.e.relVel V)) • c.e.lift.comp (c.contactVar q V))
/-- The tangent map of a collision, with the clock kept fixed: position variations are reflected,
velocity variations are reflected and kicked. -/
noncomputable def Contact.tangent (c : M.Contact) (q V : Conf ι ν) :
    (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν) :=
  ((c.e.refl ((2 * M.radius)⁻¹ • c.rel q)).comp (LinearMap.fst ℝ _ _)).prod
    ((c.e.refl ((2 * M.radius)⁻¹ • c.rel q)).comp (LinearMap.snd ℝ _ _) +
      (c.kick q V).comp (LinearMap.fst ℝ _ _))
/-- The tangent map of a segment. -/
noncomputable def tangentMap : Conf ι ν → Conf ι ν → ℝ → List (M.Contact × ℝ) →
    (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)
  | _, _, s, [] => freeMap ι ν s
  | q, V, s, a :: l => (tangentMap (q + s • V) (a.1.out (q + s • V) V) a.2 l).comp
      ((a.1.tangent (q + s • V) V).comp (freeMap ι ν s))
/-- The smaller root of `‖y + u U‖² = (2 r)²`, with `y` the relative position, `U ≠ 0` the relative
velocity, when there is one. -/
noncomputable def Contact.hitTime (c : M.Contact) (z : Conf ι ν × Conf ι ν) : ℝ :=
  (-inner ℝ (c.rel z.1) (c.e.relVel z.2) -
    √(inner ℝ (c.rel z.1) (c.e.relVel z.2) ^ 2 -
      ‖c.e.relVel z.2‖ ^ 2 * (‖c.rel z.1‖ ^ 2 - (2 * M.radius) ^ 2))) / ‖c.e.relVel z.2‖ ^ 2
/-- The virtual word of a segment: its symbols with the unit collision normals. -/
noncomputable def wordOf : Conf ι ν → Conf ι ν → ℝ → List (M.Contact × ℝ) → M.Word
  | _, _, _, [] => []
  | q, V, s, a :: l => (a.1.e, (2 * M.radius)⁻¹ • a.1.rel (q + s • V)) ::
      wordOf (q + s • V) (a.1.out (q + s • V) V) a.2 l

/-! ## States that follow given contacts, and simple singularities -/
/-- Virtual points for a word of length `n`: an initial velocity and `n` collision directions. -/
abbrev VPoint (ι : Type*) (ν n : ℕ) : Type _ := Conf ι ν × (Fin n → EuclideanSpace ℝ (Fin ν))
variable {n : ℕ} (es : Fin n → M.Symbol) (cs : Fin n → M.Contact)
/-- The product `G_{0→k}` of the first `k` reflections. -/
noncomputable def vframe (ω : Fin n → EuclideanSpace ℝ (Fin ν)) : ℕ → Conf ι ν →ₗ[ℝ] Conf ι ν
  | 0 => LinearMap.id
  | k + 1 => if h : k < n then (es ⟨k, h⟩).refl (‖ω ⟨k, h⟩‖⁻¹ • ω ⟨k, h⟩) ∘ₗ vframe ω k
      else vframe ω k
/-- The velocity `V_k` after `k` hits. -/
noncomputable def vvel (z : VPoint ι ν n) (k : ℕ) : Conf ι ν := vframe es z.2 k z.1
/-- The neutral space of the first `k` hits, in the initial frame. -/
noncomputable def vneutral (z : VPoint ι ν n) (k : ℕ) : Submodule ℝ (Conf ι ν) :=
  M.velSpace ⊓ ⨅ i : Fin n, ⨅ _ : (i : ℕ) < k,
    (Submodule.span ℝ {(es i).relVel (vvel es z i)}).comap ((es i).relVel ∘ₗ vframe es z.2 i)
/-- The state just after a hit of the contact `c`. -/
noncomputable def Contact.hitState (c : M.Contact) (x : Conf ι ν × Conf ι ν) :
    Conf ι ν × Conf ι ν :=
  (x.1 + c.hitTime x • x.2, c.out (x.1 + c.hitTime x • x.2) x.2)
/-- The state just after `k` hits of the contacts `cs`. -/
noncomputable def nstate (x : Conf ι ν × Conf ι ν) : ℕ → Conf ι ν × Conf ι ν
  | 0 => x
  | k + 1 => if h : k < n then (cs ⟨k, h⟩).hitState (nstate x k) else nstate x k
/-- The relative position at the hit `i`. -/
noncomputable def nrel (x : Conf ι ν × Conf ι ν) (i : Fin n) : EuclideanSpace ℝ (Fin ν) :=
  (cs i).rel ((nstate cs x i).1 + (cs i).hitTime (nstate cs x i) • (nstate cs x i).2)
/-- The virtual point of a state. -/
noncomputable def pmap (x : Conf ι ν × Conf ι ν) : VPoint ι ν n := (x.2, nrel cs x)
/-- The state starts away from all contacts and its first hits are transverse hits of the contacts
`cs`, in this order, each of them the only active contact. -/
def FollowsWord (x : Conf ι ν × Conf ι ν) : Prop :=
  M.UStrict x.1 ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧
    l.map Prod.fst = List.ofFn cs
/-- The dimension of the neutral space of the word that a state follows (for a state that follows
the contacts `cs` this is the neutral space of its word in the sense of Section 6.1). -/
noncomputable def neutralDim {n : ℕ} (cs : Fin n → M.Contact) (x : Conf ι ν × Conf ι ν) : ℕ :=
  Module.finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) n)
variable (M)
/-- A simple outgoing singular state: either exactly one contact is active and the velocity is
tangent to it, with nonzero relative velocity, or exactly two contacts are active, with linearly
independent normals, and the velocity points strictly away from both. -/
def SimpleSingular (q V : Conf ι ν) : Prop :=
  (∃ c : M.Contact, c.Only q ∧ inner ℝ (c.rel q) (c.e.relVel V) = 0 ∧ c.e.relVel V ≠ 0) ∨
  ∃ c₁ c₂ : M.Contact, c₁ ≠ c₂ ∧ ‖c₁.rel q‖ = 2 * M.radius ∧ ‖c₂.rel q‖ = 2 * M.radius ∧
    (∀ c, c ≠ c₁ → c ≠ c₂ → 2 * M.radius < ‖c.rel q‖) ∧
    LinearIndependent ℝ ![c₁.e.lift (c₁.rel q), c₂.e.lift (c₂.rel q)] ∧
    0 < inner ℝ (c₁.rel q) (c₁.e.relVel V) ∧ 0 < inner ℝ (c₂.rel q) (c₂.e.relVel V)
/-- The state is in the first free flight after a simple singularity at which exactly the contacts
in the set `a` are active. These states form the past singular flow-out that belongs to `a`. -/
def PastSingularAt (a : Set M.Contact) (x : Conf ι ν × Conf ι ν) : Prop :=
  ∃ σ > (0 : ℝ), (∀ u ∈ Ico (0 : ℝ) σ, M.UStrict (x.1 - u • x.2)) ∧
    M.SimpleSingular (x.1 - σ • x.2) x.2 ∧ ∀ c, ‖c.rel (x.1 - σ • x.2)‖ = 2 * M.radius ↔ c ∈ a

/-! ## The unfolded phase space, stable vectors, sufficiency, the Ansatz and the collision bound -/
/-- At time `t` no contact is active. -/
def IsFree (q : ℝ → Conf ι ν) (t : ℝ) : Prop := ∀ e n, ¬ M.UActive (q t) e n
/-- `A` is the derivative `D S^t` of the unfolded flow along the regular orbit `(q, v)`, from time
`0` to time `t`: the tangent map of the word that the orbit follows. -/
def IsTangent (q v : ℝ → Conf ι ν) (t : ℝ)
    (A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)) : Prop :=
  ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows (q 0) (v 0) s l ∧ totalTime s l = t ∧
    A = tangentMap (q 0) (v 0) s l
/-- `(p, u)` belongs to the stable graph of the regular forward half-orbit `(q, v)`: `u` is the
limit, as the horizon `T` tends to infinity, of the velocity variations `u'` for which the velocity
component of `D S^T (p, u')` vanishes (the backward flat terminal graphs). -/
def StableVec (q v : ℝ → Conf ι ν) (p u : Conf ι ν) : Prop :=
  p ∈ M.velSpace ∧ u ∈ M.velSpace ∧ ∀ ε > 0, ∃ T₀ : ℝ, ∀ T > T₀, ∀ A, M.IsTangent q v T A →
    ∀ u' ∈ M.velSpace, (A (p, u')).2 = 0 → M.massNorm (u - u') < ε
/-- The ambient space of the unfolded phase space. -/
abbrev UPhase : Type _ := M.UReduced × M.velSpace
/-- The Borel sets of the unfolded reduced torus. -/
instance : MeasurableSpace M.UReduced := borel _
instance : BorelSpace M.UReduced := ⟨rfl⟩
/-- Volume on `Q̃` times the uniform measure on the velocity sphere, not yet normalized. -/
noncomputable def uliouville₀ : Measure M.UPhase :=
  ((Measure.addHaar : Measure M.UReduced).restrict M.uconfSpace).prod M.sphereMeasure
/-- The normalized Liouville measure of the unfolded system. -/
noncomputable def uliouville : Measure M.UPhase := (M.uliouville₀ univ)⁻¹ • M.uliouville₀
/-- The unfolded billiard flow, defined modulo null sets. -/
structure IsUBilliardFlow (S : ℝ → M.UPhase → M.UPhase) : Prop where
  measurable : Measurable fun x : ℝ × M.UPhase => S x.1 x.2
  trajectory : ∀ᵐ x ∂M.uliouville, S 0 x = x ∧ ∃ q v : ℝ → Conf ι ν,
    M.IsURegularTrajectoryOn univ q v ∧ ∀ t, M.uproj (q t) = (S t x).1 ∧ v t = (S t x).2.1
/-- The regular orbit `(q, v)` is sufficient on `[a, b]`: at both ends no contact is active, and the
neutral space of the collisions between them is spanned by the velocity. -/
def SufficientOn (q v : ℝ → Conf ι ν) (a b : ℝ) : Prop :=
  a < b ∧ M.IsFree q a ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows (q a) (v a) s l ∧
    totalTime s l = b - a ∧ Word.neutral (wordOf (q a) (v a) s l) (v a) = Submodule.span ℝ {v a}
/-- `(q, v)` is the forward orbit of the state `x`, which may be an outgoing singular state: it
flies freely for a short time and is regular at all positive times. -/
def IsForwardOrbit (q v : ℝ → Conf ι ν) (x : Conf ι ν × Conf ι ν) : Prop :=
  (q 0, v 0) = x ∧ (∃ ε > 0, ∀ u ∈ Ico 0 ε, v u = v 0 ∧ q u = q 0 + u • v 0) ∧
    M.IsURegularTrajectoryOn (Ioi 0) q v
/-- `(q, v)` is the backward orbit of the state `x`, which may be an incoming singular state. -/
def IsBackwardOrbit (q v : ℝ → Conf ι ν) (x : Conf ι ν × Conf ι ν) : Prop :=
  (q 0, v 0) = x ∧ (∃ ε > 0, ∀ u ∈ Ioc (-ε) 0, v u = v 0 ∧ q u = q 0 + u • v 0) ∧
    M.IsURegularTrajectoryOn (Iio 0) q v
/-- The state has a regular and sufficient forward orbit. -/
def ForwardSufficient (x : Conf ι ν × Conf ι ν) : Prop :=
  ∃ q v, M.IsForwardOrbit q v x ∧ ∃ a b, 0 < a ∧ M.SufficientOn q v a b
/-- The state has a regular and sufficient backward orbit. -/
def BackwardSufficient (x : Conf ι ν × Conf ι ν) : Prop :=
  ∃ q v, M.IsBackwardOrbit q v x ∧ ∃ a b, b < 0 ∧ M.SufficientOn q v a b
/-- The section of simple outgoing singular states of energy `1/2` in `𝒵`, in lifted coordinates. -/
def outgoingSection : Set (Conf ι ν × Conf ι ν) :=
  {x | x.2 ∈ M.velSpace ∧ M.kinetic x.2 = 1 / 2 ∧ M.SimpleSingular x.1 x.2}
/-- The section of simple incoming singular states. -/
def incomingSection : Set (Conf ι ν × Conf ι ν) := {x | (x.1, -x.2) ∈ M.outgoingSection}
/-- Null sets of the singular sections: the sections are smooth of codimension two in the space of
lifted states of energy `1/2`, and null means Hausdorff measure zero in that dimension. -/
def SectionNull (A : Set (Conf ι ν × Conf ι ν)) : Prop :=
  μH[(Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3] A = 0
/-- The Chernov-Sinai Ansatz in both directions: almost every simple outgoing singular state has a
regular and sufficient forward orbit, almost every simple incoming one a regular and sufficient
backward orbit. -/
def Ansatz : Prop :=
  M.SectionNull {x ∈ M.outgoingSection | ¬ M.ForwardSufficient x} ∧
    M.SectionNull {x ∈ M.incomingSection | ¬ M.BackwardSufficient x}
/-- The time `t` is a collision time of the orbit. -/
def IsHit (q : ℝ → Conf ι ν) (t : ℝ) : Prop := ∃ e n, M.UActive (q t) e n
/-- The uniform collision bound: among any `N₀` consecutive collisions of a regular orbit segment of
energy `1/2` two consecutive ones are separated in time by at least `ε₀`. -/
def CollisionBound (N₀ : ℕ) (ε₀ : ℝ) : Prop :=
  ∀ (q v : ℝ → Conf ι ν) (a b : ℝ), M.IsURegularTrajectoryOn (Icc a b) q v → v a ∈ M.velSpace →
    M.kinetic (v a) = 1 / 2 → ∀ τ : ℕ → ℝ, (∀ i < N₀, τ i ∈ Icc a b ∧ M.IsHit q (τ i)) →
    (∀ i, i + 1 < N₀ → τ i < τ (i + 1) ∧ ∀ t ∈ Ioo (τ i) (τ (i + 1)), ¬ M.IsHit q t) →
    ∃ i, i + 1 < N₀ ∧ ε₀ ≤ τ (i + 1) - τ i

/-! ## Two-sided slimness, walls and local ergodicity -/
/-- The orbit `(q, v)` has box-rich blocks arbitrarily late. -/
def RichForward (q v : ℝ → Conf ι ν) : Prop :=
  ∀ a : ℝ, ∃ b > a, M.BoxRich (M.symbolsOn (Ioc a b) q v)
/-- The orbit `(q, v)` has box-rich blocks arbitrarily far in the past. -/
def RichBackward (q v : ℝ → Conf ι ν) : Prop :=
  ∀ b : ℝ, ∃ a < b, M.BoxRich (M.symbolsOn (Ioc a b) q v)
/-- Lifted states: arbitrary lifted positions, and velocities in `𝒵`. -/
abbrev LState : Type _ := Conf ι ν × M.velSpace
/-- The lifted states with nonzero velocity and position in the interior. -/
def interiorStates : Set M.LState := {x | M.UStrict x.1 ∧ x.2 ≠ 0}
/-- The point of the unfolded phase space of energy `1/2` under a lifted state with `v ≠ 0`. -/
noncomputable def toPhase (x : M.LState) : M.UPhase := (M.uproj x.1, M.toUnitSpeed x.2)
/-- A closed set of topological codimension at least two: it has empty interior and does not
disconnect any connected open set. -/
def IsCodimTwo {X : Type*} [TopologicalSpace X] (A : Set X) : Prop :=
  IsClosed A ∧ interior A = ∅ ∧ ∀ G, IsOpen G → IsPreconnected G → IsPreconnected (G \ A)
variable {M}
/-- Measurable sets that are invariant, modulo null sets, under a flow of the unfolded system. -/
def IsInvariant (T : ℝ → M.UPhase → M.UPhase) (E : Set M.UPhase) : Prop :=
  MeasurableSet E ∧ ∀ t, T t ⁻¹' E =ᵐ[M.uliouville] E
/-- The set `O` of lifted states belongs, modulo null sets, to a single ergodic component. -/
def OneComponent (T : ℝ → M.UPhase → M.UPhase) (O : Set M.LState) : Prop :=
  ∀ E, IsInvariant T E →
    (Measure.addHaar : Measure M.LState) (O ∩ M.toPhase ⁻¹' E) = 0 ∨
      (Measure.addHaar : Measure M.LState) (O \ M.toPhase ⁻¹' E) = 0
/-- Some open neighbourhood of the state belongs to a single ergodic component. -/
def LocallyErgodic (T : ℝ → M.UPhase → M.UPhase) (x : M.LState) : Prop :=
  ∃ O, IsOpen O ∧ x ∈ O ∧ O ⊆ M.interiorStates ∧ OneComponent T O
/-- The velocities obtained from `V` by reflecting alternately in the contacts `c`, `c'` at `q`. -/
noncomputable def altOut (c c' : M.Contact) (q V : Conf ι ν) : ℕ → Conf ι ν
  | 0 => V
  | m + 1 => (if Even m then c else c').out q (altOut c c' q V m)
variable (M)
/-- `V'` is the outgoing velocity of a branch for the incoming velocity `V` at a simple singular
position `q`: at a tangency the velocity does not change, at a double contact it is reflected
alternately in the two contacts, starting with either, until it points away from both. -/
def IsBranch (q V V' : Conf ι ν) : Prop :=
  M.SimpleSingular q V' ∧ M.SimpleSingular q (-V) ∧
    ((V' = V ∧ ∃ c : M.Contact, c.Only q) ∨
      ∃ (c c' : M.Contact) (m : ℕ), c ≠ c' ∧ ‖c.rel q‖ = 2 * M.radius ∧ ‖c'.rel q‖ = 2 * M.radius ∧
        1 ≤ m ∧ V' = altOut c c' q V m ∧
        ∀ k < m, inner ℝ ((if Even k then c else c').rel q)
          ((if Even k then c else c').e.relVel (altOut c c' q V k)) < 0)
/-- At a double contact at `q` with the incoming velocity `V` both orders of the alternating
reflections end in a simple outgoing velocity, without a tangency on the way. The condition is
empty at positions with fewer than two contacts. -/
def NoInternalTangency (q V : Conf ι ν) : Prop :=
  ∀ c c' : M.Contact, c ≠ c' → ‖c.rel q‖ = 2 * M.radius → ‖c'.rel q‖ = 2 * M.radius →
    ∃ m : ℕ, 1 ≤ m ∧ M.SimpleSingular q (altOut c c' q V m) ∧
      ∀ k < m, inner ℝ ((if Even k then c else c').rel q)
        ((if Even k then c else c').e.relVel (altOut c c' q V k)) < 0
/-- A trajectory with exactly one singularity, a simple one at the time `t₀`; it follows a branch
there. -/
def IsSingularTrajectory (q v : ℝ → Conf ι ν) (t₀ : ℝ) : Prop :=
  M.IsURegularTrajectoryOn (Iio t₀) q v ∧ M.IsURegularTrajectoryOn (Ioi t₀) q v ∧
    ∃ V : Conf ι ν, ∃ ε > (0 : ℝ),
      (∀ u ∈ Ioo (t₀ - ε) t₀, v u = V ∧ q u = q t₀ + (u - t₀) • V) ∧
      (∀ u ∈ Ico t₀ (t₀ + ε), v u = v t₀ ∧ q u = q t₀ + (u - t₀) • v t₀) ∧
      M.IsBranch (q t₀) V (v t₀)
/-- The state has at most one singularity, a simple one: either its trajectory is regular, or it has
a singular trajectory, and then every outgoing branch of a singularity in the future and every
incoming branch of a singularity in the past continues to one, and at a double collision no order of
the two reflections runs into a tangency. -/
def AtMostOneSingularity (x : M.LState) : Prop :=
  (∃ q v, M.IsURegularTrajectoryOn univ q v ∧ (q 0, v 0) = (x.1, x.2.1)) ∨
    ∃ q v t₀, M.IsSingularTrajectory q v t₀ ∧ (q 0, v 0) = (x.1, x.2.1) ∧
      (0 < t₀ → ∀ V V', (∃ ε > (0 : ℝ), ∀ u ∈ Ioo (t₀ - ε) t₀, v u = V) → M.IsBranch (q t₀) V V' →
        ∃ q' v', M.IsSingularTrajectory q' v' t₀ ∧ (q' 0, v' 0) = (x.1, x.2.1) ∧ v' t₀ = V') ∧
      (t₀ < 0 → ∀ V, M.IsBranch (q t₀) V (v t₀) →
        ∃ q' v', M.IsSingularTrajectory q' v' t₀ ∧ (q' 0, v' 0) = (x.1, x.2.1) ∧
          ∃ ε > (0 : ℝ), ∀ u ∈ Ioo (t₀ - ε) t₀, v' u = V) ∧
      (0 < t₀ → ∀ V, (∃ ε > (0 : ℝ), ∀ u ∈ Ioo (t₀ - ε) t₀, v u = V) →
        M.NoInternalTangency (q t₀) V) ∧
      (t₀ < 0 → M.NoInternalTangency (q t₀) (-v t₀))
/-- The class `M^#` with a sufficient segment: a regular trajectory, or one with exactly one simple
singularity, that has infinitely many collisions in both directions of time and is sufficient on
some regular time interval. -/
def IsSufficientOrbit (q v : ℝ → Conf ι ν) : Prop :=
  (M.IsURegularTrajectoryOn univ q v ∨ ∃ t₀, M.IsSingularTrajectory q v t₀) ∧
    (∀ a : ℝ, ∃ t > a, M.IsHit q t) ∧ (∀ a : ℝ, ∃ t < a, M.IsHit q t) ∧
    ∃ a b, M.IsURegularTrajectoryOn (Icc a b) q v ∧ M.SufficientOn q v a b
variable {M}
/-- A smooth hypersurface patch `φ = 0` in the open set `W` of interior states that separates two
different ergodic components. It is locally invariant under the flow, under changes of the speed and
under common translations, which is expressed by its conormal `(z, w)`: both entries lie in `𝒵` and
are orthogonal to the velocity. -/
structure IsWall (T : ℝ → M.UPhase → M.UPhase) (W : Set M.LState) (φ : M.LState → ℝ)
    (n : M.LState → Conf ι ν × Conf ι ν) : Prop where
  isOpen : IsOpen W
  subset : W ⊆ M.interiorStates
  smooth : ContDiffOn ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ W
  nonempty : ∃ x ∈ W, φ x = 0
  conormal : ∀ x ∈ W, φ x = 0 → n x ≠ 0 ∧ (n x).1 ∈ M.velSpace ∧ (n x).2 ∈ M.velSpace ∧
    M.massInner (n x).1 x.2.1 = 0 ∧ M.massInner (n x).2 x.2.1 = 0 ∧
    ∀ ξ : M.LState, fderiv ℝ φ x ξ = M.massInner (n x).1 ξ.1 + M.massInner (n x).2 ξ.2.1
  flow_invariant : ∀ x ∈ W, φ x = 0 → ∀ᶠ t in 𝓝 (0 : ℝ), φ (x.1 + t • x.2.1, x.2) = 0
  separates : ∃ E, IsInvariant T E ∧
    (Measure.addHaar : Measure M.LState) ((W ∩ {x | 0 < φ x}) \ M.toPhase ⁻¹' E) = 0 ∧
    (Measure.addHaar : Measure M.LState) ((W ∩ {x | φ x < 0}) ∩ M.toPhase ⁻¹' E) = 0
  positive_side : OneComponent T (W ∩ {x | 0 < φ x})
  negative_side : OneComponent T (W ∩ {x | φ x < 0})
/-- Local ergodicity at sufficient points with at most one simple singularity: the conclusion of the
local ergodicity theorem for the flow `T`. All branches of the trajectory have to be sufficient. -/
def LocalErgodicity (T : ℝ → M.UPhase → M.UPhase) : Prop :=
  ∀ x ∈ M.interiorStates, M.AtMostOneSingularity x →
    (∀ q v, (q 0, v 0) = (x.1, x.2.1) →
      (M.IsURegularTrajectoryOn univ q v ∨ ∃ t₀, M.IsSingularTrajectory q v t₀) →
      M.IsSufficientOrbit q v) → LocallyErgodic T x
/-- Almost every state has a regular trajectory that is sufficient on some interval of positive
times and on some interval of negative times. -/
def AlmostSureSufficiency (T : ℝ → M.UPhase → M.UPhase) : Prop :=
  ∀ᵐ x ∂M.uliouville, ∃ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn univ q v ∧
    (∀ t, M.uproj (q t) = (T t x).1 ∧ v t = (T t x).2.1) ∧
    (∃ a b, 0 < a ∧ M.SufficientOn q v a b) ∧ ∃ a b, b < 0 ∧ M.SufficientOn q v a b
/-- The conclusion of Theorem 7.3: no wall has `Q(n) ≤ -c₁ < 0` for its unit conormal `n`. -/
def WallExclusion (T : ℝ → M.UPhase → M.UPhase) : Prop :=
  ¬ ∃ (W : Set M.LState) (φ : M.LState → ℝ) (n : M.LState → Conf ι ν × Conf ι ν),
    IsWall T W φ n ∧ ∃ c₁ > (0 : ℝ), ∀ x ∈ W, φ x = 0 → M.massInner (n x).1 (n x).2 ≤
      -c₁ * (M.massInner (n x).1 (n x).1 + M.massInner (n x).2 (n x).2)
/-- Complete hyperbolicity of the unfolded flow: for almost every state every nonzero tangent vector
of the reduced phase space with both components orthogonal to the velocity has a nonzero Lyapunov
exponent along the free times. -/
def UCompletelyHyperbolic (T : ℝ → M.UPhase → M.UPhase) : Prop :=
  ∀ᵐ x ∂M.uliouville, ∃ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn univ q v ∧
    (∀ t, M.uproj (q t) = (T t x).1 ∧ v t = (T t x).2.1) ∧
    ∀ ξ : Conf ι ν × Conf ι ν, ξ.1 ∈ M.velSpace → ξ.2 ∈ M.velSpace →
      M.massInner ξ.1 (v 0) = 0 → M.massInner ξ.2 (v 0) = 0 → ξ ≠ 0 →
      ∃ χ : ℝ, χ ≠ 0 ∧ ∀ ε > (0 : ℝ), ∃ t₁ : ℝ, ∀ t > t₁, ∀ A, M.IsTangent q v t A →
        |t⁻¹ * Real.log ‖A ξ‖ - χ| < ε
end
end Model

/-! ## Semi-barycentric velocities of a cluster -/
section
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)
/-- The mass of a cluster. -/
noncomputable def clusterMass (C : Finset ι) : ℝ := ∑ i ∈ C, M.mass i
/-- The barycentric signed velocity of a cluster `C` along the axis `s`, for vertex signs `τ`. -/
noncomputable def baryVel (C : Finset ι) (τ : Fin ν → ι → ℤˣ) (v : Conf ι ν) (s : Fin ν) : ℝ :=
  (clusterMass M C)⁻¹ * ∑ p ∈ C, M.mass p * (((τ s p : ℤ) : ℝ) * v p s)
end

/-! ## Ergodic, `K` and Bernoulli flows, and published theorems on them -/
section
variable {X : Type*} [MeasurableSpace X]
/-- Ergodicity of a flow: a measurable set that is invariant modulo null sets under every time map
is null or has a null complement. -/
def ErgodicFlow (μ : Measure X) (S : ℝ → X → X) : Prop :=
  ∀ E, MeasurableSet E → (∀ t, S t ⁻¹' E =ᵐ[μ] E) → μ E = 0 ∨ μ Eᶜ = 0
/-- The `K`-property of a flow, modulo null sets: there is a σ-algebra `𝒜` that increases under the
flow, whose images generate all measurable sets, and whose images have a trivial intersection. The
image of `B` under the time-`t` map is written as the preimage under the time-`(-t)` map. -/
def KFlow {X : Type*} [m : MeasurableSpace X] (μ : Measure X) (S : ℝ → X → X) : Prop :=
  ∃ 𝒜 : MeasurableSpace X, 𝒜 ≤ m ∧
    (∀ t ≥ 0, ∀ E, MeasurableSet[𝒜] E → ∃ B, MeasurableSet[𝒜] B ∧ E =ᵐ[μ] S (-t) ⁻¹' B) ∧
    (∀ E, MeasurableSet[m] E → ∃ B, MeasurableSet[⨆ t : ℝ, 𝒜.comap (S t)] B ∧ E =ᵐ[μ] B) ∧
    ∀ E, MeasurableSet[m] E → (∀ t : ℝ, ∃ B, MeasurableSet[𝒜] B ∧ E =ᵐ[μ] S t ⁻¹' B) →
      μ E = 0 ∨ μ Eᶜ = 0
/-- A measure-preserving map is a Bernoulli automorphism if it is isomorphic, modulo null sets, to
the two-sided shift on a product of copies of one probability space. -/
def IsBernoulliAuto (μ : Measure X) (T : X → X) : Prop :=
  ∃ (α : Type) (_ : MeasurableSpace α) (_ : StandardBorelSpace α) (ρ : Measure α)
    (_ : IsProbabilityMeasure ρ) (φ : X → ℤ → α) (ψ : (ℤ → α) → X),
    MeasurePreserving φ μ (Measure.infinitePi fun _ : ℤ => ρ) ∧ Measurable ψ ∧
    (∀ᵐ x ∂μ, ψ (φ x) = x) ∧ (∀ᵐ x ∂μ, φ (T x) = fun n => φ x (n + 1))
/-- A Bernoulli flow: every time map at a nonzero time is a Bernoulli automorphism. -/
def BernoulliFlow (μ : Measure X) (S : ℝ → X → X) : Prop := ∀ t ≠ 0, IsBernoulliAuto μ (S t)
end
/-- The published theorem that a factor of a `K`-flow on a standard probability space is a `K`-flow
(Cornfeld, Fomin, Sinai, Ergodic Theory, Chapter 10). -/
def KFactorTheorem : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure X) (κ : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure κ] (T : ℝ → X → X) (S : ℝ → Y → Y) (π : X → Y),
    (∀ t, MeasurePreserving (T t) μ μ) → (∀ t, MeasurePreserving (S t) κ κ) →
    (Measurable fun x : ℝ × X => T x.1 x.2) → (Measurable fun x : ℝ × Y => S x.1 x.2) →
    (∀ s t, ∀ᵐ x ∂μ, T (s + t) x = T s (T t x)) → (∀ s t, ∀ᵐ y ∂κ, S (s + t) y = S s (S t y)) →
    MeasurePreserving π μ κ → (∀ t, ∀ᵐ x ∂μ, π (T t x) = S t (π x)) → KFlow μ T → KFlow κ S
/-- The published theorem of Ornstein (Factors of Bernoulli shifts are Bernoulli shifts, Adv. Math.
5, 1970): a factor of a Bernoulli automorphism of a standard probability space, itself invertible up
to null sets, is a Bernoulli automorphism. -/
def OrnsteinFactorTheorem : Prop :=
  ∀ (X Y : Type) [MeasurableSpace X] [StandardBorelSpace X] [MeasurableSpace Y]
    [StandardBorelSpace Y] (μ : Measure X) (κ : Measure Y) [IsProbabilityMeasure μ]
    [IsProbabilityMeasure κ] (f : X → X) (g g' : Y → Y) (π : X → Y), MeasurePreserving f μ μ →
    MeasurePreserving g κ κ → Measurable g' → (∀ᵐ y ∂κ, g' (g y) = y) → (∀ᵐ y ∂κ, g (g' y) = y) →
    MeasurePreserving π μ κ → (∀ᵐ x ∂μ, π (f x) = g (π x)) →
    IsBernoulliAuto μ f → IsBernoulliAuto κ g

/-! ## Published theorems on semialgebraic sets and on billiard paths among convex walls -/
/-- Semialgebraic subsets of `ℝ^α`: the sets that are definable with parameters in the field of real
numbers. By the theorem of Tarski and Seidenberg these are the finite Boolean combinations of
polynomial inequalities. -/
def IsSemialgebraic {α : Type} (S : Set (α → ℝ)) : Prop :=
  letI := FirstOrder.Ring.compatibleRingOfRing ℝ
  (univ : Set ℝ).Definable FirstOrder.Language.ring S
/-- The published theorem on semialgebraic sets: a bounded semialgebraic subset of `ℝ^{n+1}` without
interior points is contained in finitely many graphs of Lipschitz functions of `n` variables, each
in suitable linear coordinates (Kurdyka, On a subanalytic stratification satisfying a Whitney
property with exponent 1, 1992), and its frontier `closure S \ S` has a smaller dimension (Bochnak,
Coste, Roy, Real Algebraic Geometry, Proposition 2.8.13). -/
def SemialgebraicGraphs : Prop :=
  ∀ (n : ℕ) (S : Set (Fin (n + 1) → ℝ)), IsSemialgebraic S → Bornology.IsBounded S →
    interior S = ∅ → μH[(n : ℝ)] (closure S \ S) = 0 ∧
      ∃ (m : ℕ) (L : ℝ≥0) (e : Fin m → (Fin (n + 1) → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) × ℝ)
        (g : Fin m → (Fin n → ℝ) → ℝ), (∀ i, LipschitzWith L (g i)) ∧
          ∀ x ∈ S, ∃ i, (e i x).2 = g i (e i x).1

section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {n : ℕ}
/-- A billiard path of unit speed over the times `[a, b]` outside of the walls, with
right-continuous velocity `v`. Around every time there is free flight on both sides. Either no wall
is touched and the velocity does not change, or exactly one wall is touched, the incoming velocity
points strictly into it, and the velocity is reflected in its tangent hyperplane. -/
def IsWallPath (f : Fin n → E → ℝ) (g : Fin n → E → E) (a b : ℝ) (q v : ℝ → E) : Prop :=
  ∀ t ∈ Icc a b, ‖v t‖ = 1 ∧ (∀ k, 0 ≤ f k (q t)) ∧ ∃ vm : E, ∃ ε > (0 : ℝ),
    (∀ u ∈ Ioo (t - ε) t, v u = vm ∧ q u = q t + (u - t) • vm) ∧
    (∀ u ∈ Ico t (t + ε), v u = v t ∧ q u = q t + (u - t) • v t) ∧
    ((v t = vm ∧ ∀ k, f k (q t) ≠ 0) ∨
      ∃ k, (∀ j, f j (q t) = 0 ↔ j = k) ∧ inner ℝ vm (g k (q t)) < 0 ∧
        v t = vm - (2 * inner ℝ vm (g k (q t)) / ‖g k (q t)‖ ^ 2) • g k (q t))
/-- The walls are non-degenerate in `U` with the constant `C`: for every set `I` of walls with a
common point and every admissible `y ∈ U` outside of their intersection, the largest distance from
`y` to a wall of `I` is at least `C` times the distance from `y` to the intersection. -/
def NondegenerateWalls (f : Fin n → E → ℝ) (U : Set E) (C : ℝ) : Prop :=
  ∀ I : Finset (Fin n), (∃ z, ∀ j ∈ I, f j z ≤ 0) → ∀ y ∈ U, (∀ k, 0 ≤ f k y) →
    (∃ j ∈ I, 0 < f j y) → ∃ k ∈ I,
      C * Metric.infDist y {z | ∀ j ∈ I, f j z ≤ 0} ≤ Metric.infDist y {z | f k z ≤ 0}
end
/-- The published local bound for the number of collisions in a non-degenerate semi-dispersing
billiard (Burago, Ferleger, Kononenko, Uniform estimates on the number of collisions in
semi-dispersing billiards, Ann. of Math. 147, 1998, Theorem 2 of the preprint), for finitely many
convex walls in a Euclidean space: when the walls are non-degenerate in a neighbourhood `U` of `x`,
there are a neighbourhood `V` of `x` and a number `P` such that a billiard path has at most `P`
collisions while it stays in `V`. -/
def LocalCollisionTheorem : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (n : ℕ)
    (f : Fin n → E → ℝ) (g : Fin n → E → E), (∀ k, ConvexOn ℝ univ (f k)) →
    (∀ k x, HasGradientAt (f k) (g k x) x) → (∀ k, Continuous (g k)) →
    (∀ k x, f k x = 0 → g k x ≠ 0) → ∀ (U : Set E) (C : ℝ) (x : E), IsOpen U → x ∈ U → 0 < C →
    NondegenerateWalls f U C → ∃ V ∈ 𝓝 x, ∃ P : ℕ, ∀ (a b : ℝ) (q v : ℝ → E),
      IsWallPath f g a b q v → (∀ t ∈ Icc a b, q t ∈ V) →
        ∀ S : Finset ℝ, (∀ t ∈ S, t ∈ Icc a b ∧ ∃ k, f k (q t) = 0) → S.card ≤ P

/-! ## The conclusion of Theorem 4.4, and the published theorems on semi-dispersing billiards -/
namespace Model
variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)
/-- The resonance hyperplanes of the velocities, of the two kinds that the exceptional arrangement
of Section 4 has. The first kind belongs to a partition of the balls into clusters, at least one
with two or more balls, vertex signs on the axes with walls, and integers `n V s`, not all zero,
whose sum over the clusters is zero on each axis without walls: the mass-weighted mean signed
velocities of the clusters, in units of the periods, satisfy the linear equation with these
integers. The second kind belongs to a symbol and integers `n s`, not all zero: the relative
velocity of the pair, in units of the periods, satisfies the equation with these integers. -/
def IsResonance (H : Submodule ℝ (Conf ι ν)) : Prop :=
  (∃ (P : Finset (Finset ι)) (σ : Fin ν → ι → ℤˣ) (n : Finset ι → Fin ν → ℤ),
    ((∀ V ∈ P, V.Nonempty) ∧ (∀ V ∈ P, ∀ V' ∈ P, V ≠ V' → Disjoint V V') ∧
      (∀ i, ∃ V ∈ P, i ∈ V) ∧ ∃ V ∈ P, 2 ≤ V.card) ∧
    (∀ s ∉ M.box, (∀ i, σ s i = 1) ∧ ∑ V ∈ P, n V s = 0) ∧ (∃ V ∈ P, ∃ s, n V s ≠ 0) ∧
    ∀ v, v ∈ H ↔ v ∈ M.velSpace ∧
      ∑ V ∈ P, ∑ s, (n V s : ℝ) * (baryVel M V σ v s / M.period s) = 0) ∨
  ∃ (e : M.Symbol) (n : Fin ν → ℤ), n ≠ 0 ∧
    ∀ v, v ∈ H ↔ v ∈ M.velSpace ∧ ∑ s, (n s : ℝ) * (e.relVel v s / M.period s) = 0
/-- The conclusion of Theorem 4.4, in the unfolded phase space of energy `1/2`: outside finitely
many resonance hyperplanes of velocities and countably many closed null sets of topological
codimension at least two, every interior state has at most one singularity, simple if present, and
every branch is rich in at least one direction. This holds for each lift `q₀` of the position. -/
def TwoSidedSlimness : Prop :=
  ∃ (P : Set (Submodule ℝ (Conf ι ν))) (C : ℕ → Set {y : M.UPhase // M.kinetic y.2.1 = 1 / 2}),
    P.Finite ∧ (∀ H ∈ P, H < M.velSpace ∧ M.IsResonance H) ∧
    (∀ k, IsCodimTwo (C k) ∧ M.uliouville (Subtype.val '' C k) = 0) ∧
    ∀ y, (∀ k, y ∉ C k) → (∀ H ∈ P, y.1.2.1 ∉ H) → ∀ q₀, M.uproj q₀ = y.1.1 → M.UStrict q₀ →
      M.AtMostOneSingularity (q₀, y.1.2) ∧ ∀ q v, (q 0, v 0) = (q₀, y.1.2.1) →
        (M.IsURegularTrajectoryOn univ q v ∨ ∃ t₀, M.IsSingularTrajectory q v t₀) →
        M.RichForward q v ∨ M.RichBackward q v
/-- The published theorem on rich words (Simányi 2002, Corollary 3.24 and Lemma 4.2, for the
cylindric billiard of the unfolded system): there is a number `C` such that a regular segment that
contains `C` consecutive blocks with the orthogonal non-splitting property is sufficient for states
arbitrarily near the given one. (There the exceptional set is a proper closed algebraic subset, and
the bases of the cylinders have at least two dimensions.) -/
def RichWordsTheorem : Prop :=
  2 ≤ ν → ∃ C : ℕ, ∀ (n : ℕ) (cs : Fin n → M.Contact) (x : Conf ι ν × Conf ι ν), FollowsWord cs x →
    x.2 ∈ M.velSpace → x.2 ≠ 0 → (∃ m : ℕ → ℕ, Monotone m ∧ m C ≤ n ∧ ∀ k < C,
      M.HasONSP {e | ∃ i : Fin n, m k ≤ i ∧ (i : ℕ) < m (k + 1) ∧ (cs i).e = e}) →
    ∃ᶠ y in 𝓝 x, neutralDim cs y = 1
/-- The unfolded system is non-degenerate: at every configuration the inward unit normals of the
active contacts are positively independent. -/
def UNondegenerate : Prop :=
  ∀ q : Conf ι ν, M.UAdmissible q → ∀ a : M.Contact →₀ ℝ,
    (∀ c ∈ a.support, ‖c.rel q‖ = 2 * M.radius) → (∀ c, 0 ≤ a c) →
      (a.sum fun c x => x • M.unormal q c.e c.n) = 0 → a = 0
/-- The unfolded system is a non-degenerate semi-dispersing billiard with a uniform collision bound,
and its normalized Liouville measure is a probability measure: the states have positive volume. -/
def UnfoldedBilliard : Prop :=
  2 ≤ ν ∧ 2 ≤ Fintype.card ι ∧ IsProbabilityMeasure M.uliouville ∧ M.UNondegenerate ∧
    ∃ (N₀ : ℕ) (ε₀ : ℝ), 0 < ε₀ ∧ M.CollisionBound N₀ ε₀
/-- The published local ergodicity theorem for semi-dispersing billiards (Sinai and Chernov 1987,
Theorem 5, in the words of Simányi 2009, Section 2; see also Bálint, Chernov, Szász, Tóth 2002), for
the unfolded system, whose scatterers are algebraic: when the Ansatz holds, every sufficient
interior point with at most one simple singularity has a neighbourhood that belongs to one ergodic
component. -/
def LocalErgodicityTheorem : Prop :=
  M.UnfoldedBilliard → M.Ansatz →
    ∀ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T → LocalErgodicity T
/-- The published criterion for hyperbolicity (Simányi and Szász 1999, Lemma 5.9, after Sinai and
Chernov 1987): near a sufficient orbit segment all relevant Lyapunov exponents are nonzero almost
everywhere. It is used when almost every orbit is sufficient. -/
def HyperbolicityTheorem : Prop :=
  M.UnfoldedBilliard →
    ∀ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T → AlmostSureSufficiency T →
      UCompletelyHyperbolic T
/-- The published theorem that the `K`-property of a semi-dispersing billiard flow follows from its
ergodicity (Sinai 1970, in the words of Simányi, arXiv:1512.08272, Remark 3.4). Complete
hyperbolicity is a further hypothesis here. -/
def KPropertyTheorem : Prop :=
  M.UnfoldedBilliard →
    ∀ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T → UCompletelyHyperbolic T →
      ErgodicFlow M.uliouville T → KFlow M.uliouville T
/-- The published theorem that the `K`-property of a semi-dispersing billiard flow on an ergodic
component of positive measure implies its Bernoulli property (Simányi and Szász, Hard ball systems
are completely hyperbolic, Ann. of Math. 149 (1999), page 38, Note 2, attributed there to Chernov
and Haskell 1996 and to Ornstein and Weiss 1998). Here the flow is ergodic, so the component is the
whole phase space, and complete hyperbolicity is a further hypothesis. -/
def BernoulliTheorem : Prop :=
  M.UnfoldedBilliard →
    ∀ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T → UCompletelyHyperbolic T →
      ErgodicFlow M.uliouville T → KFlow M.uliouville T → BernoulliFlow M.uliouville T
end Model
/-- The published theorems for the induction over all systems, which proves two-sided slimness, the
Ansatz, and that the unfolded flow is completely hyperbolic, ergodic and a `K`-flow. -/
structure InductionTheorems : Prop where
  semialgebraic : SemialgebraicGraphs
  collisionBound : LocalCollisionTheorem
  richWords : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν), M.RichWordsTheorem
  localErgodicity : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν),
    M.LocalErgodicityTheorem
  hyperbolicity : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν),
    M.HyperbolicityTheorem
  kProperty : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν), M.KPropertyTheorem
/-- All published theorems that are used: those of the induction, the two theorems on factors for
the descent from the unfolded to the physical flow, and the theorem for the Bernoulli property. -/
structure PublishedTheorems : Prop extends InductionTheorems where
  kFactor : KFactorTheorem
  ornstein : OrnsteinFactorTheorem
  bernoulli : ∀ {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν), M.BernoulliTheorem

/-! ## The compared theorems -/

namespace Model

/-- **Theorem 1.2** (hard balls in rectangular containers), given `PublishedTheorems`, for at least
two balls in dimension at least two under the hypothesis (H). The reduced billiard flow exists, and
each version of it is completely hyperbolic, ergodic, a `K`-flow and Bernoulli. -/
theorem theorem_1_2 (hin : PublishedTheorems) {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ}
    (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) :
    (∃ S : ℝ → M.Phase → M.Phase, M.IsBilliardFlow S) ∧
      ∀ S : ℝ → M.Phase → M.Phase, M.IsBilliardFlow S →
        M.CompletelyHyperbolic S ∧ ErgodicFlow M.liouville S ∧ KFlow M.liouville S ∧
          BernoulliFlow M.liouville S := by
  sorry

/-- **Theorem 1.2 for roomy containers** (Theorem 1.2 with Proposition 1.3), given
`PublishedTheorems`. For at least two balls in dimension at least two, when every side is longer
than `2 N r`, the billiard flow exists, and each version of it is completely hyperbolic, ergodic, a
`K`-flow and Bernoulli. -/
theorem theorem_1_2_roomy (hin : PublishedTheorems) {ι : Type} [Fintype ι] [LinearOrder ι]
    {ν : ℕ} (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hL : ∀ s, 2 * Fintype.card ι * M.radius < M.len s) :
    (∃ S : ℝ → M.Phase → M.Phase, M.IsBilliardFlow S) ∧
      ∀ S : ℝ → M.Phase → M.Phase, M.IsBilliardFlow S →
        M.CompletelyHyperbolic S ∧ ErgodicFlow M.liouville S ∧ KFlow M.liouville S ∧
          BernoulliFlow M.liouville S := by
  sorry

/-- **Theorem 4.4** (two-sided slimness), given `InductionTheorems`, for at least two balls in
dimension at least two under the hypothesis (H). In the unfolded phase space of energy `1/2`,
outside finitely many resonance hyperplanes of velocities, of the kinds that form the arrangement
`𝒫₀` of the paper, and countably many closed null sets of topological codimension at least two,
every interior state has at most one singularity, simple if present, and every branch is box-rich
infinitely often in at least one direction of time. -/
theorem theorem_4_4 (hin : InductionTheorems) {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ}
    (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) :
    M.TwoSidedSlimness := by
  sorry

/-- **Theorem 5.5** (contraction), for at least two balls in dimension at least two under the
hypothesis (H). A regular unfolded forward orbit starts at a free time with a velocity in `𝒵` of
energy `1/2`, and box-rich blocks occur arbitrarily late. Then for every `L > 0` some nonzero stable
vector orthogonal to the velocity has at some positive free time a combined mass norm that is less
than `1 / L` times its initial one. -/
theorem theorem_5_5 {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν) (hν : 2 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) {q v : ℝ → Conf ι ν}
    (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (h0 : M.IsFree q 0) (hZ : v 0 ∈ M.velSpace)
    (hE : M.kinetic (v 0) = 1 / 2)
    (hrich : ∀ T : ℝ, ∃ a b, T ≤ a ∧ a ≤ b ∧ M.BoxRich (M.symbolsOn (Ioc a b) q v)) {L : ℝ}
    (hL : 0 < L) :
    ∃ t > 0, M.IsFree q t ∧ ∃ A, M.IsTangent q v t A ∧ ∃ p u, M.StableVec q v p u ∧
      M.massInner p (v 0) = 0 ∧ M.massInner u (v 0) = 0 ∧ (p, u) ≠ 0 ∧
      √(M.massInner (A (p, u)).1 (A (p, u)).1 + M.massInner (A (p, u)).2 (A (p, u)).2) <
        L⁻¹ * √(M.massInner p p + M.massInner u u) := by
  sorry

/-- **Proposition 6.10** (non-coincidence). Let the states of the open set `U` with velocity in `𝒵`
and energy `1/2` be connected and follow one fixed list `cs` of contacts. A past singular flow-out
consists of the states in the first free flight after a simple singularity with a given set `a` of
active contacts. No nonempty relatively open part of one flow-out is contained in the set where the
neutral dimension of these contacts exceeds its minimum on this chart. -/
theorem proposition_6_10 {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν) {n : ℕ}
    (cs : Fin n → M.Contact) {U : Set (Conf ι ν × Conf ι ν)} (hU : IsOpen U)
    (hUc : IsPreconnected (U ∩ {x | x.2 ∈ M.velSpace ∧ M.kinetic x.2 = 1 / 2}))
    (hf : ∀ x ∈ U, x.2 ∈ M.velSpace → M.kinetic x.2 = 1 / 2 → FollowsWord cs x)
    {G : Set (Conf ι ν × Conf ι ν)} (hG : IsOpen G) (hGU : G ⊆ U) {a : Set M.Contact}
    (hne : ∃ x ∈ G, x.2 ∈ M.velSpace ∧ M.kinetic x.2 = 1 / 2 ∧ M.PastSingularAt a x) :
    ¬ ∀ x ∈ G, x.2 ∈ M.velSpace → M.kinetic x.2 = 1 / 2 → M.PastSingularAt a x →
      ∃ y ∈ U, y.2 ∈ M.velSpace ∧ M.kinetic y.2 = 1 / 2 ∧ neutralDim cs y < neutralDim cs x := by
  sorry

/-- **Theorem 6.16** (forward sufficiency, the Ansatz), given `InductionTheorems`, for at least two
balls in dimension at least two under the hypothesis (H). Almost every simple outgoing singular
state has a regular and sufficient forward orbit, and almost every simple incoming one a backward
one. -/
theorem theorem_6_16 (hin : InductionTheorems) {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ}
    (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) : M.Ansatz := by
  sorry

/-- **Theorem 7.3** (exclusion of a separating wall), given `SemialgebraicGraphs`, for at least two
balls in dimension at least two under the hypothesis (H). Let the unfolded flow have the uniform
collision bound, the Ansatz, and local ergodicity at sufficient points with at most one simple
singularity. Then no smooth locally invariant hypersurface patch whose unit conormal `n` has `Q(n) ≤
-c₁ < 0` separates two different ergodic components. -/
theorem theorem_7_3 {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν) (hν : 2 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) (hin : SemialgebraicGraphs) (hA : M.Ansatz)
    {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hloc : LocalErgodicity T) :
    WallExclusion T := by
  sorry

/-- **Theorem 7.5** (the induction step, carried out), given `PublishedTheorems`, for at least two
balls in dimension at least two under the hypothesis (H). The unfolded flow exists, each version of
it is completely hyperbolic, ergodic, a `K`-flow and Bernoulli, and each version of the physical
flow, which exists by Theorem 1.2, has the same properties. -/
theorem theorem_7_5 (hin : PublishedTheorems) {ι : Type} [Fintype ι] [LinearOrder ι] {ν : ℕ}
    (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) :
    (∃ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T) ∧
    (∀ T : ℝ → M.UPhase → M.UPhase, M.IsUBilliardFlow T →
      UCompletelyHyperbolic T ∧ ErgodicFlow M.uliouville T ∧ KFlow M.uliouville T ∧
        BernoulliFlow M.uliouville T) ∧
    ∀ S : ℝ → M.Phase → M.Phase, M.IsBilliardFlow S →
      M.CompletelyHyperbolic S ∧ ErgodicFlow M.liouville S ∧ KFlow M.liouville S ∧
        BernoulliFlow M.liouville S := by
  sorry

end Model

end HardBallsBox
