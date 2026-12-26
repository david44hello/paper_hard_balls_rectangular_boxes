-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.LeafDefs

/-!
# The finest type of a non-rich tail: definitions

A tail that is not rich splits into clusters of balls. Inside a cluster the parities are balanced on
some axes, or a pair of equal balls uses one antipodal pair of parities. Each cluster is, after a
change of signs, an orbit of a smaller system, and an antipodal pair gives two of them.
-/

@[expose] public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

section Maps

variable {ι : Type*} {ν : ℕ}

/-- The restriction to the balls of `V`, with a change of the signs on the axes in `S`. -/
noncomputable def clusterMap (V : Finset ι) (S : Finset (Fin ν)) (σ : Fin ν → ι → ℤˣ) :
    Conf ι ν →ₗ[ℝ] Conf V ν where
  toFun q := fun i => WithLp.toLp 2 fun s => if s ∈ S then ((σ s i : ℤ) : ℝ) * q i s else q i s
  map_add' a b := by
    ext i s
    by_cases hs : s ∈ S <;> simp [hs, mul_add]
  map_smul' k a := by
    ext i s
    by_cases hs : s ∈ S
    · simp [hs]; ring
    · simp [hs]

/-- For a pair `V` of balls `i < j`: half of the relative vector `q_i - ε q_j`, as a configuration of the
two balls with the centre of mass at the origin. -/
noncomputable def halfMap [LinearOrder ι] (V : Finset ι) (hV : V.Nonempty) (ε : Fin ν → ℤˣ) :
    Conf ι ν →ₗ[ℝ] Conf V ν where
  toFun q := fun l => WithLp.toLp 2 fun s => (if (l : ι) = V.min' hV then (1 : ℝ) else -1) *
    ((q (V.min' hV) s - ((ε s : ℤ) : ℝ) * q (V.max' hV) s) / 2)
  map_add' a b := by
    ext l s
    by_cases h : (l : ι) = V.min' hV <;> simp [h] <;> ring
  map_smul' k a := by
    ext l s
    by_cases h : (l : ι) = V.min' hV <;> simp [h] <;> ring

end Maps

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ}

/-- A type of tails: a partition of the balls into clusters, balanced axes with signs for each cluster, and
the clusters that are antipodal pairs, with their parities. -/
structure TailMode (M : Model ι ν) where
  /-- the clusters -/
  parts : Finset (Finset ι)
  /-- the balanced axes of a cluster -/
  bal : Finset ι → Finset (Fin ν)
  /-- the signs -/
  sign : Fin ν → ι → ℤˣ
  /-- the antipodal pairs -/
  anti : Finset (Finset ι)
  /-- one of the two parities of an antipodal pair -/
  par : Finset ι → Fin ν → ℤˣ
  nonempty : ∀ V ∈ parts, V.Nonempty
  disjoint : ∀ V ∈ parts, ∀ V' ∈ parts, V ≠ V' → Disjoint V V'
  cover : ∀ i, ∃ V ∈ parts, i ∈ V
  bal_sub : ∀ V, bal V ⊆ M.box
  anti_sub : anti ⊆ parts
  anti_pair : ∀ V ∈ anti, V.card = 2 ∧ M.box = Finset.univ ∧ bal V = ∅ ∧
    ∀ i ∈ V, ∀ j ∈ V, M.mass i = M.mass j

namespace TailMode

variable {M : Model ι ν} (m : TailMode M)

/-- The symbols of the tails of this type. -/
def symbols : Set M.Symbol :=
  {e | ∃ V ∈ m.parts, e.i ∈ V ∧ e.j ∈ V ∧ (∀ s ∈ m.bal V, e.ε s = m.sign s e.i * m.sign s e.j) ∧
    (V ∈ m.anti → e.ε = m.par V ∨ e.ε = -m.par V)}

/-- The type is neither the one of the free rays nor the one of the rich tails. -/
def Proper : Prop :=
  (∃ V ∈ m.parts, 2 ≤ V.card) ∧
    (2 ≤ m.parts.card ∨ (∃ V ∈ m.parts, 2 ≤ V.card ∧ (m.bal V).Nonempty) ∨ m.anti.Nonempty)

/-- The smaller system of a cluster. -/
def small (V : Finset ι) : Model V ν := M.sub V (m.bal V) (m.bal_sub V)

/-- The system of each of the two halves of an antipodal pair: two balls on a torus. -/
def torus (_ : TailMode M) (V : Finset ι) : Model V ν := M.sub V M.box subset_rfl

/-- The part of a vector in the smaller system of a cluster. -/
noncomputable def proj (V : Finset ι) : Conf ι ν →ₗ[ℝ] Conf V ν := clusterMap V (m.bal V) m.sign

/-- The two halves of a vector for an antipodal pair, for `b = 1` and `b = -1`. -/
noncomputable def half (V : Finset ι) (hV : V.Nonempty) (b : ℤˣ) : Conf ι ν →ₗ[ℝ] Conf V ν :=
  halfMap V hV (b • m.par V)

/-- The flat vectors at the velocity `v`: in each cluster of at least two balls multiples of the velocity
up to common translations, in both halves of an antipodal pair separately. The vectors of single
balls are free. -/
noncomputable def flat (v : Conf ι ν) : Submodule ℝ (Conf ι ν) :=
  (⨅ V ∈ m.parts, ⨅ _ : 2 ≤ V.card ∧ V ∉ m.anti,
      ((m.small V).flatSpace (m.proj V v)).comap (m.proj V)) ⊓
    ⨅ V ∈ m.anti, ⨅ hV : V.Nonempty, ⨅ b : ℤˣ,
      ((m.torus V).flatSpace (m.half V hV b v)).comap (m.half V hV b)

/-- In every cluster the state has a sufficient window in the smaller system, in both halves of an
antipodal pair, too. -/
def HasWindows (x : Conf ι ν × Conf ι ν) : Prop :=
  (∀ V ∈ m.parts, 2 ≤ V.card → V ∉ m.anti → (m.small V).HasWindow (m.proj V x.1, m.proj V x.2)) ∧
    ∀ V ∈ m.anti, ∀ (hV : V.Nonempty) (b : ℤˣ),
      (m.torus V).HasWindow (m.half V hV b x.1, m.half V hV b x.2)

/-- The orbits of the smaller systems of all clusters are regular up to the time `T`. -/
def RegularTo (T : ℝ) (x : Conf ι ν × Conf ι ν) : Prop :=
  (∀ V ∈ m.parts, V ∉ m.anti → (m.proj V x.1, m.proj V x.2) ∈ (m.small V).regularTo T) ∧
    ∀ V ∈ m.anti, ∀ (hV : V.Nonempty) (b : ℤˣ),
      (m.half V hV b x.1, m.half V hV b x.2) ∈ (m.torus V).regularTo T

/-- `Q` is the position at the time `T` that belongs to the orbits of the smaller systems. -/
def EndsAt (T : ℝ) (x : Conf ι ν × Conf ι ν) (Q : Conf ι ν) : Prop :=
  (∀ V ∈ m.parts, V ∉ m.anti →
      m.proj V Q = m.proj V x.1 + (twoPoint (m.small V) T (m.proj V x.1, m.proj V x.2)).2) ∧
    ∀ V ∈ m.anti, ∀ (hV : V.Nonempty) (b : ℤˣ),
      m.half V hV b Q =
        m.half V hV b x.1 + (twoPoint (m.torus V) T (m.half V hV b x.1, m.half V hV b x.2)).2

/-- At some time after `T₀` the orbits of the smaller systems, all regular up to then, lead to a position at
which two balls of the given system overlap. -/
def Violates (T₀ : ℝ) (x : Conf ι ν × Conf ι ν) : Prop :=
  ∃ T ≥ T₀, m.RegularTo T x ∧ ∃ Q, m.EndsAt T x Q ∧ ∃ c : M.Contact, ‖c.rel Q‖ < 2 * M.radius

/-- The tail of the orbit after the time `a` has exactly this type: its symbols belong to the type, and in
every cluster it is rich in the smaller system. Both parities of an antipodal pair recur. -/
def Exact (q v : ℝ → Conf ι ν) (a : ℝ) : Prop :=
  M.symbolsOn (Ioi a) q v ⊆ m.symbols ∧
    (∀ V ∈ m.parts, 2 ≤ V.card → V ∉ m.anti →
      (m.small V).RichForward (fun t => m.proj V (q t)) (fun t => m.proj V (v t))) ∧
    ∀ V ∈ m.anti, ∀ b : ℤˣ, ∀ a' : ℝ, ∃ e ∈ M.symbolsOn (Ioi a') q v, e.i ∈ V ∧ e.ε = b • m.par V

end TailMode

/-- The closed set of the states that are limits, for every time `j`, of states with a regular orbit up to
the time `j` that uses only symbols of `P`. -/
def tailClosure (M : Model ι ν) (P : Set M.Symbol) : Set (Conf ι ν × Conf ι ν) :=
  {x | ∀ j : ℕ, x ∈ closure {y : Conf ι ν × Conf ι ν | M.UStrict y.1 ∧
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows y.1 y.2 s l ∧ (j : ℝ) ≤ totalTime s l ∧
      ∀ a ∈ l, a.1.e ∈ P}}

/-- The words that the state follows have locally constant neutral dimensions. -/
def GenericRanks (M : Model ι ν) (x : Conf ι ν × Conf ι ν) : Prop :=
  ∀ (n : ℕ) (cs : Fin n → M.Contact), FollowsWord cs x →
    ∀ᶠ y in 𝓝 x, neutralDim cs x ≤ neutralDim cs y

end Model

end HardBallsBox
