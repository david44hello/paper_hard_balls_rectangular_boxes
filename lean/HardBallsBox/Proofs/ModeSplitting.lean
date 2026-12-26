-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Top
public import HardBallsBox.ModeDefs
public import HardBallsBox.Proofs.Mass

/-!
# The splitting of the mass inner product along a type of tails

The mass inner product of two vectors is the sum of the mass inner products of their parts in the
clusters, in both halves for an antipodal pair, and the parts can be prescribed independently.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem mspl_proj_apply (m : TailMode M) (V : Finset ι) (u : Conf ι ν) (i : V) (s : Fin ν) :
    m.proj V u i s = if s ∈ m.bal V then ((m.sign s i : ℤ) : ℝ) * u i s else u i s := rfl

theorem mspl_half_apply (m : TailMode M) (V : Finset ι) (hV : V.Nonempty) (b : ℤˣ) (u : Conf ι ν)
    (l : V) (s : Fin ν) :
    m.half V hV b u l s = (if (l : ι) = V.min' hV then (1 : ℝ) else -1) *
      ((u (V.min' hV) s - ((((b • m.par V) s : ℤˣ) : ℤ) : ℝ) * u (V.max' hV) s) / 2) := rfl

theorem mspl_unit_sq (e : ℤˣ) : ((e : ℤ) : ℝ) * ((e : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or e with h | h <;> simp [h]

theorem mspl_inner (a b : EuclideanSpace ℝ (Fin ν)) : inner ℝ a b = ∑ s, a s * b s := by
  simp [PiLp.inner_apply, mul_comm]

/-- The inner product of the part of a cluster. -/
theorem mspl_small (m : TailMode M) (V : Finset ι) (u w : Conf ι ν) :
    (m.small V).massInner (m.proj V u) (m.proj V w) = ∑ i ∈ V, M.mass i * inner ℝ (u i) (w i) := by
  rw [← Finset.sum_coe_sort V]
  unfold massInner
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : (m.small V).mass i = M.mass i := rfl
  rw [h1, mspl_inner, mspl_inner]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [mspl_proj_apply, mspl_proj_apply]
  split_ifs
  · linear_combination (u i s * w i s) * mspl_unit_sq (m.sign s i)
  · rfl

/-- The two balls of an antipodal pair. -/
theorem mspl_pair {V : Finset ι} (hV : V.Nonempty) (h2 : V.card = 2) :
    V.min' hV ≠ V.max' hV ∧ ∀ f : ι → ℝ, ∑ i ∈ V, f i = f (V.min' hV) + f (V.max' hV) := by
  have hlt : V.min' hV < V.max' hV := Finset.min'_lt_max'_of_card V (by omega)
  refine ⟨hlt.ne, fun f => ?_⟩
  have hsub : {V.min' hV, V.max' hV} ⊆ V := by
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact V.min'_mem hV
    · rw [Finset.mem_singleton.1 hi]; exact V.max'_mem hV
  have heq : {V.min' hV, V.max' hV} = V := Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_pair hlt.ne, h2])
  calc ∑ i ∈ V, f i = ∑ i ∈ {V.min' hV, V.max' hV}, f i := by rw [heq]
    _ = _ := Finset.sum_pair hlt.ne

/-- The inner products of the two halves of an antipodal pair. -/
theorem mspl_anti (m : TailMode M) {V : Finset ι} (hV : V.Nonempty) (h2 : V.card = 2)
    (hm : ∀ i ∈ V, ∀ j ∈ V, M.mass i = M.mass j) (u w : Conf ι ν) :
    ∑ b : ℤˣ, (m.torus V).massInner (m.half V hV b u) (m.half V hV b w)
      = ∑ i ∈ V, M.mass i * inner ℝ (u i) (w i) := by
  obtain ⟨hne, hsum⟩ := mspl_pair hV h2
  have hmass : M.mass (V.max' hV) = M.mass (V.min' hV) := hm _ (V.max'_mem hV) _ (V.min'_mem hV)
  have hhalf : ∀ b : ℤˣ, (m.torus V).massInner (m.half V hV b u) (m.half V hV b w)
      = 2 * M.mass (V.min' hV) * ∑ s, ((u (V.min' hV) s - ((((b • m.par V) s : ℤˣ) : ℤ) : ℝ) *
          u (V.max' hV) s) / 2) * ((w (V.min' hV) s - ((((b • m.par V) s : ℤˣ) : ℤ) : ℝ) *
          w (V.max' hV) s) / 2) := by
    intro b
    set c : ℝ := ∑ s, ((u (V.min' hV) s - ((((b • m.par V) s : ℤˣ) : ℤ) : ℝ) *
          u (V.max' hV) s) / 2) * ((w (V.min' hV) s - ((((b • m.par V) s : ℤˣ) : ℤ) : ℝ) *
          w (V.max' hV) s) / 2) with hc
    have h3 : (m.torus V).massInner (m.half V hV b u) (m.half V hV b w)
        = ∑ i ∈ V, M.mass i * c := by
      rw [← Finset.sum_coe_sort V]
      unfold massInner
      refine Finset.sum_congr rfl fun i _ => ?_
      have h1 : (m.torus V).mass i = M.mass i := rfl
      rw [h1, mspl_inner, hc]
      congr 1
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [mspl_half_apply, mspl_half_apply]
      split_ifs <;> ring
    rw [h3, hsum, hmass]
    ring
  have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
  rw [huniv, Finset.sum_pair (by decide), hhalf, hhalf, hsum, hmass, mspl_inner, mspl_inner,
    ← mul_add, ← mul_add, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib, mul_comm (2 : ℝ),
    mul_assoc, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ((((1 : ℤˣ) • m.par V) s : ℤˣ) : ℤ) = ((m.par V s : ℤˣ) : ℤ) := by simp
  have h2 : ((((-1 : ℤˣ) • m.par V) s : ℤˣ) : ℤ) = -((m.par V s : ℤˣ) : ℤ) := by simp
  rw [h1, h2]
  push_cast
  linear_combination (u (V.max' hV) s * w (V.max' hV) s) * mspl_unit_sq (m.par V s)

/-- The part of a vector in a cluster depends only on the balls of the cluster. -/
theorem mspl_proj_congr (m : TailMode M) {V : Finset ι} {u w : Conf ι ν} (h : ∀ i ∈ V, u i = w i) :
    m.proj V u = m.proj V w := by
  ext i s
  rw [mspl_proj_apply, mspl_proj_apply, h i i.2]

theorem mspl_half_congr (m : TailMode M) {V : Finset ι} (hV : V.Nonempty) (b : ℤˣ)
    {u w : Conf ι ν} (h : ∀ i ∈ V, u i = w i) : m.half V hV b u = m.half V hV b w := by
  ext l s
  rw [mspl_half_apply, mspl_half_apply, h _ (V.min'_mem hV), h _ (V.max'_mem hV)]

/-- The part in one cluster can be prescribed. -/
theorem mspl_local (m : TailMode M) (V : Finset ι) (z : Conf V ν) :
    ∃ a : Conf ι ν, m.proj V a = z := by
  refine ⟨fun i => WithLp.toLp 2 fun s => if h : i ∈ V then
    (if s ∈ m.bal V then ((m.sign s i : ℤ) : ℝ) * z ⟨i, h⟩ s else z ⟨i, h⟩ s) else 0, ?_⟩
  ext i s
  rw [mspl_proj_apply]
  simp only [i.2, dite_true]
  split_ifs
  · linear_combination (z i s) * mspl_unit_sq (m.sign s i)
  · rfl

/-- Both halves of an antipodal pair can be prescribed. -/
theorem mspl_local_anti (m : TailMode M) {V : Finset ι} (hV : V.Nonempty) (h2 : V.card = 2)
    (y : ℤˣ → Conf V ν) (hy : ∀ b, y b ∈ LinearMap.range (m.half V hV b)) :
    ∃ a : Conf ι ν, ∀ b, m.half V hV b a = y b := by
  obtain ⟨hne, -⟩ := mspl_pair hV h2
  choose p hp using hy
  refine ⟨fun i => WithLp.toLp 2 fun s =>
    if i = V.min' hV then
      ((p 1 (V.min' hV) s - ((m.par V s : ℤ) : ℝ) * p 1 (V.max' hV) s) +
        (p (-1) (V.min' hV) s + ((m.par V s : ℤ) : ℝ) * p (-1) (V.max' hV) s)) / 2
    else ((m.par V s : ℤ) : ℝ) *
      ((p (-1) (V.min' hV) s + ((m.par V s : ℤ) : ℝ) * p (-1) (V.max' hV) s) -
        (p 1 (V.min' hV) s - ((m.par V s : ℤ) : ℝ) * p 1 (V.max' hV) s)) / 2, fun b => ?_⟩
  rw [← hp b]
  ext l s
  rw [mspl_half_apply, mspl_half_apply]
  congr 2
  simp only [if_neg hne.symm, if_true]
  have hsq := mspl_unit_sq (m.par V s)
  rcases Int.units_eq_one_or b with rfl | rfl
  · simp only [one_smul]
    linear_combination (((p 1 (V.min' hV) s - ((m.par V s : ℤ) : ℝ) * p 1 (V.max' hV) s) -
      (p (-1) (V.min' hV) s + ((m.par V s : ℤ) : ℝ) * p (-1) (V.max' hV) s)) / 2) * hsq
  · have h2 : ((((-1 : ℤˣ) • m.par V) s : ℤˣ) : ℤ) = -((m.par V s : ℤˣ) : ℤ) := by simp
    rw [h2]
    push_cast
    linear_combination (((p (-1) (V.min' hV) s + ((m.par V s : ℤ) : ℝ) * p (-1) (V.max' hV) s) -
      (p 1 (V.min' hV) s - ((m.par V s : ℤ) : ℝ) * p 1 (V.max' hV) s)) / 2) * hsq

/-- The parts of a vector in the clusters, in both halves for the antipodal pairs, determine it, the mass
inner product is the sum of those of the parts, and the parts are independent. -/
theorem mode_splitting (m : TailMode M) (hne : ∀ V ∈ m.anti, V.Nonempty) :
    (∀ u w : Conf ι ν, M.massInner u w =
      ∑ V ∈ m.parts \ m.anti, (m.small V).massInner (m.proj V u) (m.proj V w) +
        ∑ V ∈ m.anti.attach, ∑ b : ℤˣ, (m.torus V.1).massInner (m.half V.1 (hne V.1 V.2) b u)
          (m.half V.1 (hne V.1 V.2) b w)) ∧
      ∀ (z : ∀ V : Finset ι, Conf V ν) (y : ∀ V : Finset ι, ℤˣ → Conf V ν),
        (∀ V ∈ m.anti, ∀ hV : V.Nonempty, ∀ b, y V b ∈ LinearMap.range (m.half V hV b)) →
        ∃ u : Conf ι ν, (∀ V ∈ m.parts, V ∉ m.anti → m.proj V u = z V) ∧
          ∀ V ∈ m.anti, ∀ (hV : V.Nonempty) (b : ℤˣ), m.half V hV b u = y V b := by
  constructor
  · intro u w
    have h1 : ∑ V ∈ m.anti.attach, ∑ b : ℤˣ, (m.torus V.1).massInner
        (m.half V.1 (hne V.1 V.2) b u) (m.half V.1 (hne V.1 V.2) b w)
          = ∑ V ∈ m.anti, ∑ i ∈ V, M.mass i * inner ℝ (u i) (w i) := by
      rw [← Finset.sum_attach m.anti]
      exact Finset.sum_congr rfl fun V _ => mspl_anti m (hne V.1 V.2) (m.anti_pair V.1 V.2).1
        (m.anti_pair V.1 V.2).2.2.2 u w
    have h2 : ∑ V ∈ m.parts \ m.anti, (m.small V).massInner (m.proj V u) (m.proj V w)
        = ∑ V ∈ m.parts \ m.anti, ∑ i ∈ V, M.mass i * inner ℝ (u i) (w i) :=
      Finset.sum_congr rfl fun V _ => mspl_small m V u w
    rw [h1, h2, Finset.sum_sdiff m.anti_sub]
    have hU : m.parts.biUnion id = Finset.univ := by
      ext i
      obtain ⟨V, hV, hi⟩ := m.cover i
      simp only [Finset.mem_biUnion, id, Finset.mem_univ, iff_true]
      exact ⟨V, hV, hi⟩
    unfold massInner
    rw [← hU]
    exact Finset.sum_biUnion (t := id) fun V hV V' hV' h => m.disjoint V hV V' hV' h
  · intro z y hy
    have hloc : ∀ V ∈ m.parts, ∃ a : Conf ι ν, (V ∉ m.anti → m.proj V a = z V) ∧
        (V ∈ m.anti → ∀ (hV : V.Nonempty) (b : ℤˣ), m.half V hV b a = y V b) := by
      intro V hV
      by_cases ha : V ∈ m.anti
      · obtain ⟨a, h⟩ := mspl_local_anti m (hne V ha) (m.anti_pair V ha).1 (y V)
          (hy V ha (hne V ha))
        exact ⟨a, fun hn => absurd ha hn, fun _ hV b => h b⟩
      · obtain ⟨a, h⟩ := mspl_local m V (z V)
        exact ⟨a, fun _ => h, fun hn => absurd hn ha⟩
    choose! a ha₁ ha₂ using hloc
    choose P hP hiP using m.cover
    have hPV : ∀ V ∈ m.parts, ∀ i ∈ V, P i = V := by
      intro V hV i hi
      by_contra hne'
      exact Finset.disjoint_left.1 (m.disjoint _ (hP i) _ hV hne') (hiP i) hi
    refine ⟨fun i => a (P i) i, fun V hV hn => ?_, fun V ha hV b => ?_⟩
    · rw [← ha₁ V hV hn]
      exact mspl_proj_congr m fun i hi => by rw [hPV V hV i hi]
    · rw [← ha₂ V (m.anti_sub ha) ha hV b]
      exact mspl_half_congr m hV b fun i hi => by rw [hPV V (m.anti_sub ha) i hi]

end Model

end HardBallsBox
