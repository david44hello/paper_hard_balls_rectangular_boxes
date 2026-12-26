-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.ModeDefs
public import HardBallsBox.Proofs.SingularSlim
public import HardBallsBox.Proofs.GenericWindows

/-!
# The closed set of the tails of a type is null on hypersurfaces

The closed set of the tails of a type consists of the limits, for every time, of states that follow long
words with symbols of the type. A word of a given state persists for the states nearby, and the
contacts of a shorter word are the first contacts of every longer word of the same state. Hence all
words of an interior state in the closed set use only symbols of the type. When the state has a
regular forward orbit, then the orbit uses only these symbols. On a hypersurface with a negative
quadratic form almost every state has a regular forward orbit, so only such orbits have to be
considered.

If the type has two clusters, then the orbits split into two clusters. If all balls form an antipodal pair,
then the orbits use one antipodal pair of parities. In the remaining case the parities are balanced
on a nonempty set of axes, and the states near a state with a window in the smaller system have a
window there, too. In all three cases the orbits form a thin set.
-/

public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Regular orbits of states in the closed set -/

/-- All words of an interior state in the closed set use only the given symbols. -/
theorem tcth_word_symbols {P : Set M.Symbol} {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1)
    (h : x ∈ M.tailClosure P) {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) :
    ∀ a ∈ l, a.1.e ∈ P := by
  intro a ha
  obtain ⟨n, hn⟩ := exists_nat_gt (totalTime s l)
  obtain ⟨F, -, -, hev⟩ := follows_persist_strict hF hx
  obtain ⟨y, ⟨-, s₁, l₁, h1, h2, h3, -⟩, -, s₂, l₂, k1, k2, k3⟩ :=
    ((mem_closure_iff_frequently.1 (h n)).and_eventually hev).exists.imp fun _ h => h.symm
  obtain ⟨k, hk⟩ := Wnge.wnge_prefix l₁ _ _ _ _ _ h2 k1 (by rw [h3]; exact hn.trans_le k2)
  have h4 : a.1 ∈ l₂.map Prod.fst := by
    rw [hk, h1]
    exact List.mem_append_left _ (List.mem_map_of_mem ha)
  obtain ⟨b, hb, hba⟩ := List.mem_map.1 h4
  rw [← hba]
  exact k3 b hb

/-- A state in the closed set with a regular forward orbit has an orbit that uses only the given
symbols. -/
theorem tcth_within {P : Set M.Symbol} {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1)
    (h : x ∈ M.tailClosure P) (hq : ∃ q v, M.OrbitOf (Ici 0) q v x) : x ∈ M.Within P := by
  obtain ⟨q, v, hq⟩ := hq
  rw [Wmea.within_eq, mem_iInter]
  intro n
  obtain ⟨t, ht, hfree⟩ := stab_exists_free_between hq.1 n.cast_nonneg (lt_add_one (n : ℝ))
  obtain ⟨s, l, hF, hT, -⟩ := Wmea.exists_word hx hq (n.cast_nonneg.trans_lt ht.1) hfree
  exact ⟨hx, s, l, hF, hT.symm ▸ ht.1.le, tcth_word_symbols hx h hF⟩

/-- When the orbits near `x₀` that use only the given symbols belong to a thin set, the closed set is null
near `x₀` on the hypersurfaces with a negative quadratic form. -/
theorem tcth_null_of_thin {P : Set M.Symbol} {B : Set (Conf ι ν × Conf ι ν)}
    (hno : M.Thin {x | M.UStrict x.1 ∧ ¬ ∃ q v, M.OrbitOf (Ici 0) q v x}) (hB : M.Thin B)
    {x₀ : Conf ι ν × Conf ι ν} {ρ : ℝ} (h : ∀ x ∈ Metric.ball x₀ ρ, x ∈ M.Within P → x ∈ B)
    {K : Set (Conf ι ν × Conf ι ν)} (hK : M.IsNegHypersurface K) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x ∈ K ∩ Metric.ball x₀ ρ | x ∈ M.tailClosure P} = 0 := by
  obtain ⟨W, φ, hW, hWs, hφ, hneg, rfl⟩ := hK
  refine measure_mono_null ?_ (measure_union_null (hno W φ hW hWs hφ hneg) (hB W φ hW hWs hφ hneg))
  rintro x ⟨⟨⟨hxW, hx0⟩, hxρ⟩, hx⟩
  by_cases hq : ∃ q v, M.OrbitOf (Ici 0) q v x
  · exact Or.inr ⟨hxW, hx0, h x hxρ (tcth_within (hWs x hxW) hx hq)⟩
  · exact Or.inl ⟨hxW, hx0, hWs x hxW, hq⟩

/-! ### The symbols of a type -/

/-- When there are two clusters, the symbols of the type split into two clusters. -/
theorem tcth_symbols_cluster {m : TailMode M} {V : Finset ι} (hV : V ∈ m.parts) :
    m.symbols ⊆ M.clusterSymbols V := by
  rintro e ⟨V', hV', hi, hj, -⟩
  by_cases h : V = V'
  · subst h
    exact iff_of_true hi hj
  · have hd := m.disjoint V hV V' hV' h
    exact iff_of_false (fun h1 => Finset.disjoint_left.1 hd h1 hi)
      fun h1 => Finset.disjoint_left.1 hd h1 hj

/-- A type with one cluster has the cluster of all balls. -/
theorem tcth_parts_eq {m : TailMode M} (h1 : ¬ 2 ≤ m.parts.card) {V : Finset ι}
    (hV : V ∈ m.parts) : V = Finset.univ ∧ m.parts = {Finset.univ} := by
  have h2 : ∀ V' ∈ m.parts, V' = V := fun V' hV' =>
    Finset.card_le_one.1 (by omega) V' hV' V hV
  have h3 : V = Finset.univ := by
    refine Finset.eq_univ_iff_forall.2 fun i => ?_
    obtain ⟨V', hV', hi⟩ := m.cover i
    exact h2 V' hV' ▸ hi
  exact ⟨h3, Finset.eq_singleton_iff_unique_mem.2 ⟨h3 ▸ hV, fun V' hV' => (h2 V' hV').trans h3⟩⟩

/-- With one cluster the part of a vector in the smaller system is the vector after the change of
signs. -/
theorem tcth_proj_univ (m : TailMode M) (u : Conf ι ν) :
    m.proj Finset.univ u = signFlips (m.bal Finset.univ) m.sign u := rfl

/-! ### The theorem -/

/-- Near a state with windows the closed set of the tails of the type is null on the analytic hypersurfaces
with a negative quadratic form. -/
theorem tailClosure_thin (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate) {N₀ : ℕ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) (hin : SemialgebraicGraphs)
    (hs : M.SmallerSettled) {m : TailMode M} (hm : m.Proper) {x₀ : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x₀.1) (hw : m.HasWindows x₀) :
    ∃ ρ > (0 : ℝ), ∀ K, M.IsNegHypersurface K →
      μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
        {x ∈ K ∩ Metric.ball x₀ ρ | x ∈ M.tailClosure m.symbols} = 0 := by
  have hno := thin_no_orbit (M := M) hν hN hM hε₀ hcoll
  have hmono : ∀ {P P' : Set M.Symbol}, P ⊆ P' → M.Within P ⊆ M.Within P' := by
    rintro P P' h x ⟨h1, q, v, h2, h3⟩
    exact ⟨h1, q, v, h2, h3.trans h⟩
  obtain ⟨⟨V, hV, hVc⟩, hm⟩ := hm
  by_cases hp : 2 ≤ m.parts.card
  · -- two clusters
    obtain ⟨V', hV', hne⟩ := Finset.exists_mem_ne (s := m.parts) (by omega) V
    obtain ⟨i, hi⟩ := m.nonempty V' hV'
    have hVn : Vᶜ.Nonempty :=
      ⟨i, Finset.mem_compl.2 fun h => Finset.disjoint_left.1 (m.disjoint V hV V' hV' hne.symm) h hi⟩
    exact ⟨1, one_pos, fun K hK => tcth_null_of_thin hno (thin_cluster hν hin hs (m.nonempty V hV) hVn)
      (fun x _ h => hmono (tcth_symbols_cluster hV) h) hK⟩
  obtain ⟨rfl, hparts⟩ := tcth_parts_eq hp hV
  have hsym : ∀ e ∈ m.symbols, (∀ s ∈ m.bal Finset.univ, e.ε s = m.sign s e.i * m.sign s e.j) ∧
      (Finset.univ ∈ m.anti → e.ε = m.par Finset.univ ∨ e.ε = -m.par Finset.univ) := by
    rintro e ⟨V', hV', -, -, h1, h2⟩
    rw [hparts, Finset.mem_singleton] at hV'
    subst hV'
    exact ⟨h1, h2⟩
  by_cases ha : Finset.univ ∈ m.anti
  · -- all balls form an antipodal pair
    obtain ⟨h1, h2, -, h3⟩ := m.anti_pair _ ha
    exact ⟨1, one_pos, fun K hK => tcth_null_of_thin hno
      (thin_antipodal hν hin hs (by rwa [Finset.card_univ] at h1) h2
        (fun i j => h3 i (Finset.mem_univ i) j (Finset.mem_univ j)) (m.par Finset.univ))
      (fun x _ h => hmono (fun e he => (hsym e he).2 ha) h) hK⟩
  -- balanced parities
  have hne : (m.bal Finset.univ).Nonempty := by
    rcases hm with h | ⟨V', hV', -, h⟩ | ⟨V', hV'⟩
    · exact absurd h hp
    · rw [hparts, Finset.mem_singleton] at hV'
      rwa [hV'] at h
    · have h1 := m.anti_sub hV'
      rw [hparts, Finset.mem_singleton] at h1
      exact absurd (h1 ▸ hV') ha
  have hS := m.bal_sub Finset.univ
  have hset : (M.sub Finset.univ (m.bal Finset.univ) hS).Settled :=
    hs Finset.univ _ hS hVc (Or.inr hne)
  have hcard : 2 ≤ Fintype.card (Finset.univ : Finset ι) := by
    rwa [Fintype.card_coe, Finset.card_univ]
  have hstrict : ∀ q, M.UStrict q → (M.sub Finset.univ (m.bal Finset.univ) hS).UStrict
      (signFlips (m.bal Finset.univ) m.sign q) := by
    intro q hq
    rw [← Bwin.flipEmbedding_map hS m.sign]
    exact (Bwin.flipEmbedding hS m.sign).map_strict hq
  have hwin : (M.sub Finset.univ (m.bal Finset.univ) hS).HasWindow
      (signFlips (m.bal Finset.univ) m.sign x₀.1, signFlips (m.bal Finset.univ) m.sign x₀.2) :=
    hw.1 _ hV hVc ha
  -- the states nearby have a window in the smaller system
  have hev : ∀ᶠ x in 𝓝 x₀, (M.sub Finset.univ (m.bal Finset.univ) hS).HasWindow
      (Bwin.flipStates hS m.sign x) := by
    refine (Bwin.flipStates hS m.sign).continuous.continuousAt.eventually ?_
    rw [Bwin.flipStates_apply hS m.sign]
    exact Sg19.slim_window_open (by omega) hcard (hstrict _ hx) hwin
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hev
  refine ⟨ρ, hρ, fun K hK => tcth_null_of_thin hno
    (thin_balanced_window hν hN hin hS hne hset m.sign) (fun x hxρ h => ?_) hK⟩
  obtain ⟨hxs, q, v, hq, h1⟩ := hmono (P' := M.balancedSymbols (m.bal Finset.univ) m.sign)
    (fun e he => (hsym e he).1) h
  refine ⟨⟨hxs, q, v, hq, h1⟩, ?_⟩
  have h2 : q 0 = x.1 := congrArg Prod.fst hq.2
  have h3 := (flips_trajectory hq.1 hS
    ((Bwin.symbolsOn_Ici_subset hq.1 (h2 ▸ hxs)).trans h1)).1
  have h4 := hball x hxρ
  rw [Bwin.flipStates_apply hS m.sign] at h4
  exact Sg19.slim_windowLater (hstrict _ hxs)
    (q := fun t => signFlips (m.bal Finset.univ) m.sign (q t))
    (v := fun t => signFlips (m.bal Finset.univ) m.sign (v t)) ⟨h3, by simp only [← hq.2]⟩ h4

end Model

end HardBallsBox
