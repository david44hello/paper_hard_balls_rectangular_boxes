-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.TailKinds

/-!
# Changes of signs on several balanced axes

When the parities of the collisions are balanced on the axes in `S`, a change of signs of the
coordinates turns the trajectory into one of the smaller system in which these axes are periodic. The
symbols of the two trajectories correspond to each other: the balls are the same, the parities on the
axes in `S` become trivial, and the other parities do not change.

For a forward orbit that is not rich we choose a largest set `S` of axes with walls on which the
parities are balanced from some time on. If the changed orbit is not rich in the smaller system, then
its symbols are of one of three kinds. Two clusters are two clusters of the given orbit. One more
balanced axis contradicts the choice of `S`. One antipodal pair of parities requires walls on all axes
of the smaller system, hence `S` is empty.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

namespace Flip

open Kind

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The signs of the embedding that belongs to a change of signs on the axes in `S`. -/
@[expose] def flipSign (S : Finset (Fin ν)) (σ : Fin ν → ι → ℤˣ)
    (k : (Finset.univ : Finset ι)) (s : Fin ν) : ℤˣ := if s ∈ S then σ s k else 1

theorem flipSign_mem {S : Finset (Fin ν)} (σ : Fin ν → ι → ℤˣ) (k : (Finset.univ : Finset ι))
    {s : Fin ν} (hs : s ∈ S) : flipSign S σ k s = σ s k := ite_eq_left hs

theorem flipSign_notMem {S : Finset (Fin ν)} (σ : Fin ν → ι → ℤˣ) (k : (Finset.univ : Finset ι))
    {s : Fin ν} (hs : s ∉ S) : flipSign S σ k s = 1 := ite_eq_right hs

/-- A change of signs on the axes in `S` as an embedding of the smaller system. -/
@[expose] def flipEmbed {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ) :
    SignedEmbedding M (M.sub Finset.univ S hS) :=
  embedSub (M := M) Finset.univ S hS (flipSign S σ)
    fun _ hs k => flipSign_notMem σ k fun h => hs (hS h)

theorem flipEmbed_map {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ) (p : Conf ι ν) :
    (flipEmbed hS σ).map p = signFlips S σ p := by
  ext k s
  change ((flipSign S σ k s : ℤ) : ℝ) * p k s = if s ∈ S then ((σ s k : ℤ) : ℝ) * p k s else p k s
  by_cases hs : s ∈ S
  · rw [flipSign_mem σ k hs, ite_eq_left hs]
  · rw [flipSign_notMem σ k hs, ite_eq_right hs]
    simp

/-- The parity of a symbol of the smaller system is trivial on the axes in `S`. -/
theorem flip_parity {S : Finset (Fin ν)} (hS : S ⊆ M.box) (e' : (M.sub Finset.univ S hS).Symbol)
    {s : Fin ν} (hs : s ∈ S) : e'.ε s = 1 :=
  e'.parity s fun h => (Finset.mem_sdiff.1 h).2 hs

/-- A contact with balanced parities on `S` comes from a contact of the smaller system. -/
theorem flip_exists_contact {S : Finset (Fin ν)} (hS : S ⊆ M.box) {σ : Fin ν → ι → ℤˣ}
    (c : M.Contact) (hc : c.e ∈ M.balancedSymbols S σ) :
    ∃ c', (flipEmbed hS σ).contact c' = c := by
  refine (flipEmbed hS σ).exists_contact c (k := ⟨c.e.i, Finset.mem_univ _⟩)
    (l := ⟨c.e.j, Finset.mem_univ _⟩) rfl rfl fun s hs => ?_
  change flipSign S σ _ s * c.e.ε s * flipSign S σ _ s = 1
  by_cases h2 : s ∈ S
  · rw [flipSign_mem σ _ h2, flipSign_mem σ _ h2, hc s h2]
    rcases Int.units_eq_one_or (σ s c.e.i) with h3 | h3 <;>
      rcases Int.units_eq_one_or (σ s c.e.j) with h4 | h4 <;> simp [h3, h4]
  · have h3 : s ∉ M.box := fun h4 => hs (Finset.mem_sdiff.2 ⟨h4, h2⟩)
    rw [flipSign_notMem σ _ h2, flipSign_notMem σ _ h2, c.e.parity s h3, one_mul, one_mul]

/-- When the parities of the axes in `S` are balanced, a change of signs turns the trajectory into one of
the smaller system in which these axes are periodic, and the symbols correspond. -/
theorem flips_trajectory {I : Set ℝ} {q v : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn I q v)
    {S : Finset (Fin ν)} (hS : S ⊆ M.box) {σ : Fin ν → ι → ℤˣ}
    (hσ : M.symbolsOn I q v ⊆ M.balancedSymbols S σ) :
    (M.sub Finset.univ S hS).IsURegularTrajectoryOn I (fun t => signFlips S σ (q t))
        (fun t => signFlips S σ (v t)) ∧
      ∀ J ⊆ I, ∀ e' : (M.sub Finset.univ S hS).Symbol,
        e' ∈ (M.sub Finset.univ S hS).symbolsOn J (fun t => signFlips S σ (q t))
            (fun t => signFlips S σ (v t)) ↔
          ∃ e ∈ M.symbolsOn J q v, (e'.i : ι) = e.i ∧ (e'.j : ι) = e.j ∧
            ∀ s, e'.ε s = if s ∈ S then 1 else e.ε s := by
  have h1 : (M.sub Finset.univ S hS).IsURegularTrajectoryOn I (fun t => signFlips S σ (q t))
      (fun t => signFlips S σ (v t)) := by
    have h2 := (flipEmbed hS σ).trajectory h fun c hc => Or.inl (flip_exists_contact hS c (hσ hc))
    simpa only [flipEmbed_map] using h2
  refine ⟨h1, fun J hJ e' => ?_⟩
  rw [mem_symbolsOn_iff h1 hJ]
  constructor
  · rintro ⟨τ, hτ, c', rfl, hc⟩
    refine ⟨((flipEmbed hS σ).contact c').e, (mem_symbolsOn_iff h hJ _).2 ⟨τ, hτ, _, rfl, ?_⟩,
      rfl, rfl, fun s => ?_⟩
    · rw [← SignedEmbedding.norm_rel_map, flipEmbed_map]
      exact hc
    · by_cases hs : s ∈ S
      · rw [ite_eq_left hs, flip_parity hS _ hs]
      · rw [ite_eq_right hs]
        change c'.e.ε s = flipSign S σ _ s * c'.e.ε s * flipSign S σ _ s
        rw [flipSign_notMem σ _ hs, flipSign_notMem σ _ hs, one_mul, mul_one]
  · rintro ⟨e, he, hi, hj, hε⟩
    obtain ⟨τ, hτ, c, rfl, hc⟩ := (mem_symbolsOn_iff h hJ _).1 he
    obtain ⟨c', rfl⟩ := flip_exists_contact hS c
      (hσ ((mem_symbolsOn_iff h subset_rfl _).2 ⟨τ, hJ hτ, c, rfl, hc⟩))
    refine ⟨τ, hτ, c', kind_symbol_ext (Subtype.ext hi.symm) (Subtype.ext hj.symm) ?_, ?_⟩
    · funext s
      rw [hε s]
      by_cases hs : s ∈ S
      · rw [ite_eq_left hs, flip_parity hS _ hs]
      · rw [ite_eq_right hs]
        change c'.e.ε s = flipSign S σ _ s * c'.e.ε s * flipSign S σ _ s
        rw [flipSign_notMem σ _ hs, flipSign_notMem σ _ hs, one_mul, mul_one]
    · rw [← flipEmbed_map hS σ, SignedEmbedding.norm_rel_map]
      exact hc

/-- Every symbol of the given trajectory has a corresponding symbol of the changed one. -/
theorem flips_exists_symbol {I : Set ℝ} {q v : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn I q v)
    {S : Finset (Fin ν)} (hS : S ⊆ M.box) {σ : Fin ν → ι → ℤˣ}
    (hσ : M.symbolsOn I q v ⊆ M.balancedSymbols S σ) {J : Set ℝ} (hJ : J ⊆ I) {e : M.Symbol}
    (he : e ∈ M.symbolsOn J q v) :
    ∃ e' ∈ (M.sub Finset.univ S hS).symbolsOn J (fun t => signFlips S σ (q t))
      (fun t => signFlips S σ (v t)), e'.i = ⟨e.i, Finset.mem_univ _⟩ ∧
        e'.j = ⟨e.j, Finset.mem_univ _⟩ ∧ ∀ s, e'.ε s = if s ∈ S then 1 else e.ε s := by
  refine ⟨⟨⟨e.i, Finset.mem_univ _⟩, ⟨e.j, Finset.mem_univ _⟩, fun s => if s ∈ S then 1 else e.ε s,
    fun h2 => e.ne (congrArg Subtype.val h2), fun s hs => ?_⟩, ?_, rfl, rfl, fun _ => rfl⟩
  · by_cases h2 : s ∈ S
    · exact ite_eq_left h2
    · exact (ite_eq_right h2).trans (e.parity s fun h3 => hs (Finset.mem_sdiff.2 ⟨h3, h2⟩))
  · exact ((flips_trajectory h hS hσ).2 J hJ _).2 ⟨e, he, rfl, rfl, fun _ => rfl⟩

theorem flip_symbolsOn_mono {q v : ℝ → Conf ι ν} {a b : ℝ} (h : a ≤ b) :
    M.symbolsOn (Ioi b) q v ⊆ M.symbolsOn (Ioi a) q v := by
  rintro e ⟨t, ht, h'⟩
  exact ⟨t, lt_of_le_of_lt h ht, h'⟩

/-- Among the sets of axes with walls on which the parities are balanced from some time on there is one
that cannot be enlarged. -/
theorem flip_exists_max (q v : ℝ → Conf ι ν) :
    ∃ S ⊆ M.box, (∃ a > (0 : ℝ), ∃ σ, M.symbolsOn (Ioi a) q v ⊆ M.balancedSymbols S σ) ∧
      ∀ s ∈ M.box, s ∉ S → ∀ a > (0 : ℝ), ∀ σ,
        ¬ M.symbolsOn (Ioi a) q v ⊆ M.balancedSymbols (insert s S) σ := by
  classical
  obtain ⟨S, hS, hmax⟩ := (M.box.powerset.filter fun S =>
    ∃ a > (0 : ℝ), ∃ σ, M.symbolsOn (Ioi a) q v ⊆ M.balancedSymbols S σ).exists_max_image
      Finset.card ⟨∅, Finset.mem_filter.2 ⟨Finset.empty_mem_powerset _, 1, one_pos, fun _ _ => 1,
        fun e _ s hs => absurd hs (Finset.notMem_empty s)⟩⟩
  obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hS
  refine ⟨S, Finset.mem_powerset.1 h1, h2, fun s hs hsS a ha σ h => ?_⟩
  have h3 := hmax (insert s S) (Finset.mem_filter.2 ⟨Finset.mem_powerset.2
    (Finset.insert_subset hs (Finset.mem_powerset.1 h1)), a, ha, σ, h⟩)
  rw [Finset.card_insert_of_notMem hsS] at h3
  omega

/-- A forward orbit that is not rich splits, after some time, into two clusters, or it uses one antipodal
pair of parities, or the parities are balanced on some axes and the orbit is rich in the smaller
system in which these axes are periodic. -/
theorem nonrich_cases {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ioi 0) q v)
    (h : ¬ M.RichForward q v) :
    ∃ a > (0 : ℝ), (∃ V : Finset ι, V.Nonempty ∧ Vᶜ.Nonempty ∧
        M.symbolsOn (Ioi a) q v ⊆ M.clusterSymbols V) ∨
      (∃ (S : Finset (Fin ν)) (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ), S.Nonempty ∧
        M.symbolsOn (Ioi a) q v ⊆ M.balancedSymbols S σ ∧
        (M.sub Finset.univ S hS).RichForward (fun t => signFlips S σ (q t))
          (fun t => signFlips S σ (v t))) ∨
      (Fintype.card ι = 2 ∧ M.box = Finset.univ ∧ (∀ i j, M.mass i = M.mass j) ∧
        ∃ ε₀ : Fin ν → ℤˣ, M.symbolsOn (Ioi a) q v ⊆ M.antipodalSymbols ε₀) := by
  classical
  obtain ⟨S, hS, ⟨a, ha, σ, hσ⟩, hmax⟩ := flip_exists_max (M := M) q v
  rcases S.eq_empty_or_nonempty with rfl | hne
  · obtain ⟨b, hb⟩ := Kind.nonrich_kinds h
    have hsub := flip_symbolsOn_mono (M := M) (q := q) (v := v) (le_max_left b 1)
    have hpos : (0 : ℝ) < max b 1 := lt_max_of_lt_right one_pos
    refine ⟨max b 1, hpos, ?_⟩
    rcases hb with ⟨V, h1, h2, h3⟩ | ⟨s, hs, τ, h3⟩ | ⟨h1, h2, h3, ε₀, h4⟩
    · exact Or.inl ⟨V, h1, h2, fun e he => h3 e (hsub he)⟩
    · refine absurd (fun e he s' hs' => ?_)
        (hmax s hs (Finset.notMem_empty s) (max b 1) hpos fun _ => τ)
      rcases Finset.mem_insert.1 hs' with rfl | h4
      · exact h3 e (hsub he)
      · exact absurd h4 (Finset.notMem_empty s')
    · exact Or.inr (Or.inr ⟨h1, h2, h3, ε₀, fun e he => h4 e (hsub he)⟩)
  by_cases hr : (M.sub Finset.univ S hS).RichForward (fun t => signFlips S σ (q t))
      (fun t => signFlips S σ (v t))
  · exact ⟨a, ha, Or.inr (Or.inl ⟨S, hS, σ, hne, hσ, hr⟩)⟩
  have hrega : M.IsURegularTrajectoryOn (Ioi a) q v := fun t ht => hreg t (ha.trans ht)
  obtain ⟨b, hb⟩ := Kind.nonrich_kinds hr
  have hpos : (0 : ℝ) < max a b := lt_max_of_lt_left ha
  have hsub := flip_symbolsOn_mono (M := M) (q := q) (v := v) (le_max_left a b)
  have hsub' := flip_symbolsOn_mono (M := M.sub Finset.univ S hS)
    (q := fun t => signFlips S σ (q t)) (v := fun t => signFlips S σ (v t)) (le_max_right a b)
  have hsym := fun e (he : e ∈ M.symbolsOn (Ioi (max a b)) q v) =>
    flips_exists_symbol hrega hS hσ (Ioi_subset_Ioi (le_max_left a b)) he
  refine ⟨max a b, hpos, ?_⟩
  rcases hb with ⟨V, ⟨x, hx⟩, ⟨y, hy⟩, h3⟩ | ⟨s, hs, τ, h3⟩ | ⟨-, h2, -, -⟩
  · have hy' : y ∉ V := by simpa using hy
    refine Or.inl ⟨Finset.univ.filter fun i =>
        (⟨i, Finset.mem_univ i⟩ : (Finset.univ : Finset ι)) ∈ V,
      ⟨x, Finset.mem_filter.2 ⟨Finset.mem_univ _, hx⟩⟩, ⟨y, Finset.mem_compl.2 fun h4 =>
        hy' (Finset.mem_filter.1 h4).2⟩, fun e he => ?_⟩
    obtain ⟨e', he', hi, hj, -⟩ := hsym e he
    have h4 := h3 e' (hsub' he')
    rw [hi, hj] at h4
    change e.i ∈ Finset.filter _ _ ↔ e.j ∈ Finset.filter _ _
    simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using h4
  · obtain ⟨hsb, hsS⟩ := Finset.mem_sdiff.1 hs
    refine absurd (fun e he s' hs' => ?_) (hmax s hsb hsS (max a b) hpos
      fun s' i => if s' = s then τ ⟨i, Finset.mem_univ i⟩ else σ s' i)
    obtain ⟨e', he', hi, hj, hε⟩ := hsym e he
    rcases Finset.mem_insert.1 hs' with rfl | h4
    · have h5 := h3 e' (hsub' he')
      rw [hi, hj, hε, ite_eq_right hsS] at h5
      simpa only [ite_true] using h5
    · have h5 : s' ≠ s := fun h6 => hsS (h6 ▸ h4)
      simpa only [ite_eq_right h5] using hσ (hsub he) s' h4
  · obtain ⟨s, hs⟩ := hne
    have h4 : s ∈ M.box \ S := by
      change M.box \ S = Finset.univ at h2
      rw [h2]
      exact Finset.mem_univ s
    exact absurd hs (Finset.mem_sdiff.1 h4).2

end Flip

alias flips_trajectory := Flip.flips_trajectory
alias nonrich_cases := Flip.nonrich_cases

end Model

end HardBallsBox
