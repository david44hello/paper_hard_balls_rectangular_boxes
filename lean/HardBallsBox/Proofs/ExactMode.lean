-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ModeBase
public import HardBallsBox.Proofs.TailKinds

/-!
# The finest type of a non-rich tail

There are finitely many symbols, so from some time on every symbol that occurs recurs. The clusters are
the connected components of the graph of the recurring symbols. In every cluster we take the set of all
axes with walls on which the parities are balanced. After a change of the signs on these axes the
cluster follows a trajectory of the smaller system, and its symbols form a box-rich set, unless the
cluster is a pair of equal balls with one antipodal pair of parities in a box all of whose axes have
walls and are unbalanced. In that case both parities recur, because a single parity is balanced.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Recurring symbols -/

theorem exmd_finite_symbol : Finite M.Symbol := by
  refine Finite.of_injective (fun e : M.Symbol => (e.i, e.j, e.ε)) ?_
  rintro ⟨i, j, ε, _, _⟩ ⟨i', j', ε', _, _⟩ h
  simp only [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl, rfl⟩ := h
  rfl

/-- From some time on every symbol that occurs recurs. -/
theorem exmd_exists_recurrent (q v : ℝ → Conf ι ν) :
    ∃ a > (0 : ℝ), ∀ e ∈ M.symbolsOn (Ioi a) q v, ∀ a', e ∈ M.symbolsOn (Ioi a') q v := by
  have hfin : Finite M.Symbol := exmd_finite_symbol
  have h1 : ∀ e : M.Symbol, ∃ b : ℝ, (∃ a', e ∉ M.symbolsOn (Ioi a') q v) →
      e ∉ M.symbolsOn (Ioi b) q v := by
    intro e
    by_cases h : ∃ a', e ∉ M.symbolsOn (Ioi a') q v
    · obtain ⟨a', ha'⟩ := h
      exact ⟨a', fun _ => ha'⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose b hb using h1
  obtain ⟨B, hB⟩ := Finite.exists_le b
  refine ⟨max B 1, lt_max_of_lt_right one_pos, fun e he a' => ?_⟩
  by_contra h
  exact hb e ⟨a', h⟩ (symbolsOn_mono (Ioi_subset_Ioi ((hB e).trans (le_max_left _ _))) he)

/-- Finitely many recurring symbols all occur in one late block. -/
theorem exmd_exists_block {q v : ℝ → Conf ι ν} {G : Set M.Symbol}
    (hG : ∀ e ∈ G, ∀ a', e ∈ M.symbolsOn (Ioi a') q v) (a : ℝ) :
    ∃ b > a, G ⊆ M.symbolsOn (Ioc a b) q v := by
  have hfin : Finite M.Symbol := exmd_finite_symbol
  have h1 : ∀ e : M.Symbol, ∃ b : ℝ, e ∈ G → e ∈ M.symbolsOn (Ioc a b) q v := by
    intro e
    by_cases h : e ∈ G
    · obtain ⟨t, ht, h'⟩ := hG e h a
      exact ⟨t, fun _ => ⟨t, ⟨ht, le_rfl⟩, h'⟩⟩
    · exact ⟨0, fun h' => absurd h' h⟩
  choose b hb using h1
  obtain ⟨B, hB⟩ := Finite.exists_le b
  exact ⟨max B (a + 1), lt_of_lt_of_le (lt_add_one a) (le_max_right _ _), fun e he =>
    symbolsOn_mono (Ioc_subset_Ioc_right ((hB e).trans (le_max_left _ _))) (hb e he)⟩

/-- A symbol can occur only when the space has at least one axis. -/
theorem exmd_axis {q v : ℝ → Conf ι ν} {I : Set ℝ} {e : M.Symbol} (he : e ∈ M.symbolsOn I q v) :
    Nonempty (Fin ν) := by
  obtain ⟨τ, -, vm, -, n, h1, -, -⟩ := he
  have h2 := ((h1 e n).2 ⟨rfl, rfl⟩).2
  by_contra h3
  rw [not_nonempty_iff] at h3
  have h4 : M.urel (q τ) e.i e.j e.ε n = 0 := by
    ext s
    exact h3.elim s
  rw [h4, norm_zero] at h2
  have := M.radius_pos
  linarith

/-! ### Box-rich sets of symbols -/

theorem exmd_boxRich_mono {T T' : Set M.Symbol} (hT : T ⊆ T') (h : M.BoxRich T) : M.BoxRich T' := by
  refine ⟨fun a b => ?_, fun s hs hb => h.2.1 s hs ?_, fun h3 => h.2.2 ?_⟩
  · exact Relation.ReflTransGen.mono (fun _ _ ⟨e, he, h'⟩ => ⟨e, hT he, h'⟩) _ _ (h.1 a b)
  · obtain ⟨σ, hσ⟩ := hb
    exact ⟨σ, fun e he => hσ e (hT he)⟩
  · obtain ⟨h4, h5, h6, ε₀, h7⟩ := h3
    exact ⟨h4, h5, h6, ε₀, fun e he => h7 e (hT he)⟩

/-- A recurring box-rich set of symbols makes the orbit rich. -/
theorem exmd_richForward {q v : ℝ → Conf ι ν} {G : Set M.Symbol}
    (hG : ∀ e ∈ G, ∀ a', e ∈ M.symbolsOn (Ioi a') q v) (h : M.BoxRich G) : M.RichForward q v := by
  intro a
  obtain ⟨b, hb, h1⟩ := exmd_exists_block hG a
  exact ⟨b, hb, exmd_boxRich_mono h1 h⟩

/-! ### The symbols of a cluster in the smaller system -/

/-- The embedding of the balls of a cluster with a change of the signs on the axes in `S`. -/
@[expose] def exmd_embed (V : Finset ι) {S : Finset (Fin ν)} (hS : S ⊆ M.box)
    (σ : Fin ν → ι → ℤˣ) : Kind.SignedEmbedding M (M.sub V S hS) :=
  Kind.embedSub (M := M) V S hS (fun k s => if s ∈ S then σ s k else 1)
    fun _ hs _ => ite_eq_right fun h => hs (hS h)

theorem exmd_embed_map (V : Finset ι) {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ)
    (p : Conf ι ν) : (exmd_embed V hS σ).map p = clusterMap V S σ p := by
  ext k s
  change (((if s ∈ S then σ s k else 1 : ℤˣ) : ℤ) : ℝ) * p k s =
    if s ∈ S then ((σ s k : ℤ) : ℝ) * p k s else p k s
  split_ifs <;> simp

/-- A contact inside the cluster whose parities on `S` are balanced comes from the smaller system. -/
theorem exmd_exists_contact (V : Finset ι) {S : Finset (Fin ν)} (hS : S ⊆ M.box)
    {σ : Fin ν → ι → ℤˣ} (c : M.Contact) (hi : c.e.i ∈ V) (hj : c.e.j ∈ V)
    (hc : ∀ s ∈ S, c.e.ε s = σ s c.e.i * σ s c.e.j) :
    ∃ c', (exmd_embed V hS σ).contact c' = c := by
  refine (exmd_embed V hS σ).exists_contact c (k := ⟨c.e.i, hi⟩) (l := ⟨c.e.j, hj⟩) rfl rfl
    fun s hs => ?_
  change (if s ∈ S then σ s c.e.i else 1) * c.e.ε s * (if s ∈ S then σ s c.e.j else 1) = 1
  by_cases h2 : s ∈ S
  · rw [ite_eq_left h2, ite_eq_left h2, hc s h2]
    rcases Int.units_eq_one_or (σ s c.e.i) with h3 | h3 <;>
      rcases Int.units_eq_one_or (σ s c.e.j) with h4 | h4 <;> simp [h3, h4]
  · have h3 : s ∉ M.box := fun h4 => hs (Finset.mem_sdiff.2 ⟨h4, h2⟩)
    rw [ite_eq_right h2, ite_eq_right h2, c.e.parity s h3, one_mul, one_mul]

/-- The balls of a cluster without collisions with the other balls, whose parities on `S` are balanced,
follow after a change of signs a regular trajectory of the smaller system. -/
theorem exmd_cluster_trajectory {q v : ℝ → Conf ι ν} {I : Set ℝ}
    (h : M.IsURegularTrajectoryOn I q v) {V : Finset ι} {S : Finset (Fin ν)} (hS : S ⊆ M.box)
    {σ : Fin ν → ι → ℤˣ} (hV : ∀ e ∈ M.symbolsOn I q v, (e.i ∈ V ↔ e.j ∈ V))
    (hσ : ∀ e ∈ M.symbolsOn I q v, e.i ∈ V → ∀ s ∈ S, e.ε s = σ s e.i * σ s e.j) :
    (M.sub V S hS).IsURegularTrajectoryOn I (fun t => clusterMap V S σ (q t))
      (fun t => clusterMap V S σ (v t)) := by
  have h1 := (exmd_embed V hS σ).trajectory h fun c hc => ?_
  · simpa only [exmd_embed_map] using h1
  by_cases hi : c.e.i ∈ V
  · exact Or.inl (exmd_exists_contact V hS c hi ((hV _ hc).1 hi) (hσ _ hc hi))
  · right
    intro k
    exact ⟨fun h2 => hi (h2 ▸ k.2), fun h2 => hi ((hV _ hc).2 (h2 ▸ k.2))⟩

/-- Every symbol inside the cluster gives a symbol of the trajectory in the smaller system. -/
theorem exmd_cluster_symbol {q v : ℝ → Conf ι ν} {I : Set ℝ}
    (h : M.IsURegularTrajectoryOn I q v) {V : Finset ι} {S : Finset (Fin ν)} (hS : S ⊆ M.box)
    {σ : Fin ν → ι → ℤˣ} (hV : ∀ e ∈ M.symbolsOn I q v, (e.i ∈ V ↔ e.j ∈ V))
    (hσ : ∀ e ∈ M.symbolsOn I q v, e.i ∈ V → ∀ s ∈ S, e.ε s = σ s e.i * σ s e.j)
    {J : Set ℝ} (hJ : J ⊆ I) {e : M.Symbol} (he : e ∈ M.symbolsOn J q v) (hi : e.i ∈ V) :
    ∃ e' ∈ (M.sub V S hS).symbolsOn J (fun t => clusterMap V S σ (q t))
      (fun t => clusterMap V S σ (v t)), (e'.i : ι) = e.i ∧ (e'.j : ι) = e.j ∧
        ∀ s ∉ S, e'.ε s = e.ε s := by
  have h1 := exmd_cluster_trajectory h hS hV hσ
  have h2 := symbolsOn_mono hJ he
  obtain ⟨τ, hτ, c, rfl, hc⟩ := (mem_symbolsOn_iff h hJ _).1 he
  obtain ⟨c', rfl⟩ := exmd_exists_contact V hS c hi ((hV _ h2).1 hi) (hσ _ h2 hi)
  refine ⟨c'.e, (mem_symbolsOn_iff h1 hJ _).2 ⟨τ, hτ, c', rfl, ?_⟩, rfl, rfl, fun s hs => ?_⟩
  · rw [← exmd_embed_map V hS σ, Kind.SignedEmbedding.norm_rel_map]
    exact hc
  · change c'.e.ε s = (if s ∈ S then σ s c'.e.i else 1) * c'.e.ε s * (if s ∈ S then σ s c'.e.j else 1)
    rw [ite_eq_right hs, ite_eq_right hs, one_mul, mul_one]

/-! ### The type of a set of symbols -/

/-- Every set of symbols has a finest type: its clusters are the connected components, the balanced axes
are all balanced axes, and all possible antipodal pairs are marked. -/
theorem exmd_exists_type (G : Set M.Symbol) :
    ∃ m : TailMode M, (∀ V ∈ m.parts, ∀ e ∈ G, (e.i ∈ V ↔ e.j ∈ V)) ∧
      (∀ V ∈ m.parts, ∀ x ∈ V, ∀ y ∈ V, Relation.ReflTransGen
        (fun u w => ∃ e ∈ G, (e.i = u ∧ e.j = w) ∨ (e.i = w ∧ e.j = u)) x y) ∧
      (∀ V ∈ m.parts, ∀ s ∈ m.bal V, ∀ e ∈ G, e.i ∈ V → e.ε s = m.sign s e.i * m.sign s e.j) ∧
      (∀ V ∈ m.parts, 2 ≤ V.card → ∀ s ∈ M.box, s ∉ m.bal V →
        ¬ ∃ σ : ι → ℤˣ, ∀ e ∈ G, e.i ∈ V → e.ε s = σ e.i * σ e.j) ∧
      (∀ V ∈ m.anti, ∀ e ∈ G, e.i ∈ V → e.ε = m.par V ∨ e.ε = -m.par V) ∧
      ∀ V ∈ m.parts, V ∉ m.anti → V.card = 2 → M.box = Finset.univ → m.bal V = ∅ →
        (∀ i ∈ V, ∀ j ∈ V, M.mass i = M.mass j) →
          ¬ ∃ ε₀ : Fin ν → ℤˣ, ∀ e ∈ G, e.i ∈ V → e.ε = ε₀ ∨ e.ε = -ε₀ := by
  classical
  set r : ι → ι → Prop := fun u w => ∃ e ∈ G, (e.i = u ∧ e.j = w) ∨ (e.i = w ∧ e.j = u) with hr
  have hrs : ∀ x y, r x y → r y x := fun x y ⟨e, he, h⟩ => ⟨e, he, h.symm⟩
  have hRs : ∀ x y, Relation.ReflTransGen r x y → Relation.ReflTransGen r y x := by
    intro x y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ h2 ih => exact Relation.ReflTransGen.head (hrs _ _ h2) ih
  -- the connected components
  set comp : ι → Finset ι := fun x => Finset.univ.filter fun y => Relation.ReflTransGen r x y
    with hcomp
  have hmem : ∀ x y, y ∈ comp x ↔ Relation.ReflTransGen r x y := fun x y => by simp [hcomp]
  have hself : ∀ x, x ∈ comp x := fun x => (hmem x x).2 Relation.ReflTransGen.refl
  have heq : ∀ x y, y ∈ comp x → comp y = comp x := by
    intro x y h
    have h1 := (hmem x y).1 h
    ext z
    rw [hmem, hmem]
    exact ⟨h1.trans, (hRs _ _ h1).trans⟩
  have hparts : ∀ V ∈ Finset.univ.image comp, ∀ x ∈ V, comp x = V := by
    intro V hV x hx
    obtain ⟨y, -, rfl⟩ := Finset.mem_image.1 hV
    exact heq y x hx
  have hedge : ∀ e ∈ G, comp e.j = comp e.i := fun e he =>
    heq _ _ ((hmem _ _).2 (Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩))
  -- the balanced axes and the signs
  set P : Finset ι → Fin ν → Prop := fun V s =>
    ∃ σ : ι → ℤˣ, ∀ e ∈ G, e.i ∈ V → e.ε s = σ e.i * σ e.j with hP
  set bal : Finset ι → Finset (Fin ν) := fun V =>
    if 2 ≤ V.card then M.box.filter (P V) else ∅ with hbal
  have hbalP : ∀ V, ∀ s ∈ bal V, P V s := by
    intro V s hs
    by_cases h : 2 ≤ V.card
    · simp only [hbal, ite_eq_left h] at hs
      exact (Finset.mem_filter.1 hs).2
    · simp only [hbal, ite_eq_right h] at hs
      exact absurd hs (Finset.notMem_empty s)
  have hsg : ∀ V s, ∃ σ : ι → ℤˣ, P V s → ∀ e ∈ G, e.i ∈ V → e.ε s = σ e.i * σ e.j := by
    intro V s
    by_cases h : P V s
    · obtain ⟨σ, hσ⟩ := h
      exact ⟨σ, fun _ => hσ⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose sg hsg using hsg
  -- the antipodal pairs
  have hpar : ∀ V : Finset ι, ∃ ε₀ : Fin ν → ℤˣ,
      (∃ ε₀ : Fin ν → ℤˣ, ∀ e ∈ G, e.i ∈ V → e.ε = ε₀ ∨ e.ε = -ε₀) →
        ∀ e ∈ G, e.i ∈ V → e.ε = ε₀ ∨ e.ε = -ε₀ := by
    intro V
    by_cases h : ∃ ε₀ : Fin ν → ℤˣ, ∀ e ∈ G, e.i ∈ V → e.ε = ε₀ ∨ e.ε = -ε₀
    · obtain ⟨ε₀, h1⟩ := h
      exact ⟨ε₀, fun _ => h1⟩
    · exact ⟨1, fun h' => absurd h' h⟩
  choose par hpar using hpar
  set A : Finset ι → Prop := fun V => (V.card = 2 ∧ M.box = Finset.univ ∧ bal V = ∅ ∧
    ∀ i ∈ V, ∀ j ∈ V, M.mass i = M.mass j) ∧
      ∃ ε₀ : Fin ν → ℤˣ, ∀ e ∈ G, e.i ∈ V → e.ε = ε₀ ∨ e.ε = -ε₀ with hA
  refine ⟨{ parts := Finset.univ.image comp
            bal := bal
            sign := fun s x => sg (comp x) s x
            anti := (Finset.univ.image comp).filter A
            par := par
            nonempty := ?_
            disjoint := ?_
            cover := fun x => ⟨comp x, Finset.mem_image_of_mem _ (Finset.mem_univ x), hself x⟩
            bal_sub := ?_
            anti_sub := Finset.filter_subset _ _
            anti_pair := fun V hV => (Finset.mem_filter.1 hV).2.1 }, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro V hV
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hV
    exact ⟨x, hself x⟩
  · intro V hV V' hV' hne
    refine Finset.disjoint_left.2 fun x hx hx' => hne ?_
    rw [← hparts V hV x hx, hparts V' hV' x hx']
  · intro V s hs
    by_cases h : 2 ≤ V.card
    · simp only [hbal, ite_eq_left h] at hs
      exact (Finset.mem_filter.1 hs).1
    · simp only [hbal, ite_eq_right h] at hs
      exact absurd hs (Finset.notMem_empty s)
  · intro V hV e he
    constructor
    · intro h
      rw [← hparts V hV _ h, ← hedge e he]
      exact hself _
    · intro h
      rw [← hparts V hV _ h, hedge e he]
      exact hself _
  · intro V hV x hx y hy
    rw [← hparts V hV x hx] at hy
    exact (hmem _ _).1 hy
  · intro V hV s hs e he hi
    have h1 := hparts V hV _ hi
    change e.ε s = sg (comp e.i) s e.i * sg (comp e.j) s e.j
    rw [hedge e he, h1]
    exact hsg V s (hbalP V s hs) e he hi
  · intro V hV h2 s hs hsb hPs
    refine hsb ?_
    change s ∈ bal V
    simp only [hbal, ite_eq_left h2]
    exact Finset.mem_filter.2 ⟨hs, hPs⟩
  · intro V hV
    exact hpar V (Finset.mem_filter.1 hV).2.2
  · intro V hV hVA h1 h2 h3 h4 h5
    exact hVA (Finset.mem_filter.2 ⟨hV, ⟨h1, h2, h3, h4⟩, h5⟩)

/-! ### The finest type of a tail -/

/-- A single parity between two balls is balanced on every axis. -/
theorem exmd_single_parity {G : Set M.Symbol} {V : Finset ι} (hV : V.card = 2)
    (hG : ∀ e ∈ G, (e.i ∈ V ↔ e.j ∈ V)) {ε₁ : Fin ν → ℤˣ} (h : ∀ e ∈ G, e.i ∈ V → e.ε = ε₁)
    (s : Fin ν) : ∃ σ : ι → ℤˣ, ∀ e ∈ G, e.i ∈ V → e.ε s = σ e.i * σ e.j := by
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.1 hV
  refine ⟨fun z => if z = x then 1 else ε₁ s, fun e he hi => ?_⟩
  have hj := (hG e he).1 hi
  have hne := e.ne
  rw [h e he hi]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
  rcases hi with hi | hi <;> rcases hj with hj | hj
  · exact absurd (hi.trans hj.symm) hne
  · simp [hi, hj, hxy.symm]
  · simp [hi, hj, hxy.symm]
  · exact absurd (hi.trans hj.symm) hne

/-- The symbols of a cluster that is not an antipodal pair are box-rich in the smaller system. -/
theorem exmd_small_boxRich {G : Set M.Symbol} {V : Finset ι} {S : Finset (Fin ν)} (hS : S ⊆ M.box)
    (hG : ∀ e ∈ G, (e.i ∈ V ↔ e.j ∈ V))
    (hconn : ∀ x ∈ V, ∀ y ∈ V, Relation.ReflTransGen
        (fun u w => ∃ e ∈ G, (e.i = u ∧ e.j = w) ∨ (e.i = w ∧ e.j = u)) x y)
    (hbal : ∀ s ∈ M.box, s ∉ S → ¬ ∃ σ : ι → ℤˣ, ∀ e ∈ G, e.i ∈ V → e.ε s = σ e.i * σ e.j)
    (hanti : V.card = 2 → M.box = Finset.univ → S = ∅ → (∀ i ∈ V, ∀ j ∈ V, M.mass i = M.mass j) →
      ¬ ∃ ε₀ : Fin ν → ℤˣ, ∀ e ∈ G, e.i ∈ V → e.ε = ε₀ ∨ e.ε = -ε₀)
    {T : Set (M.sub V S hS).Symbol} (hT : ∀ e ∈ G, e.i ∈ V → ∃ e' ∈ T, (e'.i : ι) = e.i ∧
      (e'.j : ι) = e.j ∧ ∀ s ∉ S, e'.ε s = e.ε s) : (M.sub V S hS).BoxRich T := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨x, hx⟩ ⟨y, hy⟩
    have key : ∀ z, Relation.ReflTransGen
        (fun u w => ∃ e ∈ G, (e.i = u ∧ e.j = w) ∨ (e.i = w ∧ e.j = u)) x z → ∃ hz : z ∈ V,
          Relation.ReflTransGen (fun u w : V => ∃ e ∈ T, (e.i = u ∧ e.j = w) ∨
            (e.i = w ∧ e.j = u)) ⟨x, hx⟩ ⟨z, hz⟩ := by
      intro z h
      induction h with
      | refl => exact ⟨hx, Relation.ReflTransGen.refl⟩
      | tail _ h2 ih =>
        obtain ⟨hy', ih⟩ := ih
        obtain ⟨e, he, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h2
        · obtain ⟨e', he', hi, hj, -⟩ := hT e he hy'
          exact ⟨(hG e he).1 hy', ih.tail ⟨e', he', Or.inl ⟨Subtype.ext hi, Subtype.ext hj⟩⟩⟩
        · obtain ⟨e', he', hi, hj, -⟩ := hT e he ((hG e he).2 hy')
          exact ⟨(hG e he).2 hy', ih.tail ⟨e', he', Or.inr ⟨Subtype.ext hi, Subtype.ext hj⟩⟩⟩
    exact (key y (hconn x hx y hy)).2
  · rintro s hs ⟨σ, hσ⟩
    obtain ⟨hs1, hs2⟩ := Finset.mem_sdiff.1 hs
    refine hbal s hs1 hs2 ⟨fun z => if hz : z ∈ V then σ ⟨z, hz⟩ else 1, fun e he hi => ?_⟩
    obtain ⟨e', he', h1, h2, h3⟩ := hT e he hi
    have h4 := hσ e' he'
    have hj := (hG e he).1 hi
    have h5 : e'.i = ⟨e.i, hi⟩ := Subtype.ext h1
    have h6 : e'.j = ⟨e.j, hj⟩ := Subtype.ext h2
    rw [h3 s hs2, h5, h6] at h4
    simpa only [dite_eq_left hi, dite_eq_left hj] using h4
  · rintro ⟨h1, h2, h3, ε₀, h4⟩
    change M.box \ S = Finset.univ at h2
    have h5 : S = ∅ := Finset.eq_empty_of_forall_notMem fun s hs =>
      (Finset.mem_sdiff.1 (h2 ▸ Finset.mem_univ s : s ∈ M.box \ S)).2 hs
    subst h5
    rw [Fintype.card_coe] at h1
    refine hanti h1 (by simpa using h2) rfl (fun i hi j hj => h3 ⟨i, hi⟩ ⟨j, hj⟩)
      ⟨ε₀, fun e he hi => ?_⟩
    obtain ⟨e', he', -, -, h6⟩ := hT e he hi
    have h7 : e.ε = e'.ε := funext fun s => (h6 s (Finset.notMem_empty s)).symm
    rw [h7]
    exact h4 e' he'

/-- A forward orbit that is not rich and has infinitely many collisions has, from some time on, a finest
type. -/
theorem exists_exact_mode {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ioi 0) q v)
    (h : ¬ M.RichForward q v) (hinf : ∀ a : ℝ, (M.symbolsOn (Ioi a) q v).Nonempty) :
    ∃ (m : TailMode M) (a : ℝ), 0 < a ∧ m.Proper ∧ m.Exact q v a := by
  obtain ⟨a, ha, hrec⟩ := exmd_exists_recurrent (M := M) q v
  set G := M.symbolsOn (Ioi a) q v with hG
  have hrega : M.IsURegularTrajectoryOn (Ioi a) q v := fun t ht => hreg t (ha.trans ht)
  obtain ⟨e₀, he₀⟩ := hinf a
  obtain ⟨s₀⟩ := exmd_axis he₀
  obtain ⟨m, hedge, hconn, hsign, hmax, hpar, hanti⟩ := exmd_exists_type G
  refine ⟨m, a, ha, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · -- the balls of a symbol lie in one cluster
    obtain ⟨V, hV, hi⟩ := m.cover e₀.i
    exact ⟨V, hV, Finset.one_lt_card.2 ⟨_, hi, _, (hedge V hV e₀ he₀).1 hi, e₀.ne⟩⟩
  · -- one cluster without balanced axes that is not antipodal would be rich
    by_contra hcon
    push Not at hcon
    obtain ⟨h1, h2, h3⟩ := hcon
    obtain ⟨V, hV, hi⟩ := m.cover e₀.i
    have hall : ∀ x, x ∈ V := by
      intro x
      obtain ⟨V', hV', hx⟩ := m.cover x
      have h4 : m.parts.card ≤ 1 := by omega
      rwa [Finset.card_le_one.1 h4 V hV V' hV']
    have hcard : 2 ≤ V.card :=
      Finset.one_lt_card.2 ⟨_, hi, _, (hedge V hV e₀ he₀).1 hi, e₀.ne⟩
    have hbal : m.bal V = ∅ := by simpa using h2 V hV hcard
    have hVA : V ∉ m.anti := by simp [h3]
    refine h (exmd_richForward hrec ⟨fun x y => hconn V hV x (hall x) y (hall y), ?_, ?_⟩)
    · rintro s hs ⟨σ, hσ⟩
      exact hmax V hV hcard s hs (by simp [hbal]) ⟨σ, fun e he _ => hσ e he⟩
    · rintro ⟨h4, h5, h6, ε₀, h7⟩
      have h8 : V = Finset.univ := Finset.eq_univ_iff_forall.2 hall
      exact hanti V hV hVA (by rw [h8, Finset.card_univ, h4]) h5 hbal (fun i _ j _ => h6 i j)
        ⟨ε₀, fun e he _ => h7 e he⟩
  · -- all symbols belong to the type
    intro e he
    obtain ⟨V, hV, hi⟩ := m.cover e.i
    exact ⟨V, hV, hi, (hedge V hV e he).1 hi, fun s hs => hsign V hV s hs e he hi,
      fun hVA => hpar V hVA e he hi⟩
  · -- the clusters are rich
    intro V hV hcard hVA a'
    obtain ⟨b, hb, hGb⟩ := exmd_exists_block hrec (max a a')
    refine ⟨b, (le_max_right _ _).trans_lt hb, ?_⟩
    refine exmd_boxRich_mono (symbolsOn_mono (Ioc_subset_Ioc_left (le_max_right a a')))
      (exmd_small_boxRich (m.bal_sub V) (hedge V hV) (hconn V hV) (hmax V hV hcard)
        (hanti V hV hVA) fun e he hi => ?_)
    exact exmd_cluster_symbol hrega (m.bal_sub V) (hedge V hV)
      (fun e he hi s hs => hsign V hV s hs e he hi)
      (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi (le_max_left a a'))) (hGb he) hi
  · -- both parities of an antipodal pair recur
    intro V hVA b a'
    by_contra hcon
    push Not at hcon
    have hV := m.anti_sub hVA
    obtain ⟨h1, h2, h3, -⟩ := m.anti_pair V hVA
    refine hmax V hV h1.ge s₀ (h2 ▸ Finset.mem_univ s₀) (by simp [h3])
      (exmd_single_parity h1 (hedge V hV) (ε₁ := -(b • m.par V)) (fun e he hi => ?_) s₀)
    have h4 := hcon e (hrec e he a') hi
    rcases Int.units_eq_one_or b with rfl | rfl
    · rw [one_smul] at h4 ⊢
      exact (hpar V hVA e he hi).resolve_left h4
    · have h5 : (-1 : ℤˣ) • m.par V = -m.par V := by
        ext s
        simp
      rw [h5] at h4 ⊢
      rw [neg_neg]
      exact (hpar V hVA e he hi).resolve_right h4

end Model

end HardBallsBox
