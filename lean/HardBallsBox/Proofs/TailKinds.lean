-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.Trajectory
public import HardBallsBox.Proofs.Coercivity

/-!
# The three kinds of non-rich tails and their reduction to smaller systems

A forward orbit that is not rich has, after some time, no rich block at all. Its blocks increase, and
there are only finitely many ways in which a block can fail to be rich, so one of them applies to all
symbols after that time.

For the reduction to the smaller systems we consider an increasing embedding of the balls of a system
`M'` into those of a system `M`, with the same masses, the same radius and the same periods, and with
signs on the axes. It maps configurations of `M` linearly to configurations of `M'`: forget the other
balls and change the signs of the coordinates. Every contact of `M'` comes from a contact of `M`, the
relative vectors differ only by signs of the coordinates, and the reflections correspond to each
other. A contact of `M` between two forgotten balls does not change the velocities of the others.
Hence regular trajectories are mapped to regular trajectories, provided that every collision takes
place either between two forgotten balls or at a contact of `M'`.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

namespace Kind

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Non-rich tails -/

/-- If an increasing family of sets has, for every late index, one of finitely many properties that are
inherited by subsets, then one of these properties holds for all indices. -/
theorem kind_exists_uniform {W α : Type*} [Finite W] {T : ℝ → Set α} (hT : Monotone T) (a : ℝ)
    (Q : W → Prop) (P : W → α → Prop) (h : ∀ b > a, ∃ w, Q w ∧ ∀ e ∈ T b, P w e) :
    ∃ w, Q w ∧ ∀ b, ∀ e ∈ T b, P w e := by
  by_contra hcon
  have h1 : ∀ w, ∃ b, Q w → ∃ e ∈ T b, ¬ P w e := by
    intro w
    by_contra h2
    push Not at h2
    exact hcon ⟨w, (h2 0).1, fun b => (h2 b).2⟩
  choose b hb using h1
  obtain ⟨B, hB⟩ := Finite.exists_le b
  obtain ⟨w, hw, h2⟩ := h (max B (a + 1)) (lt_of_lt_of_le (lt_add_one a) (le_max_right _ _))
  obtain ⟨e, he, hne⟩ := hb w hw
  exact hne (h2 e (hT ((hB w).trans (le_max_left _ _)) he))

/-- The three ways in which a set of symbols can fail to be rich. -/
theorem kind_of_not_boxRich {T : Set M.Symbol} (h : ¬ M.BoxRich T) :
    (∃ V : Finset ι, (V.Nonempty ∧ Vᶜ.Nonempty) ∧ ∀ e ∈ T, (e.i ∈ V ↔ e.j ∈ V)) ∨
      (∃ s ∈ M.box, ∃ σ : ι → ℤˣ, ∀ e ∈ T, e.ε s = σ e.i * σ e.j) ∨
      ((Fintype.card ι = 2 ∧ M.box = Finset.univ ∧ ∀ i j, M.mass i = M.mass j) ∧
        ∃ ε₀ : Fin ν → ℤˣ, ∀ e ∈ T, e.ε = ε₀ ∨ e.ε = -ε₀) := by
  classical
  by_cases h1 : M.SymbolsConnected T
  · by_cases h2 : ∃ s ∈ M.box, M.ParityBalanced T s
    · exact Or.inr (Or.inl h2)
    · refine Or.inr (Or.inr ?_)
      by_contra h3
      exact h ⟨h1, fun s hs hb => h2 ⟨s, hs, hb⟩, fun h4 => h3 ⟨⟨h4.1, h4.2.1, h4.2.2.1⟩, h4.2.2.2⟩⟩
  · left
    unfold SymbolsConnected at h1
    push Not at h1
    obtain ⟨a, b, hab⟩ := h1
    refine ⟨Finset.univ.filter fun x => Relation.ReflTransGen
      (fun u w => ∃ e ∈ T, (e.i = u ∧ e.j = w) ∨ (e.i = w ∧ e.j = u)) a x,
      ⟨⟨a, ?_⟩, ⟨b, ?_⟩⟩, fun e he => ?_⟩
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, Relation.ReflTransGen.refl⟩
    · exact Finset.mem_compl.2 fun hb => hab (Finset.mem_filter.1 hb).2
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h => h.tail ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩, fun h => h.tail ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩

/-- After some time all symbols of a forward orbit that is not rich belong to one of three kinds of
alphabets: the balls split into two clusters without mutual collisions, or the parities of one axis
with walls are balanced, or there are two equal balls and only one antipodal pair of parities. -/
theorem nonrich_kinds {q v : ℝ → Conf ι ν} (h : ¬ M.RichForward q v) :
    ∃ a : ℝ, (∃ V : Finset ι, V.Nonempty ∧ Vᶜ.Nonempty ∧
        ∀ e ∈ M.symbolsOn (Ioi a) q v, (e.i ∈ V ↔ e.j ∈ V)) ∨
      (∃ s ∈ M.box, ∃ σ : ι → ℤˣ, ∀ e ∈ M.symbolsOn (Ioi a) q v, e.ε s = σ e.i * σ e.j) ∨
      (Fintype.card ι = 2 ∧ M.box = Finset.univ ∧ (∀ i j, M.mass i = M.mass j) ∧
        ∃ ε₀ : Fin ν → ℤˣ, ∀ e ∈ M.symbolsOn (Ioi a) q v, e.ε = ε₀ ∨ e.ε = -ε₀) := by
  unfold RichForward at h
  push Not at h
  obtain ⟨a, ha⟩ := h
  refine ⟨a, ?_⟩
  have hT : Monotone fun b => M.symbolsOn (Ioc a b) q v :=
    fun b c hbc => symbolsOn_mono (Ioc_subset_Ioc_right hbc)
  have hU : ∀ e ∈ M.symbolsOn (Ioi a) q v, ∃ b, e ∈ M.symbolsOn (Ioc a b) q v := by
    rintro e ⟨t, ht, h⟩
    exact ⟨t, t, ⟨ht, le_rfl⟩, h⟩
  obtain ⟨w, hQ, hP⟩ := kind_exists_uniform
    (W := Finset ι ⊕ (Fin ν × (ι → ℤˣ)) ⊕ (Fin ν → ℤˣ)) hT a
    (Sum.elim (fun V => V.Nonempty ∧ Vᶜ.Nonempty) (Sum.elim (fun x => x.1 ∈ M.box)
      fun _ => Fintype.card ι = 2 ∧ M.box = Finset.univ ∧ ∀ i j, M.mass i = M.mass j))
    (Sum.elim (fun V e => (e.i ∈ V ↔ e.j ∈ V)) (Sum.elim (fun x e => e.ε x.1 = x.2 e.i * x.2 e.j)
      fun ε₀ e => e.ε = ε₀ ∨ e.ε = -ε₀)) fun b hb => by
    rcases kind_of_not_boxRich (ha b hb) with ⟨V, h1, h2⟩ | ⟨s, hs, σ, h2⟩ | ⟨h1, ε₀, h2⟩
    · exact ⟨Sum.inl V, h1, h2⟩
    · exact ⟨Sum.inr (Sum.inl (s, σ)), hs, h2⟩
    · exact ⟨Sum.inr (Sum.inr ε₀), h1, h2⟩
  rcases w with V | ⟨s, σ⟩ | ε₀
  · refine Or.inl ⟨V, hQ.1, hQ.2, fun e he => ?_⟩
    obtain ⟨b, hb⟩ := hU e he
    exact hP b e hb
  · refine Or.inr (Or.inl ⟨s, hQ, σ, fun e he => ?_⟩)
    obtain ⟨b, hb⟩ := hU e he
    exact hP b e hb
  · refine Or.inr (Or.inr ⟨hQ.1, hQ.2.1, hQ.2.2, ε₀, fun e he => ?_⟩)
    obtain ⟨b, hb⟩ := hU e he
    exact hP b e hb

/-! ### Changes of signs of the coordinates -/

theorem kind_symbol_ext {e e' : M.Symbol} (hi : e.i = e'.i) (hj : e.j = e'.j) (hε : e.ε = e'.ε) :
    e = e' := by
  cases e; cases e'; simp_all

/-- The change of the signs of the coordinates of a vector. -/
@[expose] noncomputable def signDiag (τ : Fin ν → ℤˣ) :
    EuclideanSpace ℝ (Fin ν) →ₗ[ℝ] EuclideanSpace ℝ (Fin ν) where
  toFun z := WithLp.toLp 2 fun s => ((τ s : ℤ) : ℝ) * z s
  map_add' u w := by ext s; simp [mul_add]
  map_smul' c w := by ext s; simp; ring

theorem signDiag_apply (τ : Fin ν → ℤˣ) (z : EuclideanSpace ℝ (Fin ν)) (s : Fin ν) :
    signDiag τ z s = ((τ s : ℤ) : ℝ) * z s := rfl

theorem inner_signDiag (τ : Fin ν → ℤˣ) (z z' : EuclideanSpace ℝ (Fin ν)) :
    inner ℝ (signDiag τ z) (signDiag τ z') = inner ℝ z z' := by
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [signDiag_apply, signDiag_apply]
  simp only [RCLike.inner_apply, conj_trivial]
  linear_combination (z s * z' s) * unit_sq (τ s)

theorem norm_signDiag (τ : Fin ν → ℤˣ) (z : EuclideanSpace ℝ (Fin ν)) :
    ‖signDiag τ z‖ = ‖z‖ := by
  rw [norm_eq_sqrt_real_inner, inner_signDiag, ← norm_eq_sqrt_real_inner]

/-! ### Signed embeddings of a smaller system -/

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {M' : Model κ ν}

/-- An increasing embedding of the balls of `M'` into the balls of `M`, with a sign for every ball and
every axis. Masses, radius and periods agree, the axes with walls of `M'` have walls in `M`, and the
signs are trivial on the periodic axes of `M`. -/
structure SignedEmbedding (M : Model ι ν) (M' : Model κ ν) where
  /-- the embedding of the balls -/
  f : κ → ι
  /-- the signs -/
  σ : κ → Fin ν → ℤˣ
  mono : StrictMono f
  mass : ∀ k, M'.mass k = M.mass (f k)
  radius : M'.radius = M.radius
  period : ∀ s, M'.period s = M.period s
  box : M'.box ⊆ M.box
  sign : ∀ s ∉ M.box, ∀ k, σ k s = 1

namespace SignedEmbedding

variable (E : SignedEmbedding M M')

/-- The restriction to the balls of `M'`, with the change of signs. -/
@[expose] noncomputable def map : Conf ι ν →ₗ[ℝ] Conf κ ν where
  toFun q k := WithLp.toLp 2 fun s => ((E.σ k s : ℤ) : ℝ) * q (E.f k) s
  map_add' u w := by ext k s; simp [mul_add]
  map_smul' c w := by ext k s; simp; ring

theorem map_apply (q : Conf ι ν) (k : κ) (s : Fin ν) :
    E.map q k s = ((E.σ k s : ℤ) : ℝ) * q (E.f k) s := rfl

/-- The symbol of `M` that belongs to a symbol of `M'`. -/
@[expose] def sym (e : M'.Symbol) : M.Symbol where
  i := E.f e.i
  j := E.f e.j
  ε s := E.σ e.i s * e.ε s * E.σ e.j s
  ne h := e.ne (E.mono.injective h)
  parity s hs := by
    change E.σ e.i s * e.ε s * E.σ e.j s = 1
    rw [E.sign s hs, E.sign s hs, e.parity s fun h => hs (E.box h), one_mul, one_mul]

/-- The contact of `M` that belongs to a contact of `M'`. -/
@[expose] def contact (c : M'.Contact) : M.Contact where
  e := E.sym c.e
  n s := (E.σ c.e.i s : ℤ) * c.n s
  lt := E.mono c.lt

theorem contact_injective : Function.Injective E.contact := by
  rintro ⟨⟨i, j, ε, h1, h2⟩, n, h3⟩ ⟨⟨i', j', ε', h1', h2'⟩, n', h3'⟩ h
  have he : E.sym ⟨i, j, ε, h1, h2⟩ = E.sym ⟨i', j', ε', h1', h2'⟩ := congrArg Contact.e h
  have hi : i = i' := E.mono.injective (congrArg Symbol.i he)
  have hj : j = j' := E.mono.injective (congrArg Symbol.j he)
  subst hi hj
  have hε : ε = ε' := by
    funext s
    have h4 : E.σ i s * ε s * E.σ j s = E.σ i s * ε' s * E.σ j s :=
      congrFun (congrArg Symbol.ε he) s
    exact mul_left_cancel (mul_right_cancel h4)
  subst hε
  have hn : n = n' := by
    funext s
    have h4 : (E.σ i s : ℤ) * n s = (E.σ i s : ℤ) * n' s := congrFun (congrArg Contact.n h) s
    exact mul_left_cancel₀ (E.σ i s).ne_zero h4
  subst hn
  rfl

/-- A contact of `M` between two balls of `M'` comes from a contact of `M'`, if its parities, corrected
by the signs, are trivial on the periodic axes of `M'`. -/
theorem exists_contact (c : M.Contact) {k l : κ} (hk : E.f k = c.e.i) (hl : E.f l = c.e.j)
    (hp : ∀ s ∉ M'.box, E.σ k s * c.e.ε s * E.σ l s = 1) : ∃ c', E.contact c' = c := by
  obtain ⟨⟨i, j, ε, h1, h2⟩, n, h3⟩ := c
  simp only at hk hl hp h3
  subst hk hl
  refine ⟨⟨⟨k, l, fun s => E.σ k s * ε s * E.σ l s, fun h => h1 (congrArg E.f h), hp⟩,
    fun s => (E.σ k s : ℤ) * n s, E.mono.lt_iff_lt.1 h3⟩,
    Contact.ext' (kind_symbol_ext rfl rfl ?_) ?_⟩
  · funext s
    change E.σ k s * (E.σ k s * ε s * E.σ l s) * E.σ l s = ε s
    rcases Int.units_eq_one_or (E.σ k s) with h | h <;>
      rcases Int.units_eq_one_or (E.σ l s) with h' | h' <;> simp [h, h']
  · funext s
    change (E.σ k s : ℤ) * ((E.σ k s : ℤ) * n s) = n s
    rcases Int.units_eq_one_or (E.σ k s) with h | h <;> simp [h]

theorem relVel_map (e : M'.Symbol) (w : Conf ι ν) :
    e.relVel (E.map w) = signDiag (E.σ e.i) ((E.sym e).relVel w) := by
  ext s
  change ((E.σ e.i s : ℤ) : ℝ) * w (E.f e.i) s -
      ((e.ε s : ℤ) : ℝ) * (((E.σ e.j s : ℤ) : ℝ) * w (E.f e.j) s) =
    ((E.σ e.i s : ℤ) : ℝ) * (w (E.f e.i) s -
      (((E.σ e.i s * e.ε s * E.σ e.j s : ℤˣ) : ℤ) : ℝ) * w (E.f e.j) s)
  push_cast
  linear_combination
    (((e.ε s : ℤ) : ℝ) * ((E.σ e.j s : ℤ) : ℝ) * w (E.f e.j) s) * unit_sq (E.σ e.i s)

theorem rel_map (c : M'.Contact) (q : Conf ι ν) :
    c.rel (E.map q) = signDiag (E.σ c.e.i) ((E.contact c).rel q) := by
  have h1 : c.rel (E.map q) = c.e.relVel (E.map q) - M'.shiftVec c.n := rfl
  have h2 : (E.contact c).rel q = (E.sym c.e).relVel q - M.shiftVec (E.contact c).n := rfl
  rw [h1, h2, map_sub, relVel_map]
  congr 1
  ext s
  change (c.n s : ℝ) * M'.period s =
    ((E.σ c.e.i s : ℤ) : ℝ) * ((((E.σ c.e.i s : ℤ) * c.n s : ℤ) : ℝ) * M.period s)
  rw [E.period]
  push_cast
  linear_combination (-((c.n s : ℝ) * M.period s)) * unit_sq (E.σ c.e.i s)

theorem norm_rel_map (c : M'.Contact) (q : Conf ι ν) :
    ‖c.rel (E.map q)‖ = ‖(E.contact c).rel q‖ := by
  rw [rel_map, norm_signDiag]

theorem redMass_sym (e : M'.Symbol) : (E.sym e).redMass = e.redMass := by
  unfold Symbol.redMass
  rw [E.mass, E.mass]
  rfl

theorem single_f (l k : κ) (x : EuclideanSpace ℝ (Fin ν)) :
    (Pi.single (E.f l) x : Conf ι ν) (E.f k) = (Pi.single l x : Conf κ ν) k := by
  rcases eq_or_ne k l with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne (E.mono.injective.ne h), Pi.single_eq_of_ne h]

theorem map_gen (e : M'.Symbol) (s : Fin ν) :
    E.map ((E.sym e).gen s) = ((E.σ e.i s : ℤ) : ℝ) • e.gen s := by
  ext k t
  have h1 : (E.sym e).gen s (E.f k) =
      (Pi.single e.i ((M'.mass e.i)⁻¹ • EuclideanSpace.single s (1 : ℝ)) : Conf κ ν) k -
      (Pi.single e.j (((((E.sym e).ε s : ℤ) : ℝ) * (M'.mass e.j)⁻¹) •
        EuclideanSpace.single s (1 : ℝ)) : Conf κ ν) k := by
    rw [← E.single_f, ← E.single_f, E.mass, E.mass]
    rfl
  have h2 : e.gen s k = (Pi.single e.i ((M'.mass e.i)⁻¹ • EuclideanSpace.single s (1 : ℝ)) :
      Conf κ ν) k - (Pi.single e.j ((((e.ε s : ℤ) : ℝ) * (M'.mass e.j)⁻¹) •
        EuclideanSpace.single s (1 : ℝ)) : Conf κ ν) k := rfl
  have h3 : (((E.sym e).ε s : ℤ) : ℝ) =
      ((E.σ e.i s : ℤ) : ℝ) * ((e.ε s : ℤ) : ℝ) * ((E.σ e.j s : ℤ) : ℝ) := by
    change (((E.σ e.i s * e.ε s * E.σ e.j s : ℤˣ) : ℤ) : ℝ) = _
    push_cast
    ring
  rw [map_apply, h1, Pi.smul_apply, PiLp.smul_apply, h2, h3, smul_eq_mul]
  rcases eq_or_ne t s with rfl | hts
  · rcases eq_or_ne k e.i with rfl | hki
    · rw [Pi.single_eq_same, Pi.single_eq_of_ne e.ne, Pi.single_eq_of_ne e.ne]
    · rcases eq_or_ne k e.j with rfl | hkj
      · rw [Pi.single_eq_of_ne hki, Pi.single_eq_same, Pi.single_eq_same]
        simp only [PiLp.sub_apply, PiLp.zero_apply, PiLp.smul_apply, smul_eq_mul,
          PiLp.single_apply, ite_true]
        linear_combination (-(((E.σ e.i t : ℤ) : ℝ) * ((e.ε t : ℤ) : ℝ) * (M'.mass e.j)⁻¹)) *
          unit_sq (E.σ e.j t)
      · rw [Pi.single_eq_of_ne hki, Pi.single_eq_of_ne hkj, Pi.single_eq_of_ne hkj]
        simp
  · have h4 : ∀ (l : κ) (r : ℝ),
        (Pi.single l (r • EuclideanSpace.single s (1 : ℝ)) : Conf κ ν) k t = 0 := by
      intro l r
      rcases eq_or_ne k l with rfl | hkl
      · rw [Pi.single_eq_same]; simp [hts]
      · rw [Pi.single_eq_of_ne hkl]; rfl
    simp only [PiLp.sub_apply, h4, sub_zero, mul_zero]

theorem map_lift (e : M'.Symbol) (z : EuclideanSpace ℝ (Fin ν)) :
    E.map ((E.sym e).lift z) = e.lift (signDiag (E.σ e.i) z) := by
  have h1 : (E.sym e).lift z = (E.sym e).redMass • ∑ s, z s • (E.sym e).gen s := rfl
  have h2 : e.lift (signDiag (E.σ e.i) z) =
      e.redMass • ∑ s, signDiag (E.σ e.i) z s • e.gen s := rfl
  rw [h1, h2, map_smul, map_sum, redMass_sym]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, map_gen, signDiag_apply, smul_smul, mul_comm]

/-- The reflections correspond to each other. -/
theorem out_map (c : M'.Contact) (q w : Conf ι ν) :
    c.out (E.map q) (E.map w) = E.map ((E.contact c).out q w) := by
  have h1 : (E.contact c).e = E.sym c.e := rfl
  rw [Contact.out_eq, Contact.out_eq, map_sub, map_smul, h1, map_lift, rel_map, relVel_map,
    inner_signDiag, E.radius]

theorem inner_rel_map (c : M'.Contact) (q w : Conf ι ν) :
    inner ℝ (c.rel (E.map q)) (c.e.relVel (E.map w)) =
      inner ℝ ((E.contact c).rel q) ((E.contact c).e.relVel w) := by
  rw [rel_map, relVel_map, inner_signDiag]
  rfl

/-- A collision of two forgotten balls does not change the velocities of the others. -/
theorem map_out_of_ne {c : M.Contact} (hc : ∀ k, E.f k ≠ c.e.i ∧ E.f k ≠ c.e.j) (q w : Conf ι ν) :
    E.map (c.out q w) = E.map w := by
  have h1 : ∀ s, E.map (c.e.gen s) = 0 := by
    intro s
    ext k t
    rw [map_apply]
    have h2 : c.e.gen s (E.f k) = 0 := by
      change (Pi.single c.e.i _ : Conf ι ν) (E.f k) - (Pi.single c.e.j _ : Conf ι ν) (E.f k) = 0
      rw [Pi.single_eq_of_ne (hc k).1, Pi.single_eq_of_ne (hc k).2, sub_zero]
    rw [h2]
    simp
  have h3 : ∀ z, E.map (c.e.lift z) = 0 := by
    intro z
    have h4 : c.e.lift z = c.e.redMass • ∑ s, z s • c.e.gen s := rfl
    rw [h4, map_smul, map_sum]
    simp [h1]
  rw [c.out_eq, map_sub, map_smul, h3, smul_zero, sub_zero]

theorem map_strict {q : Conf ι ν} (h : M.UStrict q) : M'.UStrict (E.map q) := by
  intro c
  rw [norm_rel_map, E.radius]
  exact h _

theorem map_only {c : M'.Contact} {q : Conf ι ν} (h : (E.contact c).Only q) :
    c.Only (E.map q) := by
  refine ⟨by rw [norm_rel_map, E.radius]; exact h.1, fun c' hc => ?_⟩
  rw [norm_rel_map, E.radius]
  exact h.2 _ (E.contact_injective.ne hc)

theorem map_strict_of_only {c : M.Contact} (hc : ∀ k, E.f k ≠ c.e.i ∧ E.f k ≠ c.e.j)
    {q : Conf ι ν} (h : c.Only q) : M'.UStrict (E.map q) := by
  intro c'
  rw [norm_rel_map, E.radius]
  refine h.2 _ fun h1 => (hc c'.e.i).1 ?_
  rw [← h1]
  rfl

/-- Regular trajectories are mapped to regular trajectories, if every collision takes place between two
forgotten balls or at a contact of the smaller system. -/
theorem trajectory {I : Set ℝ} {q v : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn I q v)
    (hT : ∀ c : M.Contact, c.e ∈ M.symbolsOn I q v →
      (∃ c', E.contact c' = c) ∨ ∀ k, E.f k ≠ c.e.i ∧ E.f k ≠ c.e.j) :
    M'.IsURegularTrajectoryOn I (fun t => E.map (q t)) (fun t => E.map (v t)) := by
  rw [regularOn_iff]
  intro t ht
  obtain ⟨vm, ε, hε, hl, hr, hc⟩ := (regularOn_iff _ _ _).1 h t ht
  refine ⟨E.map vm, ε, hε, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hl u hu
    exact ⟨congrArg E.map h1, (congrArg E.map h2).trans (by rw [map_add, map_smul])⟩
  · obtain ⟨h1, h2⟩ := hr u hu
    exact ⟨congrArg E.map h1, (congrArg E.map h2).trans (by rw [map_add, map_smul])⟩
  · rcases hc with ⟨h1, h2⟩ | ⟨c, h1, h2, h3⟩
    · exact Or.inl ⟨congrArg E.map h1, E.map_strict h2⟩
    · have h0 := (mem_symbolsOn_iff h subset_rfl c.e).2 ⟨t, ht, c, rfl, h1.1⟩
      rcases hT c h0 with ⟨c', rfl⟩ | h4
      · exact Or.inr ⟨c', E.map_only h1, (E.inner_rel_map c' (q t) vm).trans_lt h2,
          (congrArg E.map h3).trans (E.out_map c' (q t) vm).symm⟩
      · exact Or.inl ⟨(congrArg E.map h3).trans (E.map_out_of_ne h4 (q t) vm),
          E.map_strict_of_only h4 h1⟩

end SignedEmbedding

/-! ### The members of the inductive family -/

/-- The periods do not change in the inductive family. -/
theorem kind_period_sub (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box) (s : Fin ν) :
    (M.sub V S hS).period s = M.period s := by
  by_cases h1 : s ∈ S
  · have h2 := hS h1
    simp [period, width, sub, h1, h2]
  · by_cases h2 : s ∈ M.box <;> simp [period, width, sub, h1, h2]

/-- The embedding of the balls of `V`, with signs that are trivial on the periodic axes. -/
@[expose] def embedSub (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box) (σ : V → Fin ν → ℤˣ)
    (hσ : ∀ s ∉ M.box, ∀ k, σ k s = 1) : SignedEmbedding M (M.sub V S hS) where
  f := Subtype.val
  σ := σ
  mono := fun _ _ h => h
  mass _ := rfl
  radius := rfl
  period := kind_period_sub V S hS
  box := Finset.sdiff_subset
  sign := hσ

/-- The balls of a cluster without collisions with the other balls follow a regular trajectory of the
smaller system. -/
theorem cluster_trajectory {q v : ℝ → Conf ι ν} {a : ℝ}
    (h : M.IsURegularTrajectoryOn (Ioi a) q v) {V : Finset ι}
    (hV : ∀ e ∈ M.symbolsOn (Ioi a) q v, (e.i ∈ V ↔ e.j ∈ V)) :
    (M.sub V ∅ (Finset.empty_subset _)).IsURegularTrajectoryOn (Ioi a)
      (fun t i => q t i) (fun t i => v t i) := by
  set E := embedSub (M := M) V ∅ (Finset.empty_subset _) (fun _ _ => 1) fun _ _ _ => rfl with hE
  have hmap : ∀ p : Conf ι ν, E.map p = fun i : V => p i := by
    intro p
    ext k s
    rw [E.map_apply]
    simp [hE, embedSub]
  have h1 := E.trajectory h fun c hc => ?_
  · simpa only [hmap] using h1
  by_cases hi : c.e.i ∈ V
  · left
    refine E.exists_contact c (k := ⟨c.e.i, hi⟩) (l := ⟨c.e.j, (hV _ hc).1 hi⟩) rfl rfl
      fun s hs => ?_
    have h2 : s ∉ M.box := fun h3 => hs (Finset.mem_sdiff.2 ⟨h3, Finset.notMem_empty s⟩)
    change 1 * c.e.ε s * 1 = 1
    rw [c.e.parity s h2, one_mul, one_mul]
  · right
    intro k
    exact ⟨fun h2 => hi (h2 ▸ k.2), fun h2 => hi ((hV _ hc).2 (h2 ▸ k.2))⟩

/-- When the parities of the axis `s` are balanced, a change of signs turns the trajectory into one of
the smaller system in which this axis is periodic. -/
theorem balanced_trajectory {q v : ℝ → Conf ι ν} {a : ℝ}
    (h : M.IsURegularTrajectoryOn (Ioi a) q v) {s : Fin ν} (hs : s ∈ M.box) {σ : ι → ℤˣ}
    (hσ : ∀ e ∈ M.symbolsOn (Ioi a) q v, e.ε s = σ e.i * σ e.j) :
    (M.sub Finset.univ {s} (Finset.singleton_subset_iff.2 hs)).IsURegularTrajectoryOn (Ioi a)
      (fun t => signFlip s σ (q t)) (fun t => signFlip s σ (v t)) := by
  set E := embedSub (M := M) Finset.univ {s} (Finset.singleton_subset_iff.2 hs)
    (fun k s' => if s' = s then σ k else 1)
    (fun s' hs' k => by
      have h1 : s' ≠ s := fun h2 => hs' (by rw [h2]; exact hs)
      simp [h1]) with hE
  have hmap : ∀ p : Conf ι ν, E.map p = signFlip s σ p := by
    intro p
    ext k s'
    rw [E.map_apply]
    change (((if s' = s then σ k else 1 : ℤˣ) : ℤ) : ℝ) * p k s' =
      if s' = s then ((σ k : ℤ) : ℝ) * p k s' else p k s'
    split_ifs <;> simp
  have h1 := E.trajectory h fun c hc => ?_
  · simpa only [hmap] using h1
  left
  refine E.exists_contact c (k := ⟨c.e.i, Finset.mem_univ _⟩) (l := ⟨c.e.j, Finset.mem_univ _⟩)
    rfl rfl fun s' hs' => ?_
  change (if s' = s then σ c.e.i else 1) * c.e.ε s' * (if s' = s then σ c.e.j else 1) = 1
  split_ifs with h2
  · rw [h2, hσ _ hc]
    rcases Int.units_eq_one_or (σ c.e.i) with h3 | h3 <;>
      rcases Int.units_eq_one_or (σ c.e.j) with h4 | h4 <;> simp [h3, h4]
  · have h3 : s' ∉ M.box := fun h4 =>
      hs' (Finset.mem_sdiff.2 ⟨h4, fun h5 => h2 (Finset.mem_singleton.1 h5)⟩)
    rw [c.e.parity s' h3, one_mul, one_mul]

end Kind

alias nonrich_kinds := Kind.nonrich_kinds
alias cluster_trajectory := Kind.cluster_trajectory
alias balanced_trajectory := Kind.balanced_trajectory

end Model

end HardBallsBox
