-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.SignFlips
public import HardBallsBox.Proofs.TailKinds
public import HardBallsBox.Proofs.RankFamily
public import HardBallsBox.Proofs.OutgoingSufficient

/-!
# Neutral spaces of orbits with balanced parities

When the parities of a forward orbit are balanced on the axes in `S`, a change of signs maps the orbit
to an orbit of the smaller system in which these axes are periodic. The contacts, the words and the
transported relative projections correspond to each other. When the orbit is rich in the smaller
system, the neutral space of a word there is the line of the velocity for states arbitrarily near.
Back in the original system this leaves the line of the velocity and the common translations on the
axes in `S`.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology Module
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Bneu

/-! ### Words under a signed embedding -/

section Words

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] {ν : ℕ}
  {M : Model ι ν} {M' : Model κ ν} (E : Kind.SignedEmbedding M M')

/-- The list of contacts of `M` that belongs to a list of contacts of `M'`. -/
@[expose] def bneuPush (l : List (M'.Contact × ℝ)) : List (M.Contact × ℝ) :=
  l.map fun a => (E.contact a.1, a.2)

theorem bneu_push_fst (l : List (M'.Contact × ℝ)) :
    (bneuPush E l).map Prod.fst = (l.map Prod.fst).map E.contact := by
  simp [bneuPush, Function.comp_def]

theorem bneu_push_totalTime (s : ℝ) (l : List (M'.Contact × ℝ)) :
    totalTime s (bneuPush E l) = totalTime s l := by
  simp [bneuPush, totalTime, Function.comp_def]

theorem bneu_exists_pull (l : List (M.Contact × ℝ)) :
    (∀ a ∈ l, ∃ c', E.contact c' = a.1) → ∃ l', bneuPush E l' = l := by
  induction l with
  | nil => exact fun _ => ⟨[], rfl⟩
  | cons a l ih =>
    intro h
    obtain ⟨l', hl'⟩ := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    obtain ⟨c', hc'⟩ := h a List.mem_cons_self
    refine ⟨(c', a.2) :: l', ?_⟩
    change (E.contact c', a.2) :: bneuPush E l' = a :: l
    rw [hc', hl']

/-- A state that follows contacts coming from `M'` is mapped to a state that follows these contacts. -/
theorem bneu_follows (l : List (M'.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s (bneuPush E l) → Follows (E.map q) (E.map V) s l := by
  induction l with
  | nil =>
    rintro q V s ⟨hs, h⟩
    refine ⟨hs, fun u hu => ?_⟩
    have h1 := E.map_strict (h u hu)
    rwa [map_add, map_smul] at h1
  | cons a l ih =>
    rintro q V s ⟨hs, h1, h2, h3, h4⟩
    have hf : E.map q + s • E.map V = E.map (q + s • V) := by rw [map_add, map_smul]
    refine ⟨hs, fun u hu => ?_, ?_, ?_, ?_⟩
    · have h5 := E.map_strict (h1 u hu)
      rwa [map_add, map_smul] at h5
    · rw [hf]; exact E.map_only h2
    · rw [hf, E.inner_rel_map]; exact h3
    · rw [hf, E.out_map]; exact ih _ _ _ h4

/-- Neutral vectors are mapped to neutral vectors, up to a common translation. -/
theorem bneu_neutral (l : List (M'.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ) (u : Conf ι ν)
    (w : Conf κ ν), u ∈ Word.neutral (wordOf q V s (bneuPush E l)) V → w ∈ M'.velSpace →
    Rfam.SameRel M' w (E.map u) →
    w ∈ Word.neutral (wordOf (E.map q) (E.map V) s l) (E.map V) := by
  induction l with
  | nil => intro q V s u w _ hw _; exact hw
  | cons a l ih =>
    intro q V s u w hu hw hr
    obtain ⟨-, h1, h2⟩ := Word.mem_neutral_cons.1 hu
    have hf : E.map q + s • E.map V = E.map (q + s • V) := by rw [map_add, map_smul]
    have h3 : ∀ z, a.1.out (E.map q + s • E.map V) (E.map z) =
        E.map ((E.contact a.1).out (q + s • V) z) := fun z => by rw [hf, E.out_map]
    refine Word.mem_neutral_cons.2 ⟨hw, ?_, ?_⟩
    · change a.1.e.relVel w ∈ Submodule.span ℝ {a.1.e.relVel (E.map V)}
      rw [hr a.1.e, E.relVel_map, E.relVel_map]
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h1
      exact Submodule.mem_span_singleton.2 ⟨c, by rw [← map_smul]; exact congrArg _ hc⟩
    · change a.1.out (E.map q + s • E.map V) w ∈
        Word.neutral (wordOf (E.map q + s • E.map V) (a.1.out (E.map q + s • E.map V) (E.map V))
          a.2 l) (a.1.out (E.map q + s • E.map V) (E.map V))
      have h4 : Rfam.SameRel M' (a.1.out (E.map q + s • E.map V) w)
          (E.map ((E.contact a.1).out (q + s • V) u)) := by
        rw [← h3]
        exact hr.refl _ _
      have h5 := ih (q + s • V) ((E.contact a.1).out (q + s • V) V) a.2 _ _ h2
        (refl_mem_velSpace _ _ hw) h4
      rw [← hf] at h5
      rwa [h3]

/-- The words of `M` that come from words of `M'`, and their neutral spaces. -/
theorem bneu_word {n : ℕ} {cs : Fin n → M'.Contact} {y : Conf ι ν × Conf ι ν}
    (h : FollowsWord (fun i => E.contact (cs i)) y) :
    FollowsWord cs (E.map y.1, E.map y.2) ∧
      ∀ u ∈ vneutral (fun i => (E.contact (cs i)).e) (pmap (fun i => E.contact (cs i)) y) n,
        ∀ w ∈ M'.velSpace, Rfam.SameRel M' w (E.map u) →
          w ∈ vneutral (fun i => (cs i).e) (pmap cs (E.map y.1, E.map y.2)) n := by
  obtain ⟨h0, s, l, hF, hl⟩ := id h
  have hofn : List.ofFn (fun i => E.contact (cs i)) = (List.ofFn cs).map E.contact := by
    rw [List.map_ofFn]; rfl
  obtain ⟨l', rfl⟩ := bneu_exists_pull E l fun a ha => by
    have h1 : a.1 ∈ l.map Prod.fst := List.mem_map_of_mem ha
    rw [hl, hofn] at h1
    obtain ⟨c', -, hc'⟩ := List.mem_map.1 h1
    exact ⟨c', hc'⟩
  have hl' : l'.map Prod.fst = List.ofFn cs := by
    rw [bneu_push_fst, hofn] at hl
    exact E.contact_injective.list_map hl
  have hF' := bneu_follows E l' _ _ _ hF
  have h' : FollowsWord cs (E.map y.1, E.map y.2) := ⟨E.map_strict h0, s, l', hF', hl'⟩
  refine ⟨h', fun u hu w hw hr => ?_⟩
  rw [vneutral_pmap _ h hF hl] at hu
  rw [vneutral_pmap cs h' hF' hl']
  exact bneu_neutral E l' _ _ _ u w hu hw hr

end Words

/-! ### The velocity without the common drift -/

section Internal

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

theorem bneu_internal_apply (V : Conf ι ν) (i : ι) (s : Fin ν) : M.internalFun V i s =
    V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j := rfl

theorem bneu_internal_mem [Nonempty ι] (V : Conf ι ν) : M.internalFun V ∈ M.velSpace :=
  (M.internal V).2

theorem bneu_internal_sameRel (V : Conf ι ν) : Rfam.SameRel M (M.internalFun V) V := by
  intro e
  ext s
  rw [relVel_apply, relVel_apply, bneu_internal_apply, bneu_internal_apply]
  by_cases hs : s ∈ M.box
  · simp [hs]
  · simp [hs, e.parity s hs]

theorem bneu_internal_continuous : Continuous M.internalFun := by
  refine continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
  by_cases hs : s ∈ M.box
  · simp only [hs, ite_true]; fun_prop
  · simp only [hs, ite_false]; fun_prop

end Internal

/-! ### The change of signs -/

section Flips

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The change of signs on the axes in `S` as a signed embedding. -/
@[expose] def bneuEmb {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ) :
    Kind.SignedEmbedding M (M.sub Finset.univ S hS) :=
  Kind.embedSub Finset.univ S hS (fun k s => if s ∈ S then σ s k else 1) fun s hs k => by
    have h1 : s ∉ S := fun h => hs (hS h)
    simp [h1]

theorem bneu_flips_apply (S : Finset (Fin ν)) (σ : Fin ν → ι → ℤˣ) (p : Conf ι ν)
    (k : (Finset.univ : Finset ι)) (s : Fin ν) :
    signFlips S σ p k s = if s ∈ S then ((σ s k : ℤ) : ℝ) * p k s else p k s := rfl

theorem bneu_emb_map {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ) (p : Conf ι ν) :
    (bneuEmb hS σ).map p = signFlips S σ p := by
  ext k s
  rw [Kind.SignedEmbedding.map_apply, bneu_flips_apply]
  change (((if s ∈ S then σ s k else 1 : ℤˣ) : ℤ) : ℝ) * p k s = _
  split_ifs <;> simp

/-- Contacts with balanced parities come from contacts of the smaller system. -/
theorem bneu_emb_contact {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ)
    {c : M.Contact} (hc : c.e ∈ M.balancedSymbols S σ) : ∃ c', (bneuEmb hS σ).contact c' = c := by
  refine (bneuEmb hS σ).exists_contact c (k := ⟨c.e.i, Finset.mem_univ _⟩)
    (l := ⟨c.e.j, Finset.mem_univ _⟩) rfl rfl fun s hs => ?_
  change (if s ∈ S then σ s c.e.i else 1) * c.e.ε s * (if s ∈ S then σ s c.e.j else 1) = 1
  split_ifs with h
  · rw [hc s h]
    rcases Int.units_eq_one_or (σ s c.e.i) with h3 | h3 <;>
      rcases Int.units_eq_one_or (σ s c.e.j) with h4 | h4 <;> simp [h3, h4]
  · have h3 : s ∉ M.box := fun h4 => hs (Finset.mem_sdiff.2 ⟨h4, h⟩)
    rw [c.e.parity s h3, one_mul, one_mul]

/-- The inverse of the change of signs. -/
@[expose] noncomputable def bneuInv (S : Finset (Fin ν)) (σ : Fin ν → ι → ℤˣ)
    (w : Conf (Finset.univ : Finset ι) ν) : Conf ι ν := fun i =>
  WithLp.toLp 2 fun s => if s ∈ S then ((σ s i : ℤ) : ℝ) * w ⟨i, Finset.mem_univ i⟩ s
    else w ⟨i, Finset.mem_univ i⟩ s

theorem bneu_inv_continuous (S : Finset (Fin ν)) (σ : Fin ν → ι → ℤˣ) :
    Continuous (bneuInv S σ) := by
  refine continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
  by_cases hs : s ∈ S
  · simp only [hs, ite_true]; fun_prop
  · simp only [hs, ite_false]; fun_prop

theorem bneu_flips_continuous (S : Finset (Fin ν)) (σ : Fin ν → ι → ℤˣ) :
    Continuous (signFlips S σ : Conf ι ν → _) := by
  refine continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
  by_cases hs : s ∈ S
  · simp only [hs, ite_true]; fun_prop
  · simp only [hs, ite_false]; fun_prop

theorem bneu_flips_inv (S : Finset (Fin ν)) (σ : Fin ν → ι → ℤˣ)
    (w : Conf (Finset.univ : Finset ι) ν) : signFlips S σ (bneuInv S σ w) = w := by
  ext k s
  rw [bneu_flips_apply]
  change (if s ∈ S then ((σ s k : ℤ) : ℝ) * (if s ∈ S then ((σ s k : ℤ) : ℝ) * w k s else w k s)
    else if s ∈ S then ((σ s k : ℤ) : ℝ) * w k s else w k s) = w k s
  split_ifs
  · linear_combination (w k s) * unit_sq (σ s k)
  · rfl

theorem bneu_inv_flips (S : Finset (Fin ν)) (σ : Fin ν → ι → ℤˣ) (p : Conf ι ν) :
    bneuInv S σ (signFlips S σ p) = p := by
  ext i s
  change (if s ∈ S then ((σ s i : ℤ) : ℝ) * (if s ∈ S then ((σ s i : ℤ) : ℝ) * p i s else p i s)
    else if s ∈ S then ((σ s i : ℤ) : ℝ) * p i s else p i s) = p i s
  split_ifs
  · linear_combination (p i s) * unit_sq (σ s i)
  · rfl

/-- A vector of `𝒵` whose image under the change of signs is, up to common translations, a multiple of
the image of the velocity, is a multiple of the velocity up to common translations. -/
theorem bneu_decompose {S : Finset (Fin ν)} (hS : S ⊆ M.box) (σ : Fin ν → ι → ℤˣ)
    {u V : Conf ι ν} (hu : u ∈ M.velSpace) {c : ℝ}
    (h : (M.sub Finset.univ S hS).internalFun (signFlips S σ u) =
      c • (M.sub Finset.univ S hS).internalFun (signFlips S σ V)) :
    u ∈ Submodule.span ℝ {M.internalFun V} ⊔ LinearMap.range (signedShift S σ) := by
  set M' := M.sub Finset.univ S hS with hM'
  let A : Conf (Finset.univ : Finset ι) ν → Fin ν → ℝ := fun w s =>
    (∑ j, M'.mass j * w j s) / ∑ j, M'.mass j
  refine Submodule.mem_sup.2 ⟨c • M.internalFun V, Submodule.smul_mem _ _
    (Submodule.mem_span_singleton_self _),
    signedShift S σ fun s => A (signFlips S σ u) s - c * A (signFlips S σ V) s, ⟨_, rfl⟩, ?_⟩
  have hbox : ∀ s, s ∈ M'.box ↔ s ∈ M.box ∧ s ∉ S := fun s => Finset.mem_sdiff
  have hsum : ∀ g : ι → ℝ, ∑ j : (Finset.univ : Finset ι), g j = ∑ j, g j := fun g =>
    Finset.sum_coe_sort Finset.univ g
  ext i s
  have h1 : signFlips S σ u ⟨i, Finset.mem_univ i⟩ s -
        (if s ∈ M'.box then 0 else A (signFlips S σ u) s) =
      c * (signFlips S σ V ⟨i, Finset.mem_univ i⟩ s -
        (if s ∈ M'.box then 0 else A (signFlips S σ V) s)) :=
    congrArg (fun w : Conf (Finset.univ : Finset ι) ν => w ⟨i, Finset.mem_univ i⟩ s) h
  rw [bneu_flips_apply, bneu_flips_apply] at h1
  change c * (V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j) +
    (if s ∈ S then ((σ s i : ℤ) : ℝ) * (A (signFlips S σ u) s - c * A (signFlips S σ V) s) else 0) =
      u i s
  by_cases hs : s ∈ S
  · have h2 : s ∉ M'.box := fun h3 => ((hbox s).1 h3).2 hs
    simp only [hs, h2, hS hs, ite_true, ite_false] at h1 ⊢
    linear_combination (-((σ s i : ℤ) : ℝ)) * h1 + (u i s - c * V i s) * unit_sq (σ s i)
  · by_cases hb : s ∈ M.box
    · have h2 : s ∈ M'.box := (hbox s).2 ⟨hb, hs⟩
      simp only [hs, h2, hb, ite_true, ite_false] at h1 ⊢
      linear_combination -h1
    · have h2 : s ∉ M'.box := fun h3 => hb ((hbox s).1 h3).1
      have hA : ∀ w : Conf ι ν, A (signFlips S σ w) s =
          (∑ j, M.mass j * w j s) / ∑ j, M.mass j := by
        intro w
        have h3 : ∑ j, M'.mass j * signFlips S σ w j s = ∑ j, M.mass j * w j s := by
          rw [← hsum fun j => M.mass j * w j s]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [bneu_flips_apply, ite_eq_right hs]
          rfl
        change (∑ j, M'.mass j * signFlips S σ w j s) / ∑ j, M'.mass j = _
        rw [h3]
        congr 1
        exact hsum M.mass
      simp only [hs, h2, hb, ite_false, hA, hu s hb, zero_div, sub_zero] at h1 ⊢
      linear_combination -h1

end Flips

/-! ### Rich orbits of the smaller system -/

section Rich

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The initial velocity of a state that follows a nonempty word is not a common drift. -/
theorem bneu_internal_ne_zero {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) (hl : l ≠ []) : M.internalFun V ≠ 0 := by
  cases l with
  | nil => exact absurd rfl hl
  | cons a l =>
    obtain ⟨-, -, -, h, -⟩ := hF
    intro h0
    rw [← bneu_internal_sameRel M V a.1.e, h0, map_zero, inner_zero_right] at h
    exact lt_irrefl _ h

/-- A neutral space of dimension one is the line of the velocity without the common drift. -/
theorem bneu_span [Nonempty ι] {n : ℕ} {cs : Fin n → M.Contact} {p V : Conf ι ν}
    (hw : FollowsWord cs (p, V)) (h1 : neutralDim cs (p, V) = 1) (h0 : M.internalFun V ≠ 0) :
    vneutral (fun i => (cs i).e) (pmap cs (p, V)) n = Submodule.span ℝ {M.internalFun V} := by
  symm
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem]
    obtain ⟨-, s, l, hF, hl⟩ := id hw
    rw [vneutral_pmap cs hw hF hl, ← Rfam.neutral_congr _ _ _ (bneu_internal_sameRel M V)]
    exact Word.self_mem_neutral _ (bneu_internal_mem M V)
  · rw [finrank_span_singleton h0]; exact h1.le

/-- A rich forward orbit with an arbitrary total momentum follows a word whose neutral space is a line
for states arbitrarily near. -/
theorem bneu_rich_state (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hrich : M.RichWordsTheorem)
    {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (h0 : M.IsFree q 0)
    (hR : ∀ a > (0 : ℝ), ∃ b > a, M.BoxRich (M.symbolsOn (Ioc a b) q v)) :
    M.internalFun (v 0) ≠ 0 ∧
    ∃ T > (0 : ℝ), M.IsFree q T ∧ ∃ (n : ℕ) (cs : Fin n → M.Contact) (s : ℝ)
      (l : List (M.Contact × ℝ)), Follows (q 0) (v 0) s l ∧ totalTime s l = T ∧
      l.map Prod.fst = List.ofFn cs ∧ FollowsWord cs (q 0, v 0) ∧
      ∃ᶠ y in 𝓝 (q 0, v 0), neutralDim cs y = 1 := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hv : M.internalFun (v 0) ≠ 0 := by
    obtain ⟨b, hb, h1, -⟩ := hR 1 one_pos
    have hb0 : (0 : ℝ) ≤ b := by linarith
    obtain ⟨T, hT, hfree⟩ := stab_exists_free_between hreg hb0 (lt_add_one b)
    obtain ⟨s, l, -, hF, -, -, hsym⟩ := exists_follows_of_regular (hb0.trans_lt hT.1)
      (fun τ hτ => hreg τ hτ.1) h0 hfree
    refine bneu_internal_ne_zero hF ?_
    rintro rfl
    obtain ⟨i, j, hij⟩ : ∃ i j : ι, i ≠ j := Fintype.exists_pair_of_one_lt_card (by omega)
    rcases (h1 i j).cases_head with h4 | ⟨_, ⟨e, ⟨τ, hτ, he⟩, _⟩, _⟩
    · exact hij h4
    · obtain ⟨a, ha, -⟩ := (hsym e).1 ⟨τ, ⟨by linarith [hτ.1], hτ.2.trans hT.1.le⟩, he⟩
      exact List.not_mem_nil ha
  refine ⟨hv, ?_⟩
  obtain ⟨C, hC⟩ := hrich hν
  obtain ⟨T, hT, hfree, s, l, hF, hTt, m, hm, hmC, hblocks⟩ := Outs.outs_rich_word hreg h0
    (fun a ha => let ⟨b, hb, h⟩ := hR a ha; ⟨b, hb, Outs.outs_hasONSP_of_boxRich hν hN h⟩) C
  set L := l.map Prod.fst with hL
  have hLl : L.length = l.length := by simp [hL]
  let cs : Fin L.length → M.Contact := fun i => L[i]
  have hcs : l.map Prod.fst = List.ofFn cs := List.ofFn_getElem.symm
  have hw : FollowsWord cs (q 0, v 0) := ⟨h0.stab_strict hreg le_rfl, s, l, hF, hcs⟩
  refine ⟨T, hT, hfree, L.length, cs, s, l, hF, hTt, hcs, hw, ?_⟩
  -- the state without the common drift
  set w := M.internalFun (v 0) with hwdef
  have hsame : Rfam.SameRel M (v 0) w := fun e => (bneu_internal_sameRel M (v 0) e).symm
  have hw' : FollowsWord cs (q 0, w) := (Rfam.followsWord_congr hsame hw).1
  have h1 : ∃ᶠ y in 𝓝 (q 0, w), neutralDim cs y = 1 := by
    refine hC _ _ _ hw' (bneu_internal_mem M _) hv
      ⟨m, hm, by omega, fun k hk => Outs.outs_hasONSP_mono ?_ (hblocks k hk)⟩
    rintro e ⟨i, c, hi1, hi2, hi3, hi4⟩
    obtain ⟨hi5, hi6⟩ := List.getElem?_eq_some_iff.1 hi3
    exact ⟨⟨i, hi5⟩, hi1, hi2, by simp only [cs, Fin.getElem_fin, hi6]; exact hi4⟩
  have h2 : Tendsto (fun y : Conf ι ν × Conf ι ν => (y.1, y.2 + (v 0 - w))) (𝓝 (q 0, w))
      (𝓝 (q 0, v 0)) := by
    have h3 : Continuous fun y : Conf ι ν × Conf ι ν => (y.1, y.2 + (v 0 - w)) := by fun_prop
    have h4 := h3.tendsto (q 0, w)
    simpa using h4
  refine h2.frequently ((h1.and_eventually ((isOpen_followsWord cs).mem_nhds hw')).mono ?_)
  rintro ⟨p, V⟩ ⟨h3, h4⟩
  have h5 : Rfam.SameRel M V (V + (v 0 - w)) := fun e => by
    rw [map_add, map_sub, hsame e, sub_self, add_zero]
  exact (Rfam.followsWord_congr h5 h4).2.trans h3

end Rich

/-! ### The result -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- When the forward orbit is balanced on the axes in `S` and rich in the smaller system, then it has a
word whose neutral space is contained, for states arbitrarily near, in the span of the velocity
and of the common translations on these axes. -/
theorem balanced_neutral (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {S : Finset (Fin ν)}
    (hS : S ⊆ M.box) (hrich : (M.sub Finset.univ S hS).RichWordsTheorem) {σ : Fin ν → ι → ℤˣ}
    {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1) {q v : ℝ → Conf ι ν}
    (hq : M.OrbitOf (Ici 0) q v x) (hσ : M.symbolsOn (Ioi 0) q v ⊆ M.balancedSymbols S σ)
    (hr : (M.sub Finset.univ S hS).RichForward (fun t => signFlips S σ (q t))
      (fun t => signFlips S σ (v t))) :
    ∃ (n : ℕ) (cs : Fin n → M.Contact), FollowsWord cs x ∧
      ∃ᶠ y in 𝓝 x, vneutral (fun i => (cs i).e) (pmap cs y) n ≤
        Submodule.span ℝ {M.internalFun y.2} ⊔ LinearMap.range (signedShift S σ) := by
  classical
  obtain ⟨hreg, rfl⟩ := hq
  have hN' : 2 ≤ Fintype.card (Finset.univ : Finset ι) := by
    rw [Fintype.card_coe, Finset.card_univ]; exact hN
  have hne : Nonempty (Finset.univ : Finset ι) := Fintype.card_pos_iff.1 (by omega)
  let E := bneuEmb hS σ
  have hE : ∀ p, E.map p = signFlips S σ p := bneu_emb_map hS σ
  -- every contact of the orbit comes from the smaller system
  have hcon : ∀ τ ≥ (0 : ℝ), ∀ c : M.Contact, ‖c.rel (q τ)‖ = 2 * M.radius →
      ∃ c', E.contact c' = c := by
    intro τ hτ c hc
    refine bneu_emb_contact hS σ (hσ ?_)
    refine (mem_symbolsOn_iff hreg (fun t ht => le_of_lt ht) c.e).2 ⟨τ, ?_, c, rfl, hc⟩
    refine lt_of_le_of_ne hτ ?_
    rintro rfl
    exact (hx c).ne' hc
  have hreg' : (M.sub Finset.univ S hS).IsURegularTrajectoryOn (Ici 0)
      (fun t => signFlips S σ (q t)) (fun t => signFlips S σ (v t)) := by
    have h1 := E.trajectory hreg fun c hc => ?_
    · simpa only [hE] using h1
    left
    obtain ⟨τ, hτ, c₀, h2, h3⟩ := (mem_symbolsOn_iff hreg subset_rfl c.e).1 hc
    refine bneu_emb_contact hS σ (h2 ▸ hσ ?_)
    refine (mem_symbolsOn_iff hreg (fun t ht => le_of_lt ht) c₀.e).2 ⟨τ, ?_, c₀, rfl, h3⟩
    refine lt_of_le_of_ne hτ ?_
    rintro rfl
    exact (hx c₀).ne' h3
  have h0' : (M.sub Finset.univ S hS).IsFree (fun t => signFlips S σ (q t)) 0 := by
    refine ((ustrict_iff _).1 ?_).2
    change (M.sub Finset.univ S hS).UStrict (signFlips S σ (q 0))
    rw [← hE]
    exact E.map_strict hx
  obtain ⟨hv, T, hT, hfree, n, cs, s, l, hF, hTt, hl, hw, hfreq⟩ :=
    bneu_rich_state hν hN' hrich hreg' h0' fun a _ => hr a
  -- the word of the orbit in the original system
  have hfreeM : M.IsFree q T := by
    intro e k hk
    obtain ⟨c', hc'⟩ := hcon T hT.le ⟨e, k, hk.1⟩ hk.2
    refine hfree c'.e c'.n ((Contact.uactive_iff c' _).2 ?_)
    change ‖c'.rel (signFlips S σ (q T))‖ = 2 * (M.sub Finset.univ S hS).radius
    rw [← hE, E.norm_rel_map, hc', E.radius]
    exact hk.2
  obtain ⟨s₁, l₁, -, hF₁, hT₁, -, hsym⟩ := exists_follows_of_regular hT
    (fun τ hτ => hreg τ hτ.1) ((ustrict_iff _).1 hx).2 hfreeM
  obtain ⟨l₂, rfl⟩ := bneu_exists_pull E l₁ fun a ha => by
    refine bneu_emb_contact hS σ (hσ ?_)
    obtain ⟨τ, hτ, h1⟩ := (hsym a.1.e).2 ⟨a, ha, rfl⟩
    exact ⟨τ, hτ.1, h1⟩
  have hF₂ := bneu_follows E l₂ _ _ _ hF₁
  rw [hE, hE] at hF₂
  rw [bneu_push_totalTime] at hT₁
  obtain ⟨rfl, rfl⟩ := hF.stab_unique l _ _ _ _ _ hF₂ (hTt.trans hT₁.symm)
  have hwM : FollowsWord (fun i => E.contact (cs i)) (q 0, v 0) := by
    refine ⟨hx, s, bneuPush E l, hF₁, ?_⟩
    rw [bneu_push_fst, hl, List.map_ofFn]
    rfl
  refine ⟨n, fun i => E.contact (cs i), hwM, ?_⟩
  -- back to the original system
  have h1 : Tendsto (fun z : Conf (Finset.univ : Finset ι) ν × Conf (Finset.univ : Finset ι) ν =>
      (bneuInv S σ z.1, bneuInv S σ z.2)) (𝓝 (signFlips S σ (q 0), signFlips S σ (v 0)))
      (𝓝 (q 0, v 0)) := by
    have h2 := (((bneu_inv_continuous S σ).comp continuous_fst).prodMk
      ((bneu_inv_continuous S σ).comp continuous_snd)).tendsto
        (signFlips S σ (q 0), signFlips S σ (v 0))
    simpa only [Function.comp_def, bneu_inv_flips] using h2
  have h2 : ∀ᶠ y in 𝓝 (q 0, v 0), FollowsWord (fun i => E.contact (cs i)) y :=
    (isOpen_followsWord _).mem_nhds hwM
  have h3 : ∀ᶠ z in 𝓝 (signFlips S σ (q 0), signFlips S σ (v 0)),
      (M.sub Finset.univ S hS).internalFun z.2 ≠ 0 :=
    ((bneu_internal_continuous _).comp continuous_snd).continuousAt.eventually_ne hv
  refine h1.frequently ((hfreq.and_eventually ((h1.eventually h2).and h3)).mono ?_)
  rintro ⟨p, V⟩ ⟨h4, h5, h6⟩ u hu
  simp only at h5 h6 hu ⊢
  obtain ⟨hw₁, h7⟩ := bneu_word E h5
  simp only [hE, bneu_flips_inv] at h7 hw₁
  have huZ : u ∈ M.velSpace := ((vs_mem_vneutral _).1 hu).1
  have h8 := h7 u hu _ (bneu_internal_mem _ _) (bneu_internal_sameRel _ _)
  rw [bneu_span hw₁ h4 h6] at h8
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h8
  refine bneu_decompose hS σ huZ (c := c) ?_
  rw [bneu_flips_inv]
  exact hc.symm

end Bneu

alias balanced_neutral := Bneu.balanced_neutral

end Model

end HardBallsBox
