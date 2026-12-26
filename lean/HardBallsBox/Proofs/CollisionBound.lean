-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.FoldTrajectory
public import HardBallsBox.Proofs.UnfoldedNormals
public import HardBallsBox.Proofs.Stable
public import HardBallsBox.Proofs.Folding

/-!
# The collision bound passes from the physical to the unfolded system

A finite regular unfolded orbit segment is perturbed until no ball coordinate is on a fold at a
contact, no two are on folds at the same time, and none rests on a fold. The perturbation goes
backwards along the word of the segment: for each flight the exceptional states form a closed set
whose complement is reached by changing the position only, and the map of one collision between
two interior states is continuous with a continuous inverse, by time reversal. The perturbed
segment has the same number of hits and the same total time, and it folds to a regular physical
segment. If the total time is shorter than the time scale of the physical bound, the number of
hits is bounded.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

namespace Coll

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Simple states -/

variable (M) in
/-- The coordinate `(i, s)` is on a fold. -/
@[expose] def OnFold (q : Conf ι ν) (i : ι) (s : Fin ν) : Prop := ∃ k : ℤ, q i s = k * M.width s

variable (M) in
/-- At most one coordinate is on a fold, and it crosses the fold with nonzero speed. -/
@[expose] def SimpleState (q V : Conf ι ν) : Prop :=
  ∀ i, ∀ s ∈ M.box, OnFold M q i s → V i s ≠ 0 ∧
    ∀ i', ∀ s' ∈ M.box, OnFold M q i' s' → i' = i ∧ s' = s

/-- Along the word all states are simple, and no coordinate is on a fold at a hit. -/
@[expose] def SimpleAlong : Conf ι ν → Conf ι ν → ℝ → List (M.Contact × ℝ) → Prop
  | q, V, s, [] => ∀ u ∈ Ioc 0 s, SimpleState M (q + u • V) V
  | q, V, s, a :: l => (∀ u ∈ Ioo 0 s, SimpleState M (q + u • V) V) ∧
      (∀ i, ∀ s' ∈ M.box, ¬ OnFold M (q + s • V) i s') ∧
      SimpleAlong (q + s • V) (a.1.out (q + s • V) V) a.2 l

theorem SimpleAlong.prolong {q V : Conf ι ν} {δ s : ℝ} {l : List (M.Contact × ℝ)}
    (hfree : ∀ u ∈ Ioc 0 δ, SimpleState M (q + u • V) V) (h : SimpleAlong (q + δ • V) V s l) :
    SimpleAlong q V (δ + s) l := by
  have key : q + (δ + s) • V = q + δ • V + s • V := by module
  have key' : ∀ u, q + u • V = q + δ • V + (u - δ) • V := fun u => by module
  cases l with
  | nil =>
    intro u hu
    rcases le_or_gt u δ with h1 | h1
    · exact hfree u ⟨hu.1, h1⟩
    · rw [key' u]; exact h _ ⟨sub_pos.2 h1, by linarith [hu.2]⟩
  | cons a l =>
    obtain ⟨h1, h2, h3⟩ := h
    refine ⟨fun u hu => ?_, ?_, ?_⟩
    · rcases le_or_gt u δ with h4 | h4
      · exact hfree u ⟨hu.1, h4⟩
      · rw [key' u]; exact h1 _ ⟨sub_pos.2 h4, by linarith [hu.2]⟩
    · rwa [key]
    · rwa [key]

/-! ### Open conditions that are reached by a change of the position -/

/-- An open set of states that meets every neighbourhood of every state in a state with the same
velocity. -/
@[expose] def OpenDense (D : Set (Conf ι ν × Conf ι ν)) : Prop :=
  IsOpen D ∧ ∀ w, ∃ᶠ w' in 𝓝 w, w' ∈ D ∧ w'.2 = w.2

theorem OpenDense.inter {D D' : Set (Conf ι ν × Conf ι ν)} (h : OpenDense D) (h' : OpenDense D') :
    OpenDense (D ∩ D') := by
  refine ⟨h.1.inter h'.1, fun w => ?_⟩
  rw [frequently_iff]
  intro U hU
  obtain ⟨x, hxU, hx, hx2⟩ := (frequently_iff.1 (h.2 w)) (interior_mem_nhds.2 hU)
  obtain ⟨y, ⟨hyU, hyD⟩, hyD', hy2⟩ := (frequently_iff.1 (h'.2 x))
    (inter_mem (isOpen_interior.mem_nhds hxU) (h.1.mem_nhds hx))
  exact ⟨y, interior_subset hyU, ⟨hyD, hyD'⟩, hy2.trans hx2⟩

theorem OpenDense.iInter {κ : Type*} [Finite κ] {D : κ → Set (Conf ι ν × Conf ι ν)}
    (h : ∀ k, OpenDense (D k)) : OpenDense (⋂ k, D k) := by
  classical
  have := Fintype.ofFinite κ
  have key : ∀ S : Finset κ, OpenDense (⋂ k ∈ S, D k) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨by simp, fun w => ?_⟩
      rw [frequently_iff]
      exact fun hU => ⟨w, mem_of_mem_nhds hU, by simp, rfl⟩
    | insert a S _ ih =>
      rw [Finset.set_biInter_insert]
      exact (h a).inter ih
  simpa using key Finset.univ

theorem openDense_of_countable {D : Set (Conf ι ν × Conf ι ν)} (hD : IsOpen D)
    (h : ∀ w : Conf ι ν × Conf ι ν, ∃ e : Conf ι ν,
      {x : ℝ | (w.1 + x • e, w.2) ∉ D}.Countable) : OpenDense D := by
  refine ⟨hD, fun w => ?_⟩
  obtain ⟨e, he⟩ := h w
  have hd : Dense {x : ℝ | (w.1 + x • e, w.2) ∉ D}ᶜ := he.dense_compl ℝ
  have hc : Continuous fun x : ℝ => (w.1 + x • e, w.2) := by fun_prop
  rw [frequently_iff]
  intro U hU
  have h1 : (fun x : ℝ => (w.1 + x • e, w.2)) ⁻¹' U ∈ 𝓝 (0 : ℝ) :=
    hc.continuousAt.preimage_mem_nhds (by simpa using hU)
  obtain ⟨x, hx1, hx2⟩ := hd.inter_nhds_nonempty h1
  exact ⟨_, hx2, not_not.1 hx1, rfl⟩

theorem isOpen_window {O : Set (Conf ι ν × Conf ι ν)} (hO : IsOpen O) (R : ℝ) :
    IsOpen {w : Conf ι ν × Conf ι ν | ∀ t ∈ Icc (-R) R, (w.1 + t • w.2, w.2) ∈ O} := by
  rw [isOpen_iff_mem_nhds]
  intro w hw
  refine isCompact_Icc.eventually_forall_of_forall_eventually fun t ht => ?_
  have hc : Continuous fun z : (Conf ι ν × Conf ι ν) × ℝ => (z.1.1 + z.2 • z.1.2, z.1.2) := by
    fun_prop
  exact hc.continuousAt.eventually (hO.mem_nhds (hw t ht))

theorem isClosed_multiples (a : ℝ) : IsClosed {x : ℝ | ∃ k : ℤ, x = k * a} := by
  by_cases ha : a = 0
  · subst ha
    simp
  · have h := Int.isClosedEmbedding_coe_real.isClosed_range.preimage
      ((by fun_prop : Continuous fun x : ℝ => x / a))
    convert h using 1
    ext x
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by simp only; field_simp⟩
    · rintro ⟨k, hk⟩
      exact ⟨k, by simp only at hk; rw [hk]; field_simp⟩

theorem isClosed_onFold (i : ι) (s : Fin ν) :
    IsClosed {p : Conf ι ν × Conf ι ν | OnFold M p.1 i s} :=
  (isClosed_multiples (M.width s)).preimage
    ((by fun_prop : Continuous fun p : Conf ι ν × Conf ι ν => p.1 i s))

/-- The unit vector of the coordinate `(i, s)`. -/
@[expose] noncomputable def unitDir (i : ι) (s : Fin ν) : Conf ι ν :=
  Pi.single i (EuclideanSpace.single s (1 : ℝ))

theorem unitDir_self (i : ι) (s : Fin ν) : unitDir i s i s = 1 := by simp [unitDir]

theorem unitDir_ne {i i' : ι} {s s' : Fin ν} (h : ¬ (i' = i ∧ s' = s)) :
    unitDir i s i' s' = 0 := by
  by_cases hi : i' = i
  · subst hi
    have hs : s' ≠ s := fun hs => h ⟨rfl, hs⟩
    simp [unitDir, hs]
  · simp [unitDir, Pi.single_eq_of_ne hi]

theorem coord_eq (p e V : Conf ι ν) (x t : ℝ) (i : ι) (s : Fin ν) :
    (p + x • e + t • V) i s = p i s + x * e i s + t * V i s := by simp

theorem openDense_rest (R : ℝ) (i : ι) (s : Fin ν) :
    OpenDense {w : Conf ι ν × Conf ι ν | ∀ t ∈ Icc (-R) R,
      (w.1 + t • w.2, w.2) ∈ {p : Conf ι ν × Conf ι ν | OnFold M p.1 i s ∧ p.2 i s = 0}ᶜ} := by
  refine openDense_of_countable (isOpen_window (IsClosed.isOpen_compl
    (self := (isClosed_onFold i s).inter (isClosed_eq (by fun_prop) continuous_const))) R)
    fun w => ⟨unitDir i s, ?_⟩
  refine (countable_range fun k : ℤ => k * M.width s - w.1 i s).mono fun x hx => ?_
  simp only [mem_ofPred_eq, not_forall, mem_compl_iff, not_not] at hx
  obtain ⟨t, _, ⟨k, hk⟩, h0⟩ := hx
  rw [coord_eq, unitDir_self, h0] at hk
  exact ⟨k, by simp only; linarith⟩

theorem openDense_pair (R : ℝ) {i i' : ι} {s s' : Fin ν} (hne : ¬ (i' = i ∧ s' = s)) :
    OpenDense {w : Conf ι ν × Conf ι ν | ∀ t ∈ Icc (-R) R,
      (w.1 + t • w.2, w.2) ∈
        {p : Conf ι ν × Conf ι ν | OnFold M p.1 i s ∧ OnFold M p.1 i' s'}ᶜ} := by
  refine openDense_of_countable (isOpen_window (IsClosed.isOpen_compl
    (self := (isClosed_onFold i s).inter (isClosed_onFold i' s'))) R) fun w => ?_
  by_cases h : w.2 i' s' = 0
  · refine ⟨unitDir i' s', ?_⟩
    refine (countable_range fun k : ℤ => k * M.width s' - w.1 i' s').mono fun x hx => ?_
    simp only [mem_ofPred_eq, not_forall, mem_compl_iff, not_not] at hx
    obtain ⟨t, _, -, ⟨k, hk⟩⟩ := hx
    rw [coord_eq, unitDir_self, h] at hk
    exact ⟨k, by simp only; linarith⟩
  · refine ⟨unitDir i s, ?_⟩
    refine (countable_range fun k : ℤ × ℤ => k.1 * M.width s - w.1 i s -
      (k.2 * M.width s' - w.1 i' s') / w.2 i' s' * w.2 i s).mono fun x hx => ?_
    simp only [mem_ofPred_eq, not_forall, mem_compl_iff, not_not] at hx
    obtain ⟨t, _, ⟨k, hk⟩, ⟨k', hk'⟩⟩ := hx
    rw [coord_eq, unitDir_self] at hk
    rw [coord_eq, unitDir_ne hne] at hk'
    have ht : (k' * M.width s' - w.1 i' s') / w.2 i' s' = t := by
      rw [div_eq_iff h]; linarith
    exact ⟨(k, k'), by simp only [ht]; linarith⟩

/-- A line meets a sphere in a countable set. -/
theorem countable_line_sphere (y : EuclideanSpace ℝ (Fin ν)) {u : EuclideanSpace ℝ (Fin ν)}
    (hu : u ≠ 0) (D : ℝ) : {x : ℝ | ‖y + x • u‖ = D}.Countable := by
  rcases Set.eq_empty_or_nonempty {x : ℝ | ‖y + x • u‖ = D} with h | ⟨x₀, hx₀⟩
  · rw [h]; exact countable_empty
  refine (Set.toFinite {x₀, -(2 * inner ℝ y u) / ‖u‖ ^ 2 - x₀}).countable.mono fun x hx => ?_
  have hU : ‖u‖ ^ 2 ≠ 0 := by simpa using hu
  have h1 := norm_add_smul_sq y u x
  have h2 := norm_add_smul_sq y u x₀
  rw [show ‖y + x • u‖ = D from hx] at h1
  rw [show ‖y + x₀ • u‖ = D from hx₀] at h2
  have h3 : (x - x₀) * (‖u‖ ^ 2 * (x + x₀) + 2 * inner ℝ y u) = 0 := by linear_combination h2 - h1
  rcases mul_eq_zero.1 h3 with h4 | h4
  · exact Or.inl (sub_eq_zero.1 h4)
  · refine Or.inr ?_
    change x = -(2 * inner ℝ y u) / ‖u‖ ^ 2 - x₀
    field_simp
    linarith

theorem openDense_contact (R : ℝ) (c : M.Contact) (i : ι) (s : Fin ν) :
    OpenDense {w : Conf ι ν × Conf ι ν | ∀ t ∈ Icc (-R) R,
      (w.1 + t • w.2, w.2) ∈
        {p : Conf ι ν × Conf ι ν | ‖c.rel p.1‖ = 2 * M.radius ∧ OnFold M p.1 i s}ᶜ} := by
  refine openDense_of_countable (isOpen_window (IsClosed.isOpen_compl
    (self := (isClosed_eq (c.continuous_rel.comp continuous_fst).norm continuous_const).inter
      (isClosed_onFold i s))) R) fun w => ?_
  by_cases h : w.2 i s = 0
  · refine ⟨unitDir i s, ?_⟩
    refine (countable_range fun k : ℤ => k * M.width s - w.1 i s).mono fun x hx => ?_
    simp only [mem_ofPred_eq, not_forall, mem_compl_iff, not_not] at hx
    obtain ⟨t, _, -, ⟨k, hk⟩⟩ := hx
    rw [coord_eq, unitDir_self, h] at hk
    exact ⟨k, by simp only; linarith⟩
  · obtain ⟨e, he0, hu⟩ : ∃ e : Conf ι ν, e i s = 0 ∧ c.e.relVel e ≠ 0 := by
      have hrel : ∀ e : Conf ι ν, c.e.relVel e s =
        e c.e.i s - ((c.e.ε s : ℤ) : ℝ) * e c.e.j s := fun e => rfl
      by_cases hi : i = c.e.i
      · refine ⟨unitDir c.e.j s, unitDir_ne fun h => c.e.ne (hi.symm.trans h.1), fun h0 => ?_⟩
        have h1 := hrel (unitDir c.e.j s)
        rw [h0, unitDir_self, unitDir_ne fun h => c.e.ne h.1] at h1
        rcases Int.units_eq_one_or (c.e.ε s) with h2 | h2 <;> simp [h2] at h1
      · refine ⟨unitDir c.e.i s, unitDir_ne fun h => hi h.1, fun h0 => ?_⟩
        have h1 := hrel (unitDir c.e.i s)
        rw [h0, unitDir_self, unitDir_ne fun h => c.e.ne h.1.symm] at h1
        simp at h1
    refine ⟨e, ?_⟩
    refine (countable_iUnion fun k : ℤ => countable_line_sphere
      (c.rel (w.1 + ((k * M.width s - w.1 i s) / w.2 i s) • w.2)) hu (2 * M.radius)).mono
      fun x hx => ?_
    simp only [mem_ofPred_eq, not_forall, mem_compl_iff, not_not] at hx
    obtain ⟨t, _, h1, ⟨k, hk⟩⟩ := hx
    rw [coord_eq, he0] at hk
    have ht : (k * M.width s - w.1 i s) / w.2 i s = t := by
      rw [div_eq_iff h]; linarith
    refine mem_iUnion.2 ⟨k, ?_⟩
    rw [mem_ofPred_eq, ht, ← c.rel_add_smul, ← h1]
    congr 2
    abel

theorem exists_openDense_flight (M : Model ι ν) (R : ℝ) :
    ∃ D : Set (Conf ι ν × Conf ι ν), OpenDense D ∧
      ∀ w ∈ D, ∀ t ∈ Icc (-R) R, SimpleState M (w.1 + t • w.2) w.2 := by
  refine ⟨_, (OpenDense.iInter fun p : ι × Fin ν => openDense_rest (M := M) R p.1 p.2).inter
    (OpenDense.iInter fun p : {p : (ι × Fin ν) × (ι × Fin ν) //
      ¬ (p.2.1 = p.1.1 ∧ p.2.2 = p.1.2)} => openDense_pair (M := M) R p.2), ?_⟩
  rintro w ⟨h1, h2⟩ t ht i s _ hf
  rw [mem_iInter] at h1 h2
  refine ⟨fun h0 => h1 (i, s) t ht ⟨hf, h0⟩, fun i' s' _ hf' => ?_⟩
  by_contra hne
  exact h2 ⟨((i, s), (i', s')), hne⟩ t ht ⟨hf, hf'⟩

theorem exists_openDense_contact (c : M.Contact) (R : ℝ) :
    ∃ D : Set (Conf ι ν × Conf ι ν), OpenDense D ∧
      ∀ w ∈ D, ∀ t ∈ Icc (-R) R, ‖c.rel (w.1 + t • w.2)‖ = 2 * M.radius →
        ∀ i s, ¬ OnFold M (w.1 + t • w.2) i s := by
  refine ⟨_, OpenDense.iInter fun p : ι × Fin ν => openDense_contact R c p.1 p.2, ?_⟩
  intro w hw t ht hc i s hf
  rw [mem_iInter] at hw
  exact hw (i, s) t ht ⟨hc, hf⟩

theorem frequently_inter {z : Conf ι ν × Conf ι ν} {X : Conf ι ν → Prop}
    {C : Conf ι ν × Conf ι ν → Prop} {D : Set (Conf ι ν × Conf ι ν)} (hD : OpenDense D)
    (h : ∃ᶠ w in 𝓝 z, X w.2 ∧ ∀ᶠ w' in 𝓝 w, C w') :
    ∃ᶠ w in 𝓝 z, X w.2 ∧ ∀ᶠ w' in 𝓝 w, C w' ∧ w' ∈ D := by
  rw [frequently_iff]
  intro U hU
  obtain ⟨w, hwU, hX, hC⟩ := (frequently_iff.1 h) (interior_mem_nhds.2 hU)
  obtain ⟨w', ⟨h1, h2⟩, h3, h4⟩ := (frequently_iff.1 (hD.2 w))
    (inter_mem (isOpen_interior.mem_nhds hwU) hC.eventually_nhds)
  exact ⟨w', interior_subset h1, by rw [h4]; exact hX,
    Filter.Eventually.and h2 (hD.1.mem_nhds h3)⟩

/-! ### One collision between two interior states -/

theorem follows_strict {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l) :
    ∀ u ∈ Ioo 0 s, M.UStrict (q + u • V) := by
  cases l with
  | nil => exact fun u hu => hF.2 u ⟨hu.1, hu.2.le⟩
  | cons a l => exact hF.2.1

theorem hit_reverse {c : M.Contact} {q V : Conf ι ν} {s s' : ℝ} (hF : Follows q V s [(c, s')])
    (h0 : M.UStrict q) :
    M.UStrict (endState q V s [(c, s')]).1 ∧
      Follows (endState q V s [(c, s')]).1 (-(endState q V s [(c, s')]).2) s' [(c, s)] ∧
      endState (endState q V s [(c, s')]).1 (-(endState q V s [(c, s')]).2) s' [(c, s)] =
        (q, -V) := by
  obtain ⟨hs, h1, h2, h3, h4, h5⟩ := hF
  simp only at h2 h3 h4 h5
  simp only [endState]
  set y := q + s • V with hy
  set V' := c.out y V with hV'
  have e1 : y + s' • V' + s' • (-V') = y := by module
  have e2 : c.out y (-V') = -V := by
    have h6 := out_out c y V h2.1
    change c.e.refl _ (-V') = -V
    rw [map_neg]
    exact congrArg Neg.neg h6
  refine ⟨h5 s' ⟨h4, le_rfl⟩, ⟨h4, fun u hu => ?_, ?_, ?_, ?_⟩, ?_⟩
  · have h6 := h5 (s' - u) ⟨sub_pos.2 hu.2, by linarith [hu.1]⟩
    rwa [show y + s' • V' + u • (-V') = y + (s' - u) • V' by module]
  · rw [e1]; exact h2
  · rw [e1, map_neg, inner_neg_right, hV', c.inner_rel_out _ _ h2.1]
    linarith
  · rw [e1]
    change Follows y (c.out y (-V')) s []
    rw [e2]
    refine ⟨hs, fun u hu => ?_⟩
    rw [show y + u • (-V) = q + (s - u) • V by rw [hy]; module]
    rcases hu.2.eq_or_lt with h6 | h6
    · rw [h6, sub_self, zero_smul, add_zero]; exact h0
    · exact h1 _ ⟨sub_pos.2 h6, by linarith [hu.1]⟩
  · rw [e1, e2]
    refine Prod.ext ?_ rfl
    change y + s • (-V) = q
    rw [hy]; module

theorem eq_singleton_of_map {c : M.Contact} {l : List (M.Contact × ℝ)}
    (h : l.map Prod.fst = [c]) : ∃ t, l = [(c, t)] := by
  match l, h with
  | [(c', t)], h =>
    simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at h
    exact ⟨t, by rw [h]⟩

/-- All states near the end of a segment with one collision are reached from states near its
start, in the same time. -/
theorem hit_back {c : M.Contact} {q V : Conf ι ν} {s s' : ℝ} (hF : Follows q V s [(c, s')])
    (h0 : M.UStrict q) {U : Set (Conf ι ν × Conf ι ν)} (hU : U ∈ 𝓝 (q, V)) :
    ∀ᶠ x in 𝓝 (endState q V s [(c, s')]), ∃ w ∈ U, M.UStrict w.1 ∧ ∃ t t',
      Follows w.1 w.2 t [(c, t')] ∧ t + t' = s + s' ∧ endState w.1 w.2 t [(c, t')] = x := by
  obtain ⟨h1, h2, h3⟩ := hit_reverse hF h0
  obtain ⟨G, hG, hG0, hev⟩ := follows_persist_strict h2 h1
  set x₀ := endState q V s [(c, s')] with hx₀
  have hJ : Continuous fun x : Conf ι ν × Conf ι ν => (x.1, -x.2) := by fun_prop
  have h4 := (hJ.continuousAt (x := x₀)).eventually hev
  have h5 : ContinuousAt (fun x : Conf ι ν × Conf ι ν => ((G (x.1, -x.2)).1, -(G (x.1, -x.2)).2))
      x₀ := hJ.continuousAt.comp
        (ContinuousAt.comp (g := G) (f := fun x : Conf ι ν × Conf ι ν => (x.1, -x.2)) (x := x₀)
          hG.continuousAt hJ.continuousAt)
  have h6 : ∀ᶠ x in 𝓝 x₀, ((G (x.1, -x.2)).1, -(G (x.1, -x.2)).2) ∈ U :=
    h5.eventually (by simp only [hG0, h3, neg_neg]; exact hU)
  filter_upwards [h4, h6] with x ⟨h7, t', l', hl, h8, h9, h10⟩ h11
  obtain ⟨t, rfl⟩ := eq_singleton_of_map hl
  obtain ⟨h12, h13, h14⟩ := hit_reverse h8 h7
  rw [h10] at h12 h13 h14
  refine ⟨_, h11, h12, t, t', h13, ?_, by rw [h14]; simp⟩
  simp only [totalTime, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at h9
  linarith

/-! ### Perturbation of a word -/

variable (M) in
/-- The velocities of energy `1/2` in `𝒵`. -/
@[expose] def UnitVel (V : Conf ι ν) : Prop := V ∈ M.velSpace ∧ M.kinetic V = 1 / 2

theorem UnitVel.out {c : M.Contact} {q V : Conf ι ν} (h : ‖c.rel q‖ = 2 * M.radius)
    (hV : UnitVel M V) : UnitVel M (c.out q V) :=
  ⟨out_mem c q hV.1, by unfold kinetic; rw [mInner_out c q V V h]; exact hV.2⟩

theorem UnitVel.of_out {c : M.Contact} {q V : Conf ι ν} (h : ‖c.rel q‖ = 2 * M.radius)
    (hV : UnitVel M (c.out q V)) : UnitVel M V := by
  have h1 := hV.out h
  rwa [out_out c q V h] at h1

/-- Arbitrarily close to a state that follows a word there are states of the same energy that
follow words of the same length and the same total time, with simple crossings of the folds. -/
theorem frequently_simple (l : List (M.Contact × ℝ)) : ∀ (q₀ V₀ : Conf ι ν) (s₀ δ : ℝ),
    Follows q₀ V₀ s₀ l → δ ∈ Ioo 0 s₀ → UnitVel M V₀ →
    ∃ᶠ w in 𝓝 (q₀ + δ • V₀, V₀), UnitVel M w.2 ∧ ∀ᶠ w' in 𝓝 w,
      ∃ (s : ℝ) (l' : List (M.Contact × ℝ)), l'.length = l.length ∧ Follows w'.1 w'.2 s l' ∧
        totalTime s l' = totalTime s₀ l - δ ∧ SimpleAlong w'.1 w'.2 s l' := by
  induction l with
  | nil =>
    intro q₀ V₀ s₀ δ hF hδ hV
    obtain ⟨hs, hfree⟩ := hF
    have hT : 0 < s₀ - δ := sub_pos.2 hδ.2
    have h1 := eventually_flight (M := M) ∅ (q₀ := q₀ + δ • V₀) (V₀ := V₀) hT (by
      intro u hu c _
      rw [show q₀ + δ • V₀ + u • V₀ = q₀ + (δ + u) • V₀ by module]
      exact hfree _ ⟨by linarith [hδ.1, hu.1], by linarith [hu.2]⟩ c)
    have hc : Continuous fun w : Conf ι ν × Conf ι ν => (w, s₀ - δ) := by fun_prop
    have h2 := (hc.continuousAt (x := (q₀ + δ • V₀, V₀))).eventually h1
    obtain ⟨D, hD, hD'⟩ := exists_openDense_flight M (s₀ - δ)
    have h3 := frequently_inter (X := UnitVel M) hD (frequently_iff.2 fun {U} hU =>
      ⟨(q₀ + δ • V₀, V₀), mem_of_mem_nhds hU, hV, h2⟩)
    refine h3.mono fun w hw => ⟨hw.1, hw.2.mono fun w' hw' => ?_⟩
    refine ⟨s₀ - δ, [], rfl, ⟨hT, fun u hu c => hw'.1 u ⟨hu.1.le, hu.2⟩ c (Set.notMem_empty c)⟩,
      by simp [totalTime], fun u hu => hD' w' hw'.2 u ⟨by linarith [hu.1], hu.2⟩⟩
  | cons a l ih =>
    intro q₀ V₀ s₀ δ hF hδ hV
    obtain ⟨c, s₁⟩ := a
    have hδ1 := hδ.1
    have hδ2 := hδ.2
    obtain ⟨hs, hfree, honly, hinc, htail⟩ := hF
    simp only at honly hinc htail
    set q₁ := q₀ + s₀ • V₀ with hq₁
    set V₁ := c.out q₁ V₀ with hV₁
    have hs₁ := htail.pos
    have hV1 : UnitVel M V₁ := hV.out honly.1
    -- the segment with one collision
    have e1 : q₀ + δ • V₀ + (s₀ - δ) • V₀ = q₁ := by rw [hq₁]; module
    have hF1 : Follows (q₀ + δ • V₀) V₀ (s₀ - δ) [(c, s₁ / 2)] := by
      refine ⟨sub_pos.2 hδ.2, fun u hu => ?_, ?_, ?_, ?_⟩
      · rw [show q₀ + δ • V₀ + u • V₀ = q₀ + (δ + u) • V₀ by module]
        exact hfree _ ⟨by linarith [hδ.1, hu.1], by linarith [hu.2]⟩
      · rw [e1]; exact honly
      · rw [e1]; exact hinc
      · rw [e1]
        exact ⟨half_pos hs₁, fun u hu => follows_strict htail u ⟨hu.1, by linarith [hu.2]⟩⟩
    have hF0 : M.UStrict (q₀ + δ • V₀) := hfree δ hδ
    have hE1 : endState (q₀ + δ • V₀) V₀ (s₀ - δ) [(c, s₁ / 2)] = (q₁ + (s₁ / 2) • V₁, V₁) := by
      simp only [endState, e1, hV₁]
    obtain ⟨D₁, hD₁, hD₁'⟩ := exists_openDense_flight M (s₀ + s₁)
    obtain ⟨D₂, hD₂, hD₂'⟩ := exists_openDense_contact c (s₀ + s₁)
    have h2 := frequently_inter (X := UnitVel M) hD₁
      (ih q₁ V₁ s₁ (s₁ / 2) htail ⟨half_pos hs₁, half_lt_self hs₁⟩ hV1)
    have h3 : ∃ᶠ w in 𝓝 (q₀ + δ • V₀, V₀), UnitVel M w.2 ∧ ∀ᶠ w' in 𝓝 w,
        ∃ t t', Follows w'.1 w'.2 t [(c, t')] ∧ t + t' = s₀ - δ + s₁ / 2 ∧
          ((∃ (s : ℝ) (l' : List (M.Contact × ℝ)), l'.length = l.length ∧
            Follows (endState w'.1 w'.2 t [(c, t')]).1 (endState w'.1 w'.2 t [(c, t')]).2 s l' ∧
            totalTime s l' = totalTime s₁ l - s₁ / 2 ∧
            SimpleAlong (endState w'.1 w'.2 t [(c, t')]).1
              (endState w'.1 w'.2 t [(c, t')]).2 s l') ∧
            endState w'.1 w'.2 t [(c, t')] ∈ D₁) := by
      rw [frequently_iff]
      intro U hU
      have h4 := hit_back hF1 hF0 hU
      rw [hE1] at h4
      obtain ⟨x, ⟨hx1, hx2⟩, w, hwU, hw0, t, t', hw1, hw2, hw3⟩ := (h2.and_eventually h4).exists
      refine ⟨w, hwU, ?_, ?_⟩
      · rw [← hw3] at hx1
        exact UnitVel.of_out hw1.2.2.1.1 hx1
      · obtain ⟨F, hd, hd0, hev⟩ := follows_persist_strict hw1 hw0
        have h5 : ∀ᶠ w' in 𝓝 w, _ := hd.continuousAt.eventually (by
          rw [hd0, hw3]; exact hx2)
        filter_upwards [hev, h5] with w' ⟨_, r, k, hk, h6, h7, h8⟩ h9
        obtain ⟨r', rfl⟩ := eq_singleton_of_map hk
        rw [← h8] at h9
        refine ⟨r, r', h6, ?_, h9⟩
        simp only [totalTime, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
          add_zero] at h7
        linarith
    have h4 := frequently_inter (X := UnitVel M) (hD₁.inter hD₂) h3
    refine h4.mono fun w hw => ⟨hw.1, hw.2.mono fun w' hw' => ?_⟩
    obtain ⟨⟨t, t', h5, h6, ⟨s₂, l₂, h7, h8, h9, h10⟩, h11⟩, h12, h13⟩ := hw'
    obtain ⟨ht, k1, k2, k3, ht', k4⟩ := h5
    simp only at k2 k3 ht' k4
    simp only [endState] at h8 h10 h11
    refine ⟨t, (c, t' + s₂) :: l₂, by simp [h7], ⟨ht, k1, k2, k3, (h8.prolong ht' k4).1⟩, ?_,
      fun u hu => ?_, ?_, ?_⟩
    · rw [totalTime_cons, totalTime_cons]
      unfold totalTime at h9 ⊢
      simp only at h9 ⊢
      linarith
    · exact hD₁' w' h12 u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · intro i s' _
      exact hD₂' w' h13 t ⟨by linarith, by linarith⟩ k2.1 i s'
    · refine SimpleAlong.prolong (fun u hu => ?_) h10
      have h14 := hD₁' _ h11 (u - t') ⟨by linarith [hu.1], by linarith [hu.2]⟩
      simp only at h14
      rwa [show w'.1 + t • w'.2 + t' • c.out (w'.1 + t • w'.2) w'.2 +
        (u - t') • c.out (w'.1 + t • w'.2) w'.2 =
        w'.1 + t • w'.2 + u • c.out (w'.1 + t • w'.2) w'.2 by module] at h14

/-! ### The trajectory of a word and its hits -/

/-- The trajectory of a word has as many hits as the word has contacts. -/
theorem exists_glued_hits (l : List (M.Contact × ℝ)) : ∀ (q₀ V₀ : Conf ι ν) (s : ℝ),
    Follows q₀ V₀ s l → ∃ q v : ℝ → Conf ι ν, (∀ u < s, v u = V₀ ∧ q u = q₀ + u • V₀) ∧
      (∀ τ ∈ Ioc 0 (totalTime s l), M.RegularAt q v τ) ∧
      (∃ S : Finset ℝ, S.card = l.length ∧ (∀ t ∈ S, s ≤ t ∧ t < totalTime s l) ∧
        ∀ t ∈ Ioc 0 (totalTime s l), t ∈ S ↔ ¬ M.UStrict (q t)) ∧
      (SimpleAlong q₀ V₀ s l → ∀ t ∈ Ioo 0 (totalTime s l), SimpleState M (q t) (v t) ∧
        ∀ i, ∀ s' ∈ M.box, OnFold M (q t) i s' → M.UStrict (q t)) := by
  induction l with
  | nil =>
    rintro q₀ V₀ s ⟨hs, hfree⟩
    have hT : totalTime s ([] : List (M.Contact × ℝ)) = s := by simp [totalTime]
    rw [hT]
    refine ⟨fun u => q₀ + u • V₀, fun _ => V₀, fun u _ => ⟨rfl, rfl⟩, fun τ hτ => ?_,
      ⟨∅, rfl, by simp, fun t ht => ?_⟩, fun hS t ht => ?_⟩
    · exact ⟨V₀, 1, one_pos, fun u _ => ⟨rfl, by module⟩, fun u _ => ⟨rfl, by module⟩,
        Or.inl ⟨rfl, hfree τ hτ⟩⟩
    · simpa using hfree t ht
    · exact ⟨hS t ⟨ht.1, ht.2.le⟩, fun _ _ _ _ => hfree t ⟨ht.1, ht.2.le⟩⟩
  | cons a l ih =>
    obtain ⟨c, s₁⟩ := a
    rintro q₀ V₀ s ⟨hs, hfree, honly, hinc, htail⟩
    simp only at honly hinc htail
    obtain ⟨q', v', h1, h2, ⟨S, hS1, hS2, hS3⟩, h3⟩ := ih _ _ _ htail
    have hs₁ := htail.pos
    have hT' := htail.totalTime_pos
    rw [totalTime_cons]
    simp only
    set q : ℝ → Conf ι ν := fun u => if u < s then q₀ + u • V₀ else q' (u - s) with hq
    set v : ℝ → Conf ι ν := fun u => if u < s then V₀ else v' (u - s) with hv
    have hlt : ∀ u < s, v u = V₀ ∧ q u = q₀ + u • V₀ := fun u hu => by simp [hq, hv, hu]
    have hge : ∀ u, s ≤ u → v u = v' (u - s) ∧ q u = q' (u - s) := fun u hu => by
      simp [hq, hv, not_lt.2 hu]
    have hqs : q s = q₀ + s • V₀ := by
      obtain ⟨-, h6⟩ := hge s le_rfl
      obtain ⟨-, h8⟩ := h1 0 hs₁
      rw [sub_self] at h6
      rw [h6, h8, zero_smul, add_zero]
    refine ⟨q, v, hlt, fun τ hτ => ?_, ⟨insert s (S.image fun t => s + t), ?_, ?_, ?_⟩, ?_⟩
    · rcases lt_trichotomy τ s with h4 | h4 | h4
      · -- before the first hit
        obtain ⟨h5, h6⟩ := hlt τ h4
        refine ⟨V₀, s - τ, sub_pos.2 h4, fun u hu => ?_, fun u hu => ?_, Or.inl ⟨h5, ?_⟩⟩
        · obtain ⟨h7, h8⟩ := hlt u (hu.2.trans h4)
          exact ⟨h7, by rw [h8, h6]; module⟩
        · obtain ⟨h7, h8⟩ := hlt u (by linarith [hu.2])
          exact ⟨by rw [h7, h5], by rw [h8, h6, h5]; module⟩
        · rw [h6]; exact hfree τ ⟨hτ.1, h4⟩
      · -- the first hit
        subst h4
        obtain ⟨h5, h6⟩ := hge τ le_rfl
        obtain ⟨h7, h8⟩ := h1 0 hs₁
        rw [sub_self] at h5 h6
        rw [h7] at h5
        rw [h8, zero_smul, add_zero] at h6
        refine ⟨V₀, s₁, hs₁, fun u hu => ?_, fun u hu => ?_, Or.inr ⟨c, ?_, ?_, ?_⟩⟩
        · obtain ⟨h9, h10⟩ := hlt u hu.2
          exact ⟨h9, by rw [h10, h6]; module⟩
        · obtain ⟨h9, h10⟩ := hge u hu.1
          obtain ⟨h11, h12⟩ := h1 (u - τ) (by linarith [hu.2])
          exact ⟨by rw [h9, h11, h5], by rw [h10, h12, h6, h5]⟩
        · rwa [h6]
        · rwa [h6]
        · rw [h5, h6]
      · -- after the first hit
        have hτ' : 0 < τ - s := sub_pos.2 h4
        obtain ⟨vm, ε, hε, hl, hr, h⟩ := h2 (τ - s) ⟨hτ', by linarith [hτ.2]⟩
        obtain ⟨h5, h6⟩ := hge τ h4.le
        have hsub : ∀ u, u - s - (τ - s) = u - τ := fun u => by ring
        refine ⟨vm, min ε (τ - s), lt_min hε hτ', fun u hu => ?_, fun u hu => ?_, ?_⟩
        · have h7 : τ - ε < u := by linarith [hu.1, min_le_left ε (τ - s)]
          have h8 : s < u := by linarith [hu.1, min_le_right ε (τ - s)]
          obtain ⟨h9, h10⟩ := hge u h8.le
          obtain ⟨h11, h12⟩ := hl (u - s) ⟨by linarith, by linarith [hu.2]⟩
          exact ⟨by rw [h9, h11], by rw [h10, h12, h6, hsub]⟩
        · have h7 : u < τ + ε := by linarith [hu.2, min_le_left ε (τ - s)]
          obtain ⟨h9, h10⟩ := hge u (h4.le.trans hu.1)
          obtain ⟨h11, h12⟩ := hr (u - s) ⟨by linarith [hu.1], by linarith⟩
          exact ⟨by rw [h9, h11, h5], by rw [h10, h12, h6, h5, hsub]⟩
        · rw [h5, h6]; exact h
    · rw [Finset.card_insert_of_notMem, Finset.card_image_of_injective _ (add_right_injective s),
        hS1, List.length_cons]
      intro h4
      obtain ⟨t, ht, h5⟩ := Finset.mem_image.1 h4
      have := (hS2 t ht).1
      linarith
    · intro t ht
      rcases Finset.mem_insert.1 ht with rfl | ht
      · exact ⟨le_rfl, by linarith⟩
      · obtain ⟨t', ht', rfl⟩ := Finset.mem_image.1 ht
        obtain ⟨h4, h5⟩ := hS2 t' ht'
        exact ⟨by linarith, by linarith⟩
    · intro t ht
      rw [Finset.mem_insert, Finset.mem_image]
      rcases lt_trichotomy t s with h4 | h4 | h4
      · have h5 : M.UStrict (q t) := by rw [(hlt t h4).2]; exact hfree t ⟨ht.1, h4⟩
        refine iff_of_false ?_ (not_not.2 h5)
        rintro (h6 | ⟨t', ht', h6⟩)
        · exact h4.ne h6
        · have := (hS2 t' ht').1
          linarith
      · refine iff_of_true (Or.inl h4) ?_
        rw [h4, hqs]
        exact stab_not_strict honly
      · rw [(hge t h4.le).2, ← hS3 (t - s) ⟨sub_pos.2 h4, by linarith [ht.2]⟩]
        constructor
        · rintro (h6 | ⟨t', ht', h6⟩)
          · exact absurd h6 h4.ne'
          · rwa [show t - s = t' by linarith]
        · exact fun h6 => Or.inr ⟨t - s, h6, by ring⟩
    · rintro ⟨g1, g2, g3⟩ t ht
      rcases lt_trichotomy t s with h4 | h4 | h4
      · obtain ⟨h5, h6⟩ := hlt t h4
        rw [h5, h6]
        exact ⟨g1 t ⟨ht.1, h4⟩, fun _ _ _ _ => hfree t ⟨ht.1, h4⟩⟩
      · rw [h4, hqs]
        exact ⟨fun i s' hs' hf => absurd hf (g2 i s' hs'),
          fun i s' hs' hf => absurd hf (g2 i s' hs')⟩
      · obtain ⟨h5, h6⟩ := hge t h4.le
        rw [h5, h6]
        exact h3 g3 (t - s) ⟨sub_pos.2 h4, by linarith [ht.2]⟩

/-- The word of a regular trajectory is at least as long as any set of hit times. -/
theorem card_le_length {q v : ℝ → Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hreg : M.IsURegularTrajectoryOn (Icc 0 (totalTime s l)) q v) (h0 : M.UStrict (q 0))
    (hF : Follows (q 0) (v 0) s l) (A : Finset ℝ)
    (hA : ∀ t ∈ A, t ∈ Ioc 0 (totalTime s l) ∧ M.IsHit q t) : A.card ≤ l.length := by
  obtain ⟨q', v', h1, h2, ⟨S, hS1, hS2, hS3⟩, -⟩ := exists_glued_hits l _ _ _ hF
  have hs := hF.pos
  obtain ⟨hv0, hq0⟩ := h1 0 hs
  rw [zero_smul, add_zero] at hq0
  have h3 : ∀ τ ∈ Icc 0 (totalTime s l), M.RegularAt q' v' τ := by
    intro τ hτ
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · refine ⟨v 0, s, hs, fun u hu => ?_, fun u hu => ?_, Or.inl ⟨hv0, by rwa [hq0]⟩⟩
      · obtain ⟨h4, h5⟩ := h1 u (hu.2.trans hs)
        exact ⟨h4, by rw [h5, hq0, sub_zero]⟩
      · obtain ⟨h4, h5⟩ := h1 u (by linarith [hu.2])
        exact ⟨by rw [h4, hv0], by rw [h5, hq0, hv0, sub_zero]⟩
    · exact h2 τ ⟨hτ0, hτ.2⟩
  have h4 := stab_regular_unique ((regularOn_iff _ _ _).1 hreg) h3 hq0.symm hv0.symm
  rw [← hS1]
  refine Finset.card_le_card fun t ht => ?_
  obtain ⟨h5, e, n, h6⟩ := hA t ht
  rw [hS3 t h5, ← (h4 t ⟨h5.1.le, h5.2⟩).1, ustrict_iff]
  exact fun h7 => h7.2 e n h6

/-! ### Regular trajectories: shifts, energy, isolated hits -/

theorem regularOn_shift {q v : ℝ → Conf ι ν} {a b a' b' : ℝ}
    (hreg : M.IsURegularTrajectoryOn (Icc a b) q v) (ha : a ≤ a') (hb : b' ≤ b) :
    M.IsURegularTrajectoryOn (Icc 0 (b' - a')) (shift q a') (shift v a') := by
  intro τ hτ
  obtain ⟨h1, vm, ε, hε, h2, h3, h4⟩ := hreg (a' + τ) ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  refine ⟨h1, vm, ε, hε, fun u hu => ?_, fun u hu => ?_, h4⟩
  · obtain ⟨h5, h6⟩ := h2 (a' + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩
  · obtain ⟨h5, h6⟩ := h3 (a' + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩

theorem unitVel_const {q v : ℝ → Conf ι ν} {a b : ℝ}
    (hreg : M.IsURegularTrajectoryOn (Icc a b) q v) (ha : UnitVel M (v a)) {t : ℝ}
    (ht : t ∈ Icc a b) : UnitVel M (v t) := by
  have h1 := (regularOn_iff _ _ _).1 hreg
  have key := isPreconnected_Icc.induction₂ (s := Icc a b)
    (fun x y => UnitVel M (v x) ↔ UnitVel M (v y)) (fun x hx => ?_)
    (fun x y z _ _ _ h h' => h.trans h') (fun x y _ _ h => h.symm)
    (left_mem_Icc.2 (ht.1.trans ht.2)) ht
  · exact key.1 ha
  obtain ⟨vm, ε, hε, h2, h3, h4⟩ := h1 x hx
  have h5 : UnitVel M (v x) ↔ UnitVel M vm := by
    rcases h4 with ⟨h4, -⟩ | ⟨c, h4, -, h6⟩
    · rw [h4]
    · rw [h6]; exact ⟨UnitVel.of_out h4.1, UnitVel.out h4.1⟩
  refine nhdsWithin_le_nhds ?_
  filter_upwards [Ioo_mem_nhds (sub_lt_self x hε) (lt_add_of_pos_right x hε)] with y hy
  rcases lt_or_ge y x with h6 | h6
  · rw [(h2 y ⟨hy.1, h6⟩).1]; exact h5
  · rw [(h3 y ⟨h6, hy.2⟩).1]

/-- The collision times of a regular physical trajectory over a compact interval are finitely
many. -/
theorem finite_active {q v : ℝ → Conf ι ν} {a b : ℝ}
    (hreg : M.IsRegularTrajectoryOn (Icc a b) q v) :
    {t | t ∈ Icc a b ∧ ∃ c, M.Active (q t) c}.Finite := by
  have h1 := isCompact_Icc.induction_on (s := Icc a b)
    (p := fun s => ({t | t ∈ Icc a b ∧ ∃ c, M.Active (q t) c} ∩ s).Finite) (by simp)
    (fun s t hst ht => ht.subset (inter_subset_inter_right _ hst))
    (fun s t hs ht => by rw [inter_union_distrib_left]; exact hs.union ht) (fun x hx => ?_)
  · exact h1.subset fun t ht => ⟨ht, ht.1⟩
  obtain ⟨-, vm, ε, hε, h2, h3, -⟩ := hreg x hx
  refine ⟨Ioo (x - ε) (x + ε), nhdsWithin_le_nhds
    (Ioo_mem_nhds (sub_lt_self x hε) (lt_add_of_pos_right x hε)),
    (finite_singleton x).subset ?_⟩
  rintro t ⟨⟨ht, c, hc⟩, htε⟩
  by_contra hne
  -- the velocity is constant shortly before `t`
  have h4 : ∃ a' < t, ∀ u ∈ Ioo a' t, v u = v t := by
    rcases lt_or_gt_of_ne hne with h5 | h5
    · exact ⟨x - ε, htε.1, fun u hu => by
        rw [(h2 u ⟨hu.1, hu.2.trans h5⟩).1, (h2 t ⟨htε.1, h5⟩).1]⟩
    · exact ⟨x, h5, fun u hu => by
        rw [(h3 u ⟨hu.1.le, hu.2.trans htε.2⟩).1, (h3 t ⟨h5.le, htε.2⟩).1]⟩
  obtain ⟨a', ha', h5⟩ := h4
  obtain ⟨-, vm', ε', hε', h6, -, h7⟩ := hreg t ht
  rcases h7 with ⟨-, h7⟩ | ⟨c', -, h8, h9⟩
  · exact h7 c hc
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt ha' (sub_lt_self t hε'))
  have h10 : vm' = v t := by
    rw [← (h6 u ⟨(le_max_right _ _).trans_lt hu1, hu2⟩).1]
    exact h5 u ⟨(le_max_left _ _).trans_lt hu1, hu2⟩
  rw [← h10, reflect, eq_comm, sub_eq_self, smul_eq_zero] at h9
  rcases h9 with h9 | h9
  · linarith
  · rw [h9, mInner_zero_right] at h8
    exact lt_irrefl _ h8

/-- The physical bound for a segment that is shorter than its time scale. -/
theorem card_lt_of_physical {N₀ : ℕ} {ε₀ : ℝ} (h : M.PhysicalCollisionBound N₀ ε₀)
    {q v : ℝ → Conf ι ν} {a b : ℝ} (hreg : M.IsRegularTrajectoryOn (Icc a b) q v)
    (hv : UnitVel M (v a)) (hab : b - a < ε₀) (S : Finset ℝ)
    (hS : ∀ t ∈ S, t ∈ Icc a b ∧ ∃ c, M.Active (q t) c) : S.card < N₀ := by
  by_contra hcard
  rw [not_lt] at hcard
  have hfin := finite_active hreg
  set A : Finset ℝ := hfin.toFinset with hA
  have hmem : ∀ t, t ∈ A ↔ t ∈ Icc a b ∧ ∃ c, M.Active (q t) c := fun t => by
    rw [hA, Set.Finite.mem_toFinset]; rfl
  have hk : N₀ ≤ A.card := hcard.trans (Finset.card_le_card fun t ht => (hmem t).2 (hS t ht))
  set f := A.orderEmbOfFin rfl with hf
  have hfA : ∀ i, f i ∈ A := fun i => A.orderEmbOfFin_mem rfl i
  set τ : ℕ → ℝ := fun i => if hi : i < A.card then f ⟨i, hi⟩ else 0 with hτ
  have hτf : ∀ i (hi : i < A.card), τ i = f ⟨i, hi⟩ := fun i hi => by simp [hτ, hi]
  obtain ⟨i, hi, h1⟩ := h q v a b hreg hv.1 hv.2 τ
    (fun i hi => by rw [hτf i (hi.trans_le hk)]; exact (hmem _).1 (hfA _))
    (fun i hi => by
      have hi' := hi.trans_le hk
      rw [hτf i (by omega), hτf (i + 1) hi']
      refine ⟨f.strictMono (by simp [Fin.lt_def]), fun t ht c hc => ?_⟩
      have h2 : t ∈ A := (hmem t).2 ⟨⟨((hmem _).1 (hfA _)).1.1.trans ht.1.le,
        ht.2.le.trans ((hmem _).1 (hfA _)).1.2⟩, c, hc⟩
      have h3 : t ∈ Set.range f := by rw [hf, A.range_orderEmbOfFin rfl]; exact h2
      obtain ⟨j, rfl⟩ := h3
      have h4 := f.lt_iff_lt.1 ht.1
      have h5 := f.lt_iff_lt.1 ht.2
      rw [Fin.lt_def] at h4 h5
      simp only at h4 h5
      omega)
  rw [hτf i (by omega), hτf (i + 1) (hi.trans_le hk)] at h1
  have h2 := ((hmem _).1 (hfA ⟨i, by omega⟩)).1.1
  have h3 := ((hmem _).1 (hfA ⟨i + 1, hi.trans_le hk⟩)).1.2
  linarith

/-! ### Folding -/

theorem foldSign_mul_self (a x : ℝ) : foldSign a x * foldSign a x = 1 := by
  unfold foldSign; split_ifs <;> norm_num

theorem UnitVel.foldVel {V : Conf ι ν} (hV : UnitVel M V) (q : Conf ι ν) :
    UnitVel M (M.foldVel q V) := by
  constructor
  · intro s hs
    rw [← hV.1 s hs]
    exact Finset.sum_congr rfl fun i _ => by simp [Model.foldVel, hs]
  · rw [← hV.2]
    unfold kinetic massInner
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.inner_apply, PiLp.inner_apply]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    by_cases hs : s ∈ M.box
    · have h := foldSign_mul_self (M.width s) (q i s)
      simp only [Model.foldVel, hs, ite_true, RCLike.inner_apply, conj_trivial]
      linear_combination (V i s * V i s) * h
    · simp [Model.foldVel, hs]

/-- An unfolded contact folds to a physical one. -/
theorem active_of_not_strict {q : Conf ι ν} (h : ¬ M.UStrict q)
    (hadm : M.Admissible (M.foldConf q)) : ∃ c, M.Active (M.foldConf q) c := by
  unfold UStrict at h
  push Not at h
  obtain ⟨c, hc⟩ := h
  obtain ⟨n, hn, h1⟩ := M.exists_rel_le q c.e.i c.e.j c.e.parity c.n
  rw [← c.rel_eq_urel] at h1
  exact ⟨.pair c.e.i c.e.j n, c.lt, hn, (h1.trans hc).antisymm (hadm.2 _ _ c.e.ne n hn)⟩

/-! ### The bound -/

/-- An orbit segment that follows a word and is shorter than the time scale of the physical bound
has fewer hits than the bound allows. -/
theorem length_lt_of_physical {N₀ : ℕ} {ε₀ : ℝ} (h : M.PhysicalCollisionBound N₀ ε₀)
    {q₀ V₀ : Conf ι ν} {s₀ : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q₀ V₀ s₀ l)
    (hV : UnitVel M V₀) (hT : totalTime s₀ l < ε₀) : l.length < N₀ := by
  -- a simple state nearby
  have hs₀ := hF.pos
  obtain ⟨w, hw, hw'⟩ := (frequently_simple l q₀ V₀ s₀ (s₀ / 2) hF
    ⟨half_pos hs₀, half_lt_self hs₀⟩ hV).exists
  obtain ⟨s, l', hl, hF', hT', hS'⟩ := hw'.self_of_nhds
  obtain ⟨q, v, h1, h2, ⟨S, hS1, hS2, hS3⟩, h3⟩ := exists_glued_hits l' _ _ _ hF'
  have h4 := h3 hS'
  have hs := hF'.pos
  set T := totalTime s l' with hTdef
  have hsT : s ≤ T := by
    rcases l' with _ | ⟨b, l''⟩
    · rw [hTdef, stab_totalTime_nil]
    · rw [hTdef, totalTime_cons]
      have := hF'.2.2.2.2.totalTime_pos
      linarith
  -- the folded trajectory
  have hreg : M.IsURegularTrajectoryOn (Ioo 0 T) q v :=
    (regularOn_iff _ _ _).2 fun τ hτ => h2 τ ⟨hτ.1, hτ.2.le⟩
  obtain ⟨p, hp, hp'⟩ := regular_of_unfolded M isOpen_Ioo hreg fun t ht i s' hs' hf => by
    obtain ⟨h5, h6⟩ := h4 t ht
    exact ⟨((ustrict_iff _).1 (h6 i s' hs' hf)).2, h5 i s' hs' hf⟩
  -- a start in the first flight, off the folds
  obtain ⟨a, ha, haf⟩ : ∃ a ∈ Ioo 0 s, ∀ i, ∀ s' ∈ M.box, ¬ OnFold M (q a) i s' := by
    have hZ : (⋃ x : ι × Fin ν, {u : ℝ | w.2 x.1 x.2 ≠ 0 ∧
        OnFold M (w.1 + u • w.2) x.1 x.2}).Countable := by
      refine countable_iUnion fun x => ?_
      refine (countable_range fun k : ℤ =>
        (k * M.width x.2 - w.1 x.1 x.2) / w.2 x.1 x.2).mono ?_
      rintro u ⟨h5, k, hk⟩
      refine ⟨k, ?_⟩
      have h6 : (w.1 + u • w.2) x.1 x.2 = w.1 x.1 x.2 + u * w.2 x.1 x.2 := by simp
      rw [h6] at hk
      simp only
      rw [div_eq_iff h5]; linarith
    obtain ⟨a, ha1, ha2⟩ := (hZ.dense_compl ℝ).exists_between hs
    refine ⟨a, ha2, fun i s' hs' hf => ha1 (mem_iUnion.2 ⟨(i, s'), ?_, ?_⟩)⟩
    · have h5 := ((h4 a ⟨ha2.1, ha2.2.trans_le hsT⟩).1 i s' hs' hf).1
      rwa [(h1 a ha2.2).1] at h5
    · rwa [(h1 a ha2.2).2] at hf
  have haT : a ∈ Ioo 0 T := ⟨ha.1, ha.2.trans_le hsT⟩
  -- an end after all hits
  obtain ⟨b, hb1, hb2, hb3⟩ : ∃ b, a < b ∧ b < T ∧ ∀ t ∈ S, t < b := by
    have h5 : ∀ᶠ b in 𝓝[<] T, ∀ t ∈ S, t < b := (Filter.eventually_all_finset S).2 fun t ht =>
      nhdsWithin_le_nhds (lt_mem_nhds (hS2 t ht).2)
    have h6 : ∀ᶠ b in 𝓝[<] T, a < b := nhdsWithin_le_nhds (lt_mem_nhds haT.2)
    obtain ⟨b, ⟨h7, h8⟩, h9⟩ := ((h5.and h6).and self_mem_nhdsWithin).exists
    exact ⟨b, h8, h9, h7⟩
  have hsub : Icc a b ⊆ Ioo 0 T := fun t ht => ⟨ha.1.trans_le ht.1, ht.2.trans_lt hb2⟩
  have hva : UnitVel M (p a) := by
    rw [hp' a haT fun i s' hs' k hk => haf i s' hs' ⟨k, hk⟩, (h1 a ha.2).1]
    exact hw.foldVel _
  have h5 := card_lt_of_physical h (fun t ht => hp t (hsub ht)) hva
    (by have := ha.1; linarith) S fun t ht => by
      have h6 : t ∈ Icc a b := ⟨ha.2.le.trans (hS2 t ht).1, (hb3 t ht).le⟩
      have h7 := hsub h6
      exact ⟨h6, active_of_not_strict ((hS3 t ⟨h7.1, h7.2.le⟩).1 ht) (hp t h7).1⟩
  rwa [hS1, hl] at h5

variable (M) in
/-- Proposition 2.4 (2), second half: the uniform collision bound passes from the physical to the
unfolded system. -/
theorem collisionBound_of_physical (hM : M.Nondegenerate) {N₀ : ℕ} {ε₀ : ℝ} (hε : 0 < ε₀)
    (h : M.PhysicalCollisionBound N₀ ε₀) : ∃ N₁ : ℕ, ∃ ε₁ > 0, M.CollisionBound N₁ ε₁ := by
  have hN : (0 : ℝ) < N₀ + 2 := by positivity
  refine ⟨N₀ + 3, ε₀ / (N₀ + 2), div_pos hε hN, ?_⟩
  intro q v a b hreg hv1 hv2 τ hτ hgap
  by_contra hcon
  push Not at hcon
  -- the hits are ordered and the whole time is short
  have hmono : ∀ j, j < N₀ + 3 → ∀ i < j, τ i < τ j := by
    intro j
    induction j with
    | zero => intro _ i hi; omega
    | succ j ih =>
      intro hj i hi
      have h1 := (hgap j hj).1
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h2 | rfl
      · exact (ih (by omega) i h2).trans h1
      · exact h1
  have htime : ∀ j, j < N₀ + 3 → τ j - τ 0 ≤ j * (ε₀ / (N₀ + 2)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have h1 := hcon j hj
      have h2 := ih (by omega)
      push_cast
      linarith
  have hlong : τ (N₀ + 2) - τ 0 ≤ ε₀ := by
    have h1 := htime (N₀ + 2) (by omega)
    push_cast at h1
    rwa [mul_div_cancel₀ _ hN.ne'] at h1
  -- the segment between the first two and the last two hits
  obtain ⟨a', ha1, ha2⟩ := exists_between (hmono 1 (by omega) 0 (by omega))
  obtain ⟨b', hb1, hb2⟩ := exists_between (hmono (N₀ + 2) (by omega) (N₀ + 1) (by omega))
  have h01 : τ 1 ≤ τ (N₀ + 1) := by
    rcases Nat.eq_zero_or_pos N₀ with h1 | h1
    · rw [h1]
    · exact (hmono (N₀ + 1) (by omega) 1 (by omega)).le
  have hab : 0 < b' - a' := by linarith
  have haa : a ≤ a' := (hτ 0 (by omega)).1.1.trans ha1.le
  have hbb : b' ≤ b := hb2.le.trans (hτ (N₀ + 2) (by omega)).1.2
  have hreg' := regularOn_shift hreg haa hbb
  have hfa : M.IsFree (shift q a') 0 := by
    unfold IsFree
    rw [stab_shift_zero]
    exact fun e n h1 => (hgap 0 (by omega)).2 a' ⟨ha1, ha2⟩ ⟨e, n, h1⟩
  have hfb : M.IsFree (shift q a') (b' - a') := by
    have h1 : shift q a' (b' - a') = q b' := by unfold shift; rw [add_sub_cancel]
    unfold IsFree
    rw [h1]
    exact fun e n h1 => (hgap (N₀ + 1) (by omega)).2 b' ⟨hb1, hb2⟩ ⟨e, n, h1⟩
  obtain ⟨s, l, h0, hF, hT, -, -⟩ := exists_follows_of_regular hab hreg' hfa hfb
  have hv : UnitVel M (shift v a' 0) := by
    rw [stab_shift_zero]
    exact unitVel_const hreg ⟨hv1, hv2⟩ ⟨haa, by linarith⟩
  have h1 := length_lt_of_physical h hF hv (by rw [hT]; linarith)
  -- the word is long
  have h2 : N₀ + 1 ≤ l.length := by
    have hinj : Set.InjOn (fun i : ℕ => τ (i + 1) - a') (Finset.range (N₀ + 1)) := by
      intro i hi j hj hij
      simp only [Finset.coe_range, mem_Iio] at hi hj
      simp only at hij
      rcases lt_trichotomy i j with h3 | h3 | h3
      · have := hmono (j + 1) (by omega) (i + 1) (by omega); linarith
      · exact h3
      · have := hmono (i + 1) (by omega) (j + 1) (by omega); linarith
    have h3 := card_le_length (by rw [hT]; exact hreg') h0 hF
      ((Finset.range (N₀ + 1)).image fun i : ℕ => τ (i + 1) - a') (by
        intro t ht
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 ht
        rw [Finset.mem_range] at hi
        have h4 : τ 1 ≤ τ (i + 1) := by
          rcases Nat.eq_zero_or_pos i with h1 | h1
          · rw [h1]
          · exact (hmono (i + 1) (by omega) 1 (by omega)).le
        have h5 : τ (i + 1) ≤ τ (N₀ + 1) := by
          rcases Nat.lt_or_ge i N₀ with h1 | h1
          · exact (hmono (N₀ + 1) (by omega) (i + 1) (by omega)).le
          · rw [show i = N₀ by omega]
        refine ⟨⟨by linarith, by rw [hT]; linarith⟩, ?_⟩
        have h6 := (hτ (i + 1) (by omega)).2
        unfold IsHit at h6 ⊢
        rwa [show shift q a' (τ (i + 1) - a') = q (τ (i + 1)) by
          unfold shift; rw [add_sub_cancel]])
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at h3
  omega

end Coll

alias collisionBound_of_physical := Coll.collisionBound_of_physical

end Model

end HardBallsBox
