-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.SingularFamily
public import HardBallsBox.Proofs.PhysicalChart
public import HardBallsBox.Proofs.Locus
public import HardBallsBox.Proofs.Onsp
public import HardBallsBox.Proofs.Neutral
public import HardBallsBox.Proofs.Stable

/-!
# The exceptional family of the neutral ranks

For a fixed word the states that follow it form an open set, and one analytic function tests whether
the neutral space is larger than the line of the velocity. When the word contains enough blocks with
the orthogonal non-splitting property, the theorem on rich words says that this function vanishes on
no open set. A regular trajectory that is rich in the future follows such a word. If it is rich in
the past, the state with the opposite velocity follows the reversed words. A word and its reversal
have neutral spaces that correspond to each other under the product of the reflections, so that a
sufficient reversed segment gives a sufficient segment of the trajectory.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology Module
open scoped BigOperators

namespace Model

namespace Rfam

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Common translations are invisible -/

variable (M) in
/-- Two vectors have the same relative projections. -/
@[expose] def SameRel (x y : Conf ι ν) : Prop := ∀ e : M.Symbol, e.relVel x = e.relVel y

theorem SameRel.rel {x y : Conf ι ν} (h : SameRel M x y) (c : M.Contact) : c.rel x = c.rel y := by
  rw [Contact.rel, Contact.rel, h c.e]

theorem SameRel.flight {q q' V V' : Conf ι ν} (hq : SameRel M q q') (hV : SameRel M V V') (u : ℝ) :
    SameRel M (q + u • V) (q' + u • V') := fun e => by
  rw [map_add, map_smul, map_add, map_smul, hq e, hV e]

theorem SameRel.refl {V V' : Conf ι ν} (hV : SameRel M V V') (e : M.Symbol)
    (ω : EuclideanSpace ℝ (Fin ν)) : SameRel M (e.refl ω V) (e.refl ω V') := fun e' => by
  rw [refl_apply, refl_apply, map_sub, map_sub, hV e, hV e']

theorem SameRel.out {q q' V V' : Conf ι ν} (hq : SameRel M q q') (hV : SameRel M V V')
    (c : M.Contact) : SameRel M (c.out q V) (c.out q' V') := by
  rw [Contact.out, Contact.out, hq.rel c]
  exact hV.refl _ _

theorem SameRel.ustrict {x y : Conf ι ν} (h : SameRel M x y) (hx : M.UStrict x) : M.UStrict y :=
  fun c => by rw [← h.rel c]; exact hx c

theorem SameRel.only {x y : Conf ι ν} (h : SameRel M x y) {c : M.Contact} (hx : c.Only x) :
    c.Only y :=
  ⟨by rw [← h.rel c]; exact hx.1, fun c' hc => by rw [← h.rel c']; exact hx.2 c' hc⟩

/-- The contacts that are followed depend only on relative positions and velocities. -/
theorem follows_congr (l : List (M.Contact × ℝ)) : ∀ (q V q' V' : Conf ι ν) (s : ℝ),
    SameRel M q q' → SameRel M V V' → Follows q V s l →
    Follows q' V' s l ∧ wordOf q V s l = wordOf q' V' s l := by
  induction l with
  | nil =>
    rintro q V q' V' s hq hV ⟨hs, h⟩
    exact ⟨⟨hs, fun u hu => (hq.flight hV u).ustrict (h u hu)⟩, rfl⟩
  | cons a l ih =>
    rintro q V q' V' s hq hV ⟨hs, h1, h2, h3, h4⟩
    have hf := hq.flight hV s
    obtain ⟨h5, h6⟩ := ih _ _ _ _ _ hf (hf.out hV a.1) h4
    refine ⟨⟨hs, fun u hu => (hq.flight hV u).ustrict (h1 u hu), hf.only h2, ?_, h5⟩, ?_⟩
    · rw [← hf.rel a.1, ← hV a.1.e]; exact h3
    · rw [wordOf, wordOf, h6, hf.rel a.1]

theorem neutral_congr (w : M.Word) : ∀ V V' : Conf ι ν, SameRel M V V' →
    Word.neutral w V = Word.neutral w V' := by
  induction w with
  | nil => intro V V' _; rfl
  | cons a w ih =>
    intro V V' hV
    rw [Word.neutral, Word.neutral, hV a.1, ih _ _ (hV.refl a.1 a.2)]

theorem neutralDim_eq {n : ℕ} {cs : Fin n → M.Contact} {x : Conf ι ν × Conf ι ν}
    (h : FollowsWord cs x) {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l)
    (hl : l.map Prod.fst = List.ofFn cs) :
    neutralDim cs x = finrank ℝ (Word.neutral (wordOf x.1 x.2 s l) x.2) := by
  rw [neutralDim, vneutral_pmap cs h hF hl]

theorem followsWord_congr {n : ℕ} {cs : Fin n → M.Contact} {q V V' : Conf ι ν}
    (hV : SameRel M V V') (h : FollowsWord cs (q, V)) :
    FollowsWord cs (q, V') ∧ neutralDim cs (q, V') = neutralDim cs (q, V) := by
  obtain ⟨h0, s, l, hF, hl⟩ := h
  obtain ⟨h1, h2⟩ := follows_congr l q V q V' s (fun _ => rfl) hV hF
  have h3 : FollowsWord cs (q, V') := ⟨h0, s, l, h1, hl⟩
  refine ⟨h3, ?_⟩
  rw [neutralDim_eq h3 h1 hl, neutralDim_eq ⟨h0, s, l, hF, hl⟩ hF hl]
  simp only
  rw [h2, neutral_congr _ V V' hV]

/-- The common part of a velocity along the periodic axes can be removed, continuously and without a
change of the relative velocities. -/
theorem exists_reduce [Nonempty ι] (M : Model ι ν) :
    ∃ P : Conf ι ν →L[ℝ] M.velSpace, (∀ V, SameRel M V (P V : Conf ι ν)) ∧
      ∀ V : M.velSpace, P V.1 = V := by
  classical
  have hm : 0 < ∑ i, M.mass i := Finset.sum_pos (fun i _ => M.mass_pos i) Finset.univ_nonempty
  let K : Conf ι ν →ₗ[ℝ] Conf ι ν :=
    { toFun := fun V i => WithLp.toLp 2 fun s =>
        V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j
      map_add' := fun V W => by
        ext i s
        by_cases hs : s ∈ M.box
        · simp [hs]
        · simp [hs, mul_add, Finset.sum_add_distrib, add_div]; ring
      map_smul' := fun a V => by
        ext i s
        by_cases hs : s ∈ M.box
        · simp [hs]
        · have h : ∑ j, M.mass j * (a * V j s) = a * ∑ j, M.mass j * V j s := by
            rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
          simp [hs, h]; ring }
  have hK : ∀ V i s, K V i s =
      V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j :=
    fun _ _ _ => rfl
  have hKm : ∀ V, K V ∈ M.velSpace := by
    intro V s hs
    simp only [hK, hs, ite_false, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
    field_simp
    ring
  refine ⟨(K.codRestrict M.velSpace hKm).toContinuousLinearMap, fun V e => ?_, fun V => ?_⟩
  · change e.relVel V = e.relVel (K V)
    ext s
    rw [relVel_apply, relVel_apply, hK, hK]
    by_cases hs : s ∈ M.box
    · simp [hs]
    · simp [hs, e.parity s hs]
  · refine Subtype.ext ?_
    change K V.1 = V.1
    ext i s
    rw [hK]
    by_cases hs : s ∈ M.box
    · simp [hs]
    · simp [hs, V.2 s hs]

/-! ### The rank test of one word -/

theorem isOpen_interior_states : IsOpen M.interiorStates := by
  have h1 : IsOpen {q : Conf ι ν | M.UStrict q} := by
    simpa [UStrict] using isOpen_avoid (M := M) ∅
  exact (h1.preimage continuous_fst).inter (isOpen_ne_fun continuous_snd continuous_const)

variable (M) in
/-- The state with the velocity multiplied by `σ`. -/
@[expose] noncomputable def signState (σ : ℝ) : M.LState →L[ℝ] Conf ι ν × Conf ι ν :=
  (ContinuousLinearMap.fst ℝ (Conf ι ν) M.velSpace).prod
    (σ • M.velSpace.subtypeL.comp (ContinuousLinearMap.snd ℝ (Conf ι ν) M.velSpace))

theorem signState_apply (σ : ℝ) (x : M.LState) : signState M σ x = (x.1, σ • x.2.1) := rfl

variable (M) in
/-- The number `C` of the theorem on rich words. -/
@[expose] def RichNumber (C : ℕ) : Prop :=
  ∀ (n : ℕ) (cs : Fin n → M.Contact) (x : Conf ι ν × Conf ι ν), FollowsWord cs x →
    x.2 ∈ M.velSpace → x.2 ≠ 0 → (∃ m : ℕ → ℕ, Monotone m ∧ m C ≤ n ∧ ∀ k < C,
      M.HasONSP {e | ∃ i : Fin n, m k ≤ i ∧ (i : ℕ) < m (k + 1) ∧ (cs i).e = e}) →
    ∃ᶠ y in 𝓝 x, neutralDim cs y = 1

/-- The list contains `K` consecutive blocks with the orthogonal non-splitting property. -/
@[expose] def Rich (K : ℕ) (L : List M.Contact) : Prop :=
  ∃ m : ℕ → ℕ, Monotone m ∧ m K ≤ L.length ∧ ∀ k < K,
    M.HasONSP {e | ∃ i : Fin L.length, m k ≤ i ∧ (i : ℕ) < m (k + 1) ∧ (L.get i).e = e}

/-- The states whose sign-changed velocity follows the word. -/
@[expose] def wordDom (σ : ℝ) (L : List M.Contact) : Set M.LState :=
  {x ∈ M.interiorStates | FollowsWord L.get (signState M σ x)}

theorem isOpen_wordDom (σ : ℝ) (L : List M.Contact) : IsOpen (wordDom σ L) :=
  isOpen_interior_states.inter ((isOpen_followsWord L.get).preimage (signState M σ).continuous)

/-- The velocity is neutral. -/
theorem one_le_neutralDim {n : ℕ} (cs : Fin n → M.Contact) {x : Conf ι ν × Conf ι ν}
    (hx : x.2 ∈ M.velSpace) (h0 : x.2 ≠ 0) : 1 ≤ neutralDim cs x := by
  have h1 : x.2 ∈ vneutral (fun i => (cs i).e) (pmap cs x) n :=
    (vs_mem_vneutral _).2 ⟨hx, fun i _ => Submodule.mem_span_singleton_self _⟩
  have : Nontrivial (vneutral (fun i => (cs i).e) (pmap cs x) n) :=
    ⟨⟨⟨x.2, h1⟩, 0, fun h => h0 (congrArg Subtype.val h)⟩⟩
  exact finrank_pos

theorem exists_wordTest (hN : 2 ≤ Fintype.card ι) {C : ℕ} (hC : RichNumber M C)
    {L : List M.Contact} (hL : Rich C L) {σ : ℝ} (hσ : σ * σ = 1) :
    ∃ g : M.LState → ℝ, AnalyticOnNhd ℝ g (wordDom σ L) ∧
      (∀ x ∈ wordDom σ L, ∃ᶠ y in 𝓝 x, g y ≠ 0) ∧
      ∀ x ∈ wordDom σ L, g x = 0 ↔ 1 < neutralDim L.get (signState M σ x) := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have hσ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have hne : ∀ x ∈ wordDom σ L, (signState M σ x).2 ≠ 0 := fun x hx =>
    smul_ne_zero hσ0 fun h => hx.1.2 (Subtype.ext h)
  obtain ⟨A, hA, hker⟩ := exists_analytic_neutral (fun i => (L.get i).e) L.length
  have hdim : ∀ x ∈ wordDom σ L, neutralDim L.get (signState M σ x) =
      finrank ℝ (LinearMap.ker (A (pmap L.get (signState M σ x))).toLinearMap) := fun x hx => by
    rw [hker _ (pmap_props L.get hx.2).2.1]; rfl
  have hAn : AnalyticOnNhd ℝ (fun x => A (pmap L.get (signState M σ x))) (wordDom σ L) := by
    intro x hx
    obtain ⟨h1, h2, _⟩ := pmap_props L.get hx.2
    have h3 : AnalyticAt ℝ (fun x => pmap L.get (signState M σ x)) x :=
      AnalyticAt.comp (g := pmap L.get) h1 ((signState M σ).analyticAt x)
    exact AnalyticAt.comp (g := A) (f := fun x => pmap L.get (signState M σ x))
      (hA _ fun i hi => (h2 i hi).1) h3
  obtain ⟨g, hg, hg0⟩ := exists_analytic_rank_test hAn (d := 1) fun x hx => by
    rw [← hdim x hx]
    exact one_le_neutralDim _ (M.velSpace.smul_mem _ x.2.2) (hne x hx)
  refine ⟨g, hg, fun x hx => ?_, fun x hx => by rw [hg0 x hx, hdim x hx]⟩
  obtain ⟨P, hP, hP'⟩ := exists_reduce M
  -- the reduction of a state to a velocity in `𝒵`
  let R : Conf ι ν × Conf ι ν → M.LState := fun z => (z.1, σ • P z.2)
  have hRc : Continuous R := by fun_prop
  have hRx : R (signState M σ x) = x := by
    refine Prod.ext rfl ?_
    change σ • P (σ • x.2.1) = x.2
    rw [map_smul, hP', smul_smul, hσ, one_smul]
  have hSR : ∀ z, signState M σ (R z) = (z.1, (P z.2 : Conf ι ν)) := fun z => by
    rw [signState_apply]
    refine Prod.ext rfl ?_
    change σ • (σ • (P z.2 : Conf ι ν)) = _
    rw [smul_smul, hσ, one_smul]
  have ht : Tendsto R (𝓝 (signState M σ x)) (𝓝 x) := by
    have := hRc.tendsto (signState M σ x)
    rwa [hRx] at this
  have hev1 : ∀ᶠ z in 𝓝 (signState M σ x), FollowsWord L.get z :=
    (isOpen_followsWord L.get).mem_nhds hx.2
  have hev2 : ∀ᶠ z in 𝓝 (signState M σ x), R z ∈ wordDom σ L :=
    ht.eventually ((isOpen_wordDom σ L).mem_nhds hx)
  refine ht.frequently (((hC _ L.get _ hx.2 (M.velSpace.smul_mem _ x.2.2) (hne x hx) hL).and_eventually
    (hev1.and hev2)).mono ?_)
  rintro z ⟨h1, h2, h3⟩ h4
  have h5 := (hg0 _ h3).1 h4
  rw [← hdim _ h3, hSR, (followsWord_congr (hP z.2) h2).2] at h5
  exact absurd h1 (by have : neutralDim L.get z = neutralDim L.get (z.1, z.2) := rfl; omega)

/-! ### Joining and reversing words -/

theorem wordOf_prolong (q V : Conf ι ν) (δ s : ℝ) (l : List (M.Contact × ℝ)) :
    wordOf q V (δ + s) l = wordOf (q + δ • V) V s l := by
  cases l with
  | nil => rfl
  | cons a l =>
    have h : q + (δ + s) • V = q + δ • V + s • V := by module
    rw [wordOf, wordOf, h]

/-- Two consecutive words. -/
theorem follows_append (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s s' : ℝ)
    (l' : List (M.Contact × ℝ)), Follows q V s l →
    Follows (endState q V s l).1 (endState q V s l).2 s' l' →
    ∃ (r : ℝ) (k : List (M.Contact × ℝ)), Follows q V r k ∧
      totalTime r k = totalTime s l + totalTime s' l' ∧
      k.map Prod.fst = l.map Prod.fst ++ l'.map Prod.fst ∧
      endState q V r k = endState (endState q V s l).1 (endState q V s l).2 s' l' ∧
      wordOf q V r k = wordOf q V s l ++
        wordOf (endState q V s l).1 (endState q V s l).2 s' l' := by
  induction l with
  | nil =>
    rintro q V s s' l' ⟨hs, hfree⟩ h'
    obtain ⟨h1, h2⟩ := Follows.prolong hs hfree h'
    refine ⟨s + s', l', h1, ?_, rfl, h2, wordOf_prolong q V s s' l'⟩
    simp only [totalTime, List.map_nil, List.sum_nil]; ring
  | cons a l ih =>
    rintro q V s s' l' ⟨hs, h1, h2, h3, h4⟩ h'
    obtain ⟨r, k, h5, h6, h7, h8, h9⟩ := ih _ _ _ s' l' h4 h'
    refine ⟨s, (a.1, r) :: k, ⟨hs, h1, h2, h3, h5⟩, ?_, ?_, h8, ?_⟩
    · rw [totalTime_cons, totalTime_cons, h6]; ring
    · simp [h7]
    · rw [wordOf, wordOf, h9]; rfl

theorem follows_free {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (h : Follows q V s l) :
    ∀ u ∈ Ioo 0 s, M.UStrict (q + u • V) := by
  cases l with
  | nil => exact fun u hu => h.2 u ⟨hu.1, hu.2.le⟩
  | cons a l => exact h.2.1

/-- A word can be started later in the first flight. -/
theorem follows_advance {q V : Conf ι ν} {δ s : ℝ} {l : List (M.Contact × ℝ)} (hδ : 0 < δ)
    (hs : δ < s) (h : Follows q V s l) :
    Follows (q + δ • V) V (s - δ) l ∧ endState (q + δ • V) V (s - δ) l = endState q V s l ∧
      wordOf (q + δ • V) V (s - δ) l = wordOf q V s l := by
  have key : q + δ • V + (s - δ) • V = q + s • V := by module
  have key' : ∀ u : ℝ, q + δ • V + u • V = q + (δ + u) • V := fun u => by module
  cases l with
  | nil =>
    obtain ⟨_, hF⟩ := h
    refine ⟨⟨sub_pos.2 hs, fun u hu => ?_⟩, by rw [endState, endState, key], rfl⟩
    rw [key']
    exact hF _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  | cons a l =>
    obtain ⟨_, hF, h2, h3, h4⟩ := h
    refine ⟨⟨sub_pos.2 hs, fun u hu => ?_, ?_, ?_, ?_⟩, by rw [endState, endState, key],
      by rw [wordOf, wordOf, key]⟩
    · rw [key']
      exact hF _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
    · rwa [key]
    · rwa [key]
    · rwa [key]

/-- **Reversal of a word.** The state at the end, with the opposite velocity, follows the contacts in
the opposite order, with the same collision normals. -/
theorem follows_reverse (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    M.UStrict q → Follows q V s l →
    ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)),
      Follows (endState q V s l).1 (-(endState q V s l).2) s' l' ∧
      totalTime s' l' = totalTime s l ∧
      endState (endState q V s l).1 (-(endState q V s l).2) s' l' = (q, -V) ∧
      wordOf (endState q V s l).1 (-(endState q V s l).2) s' l' = (wordOf q V s l).reverse := by
  induction l with
  | nil =>
    rintro q V s h0 ⟨hs, hF⟩
    refine ⟨s, [], ⟨hs, fun u hu => ?_⟩, rfl, ?_, rfl⟩
    · have h : q + s • V + u • (-V) = q + (s - u) • V := by module
      simp only [endState]
      rw [h]
      rcases hu.2.eq_or_lt with rfl | h1
      · simpa using h0
      · exact hF _ ⟨sub_pos.2 h1, by linarith [hu.1]⟩
    · simp only [endState]
      exact Prod.ext (by simp only; module) rfl
  | cons a l ih =>
    obtain ⟨c, t⟩ := a
    rintro q V s h0 ⟨hs, h1, h2, h3, h4⟩
    simp only at h2 h3 h4
    have ht := h4.pos
    have hδ : 0 < t / 2 := by positivity
    have hδt : t / 2 < t := by linarith
    obtain ⟨h5, h6, h7⟩ := follows_advance hδ hδt h4
    have hstart := follows_free h4 _ ⟨hδ, hδt⟩
    obtain ⟨s₁, l₁, g1, g2, g3, g4⟩ := ih _ _ _ hstart h5
    rw [h6] at g1 g3 g4
    rw [h7] at g4
    have hE : endState q V s ((c, t) :: l) =
      endState (q + s • V) (c.out (q + s • V) V) t l := rfl
    set q₂ := q + s • V with hq₂
    set V₂ := c.out q₂ V with hV₂
    have key : ∀ u : ℝ, q₂ + (t / 2) • V₂ + u • (-V₂) = q₂ + (t / 2 - u) • V₂ := fun u => by module
    have key0 : q₂ + (t / 2) • V₂ + (t / 2) • (-V₂) = q₂ := by module
    have hout : c.out q₂ (-V₂) = -V := by
      have : c.out q₂ (-V₂) = -c.out q₂ V₂ := map_neg _ _
      rw [this, hV₂, out_out c _ _ h2.1]
    have hmid : Follows (q₂ + (t / 2) • V₂) (-V₂) (t / 2) [(c, s)] := by
      refine ⟨hδ, fun u hu => ?_, ?_, ?_, ?_⟩
      · rw [key]
        exact follows_free h4 _ ⟨sub_pos.2 hu.2, by linarith [hu.1]⟩
      · rw [key0]; exact h2
      · simp only
        rw [key0, map_neg, inner_neg_right, hV₂, c.inner_rel_out _ _ h2.1, neg_neg]
        exact h3
      · simp only
        rw [key0, hout]
        refine ⟨hs, fun u hu => ?_⟩
        have h : q₂ + u • (-V) = q + (s - u) • V := by rw [hq₂]; module
        rw [h]
        rcases hu.2.eq_or_lt with rfl | h8
        · simpa using h0
        · exact h1 _ ⟨sub_pos.2 h8, by linarith [hu.1]⟩
    have hend : endState (q₂ + (t / 2) • V₂) (-V₂) (t / 2) [(c, s)] = (q, -V) := by
      simp only [endState]
      rw [key0, hout]
      exact Prod.ext (by simp only [hq₂]; module) rfl
    have hword : wordOf (q₂ + (t / 2) • V₂) (-V₂) (t / 2) [(c, s)] =
        [(c.e, (2 * M.radius)⁻¹ • c.rel q₂)] := by
      simp only [wordOf, key0]
    rw [hE]
    obtain ⟨r, k, f1, f2, -, f4, f5⟩ := follows_append l₁ _ _ _ (t / 2) [(c, s)] g1
      (by rw [g3]; exact hmid)
    rw [g3] at f4 f5
    refine ⟨r, k, f1, ?_, f4.trans hend, ?_⟩
    · rw [f2, g2, totalTime_cons]
      simp only [totalTime, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
      ring
    · have h8 : wordOf q V s ((c, t) :: l) =
          (c.e, (2 * M.radius)⁻¹ • c.rel q₂) :: wordOf q₂ V₂ t l := rfl
      rw [f5, g4, h8, List.reverse_cons]
      exact congrArg _ hword

theorem isUnit_wordOf (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → Word.IsUnit (wordOf q V s l) := by
  induction l with
  | nil => intro q V s _ a ha; exact absurd ha List.not_mem_nil
  | cons a l ih =>
    rintro q V s ⟨-, -, h2, -, h4⟩ b hb
    rcases List.mem_cons.1 hb with rfl | hb
    · have hr := M.radius_pos
      simp only
      rw [norm_smul, h2.1, norm_inv, Real.norm_of_nonneg (by positivity)]
      field_simp
    · exact ih _ _ _ h4 b hb

theorem endState_snd (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    (endState q V s l).2 = Word.map (wordOf q V s l) V := by
  induction l with
  | nil => intro q V s; rfl
  | cons a l ih => intro q V s; exact ih _ _ _

theorem wordOf_symbols (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    List.map Prod.fst (wordOf q V s l) = (l.map Prod.fst).map Contact.e := by
  induction l with
  | nil => intro q V s; rfl
  | cons a l ih => intro q V s; simp only [wordOf, List.map_cons, ih]

/-! ### Neutral spaces of reversed words -/

theorem isUnit_reverse {w : M.Word} (hw : Word.IsUnit w) : Word.IsUnit w.reverse :=
  fun a ha => hw a (List.mem_reverse.1 ha)

theorem map_reverse (w : M.Word) : Word.IsUnit w → ∀ u, Word.map w.reverse (Word.map w u) = u := by
  induction w with
  | nil => intro _ u; rfl
  | cons a w ih =>
    intro hw u
    have h1 : Word.map (a :: w) u = Word.map w (a.1.refl a.2 u) := rfl
    rw [List.reverse_cons, Word.map_append, h1, ih fun b hb => hw b (List.mem_cons_of_mem _ hb)]
    exact refl_refl a.1 (hw a List.mem_cons_self) u

/-- The product of the reflections carries the neutral space of a word to that of the reversed word. -/
theorem mem_neutral_reverse (w : M.Word) : Word.IsUnit w → ∀ V u : Conf ι ν,
    Word.map w u ∈ Word.neutral w.reverse (-(Word.map w V)) ↔ u ∈ Word.neutral w V := by
  induction w with
  | nil => intro _ V u; rfl
  | cons a w ih =>
    intro hw V u
    have hw' : Word.IsUnit w := fun b hb => hw b (List.mem_cons_of_mem _ hb)
    have ha : ‖a.2‖ = 1 := hw a List.mem_cons_self
    have h1 : ∀ u, Word.map (a :: w) u = Word.map w (a.1.refl a.2 u) := fun _ => rfl
    have h2 : w.reverse ++ [a] = w.reverse ++ [(a.1, a.2)] := rfl
    rw [List.reverse_cons, h1, h1, h2, Word.mem_neutral_append, ih hw', map_neg,
      map_reverse w hw', map_reverse w hw', Word.mem_neutral_cons, map_neg, relVel_refl, relVel_refl]
    have h3 : rho a.2 (a.1.relVel u) ∈ Submodule.span ℝ {-(rho a.2 (a.1.relVel V))} ↔
        a.1.relVel u ∈ Submodule.span ℝ {a.1.relVel V} := by
      rw [Submodule.mem_span_singleton, Submodule.mem_span_singleton]
      constructor
      · rintro ⟨x, hx⟩
        refine ⟨-x, ?_⟩
        have h4 := congrArg (rho a.2) hx
        rw [map_smul, map_neg, rho_rho ha, rho_rho ha] at h4
        rw [← h4]; module
      · rintro ⟨x, hx⟩
        exact ⟨-x, by rw [← hx, map_smul]; module⟩
    rw [h3]
    constructor
    · rintro ⟨h4, h5⟩
      refine ⟨?_, h5, h4⟩
      have h6 := refl_mem_velSpace a.1 a.2 (Word.neutral_le _ _ h4)
      rwa [refl_refl a.1 ha] at h6
    · rintro ⟨-, h5, h4⟩
      exact ⟨h4, h5⟩

theorem neutral_reverse_eq_span {w : M.Word} (hw : Word.IsUnit w) {V : Conf ι ν}
    (hV : V ∈ M.velSpace) (h : Word.neutral w V = Submodule.span ℝ {V}) :
    Word.neutral w.reverse (-(Word.map w V)) = Submodule.span ℝ {-(Word.map w V)} := by
  apply le_antisymm
  · intro y hy
    have h1 : Word.map w (Word.map w.reverse y) = y := by
      have := map_reverse w.reverse (isUnit_reverse hw) y
      rwa [List.reverse_reverse] at this
    rw [← h1, mem_neutral_reverse w hw, h, Submodule.mem_span_singleton] at hy
    obtain ⟨x, hx⟩ := hy
    rw [← h1, ← hx, Submodule.mem_span_singleton]
    exact ⟨-x, by rw [map_smul]; module⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact Word.self_mem_neutral _ (M.velSpace.neg_mem (Word.map_mem_velSpace w hV))

theorem one_lt_finrank {N : Submodule ℝ (Conf ι ν)} {V : Conf ι ν} (hV : V ∈ N) (h0 : V ≠ 0)
    (h : N ≠ Submodule.span ℝ {V}) : 1 < finrank ℝ N := by
  by_contra h1
  refine h (Submodule.eq_of_le_of_finrank_le
    ((Submodule.span_singleton_le_iff_mem _ _).2 hV) ?_).symm
  rw [finrank_span_singleton h0]; omega

/-! ### Rich lists -/

theorem hasONSP_mono {T T' : Set M.Symbol} (h : T ⊆ T') (hT : M.HasONSP T) : M.HasONSP T' := by
  rintro ⟨B₁, B₂, h1, h2, h3, h4, h5⟩
  exact hT ⟨B₁, B₂, h1, h2, h3, h4, fun e he => h5 e (h he)⟩

theorem Rich.zero (L : List M.Contact) : Rich 0 L :=
  ⟨fun _ => 0, monotone_const, Nat.zero_le _, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

theorem Rich.append {K : ℕ} {L D : List M.Contact} (h : Rich K L)
    (hD : M.HasONSP {e | ∃ c ∈ D, c.e = e}) : Rich (K + 1) (L ++ D) := by
  obtain ⟨m, hm, hmK, hr⟩ := h
  have hlen : (L ++ D).length = L.length + D.length := List.length_append
  refine ⟨fun j => if j ≤ K then m j else (L ++ D).length, fun i j hij => ?_, by simp,
    fun k hk => ?_⟩
  · simp only
    split_ifs with h1 h2 h2
    · exact hm hij
    · exact (hm h1).trans (hmK.trans (by omega))
    · omega
    · exact le_rfl
  · rcases (Nat.lt_succ_iff.1 hk).eq_or_lt with rfl | hk'
    · refine hasONSP_mono ?_ hD
      rintro e ⟨c, hc, rfl⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
      refine ⟨⟨L.length + i, by omega⟩, ?_, ?_, ?_⟩
      · simp only [le_refl, ite_true]; omega
      · simp only [Nat.not_succ_le_self, ite_false]; omega
      · simp
    · refine hasONSP_mono ?_ (hr k hk')
      rintro e ⟨i, h1, h2, rfl⟩
      refine ⟨⟨i, by have := i.2; omega⟩, ?_, ?_, ?_⟩
      · simpa only [hk'.le, ite_true] using h1
      · simpa only [Nat.succ_le_of_lt hk', ite_true] using h2
      · simp [List.getElem_append_left i.2]

/-- **Theorem 3.1.** Box-rich sets of symbols have the orthogonal non-splitting property. -/
theorem hasONSP_of_boxRich (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : Set M.Symbol}
    (h : M.BoxRich T) : M.HasONSP T := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases hN.eq_or_lt with h4 | h4
  · have hT : T.Nonempty := by
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card ι)
      rcases Relation.ReflTransGen.cases_head (h1 a b) with h5 | ⟨_, ⟨e, he, -⟩, -⟩
      · exact absurd h5 hab
      · exact ⟨e, he⟩
    by_contra h5
    refine h3 ⟨h4.symm, (not_hasONSP_iff M hν h4.symm T ?_).1 h5⟩
    exact (iSup_normalSpace_eq_iff M hν h4.symm T).2 ⟨h2, fun _ => hT⟩
  · exact (hasONSP_iff M hν h4 T).2 ⟨h1, h2⟩

/-! ### Words along a trajectory -/

section Orbit

variable {q v : ℝ → Conf ι ν}

/-- A regular trajectory follows a word between two times at which nothing is touched. -/
theorem exists_piece (hreg : M.IsURegularTrajectoryOn univ q v) {a b : ℝ} (hab : a < b)
    (hb : M.UStrict (q b)) :
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows (q a) (v a) s l ∧ totalTime s l = b - a ∧
      endState (q a) (v a) s l = (q b, v b) ∧
      ∀ e, e ∈ M.symbolsOn (Ioc a b) q v ↔ ∃ x ∈ l, x.1.e = e := by
  have H : ∀ t, M.RegularAt (fun u => q (u + a)) (fun u => v (u + a)) t := by
    intro t
    obtain ⟨vm, ε, hε, h1, h2, h3⟩ := (regularOn_iff _ _ _).1 hreg (t + a) (mem_univ _)
    refine ⟨vm, ε, hε, fun u hu => ?_, fun u hu => ?_, h3⟩
    · obtain ⟨h4, h5⟩ := h1 (u + a) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨h4, by simp only [h5]; congr 2; ring⟩
    · obtain ⟨h4, h5⟩ := h2 (u + a) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      exact ⟨h4, by simp only [h5]; congr 2; ring⟩
  obtain ⟨s, l, h1, h2, h3, h4⟩ := hasWord_zero (sub_pos.2 hab) (fun τ _ => H τ)
    (by simp only [sub_add_cancel]; exact hb)
  simp only [zero_add, sub_add_cancel] at h1 h3
  refine ⟨s, l, h1, by rw [h2, sub_zero], h3, fun e => ?_⟩
  rw [mem_symbolsOn_iff hreg (subset_univ _), ← h4 e]
  constructor
  · rintro ⟨τ, hτ, hc⟩
    exact ⟨τ - a, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, by simpa only [sub_add_cancel] using hc⟩
  · rintro ⟨τ, hτ, hc⟩
    exact ⟨τ + a, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, hc⟩

theorem exists_strict_right (hreg : M.IsURegularTrajectoryOn univ q v) (t : ℝ) :
    ∃ t' > t, M.UStrict (q t') := by
  have H := fun t => (regularOn_iff _ _ _).1 hreg t (mem_univ _)
  obtain ⟨vm, ε, hε, -, h2, -⟩ := H t
  have h3 := (h2 (t + ε / 2) ⟨by linarith, by linarith⟩).1
  refine ⟨t + ε / 2, by linarith, (H _).strict (a := t) (by linarith) fun w hw => ?_⟩
  rw [h3, (h2 w ⟨hw.1.le, by linarith [hw.2]⟩).1]

theorem exists_strict_left (hreg : M.IsURegularTrajectoryOn univ q v) (t : ℝ) :
    ∃ t' < t, M.UStrict (q t') := by
  have H := fun t => (regularOn_iff _ _ _).1 hreg t (mem_univ _)
  obtain ⟨vm, ε, hε, h1, -, -⟩ := H t
  have h3 := (h1 (t - ε / 2) ⟨by linarith, by linarith⟩).1
  refine ⟨t - ε / 2, by linarith, (H _).strict (a := t - ε) (by linarith) fun w hw => ?_⟩
  rw [h3, (h1 w ⟨hw.1, by linarith [hw.2]⟩).1]

theorem symbolsOn_mono {I J : Set ℝ} (h : I ⊆ J) : M.symbolsOn I q v ⊆ M.symbolsOn J q v :=
  fun _ ⟨t, ht, h'⟩ => ⟨t, h ht, h'⟩

/-- A trajectory that is rich in the future follows words with any number of rich blocks. -/
theorem forward_chain (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hreg : M.IsURegularTrajectoryOn univ q v) (hr : M.RichForward q v) (K : ℕ) :
    ∃ t > 0, M.UStrict (q t) ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows (q 0) (v 0) s l ∧
      totalTime s l = t ∧ endState (q 0) (v 0) s l = (q t, v t) ∧ Rich K (l.map Prod.fst) := by
  induction K with
  | zero =>
    obtain ⟨t, ht, hs⟩ := exists_strict_right hreg 0
    obtain ⟨s, l, h1, h2, h3, -⟩ := exists_piece hreg ht hs
    exact ⟨t, ht, hs, s, l, h1, by rw [h2, sub_zero], h3, Rich.zero _⟩
  | succ K ih =>
    obtain ⟨t, ht, -, s, l, h1, h2, h3, h4⟩ := ih
    obtain ⟨b, hb, hrich⟩ := hr t
    obtain ⟨t', ht', hs'⟩ := exists_strict_right hreg b
    obtain ⟨s', l', g1, g2, g3, g4⟩ := exists_piece hreg (hb.trans ht') hs'
    obtain ⟨r, k, f1, f2, f3, f4, -⟩ := follows_append l _ _ _ s' l' h1 (by rw [h3]; exact g1)
    rw [h3] at f4
    refine ⟨t', ht.trans (hb.trans ht'), hs', r, k, f1, by rw [f2, h2, g2]; ring, f4.trans g3, ?_⟩
    rw [f3]
    refine h4.append (hasONSP_mono ?_ (hasONSP_of_boxRich hν hN hrich))
    intro e he
    obtain ⟨x, hx, hxe⟩ := (g4 e).1 (symbolsOn_mono (Ioc_subset_Ioc_right ht'.le) he)
    exact ⟨x.1, List.mem_map_of_mem hx, hxe⟩

/-- When a trajectory is rich in the past, the state with the opposite velocity follows words with any
number of rich blocks. -/
theorem backward_chain (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hreg : M.IsURegularTrajectoryOn univ q v) (h0 : M.UStrict (q 0)) (hr : M.RichBackward q v)
    (K : ℕ) :
    ∃ t < 0, M.UStrict (q t) ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows (q 0) (-v 0) s l ∧
      totalTime s l = -t ∧ endState (q 0) (-v 0) s l = (q t, -v t) ∧ Rich K (l.map Prod.fst) := by
  -- a reversed piece of the trajectory
  have piece : ∀ a b, a < b → M.UStrict (q a) → M.UStrict (q b) →
      ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows (q b) (-v b) s l ∧ totalTime s l = b - a ∧
        endState (q b) (-v b) s l = (q a, -v a) ∧
        ∀ e ∈ M.symbolsOn (Ioc a b) q v, ∃ c ∈ l.map Prod.fst, c.e = e := by
    intro a b hab ha hb
    obtain ⟨s, l, h1, h2, h3, h4⟩ := exists_piece hreg hab hb
    obtain ⟨s', l', g1, g2, g3, g4⟩ := follows_reverse l _ _ _ ha h1
    rw [h3] at g1 g3 g4
    refine ⟨s', l', g1, g2.trans h2, g3, fun e he => ?_⟩
    obtain ⟨x, hx, hxe⟩ := (h4 e).1 he
    have h5 : (l'.map Prod.fst).map Contact.e = ((l.map Prod.fst).map Contact.e).reverse := by
      rw [← wordOf_symbols l' (q b) (-v b) s', g4, List.map_reverse, wordOf_symbols]
    have h6 : e ∈ (l'.map Prod.fst).map Contact.e := by
      rw [h5, List.mem_reverse]
      exact List.mem_map.2 ⟨x.1, List.mem_map_of_mem hx, hxe⟩
    exact List.mem_map.1 h6
  induction K with
  | zero =>
    obtain ⟨t, ht, hs⟩ := exists_strict_left hreg 0
    obtain ⟨s, l, h1, h2, h3, -⟩ := piece t 0 ht hs h0
    exact ⟨t, ht, hs, s, l, h1, by rw [h2, zero_sub], h3, Rich.zero _⟩
  | succ K ih =>
    obtain ⟨t, ht, hs, s, l, h1, h2, h3, h4⟩ := ih
    obtain ⟨a, ha, hrich⟩ := hr t
    obtain ⟨t', ht', hs'⟩ := exists_strict_left hreg a
    obtain ⟨s', l', g1, g2, g3, g4⟩ := piece t' t (ht'.trans ha) hs' hs
    obtain ⟨r, k, f1, f2, f3, f4, -⟩ := follows_append l _ _ _ s' l' h1 (by rw [h3]; exact g1)
    rw [h3] at f4
    refine ⟨t', (ht'.trans ha).trans ht, hs', r, k, f1, by rw [f2, h2, g2]; ring, f4.trans g3, ?_⟩
    rw [f3]
    exact h4.append (hasONSP_mono (fun e he => g4 e (symbolsOn_mono (Ioc_subset_Ioc_left ht'.le) he))
      (hasONSP_of_boxRich hν hN hrich))

/-- A trajectory without a sufficient segment that is rich in one direction: the state, or the state
with the opposite velocity, follows a word with `K` rich blocks and a large neutral space. -/
theorem exists_rich_word (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hreg : M.IsURegularTrajectoryOn univ q v) (h0 : M.UStrict (q 0)) (hV : v 0 ∈ M.velSpace)
    (hV0 : v 0 ≠ 0) (hr : M.RichForward q v ∨ M.RichBackward q v)
    (hns : ¬ ∃ a b, M.SufficientOn q v a b) (K : ℕ) :
    ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∃ L : List M.Contact, Rich K L ∧
      FollowsWord L.get (q 0, σ • v 0) ∧ 1 < neutralDim L.get (q 0, σ • v 0) := by
  have main : ∀ V ∈ M.velSpace, V ≠ 0 → ∀ (s : ℝ) (l : List (M.Contact × ℝ)),
      Follows (q 0) V s l → Word.neutral (wordOf (q 0) V s l) V ≠ Submodule.span ℝ {V} →
      FollowsWord (l.map Prod.fst).get (q 0, V) ∧
        1 < neutralDim (l.map Prod.fst).get (q 0, V) := by
    intro V hV hV0 s l hF hne
    have hl : l.map Prod.fst = List.ofFn (l.map Prod.fst).get := (List.ofFn_get _).symm
    have hW : FollowsWord (l.map Prod.fst).get (q 0, V) := ⟨h0, s, l, hF, hl⟩
    refine ⟨hW, ?_⟩
    rw [neutralDim_eq hW hF hl]
    exact one_lt_finrank (Word.self_mem_neutral _ hV) hV0 hne
  rcases hr with hr | hr
  · obtain ⟨t, ht, -, s, l, h1, h2, -, h4⟩ := forward_chain hν hN hreg hr K
    refine ⟨1, Or.inl rfl, l.map Prod.fst, h4, ?_⟩
    rw [one_smul]
    exact main _ hV hV0 s l h1 fun h => hns ⟨0, t, ht, ((ustrict_iff _).1 h0).2, s, l, h1,
      by rw [h2, sub_zero], h⟩
  · obtain ⟨t, ht, hs, s, l, h1, h2, h3, h4⟩ := backward_chain hν hN hreg h0 hr K
    refine ⟨-1, Or.inr rfl, l.map Prod.fst, h4, ?_⟩
    rw [neg_one_smul]
    refine main _ (M.velSpace.neg_mem hV) (neg_ne_zero.2 hV0) s l h1 fun h => hns ⟨t, 0, ht,
      ((ustrict_iff _).1 hs).2, ?_⟩
    obtain ⟨s', l', g1, g2, -, g4⟩ := follows_reverse l _ _ _ h0 h1
    have h5 := neutral_reverse_eq_span (isUnit_wordOf l _ _ _ h1) (M.velSpace.neg_mem hV) h
    rw [← endState_snd] at h5
    rw [h3] at g1 g4 h5
    simp only [neg_neg] at g1 g4 h5
    exact ⟨s', l', g1, by rw [g2, h2, zero_sub], by rw [g4]; exact h5⟩

end Orbit

/-! ### The family -/

theorem countable_contacts : Countable M.Contact := by
  have h : Function.Injective fun c : M.Contact => (c.e.i, c.e.j, c.e.ε, c.n) := by
    rintro ⟨⟨i, j, ε, h1, h2⟩, n, h3⟩ ⟨⟨i', j', ε', h1', h2'⟩, n', h3'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  exact h.countable

/-- The member of the family for one word and one direction of time. -/
theorem exists_member (hN : 2 ≤ Fintype.card ι) {C : ℕ} (hC : RichNumber M C)
    (L : List M.Contact) {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ (O : Set M.LState) (g : M.LState → ℝ), IsExceptional O g ∧
      ∀ x ∈ M.interiorStates, Rich C L → FollowsWord L.get (x.1, σ • x.2.1) →
        1 < neutralDim L.get (x.1, σ • x.2.1) → x ∈ O ∧ g x = 0 := by
  by_cases hL : Rich C L
  · obtain ⟨g, h1, h2, h3⟩ := exists_wordTest hN hC hL (σ := σ)
      (by rcases hσ with rfl | rfl <;> norm_num)
    refine ⟨wordDom σ L, g, ⟨isOpen_wordDom σ L, fun x hx => hx.1, h1, h2, ?_⟩,
      fun x hx _ h4 h5 => ⟨⟨hx, h4⟩, (h3 x ⟨hx, h4⟩).2 h5⟩⟩
    rcases hσ with rfl | rfl
    · refine Or.inl ⟨_, L.get, fun x hx => ?_⟩
      have h4 := hx.2
      have h5 := h3 x hx
      rw [signState_apply, one_smul] at h4 h5
      exact ⟨h4, h5⟩
    · refine Or.inr (Or.inl ⟨_, L.get, fun x hx => ?_⟩)
      have h4 := hx.2
      have h5 := h3 x hx
      rw [signState_apply, neg_one_smul] at h4 h5
      exact ⟨h4, h5⟩
  · exact ⟨∅, 0, ⟨isOpen_empty, empty_subset _, fun _ hx => absurd hx (notMem_empty _),
      fun _ hx => absurd hx (notMem_empty _),
      Or.inr (Or.inr fun _ hx => absurd hx (notMem_empty _))⟩, fun _ _ h => absurd h hL⟩

/-- The states with a regular trajectory that is rich in one direction of time, but which have no
sufficient segment, are covered by countably many exceptional zero sets. -/
theorem exists_rank_family (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hrich : M.RichWordsTheorem) :
    ∃ (O : ℕ → Set M.LState) (g : ℕ → M.LState → ℝ), (∀ j, IsExceptional (O j) (g j)) ∧
      ∀ x ∈ M.interiorStates, ∀ q v, M.IsURegularTrajectoryOn univ q v →
        (q 0, v 0) = (x.1, x.2.1) → (M.RichForward q v ∨ M.RichBackward q v) →
        (¬ ∃ a b, M.SufficientOn q v a b) → ∃ j, x ∈ O j ∧ g j x = 0 := by
  obtain ⟨C, hC⟩ := hrich hν
  have := countable_contacts (M := M)
  have : Nonempty (Bool × List M.Contact) := ⟨(true, [])⟩
  obtain ⟨f, hf⟩ := exists_surjective_nat (Bool × List M.Contact)
  have hσ : ∀ b : Bool, (if b then (1 : ℝ) else -1) = 1 ∨ (if b then (1 : ℝ) else -1) = -1 := by
    intro b; cases b <;> simp
  choose O g hO hcov using fun j : ℕ => exists_member hN hC (f j).2 (hσ (f j).1)
  refine ⟨O, g, hO, fun x hx q v hreg h0 hr hns => ?_⟩
  obtain ⟨hq0, hv0⟩ := Prod.mk.inj h0
  obtain ⟨σ, hσ', L, h1, h2, h3⟩ := exists_rich_word hν hN hreg (by rw [hq0]; exact hx.1)
    (by rw [hv0]; exact x.2.2) (by rw [hv0]; exact fun h => hx.2 (Subtype.ext h)) hr hns C
  rw [hq0, hv0] at h2 h3
  obtain ⟨b, hb⟩ : ∃ b : Bool, (if b then (1 : ℝ) else -1) = σ := by
    rcases hσ' with rfl | rfl
    · exact ⟨true, by simp⟩
    · exact ⟨false, by simp⟩
  obtain ⟨j, hj⟩ := hf (b, L)
  refine ⟨j, hcov j x hx ?_ ?_ ?_⟩
  · rw [hj]; exact h1
  · rw [hj, hb]; exact h2
  · rw [hj, hb]; exact h3

end Rfam

alias exists_rank_family := Rfam.exists_rank_family

end Model

end HardBallsBox
