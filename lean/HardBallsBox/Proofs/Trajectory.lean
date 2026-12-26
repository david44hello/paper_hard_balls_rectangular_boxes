-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.Persistence
public import HardBallsBox.Proofs.Mass

/-!
# Regular trajectories and words

A regular trajectory of the unfolded system that touches nothing at both ends follows a word, and
every state that follows a word has a regular trajectory. Hence the unfolded flow is
differentiable along regular trajectories, with the tangent map of the word as its derivative.

The word of a trajectory is found by going backwards in time: the set of times from which the rest
of the trajectory follows a word contains a left neighbourhood of the terminal time, and its
infimum is the initial time.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The two descriptions of the contacts -/

theorem Contact.rel_eq_urel (c : M.Contact) (q : Conf ι ν) :
    c.rel q = M.urel q c.e.i c.e.j c.e.ε c.n := by
  ext s; rfl

/-- Exchanging the two balls changes the relative position only by signs of the coordinates. -/
theorem norm_urel_exchange (q : Conf ι ν) (i j : ι) (ε : Fin ν → ℤˣ) (n : Fin ν → ℤ) :
    ‖M.urel q j i ε (fun s => -((ε s : ℤ) * n s))‖ = ‖M.urel q i j ε n‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  have h : M.urel q j i ε (fun s => -((ε s : ℤ) * n s)) s =
      -((ε s : ℤ) : ℝ) * M.urel q i j ε n s := by
    change q j s - ((ε s : ℤ) : ℝ) * q i s - ((-((ε s : ℤ) * n s) : ℤ) : ℝ) * M.period s =
      -((ε s : ℤ) : ℝ) * (q i s - ((ε s : ℤ) : ℝ) * q j s - n s * M.period s)
    have h4 : ((ε s : ℤ) : ℝ) * ((ε s : ℤ) : ℝ) = 1 := by
      rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]
    push_cast
    linear_combination (-(q j s)) * h4
  have h5 : ‖-((ε s : ℤ) : ℝ)‖ = 1 := by
    rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]
  rw [h, norm_mul, h5, one_mul]

theorem uadmissible_iff (q : Conf ι ν) :
    M.UAdmissible q ↔ ∀ c : M.Contact, 2 * M.radius ≤ ‖c.rel q‖ := by
  constructor
  · intro h c
    rw [c.rel_eq_urel]
    exact h _ _ c.e.ne _ c.e.parity _
  · intro h i j hij ε hε n
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have := h ⟨⟨i, j, ε, hij, hε⟩, n, hlt⟩
      rwa [Contact.rel_eq_urel] at this
    · have := h ⟨⟨j, i, ε, hij.symm, hε⟩, fun s => -((ε s : ℤ) * n s), hlt⟩
      rw [Contact.rel_eq_urel] at this
      rwa [← norm_urel_exchange]

theorem Contact.uactive_iff (c : M.Contact) (q : Conf ι ν) :
    M.UActive q c.e c.n ↔ ‖c.rel q‖ = 2 * M.radius := by
  rw [c.rel_eq_urel]
  exact ⟨fun h => h.2, fun h => ⟨c.lt, h⟩⟩

theorem ustrict_iff (q : Conf ι ν) :
    M.UStrict q ↔ M.UAdmissible q ∧ ∀ e n, ¬ M.UActive q e n := by
  rw [uadmissible_iff]
  constructor
  · intro h
    refine ⟨fun c => (h c).le, fun e n ha => ?_⟩
    exact (h ⟨e, n, ha.1⟩).ne' ((Contact.uactive_iff ⟨e, n, ha.1⟩ q).1 ha)
  · rintro ⟨h, h'⟩ c
    exact lt_of_le_of_ne (h c) fun h1 => h' _ _ ((c.uactive_iff q).2 h1.symm)

theorem Contact.only_iff (c : M.Contact) (q : Conf ι ν) :
    c.Only q ↔ M.UAdmissible q ∧ ∀ e n, M.UActive q e n ↔ e = c.e ∧ n = c.n := by
  rw [uadmissible_iff]
  constructor
  · rintro ⟨h, h'⟩
    refine ⟨fun c' => ?_, fun e n => ⟨fun ha => ?_, ?_⟩⟩
    · by_cases hc : c' = c
      · rw [hc, h]
      · exact (h' c' hc).le
    · by_cases hc : (⟨e, n, ha.1⟩ : M.Contact) = c
      · rw [← hc]; exact ⟨rfl, rfl⟩
      · exact absurd ((Contact.uactive_iff ⟨e, n, ha.1⟩ q).1 ha) (h' _ hc).ne'
    · rintro ⟨rfl, rfl⟩
      exact (c.uactive_iff q).2 h
  · rintro ⟨h, h'⟩
    refine ⟨(c.uactive_iff q).1 ((h' _ _).2 ⟨rfl, rfl⟩), fun c' hc => ?_⟩
    refine lt_of_le_of_ne (h c') fun h1 => hc ?_
    have := (h' _ _).1 ((c'.uactive_iff q).2 h1.symm)
    exact Contact.ext' this.1 this.2

/-- The outgoing velocity of a contact is the reflection in the unit normal of the mass metric. -/
theorem Contact.out_eq_reflect (c : M.Contact) (q V : Conf ι ν) (h : ‖c.rel q‖ = 2 * M.radius) :
    c.out q V = M.reflect (M.unormal q c.e c.n) V ∧
      (M.massInner V (M.unormal q c.e c.n) < 0 ↔ inner ℝ (c.rel q) (c.e.relVel V) < 0) := by
  have hr := M.radius_pos
  have hμ := redMass_pos' c.e
  set g : Conf ι ν := ∑ s, c.rel q s • c.e.gen s with hg
  have hn : M.unormal q c.e c.n = (M.massNorm g)⁻¹ • g := by
    rw [hg, c.rel_eq_urel]; rfl
  have hl : c.e.lift (c.rel q) = c.e.redMass • g := rfl
  have hin : ∀ w, M.massInner w g = inner ℝ (c.rel q) (c.e.relVel w) := by
    intro w
    have h1 := mInner_lift c.e w (c.rel q)
    rw [hl, mInner_smul_right] at h1
    rw [real_inner_comm]
    exact mul_left_cancel₀ hμ.ne' h1
  have hrel : c.e.redMass • c.e.relVel g = c.rel q := by
    rw [← map_smul, ← hl, relVel_lift']
  have hgg : c.e.redMass * M.massInner g g = (2 * M.radius) ^ 2 := by
    rw [hin, ← real_inner_smul_right, hrel, real_inner_self_eq_norm_sq, h]
  have hpos : 0 < M.massInner g g := by
    by_contra h0
    have h1 : c.e.redMass * M.massInner g g ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hμ.le (not_lt.1 h0)
    rw [hgg] at h1
    have : 0 < (2 * M.radius) ^ 2 := by positivity
    linarith
  have hN : 0 < M.massNorm g := Real.sqrt_pos.2 hpos
  have hN2 : M.massNorm g ^ 2 = M.massInner g g := Real.sq_sqrt hpos.le
  constructor
  · rw [c.out_eq, hn, reflect, mInner_smul_right, hin, hl, smul_smul, smul_smul]
    congr 2
    rw [← hgg, ← hN2]
    field_simp
  · rw [hn, mInner_smul_right, hin]
    constructor
    · intro h1
      by_contra h2
      exact absurd h1 (not_lt.2 (mul_nonneg (inv_pos.2 hN).le (not_lt.1 h2)))
    · exact fun h1 => mul_neg_of_pos_of_neg (inv_pos.2 hN) h1

/-! ### Regular times -/

variable (M) in
/-- The local description of a regular trajectory at the time `t`, in terms of contacts. -/
@[expose] def RegularAt (q v : ℝ → Conf ι ν) (t : ℝ) : Prop :=
  ∃ vm : Conf ι ν, ∃ ε > 0,
    (∀ u ∈ Ioo (t - ε) t, v u = vm ∧ q u = q t + (u - t) • vm) ∧
    (∀ u ∈ Ico t (t + ε), v u = v t ∧ q u = q t + (u - t) • v t) ∧
    ((v t = vm ∧ M.UStrict (q t)) ∨ ∃ c : M.Contact, c.Only (q t) ∧
      inner ℝ (c.rel (q t)) (c.e.relVel vm) < 0 ∧ v t = c.out (q t) vm)

theorem regularOn_iff (I : Set ℝ) (q v : ℝ → Conf ι ν) :
    M.IsURegularTrajectoryOn I q v ↔ ∀ t ∈ I, M.RegularAt q v t := by
  refine forall₂_congr fun t _ => ?_
  constructor
  · rintro ⟨ha, vm, ε, hε, hl, hr, h⟩
    refine ⟨vm, ε, hε, hl, hr, ?_⟩
    rcases h with ⟨h1, h2⟩ | ⟨e, n, h1, h2, h3⟩
    · exact Or.inl ⟨h1, (ustrict_iff _).2 ⟨ha, h2⟩⟩
    · have hact := (h1 e n).2 ⟨rfl, rfl⟩
      set c : M.Contact := ⟨e, n, hact.1⟩ with hc
      have honly : c.Only (q t) := (c.only_iff _).2 ⟨ha, h1⟩
      obtain ⟨h4, h5⟩ := c.out_eq_reflect (q t) vm honly.1
      exact Or.inr ⟨c, honly, h5.1 h2, h3.trans h4.symm⟩
  · rintro ⟨vm, ε, hε, hl, hr, h⟩
    rcases h with ⟨h1, h2⟩ | ⟨c, h1, h2, h3⟩
    · obtain ⟨h3, h4⟩ := (ustrict_iff _).1 h2
      exact ⟨h3, vm, ε, hε, hl, hr, Or.inl ⟨h1, h4⟩⟩
    · obtain ⟨h4, h5⟩ := (c.only_iff _).1 h1
      obtain ⟨h6, h7⟩ := c.out_eq_reflect (q t) vm h1.1
      exact ⟨h4, vm, ε, hε, hl, hr, Or.inr ⟨c.e, c.n, h5, h7.2 h2, h3.trans h6⟩⟩

/-- At a regular time where the velocity does not change, nothing is touched. -/
theorem RegularAt.strict {q v : ℝ → Conf ι ν} {u : ℝ} (h : M.RegularAt q v u) {a : ℝ} (ha : a < u)
    (hl : ∀ w ∈ Ioo a u, v w = v u) : M.UStrict (q u) := by
  obtain ⟨vm, ε, hε, h1, -, h2 | ⟨c, h2, h3, h4⟩⟩ := h
  · exact h2.2
  exfalso
  obtain ⟨w, hw1, hw2⟩ := exists_between (max_lt ha (sub_lt_self u hε))
  have h5 : vm = v u := by
    rw [← (h1 w ⟨(le_max_right _ _).trans_lt hw1, hw2⟩).1]
    exact hl w ⟨(le_max_left _ _).trans_lt hw1, hw2⟩
  have h6 := c.inner_rel_out (q u) vm h2.1
  rw [← h4, ← h5] at h6
  linarith

/-- The symbols of the collisions are the symbols of the contacts that are touched. -/
theorem mem_symbolsOn_iff {I J : Set ℝ} {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn I q v)
    (hJ : J ⊆ I) (e : M.Symbol) :
    e ∈ M.symbolsOn J q v ↔ ∃ τ ∈ J, ∃ c : M.Contact, c.e = e ∧ ‖c.rel (q τ)‖ = 2 * M.radius := by
  constructor
  · rintro ⟨τ, hτ, vm, -, n, h1, -, -⟩
    have hact := (h1 e n).2 ⟨rfl, rfl⟩
    exact ⟨τ, hτ, ⟨e, n, hact.1⟩, rfl, (Contact.uactive_iff ⟨e, n, hact.1⟩ _).1 hact⟩
  · rintro ⟨τ, hτ, c, rfl, hc⟩
    obtain ⟨-, vm, ε, hε, hl, -, h⟩ := hreg τ (hJ hτ)
    have hact := (c.uactive_iff _).2 hc
    rcases h with ⟨-, h⟩ | ⟨e, n, h1, h2, h3⟩
    · exact absurd hact (h _ _)
    · obtain ⟨h4, -⟩ := (h1 _ _).1 hact
      rw [h4]
      exact ⟨τ, hτ, vm, ⟨ε, hε, fun u hu => (hl u hu).1⟩, n, h1, h2, h3⟩

/-! ### From a trajectory to a word -/

theorem Follows.pos {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (h : Follows q V s l) :
    0 < s := by
  cases l with
  | nil => exact h.1
  | cons a l => exact h.1

theorem totalTime_cons (s : ℝ) (a : M.Contact × ℝ) (l : List (M.Contact × ℝ)) :
    totalTime s (a :: l) = s + totalTime a.2 l := by
  simp [totalTime]

theorem Follows.totalTime_pos {l : List (M.Contact × ℝ)} : ∀ {q V : Conf ι ν} {s : ℝ},
    Follows q V s l → 0 < totalTime s l := by
  induction l with
  | nil => intro q V s h; simpa [totalTime] using h.1
  | cons a l ih =>
    intro q V s h
    rw [totalTime_cons]
    exact add_pos h.1 (ih h.2.2.2.2)

/-- The first flight can be prolonged into the past. -/
theorem Follows.prolong {q V : Conf ι ν} {δ s : ℝ} {l : List (M.Contact × ℝ)} (hδ : 0 < δ)
    (hfree : ∀ u ∈ Ioc 0 δ, M.UStrict (q + u • V)) (h : Follows (q + δ • V) V s l) :
    Follows q V (δ + s) l ∧ endState q V (δ + s) l = endState (q + δ • V) V s l := by
  have key : ∀ x : ℝ, q + (δ + x) • V = q + δ • V + x • V := fun x => by module
  have key' : ∀ u, δ < u → q + u • V = q + δ • V + (u - δ) • V := fun u _ => by module
  cases l with
  | nil =>
    obtain ⟨hs, hF⟩ := h
    refine ⟨⟨add_pos hδ hs, fun u hu => ?_⟩, by simp only [endState, key]⟩
    rcases le_or_gt u δ with h1 | h1
    · exact hfree u ⟨hu.1, h1⟩
    · rw [key' u h1]
      exact hF _ ⟨sub_pos.2 h1, by linarith [hu.2]⟩
  | cons a l =>
    obtain ⟨hs, hF, h2, h3, h4⟩ := h
    refine ⟨⟨add_pos hδ hs, fun u hu => ?_, ?_, ?_, ?_⟩, by simp only [endState, key]⟩
    · rcases le_or_gt u δ with h1 | h1
      · exact hfree u ⟨hu.1, h1⟩
      · rw [key' u h1]
        exact hF _ ⟨sub_pos.2 h1, by linarith [hu.2]⟩
    · rwa [key]
    · rwa [key]
    · rwa [key]

variable (M) in
/-- From the time `a` on, the trajectory follows a word up to the time `t`. -/
@[expose] def HasWord (q v : ℝ → Conf ι ν) (t a : ℝ) : Prop :=
  ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows (q a) (v a) s l ∧ totalTime s l = t - a ∧
    endState (q a) (v a) s l = (q t, v t) ∧
    ∀ e : M.Symbol, (∃ τ ∈ Ioc a t, ∃ c : M.Contact, c.e = e ∧ ‖c.rel (q τ)‖ = 2 * M.radius) ↔
      ∃ x ∈ l, x.1.e = e

/-- A free flight up to the terminal time. -/
theorem HasWord.last {q v : ℝ → Conf ι ν} {t a : ℝ} (hat : a < t) (hv : v t = v a)
    (h : ∀ u ∈ Ioc a t, q u = q a + (u - a) • v a ∧ M.UStrict (q u)) : M.HasWord q v t a := by
  refine ⟨t - a, [], ⟨sub_pos.2 hat, fun u hu => ?_⟩, by simp [totalTime], ?_, fun e => ?_⟩
  · obtain ⟨h1, h2⟩ := h (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rwa [h1, add_sub_cancel_left] at h2
  · rw [endState, ← (h t ⟨hat, le_rfl⟩).1, hv]
  · constructor
    · rintro ⟨τ, hτ, c, -, hc⟩
      exact absurd hc ((h τ hτ).2 c).ne'
    · rintro ⟨x, hx, -⟩
      exact absurd hx List.not_mem_nil

/-- A free flight before a word. -/
theorem HasWord.free {q v : ℝ → Conf ι ν} {t a b : ℝ} (hab : a < b)
    (hv : v b = v a) (h : ∀ u ∈ Ioc a b, q u = q a + (u - a) • v a ∧ M.UStrict (q u))
    (hb : M.HasWord q v t b) : M.HasWord q v t a := by
  obtain ⟨s, l, hF, hT, hE, hS⟩ := hb
  have hqb := (h b ⟨hab, le_rfl⟩).1
  rw [hv, hqb] at hF hE
  obtain ⟨h1, h2⟩ := hF.prolong (sub_pos.2 hab) fun u hu => by
    obtain ⟨h1, h2⟩ := h (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rwa [h1, add_sub_cancel_left] at h2
  refine ⟨b - a + s, l, h1, ?_, h2.trans hE, fun e => ?_⟩
  · unfold totalTime at hT ⊢; linarith
  · rw [← hS e]
    constructor
    · rintro ⟨τ, hτ, c, he, hc⟩
      refine ⟨τ, ⟨?_, hτ.2⟩, c, he, hc⟩
      by_contra hτb
      exact absurd hc ((h τ ⟨hτ.1, not_lt.1 hτb⟩).2 c).ne'
    · rintro ⟨τ, hτ, hc⟩
      exact ⟨τ, ⟨hab.trans hτ.1, hτ.2⟩, hc⟩

/-- A free flight and a collision before a word. -/
theorem HasWord.collision {q v : ℝ → Conf ι ν} {t a b : ℝ} (hab : a < b) (hbt : b < t)
    (h : ∀ u ∈ Ioo a b, q u = q a + (u - a) • v a ∧ M.UStrict (q u))
    (hqb : q b = q a + (b - a) • v a) {c : M.Contact} (hc : c.Only (q b))
    (hin : inner ℝ (c.rel (q b)) (c.e.relVel (v a)) < 0) (hv : v b = c.out (q b) (v a))
    (hb : M.HasWord q v t b) : M.HasWord q v t a := by
  obtain ⟨s, l, hF, hT, hE, hS⟩ := hb
  refine ⟨b - a, (c, s) :: l, ⟨sub_pos.2 hab, fun u hu => ?_, ?_, ?_, ?_⟩, ?_, ?_, fun e => ?_⟩
  · obtain ⟨h1, h2⟩ := h (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rwa [h1, add_sub_cancel_left] at h2
  · rwa [← hqb]
  · rwa [← hqb]
  · rwa [← hqb, ← hv]
  · rw [totalTime_cons, hT]; ring
  · rw [endState, ← hqb, ← hv]; exact hE
  · constructor
    · rintro ⟨τ, hτ, c', he, hc'⟩
      rcases lt_trichotomy τ b with h1 | h1 | h1
      · exact absurd hc' ((h τ ⟨hτ.1, h1⟩).2 c').ne'
      · subst h1
        refine ⟨(c, s), List.mem_cons_self, ?_⟩
        by_cases hcc : c' = c
        · rw [← he, hcc]
        · exact absurd hc' (hc.2 c' hcc).ne'
      · obtain ⟨x, hx, hxe⟩ := (hS e).1 ⟨τ, ⟨h1, hτ.2⟩, c', he, hc'⟩
        exact ⟨x, List.mem_cons_of_mem _ hx, hxe⟩
    · rintro ⟨x, hx, hxe⟩
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨b, ⟨hab, hbt.le⟩, c, hxe, hc.1⟩
      · obtain ⟨τ, hτ, hc'⟩ := (hS e).2 ⟨x, hx, hxe⟩
        exact ⟨τ, ⟨hab.trans hτ.1, hτ.2⟩, hc'⟩

/-- Before every time the trajectory follows a word, if it does so after that time. -/
theorem hasWord_left {q v : ℝ → Conf ι ν} {t : ℝ} (hreg : ∀ τ ∈ Icc 0 t, M.RegularAt q v τ)
    (h1 : M.UStrict (q t)) {b : ℝ} (hb : b ∈ Ioc 0 t) (hw : b < t → M.HasWord q v t b) :
    ∃ a ∈ Ico 0 b, M.HasWord q v t a := by
  obtain ⟨vm, ε, hε, hl, -, h⟩ := hreg b ⟨hb.1.le, hb.2⟩
  obtain ⟨a, ha1, hab⟩ := exists_between (max_lt hb.1 (sub_lt_self b hε))
  have ha0 : 0 < a := (le_max_left _ _).trans_lt ha1
  have haε : b - ε < a := (le_max_right _ _).trans_lt ha1
  obtain ⟨hva, hqa⟩ := hl a ⟨haε, hab⟩
  have hqb : q b = q a + (b - a) • v a := by rw [hqa, hva]; module
  have hfree : ∀ u ∈ Ioo a b, q u = q a + (u - a) • v a ∧ M.UStrict (q u) := by
    intro u hu
    obtain ⟨hvu, hqu⟩ := hl u ⟨haε.trans hu.1, hu.2⟩
    refine ⟨by rw [hqu, hqa, hva]; module, ?_⟩
    refine (hreg u ⟨(ha0.trans hu.1).le, (hu.2.trans_le hb.2).le⟩).strict hu.1 fun w hw => ?_
    rw [hvu, (hl w ⟨haε.trans hw.1, hw.2.trans hu.2⟩).1]
  refine ⟨a, ⟨ha0.le, hab⟩, ?_⟩
  have hclosed : M.UStrict (q b) → ∀ u ∈ Ioc a b, q u = q a + (u - a) • v a ∧ M.UStrict (q u) := by
    intro hs u hu
    rcases hu.2.eq_or_lt with rfl | hub
    · exact ⟨hqb, hs⟩
    · exact hfree u ⟨hu.1, hub⟩
  rcases h with ⟨h2, h3⟩ | ⟨c, h2, h3, h4⟩
  · rcases hb.2.eq_or_lt with rfl | hbt
    · exact HasWord.last hab (by rw [h2, hva]) (hclosed h3)
    · exact HasWord.free hab (by rw [h2, hva]) (hclosed h3) (hw hbt)
  · rcases hb.2.eq_or_lt with rfl | hbt
    · exact absurd h2.1 (h1 c).ne'
    · rw [← hva] at h3 h4
      exact HasWord.collision hab hbt hfree hqb h2 h3 h4 (hw hbt)

/-- The trajectory follows a word from the time `a` on, if it does so from times arbitrarily close
after `a`. -/
theorem hasWord_right {q v : ℝ → Conf ι ν} {t : ℝ} (hreg : ∀ τ ∈ Icc 0 t, M.RegularAt q v τ)
    {a : ℝ} (ha : a ∈ Ico 0 t) :
    ∃ δ > 0, ∀ b ∈ Ioo a (a + δ), b < t → M.HasWord q v t b → M.HasWord q v t a := by
  obtain ⟨vm, ε, hε, -, hr, -⟩ := hreg a ⟨ha.1, ha.2.le⟩
  refine ⟨ε, hε, fun b hb hbt hw => HasWord.free hb.1 (hr b ⟨hb.1.le, hb.2⟩).1 ?_ hw⟩
  intro u hu
  have hu' : u < a + ε := hu.2.trans_lt hb.2
  obtain ⟨hvu, hqu⟩ := hr u ⟨hu.1.le, hu'⟩
  refine ⟨hqu, (hreg u ⟨ha.1.trans hu.1.le, hu.2.trans hbt.le⟩).strict hu.1 fun w hw => ?_⟩
  rw [hvu, (hr w ⟨hw.1.le, hw.2.trans hu'⟩).1]

theorem hasWord_zero {q v : ℝ → Conf ι ν} {t : ℝ} (ht : 0 < t)
    (hreg : ∀ τ ∈ Icc 0 t, M.RegularAt q v τ) (h1 : M.UStrict (q t)) : M.HasWord q v t 0 := by
  set A : Set ℝ := {a | a ∈ Ico 0 t ∧ M.HasWord q v t a} with hA
  have hbdd : BddBelow A := ⟨0, fun a ha => ha.1.1⟩
  obtain ⟨a₀, ha₀, hw₀⟩ := hasWord_left hreg h1 ⟨ht, le_rfl⟩ fun h => absurd h (lt_irrefl t)
  have hne : A.Nonempty := ⟨a₀, ha₀, hw₀⟩
  set m := sInf A with hm
  have hm0 : 0 ≤ m := le_csInf hne fun a ha => ha.1.1
  have hmt : m < t := (csInf_le hbdd ⟨ha₀, hw₀⟩).trans_lt ha₀.2
  have hmA : M.HasWord q v t m := by
    obtain ⟨δ, hδ, h⟩ := hasWord_right hreg ⟨hm0, hmt⟩
    obtain ⟨b, hbA, hb⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right m hδ)
    rcases (csInf_le hbdd hbA).eq_or_lt with h2 | h2
    · rw [hm, h2]; exact hbA.2
    · exact h b ⟨h2, hb⟩ hbA.1.2 hbA.2
  rcases hm0.eq_or_lt with h2 | h2
  · rw [h2]; exact hmA
  · obtain ⟨a, ha, hw⟩ := hasWord_left hreg h1 ⟨h2, hmt.le⟩ fun _ => hmA
    exact absurd (csInf_le hbdd ⟨⟨ha.1, ha.2.trans hmt⟩, hw⟩) (not_le.2 ha.2)

/-- A regular trajectory over `[0, t]` that touches nothing at both ends follows a word, whose
symbols are those of its collisions. -/
theorem exists_follows_of_regular {q v : ℝ → Conf ι ν} {t : ℝ} (ht : 0 < t)
    (hreg : M.IsURegularTrajectoryOn (Icc 0 t) q v) (h0 : ∀ e n, ¬ M.UActive (q 0) e n)
    (h1 : ∀ e n, ¬ M.UActive (q t) e n) :
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), M.UStrict (q 0) ∧ Follows (q 0) (v 0) s l ∧
      totalTime s l = t ∧ endState (q 0) (v 0) s l = (q t, v t) ∧
      ∀ e, e ∈ M.symbolsOn (Ioc 0 t) q v ↔ ∃ a ∈ l, a.1.e = e := by
  have hs0 : M.UStrict (q 0) := (ustrict_iff _).2 ⟨(hreg 0 ⟨le_rfl, ht.le⟩).1, h0⟩
  have hs1 : M.UStrict (q t) := (ustrict_iff _).2 ⟨(hreg t ⟨ht.le, le_rfl⟩).1, h1⟩
  obtain ⟨s, l, hF, hT, hE, hS⟩ := hasWord_zero ht ((regularOn_iff _ _ _).1 hreg) hs1
  refine ⟨s, l, hs0, hF, by rw [hT, sub_zero], hE, fun e => ?_⟩
  rw [mem_symbolsOn_iff hreg Ioc_subset_Icc_self, hS e]

/-! ### From a word to a trajectory -/

/-- The trajectory of a word, glued at the hit times. It is a free flight before the first hit,
also at negative times. -/
theorem exists_glued (l : List (M.Contact × ℝ)) : ∀ (q₀ V₀ : Conf ι ν) (s : ℝ),
    Follows q₀ V₀ s l → ∃ q v : ℝ → Conf ι ν, (∀ u < s, v u = V₀ ∧ q u = q₀ + u • V₀) ∧
      (∀ τ ∈ Ioc 0 (totalTime s l), M.RegularAt q v τ) ∧
      (q (totalTime s l), v (totalTime s l)) = endState q₀ V₀ s l := by
  induction l with
  | nil =>
    rintro q₀ V₀ s ⟨hs, hfree⟩
    have hT : totalTime s ([] : List (M.Contact × ℝ)) = s := by simp [totalTime]
    rw [hT]
    refine ⟨fun u => q₀ + u • V₀, fun _ => V₀, fun u _ => ⟨rfl, rfl⟩, fun τ hτ => ?_, rfl⟩
    exact ⟨V₀, 1, one_pos, fun u _ => ⟨rfl, by module⟩, fun u _ => ⟨rfl, by module⟩,
      Or.inl ⟨rfl, hfree τ hτ⟩⟩
  | cons a l ih =>
    obtain ⟨c, s₁⟩ := a
    rintro q₀ V₀ s ⟨hs, hfree, honly, hinc, htail⟩
    simp only at honly hinc htail
    obtain ⟨q', v', h1, h2, h3⟩ := ih _ _ _ htail
    have hs₁ := htail.pos
    have hT' := htail.totalTime_pos
    rw [totalTime_cons]
    simp only
    set q : ℝ → Conf ι ν := fun u => if u < s then q₀ + u • V₀ else q' (u - s) with hq
    set v : ℝ → Conf ι ν := fun u => if u < s then V₀ else v' (u - s) with hv
    have hlt : ∀ u < s, v u = V₀ ∧ q u = q₀ + u • V₀ := fun u hu => by simp [hq, hv, hu]
    have hge : ∀ u, s ≤ u → v u = v' (u - s) ∧ q u = q' (u - s) := fun u hu => by
      simp [hq, hv, not_lt.2 hu]
    refine ⟨q, v, hlt, fun τ hτ => ?_, ?_⟩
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
    · obtain ⟨h5, h6⟩ := hge (s + totalTime s₁ l) (by linarith)
      rw [h5, h6, add_sub_cancel_left, h3]
      rfl

/-- A state that follows a word has a regular trajectory. -/
theorem exists_trajectory_of_follows {q₀ V₀ : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (h0 : M.UStrict q₀) (hF : Follows q₀ V₀ s l) :
    ∃ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Icc 0 (totalTime s l)) q v ∧ q 0 = q₀ ∧
      v 0 = V₀ ∧ (q (totalTime s l), v (totalTime s l)) = endState q₀ V₀ s l := by
  obtain ⟨q, v, h1, h2, h3⟩ := exists_glued l q₀ V₀ s hF
  have hs := hF.pos
  obtain ⟨hv0, hq0⟩ := h1 0 hs
  rw [zero_smul, add_zero] at hq0
  refine ⟨q, v, (regularOn_iff _ _ _).2 fun τ hτ => ?_, hq0, hv0, h3⟩
  rcases hτ.1.eq_or_lt with rfl | hτ0
  · refine ⟨V₀, s, hs, fun u hu => ?_, fun u hu => ?_, Or.inl ⟨hv0, by rwa [hq0]⟩⟩
    · obtain ⟨h4, h5⟩ := h1 u (hu.2.trans hs)
      exact ⟨h4, by rw [h5, hq0, sub_zero]⟩
    · obtain ⟨h4, h5⟩ := h1 u (by linarith [hu.2])
      exact ⟨by rw [h4, hv0], by rw [h5, hq0, hv0, sub_zero]⟩
  · exact h2 τ ⟨hτ0, hτ.2⟩

/-- The unfolded flow is differentiable along every regular trajectory that touches nothing at both
ends, and its derivative is the tangent map of the word of the trajectory. -/
theorem exists_flowDerivative {q v : ℝ → Conf ι ν} {t : ℝ} (ht : 0 < t)
    (hreg : M.IsURegularTrajectoryOn (Icc 0 t) q v) (h0 : ∀ e n, ¬ M.UActive (q 0) e n)
    (h1 : ∀ e n, ¬ M.UActive (q t) e n) :
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), M.UStrict (q 0) ∧ Follows (q 0) (v 0) s l ∧
      totalTime s l = t ∧ endState (q 0) (v 0) s l = (q t, v t) ∧
      M.IsUFlowDerivative q v t
        (LinearMap.toContinuousLinearMap (tangentMap (q 0) (v 0) s l)) := by
  obtain ⟨s, l, hs, hF, hT, hE, -⟩ := exists_follows_of_regular ht hreg h0 h1
  obtain ⟨F, hd, -, hev⟩ := follows_persist_strict hF hs
  refine ⟨s, l, hs, hF, hT, hE, F, hd, ?_⟩
  filter_upwards [hev] with y ⟨hy0, s', l', _, hF', hT', hE'⟩
  obtain ⟨q', v', hr, hq0, hv0, hend⟩ := exists_trajectory_of_follows hy0 hF'
  rw [hT', hT] at hr hend
  refine ⟨q', v', ?_, by rw [hq0, hv0], hend.trans hE'⟩
  rwa [uIcc_of_le ht.le]

end Model

end HardBallsBox
