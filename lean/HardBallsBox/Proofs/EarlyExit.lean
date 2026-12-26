-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.TwoPoint
public import HardBallsBox.Proofs.UniformWindow
public import HardBallsBox.Proofs.FluxLemma
public import HardBallsBox.Proofs.WallTube
public import HardBallsBox.Proofs.NonCoincidence
public import HardBallsBox.Proofs.Contraction
public import HardBallsBox.Proofs.RankFamily

/-!
# Lifts that end too early

The lift of a segment that moves the initial position and fixes the final position ends too early only
when its limit state `P` runs into a singularity before the horizon. The states of the lift are seen
without the common drift, with a constant speed, and with a clock that agrees at the horizon. This
gives a family of orbits with a common final position whose variations are orthogonal to the velocity.
Their spatial parts do not grow, and they are contracted by a fixed factor in every window of
sufficient collisions that starts at a visit to a neighbourhood of the given state. So the orbits of the
first state and of `P` are near each other at all times before the singularity, with a factor for each
visit. In a common free interval of a fixed length before the singularity the velocities are as near as
the positions, and there `P` runs into its singularity soon.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Exit

open Rate Final Comi Coma

section Tools

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Common drifts, changes of the clock and translations -/

theorem exit_internal [Nonempty ι] (V : Conf ι ν) :
    (M.internal V : Conf ι ν) = V - noncShift M V := by
  funext i
  ext s
  rfl

theorem exit_out_add (c : M.Contact) (q V : Conf ι ν) {N : Conf ι ν} (hN : NoncNull M N) :
    c.out q (V + N) = c.out q V + N := by
  have h := nonc_refl c.e ((2 * M.radius)⁻¹ • c.rel q) 1 V hN
  rw [one_smul, one_smul] at h
  exact h

/-- The component of a tangent vector along the velocity, with any common drift added, grows as in free
flight. -/
theorem exit_pair (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    ∀ N : Conf ι ν, NoncNull M N → ∀ p w : Conf ι ν,
      M.massInner (tangentMap q V s l (p, w)).1 ((endState q V s l).2 + N) =
        M.massInner p (V + N) + totalTime s l * M.massInner w (V + N) := by
  induction l with
  | nil =>
    intro q V s _ N _ p w
    rw [tangentMap_nil, freeMap_apply, stab_totalTime_nil]
    simp only [endState]
    rw [mInner_add_left, mInner_smul_left]
  | cons a l ih =>
    intro q V s hF N hN p w
    obtain ⟨_, _, h3, h4, h5⟩ := hF
    have h0 := exit_out_add a.1 (q + s • V) V hN
    have hV : a.1.contactVar (q + s • V) V (V + N) = 0 := by
      refine (contactVar_eq_zero_iff a.1 _ V (V + N) h4.ne).2 ?_
      rw [map_add, hN, add_zero]
      exact Submodule.mem_span_singleton_self _
    have h6 : M.massInner (a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w))
        (a.1.out (q + s • V) V + N) = M.massInner w (V + N) := by
      rw [← h0, mInner_add_left, mInner_out _ _ _ _ h3.1,
        mInner_comm (a.1.kick (q + s • V) V (p + s • w)),
        mInner_out_kick _ _ _ _ _ h3.1 h4.ne, hV, inner_zero_left, mul_zero, add_zero]
    rw [tangentMap_cons]
    simp only [endState]
    rw [ih _ _ _ h5 N hN, h6, ← h0, mInner_out _ _ _ _ h3.1, mInner_add_left, mInner_smul_left,
      totalTime_cons]
    ring

/-- A common drift can be added to a regular trajectory. -/
theorem exit_drift {q v : ℝ → Conf ι ν} {u : ℝ} {h D : Conf ι ν} (hh : NoncNull M h)
    (hD : NoncNull M D) (H : M.RegularAt q v u) :
    M.RegularAt (fun w => q w + (h + w • D)) (fun w => v w + D) u := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := H
  have hn : NoncNull M (h + u • D) := noncNull_add hh (noncNull_smul _ hD)
  refine ⟨vm + D, ε, hε, fun w hw => ?_, fun w hw => ?_, ?_⟩
  · obtain ⟨h4, h5⟩ := h1 w hw
    exact ⟨by simp only [h4], by simp only [h5]; module⟩
  · obtain ⟨h4, h5⟩ := h2 w hw
    exact ⟨by simp only [h4], by simp only [h5]; module⟩
  · rcases h3 with ⟨h4, h5⟩ | ⟨c, h4, h5, h6⟩
    · exact Or.inl ⟨by simp only [h4], (nonc_ustrict_add _ hn).2 h5⟩
    · refine Or.inr ⟨c, (nonc_only_add _ _ hn).2 h4, ?_, ?_⟩
      · rw [nonc_rel_add _ _ hn, map_add, hD, add_zero]
        exact h5
      · simp only [h6]
        rw [← exit_out_add c _ _ hD]
        unfold Contact.out
        rw [nonc_rel_add _ _ hn]

/-- An orbit whose first flight is free up to `s₁`. -/
theorem exit_free {x : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν} {t s₁ : ℝ}
    (horb : M.OrbitOf (Icc 0 t) q v x) (hst : s₁ ≤ t)
    (hfree : ∀ u ∈ Icc 0 s₁, M.UStrict (x.1 + u • x.2)) :
    ∀ u ∈ Icc 0 s₁, q u = x.1 + u • x.2 ∧ v u = x.2 := by
  obtain ⟨hreg, h0⟩ := horb
  rw [regularOn_iff] at hreg
  refine stab_regular_unique (q' := fun u => x.1 + u • x.2) (v' := fun _ => x.2)
    (fun u hu => hreg u ⟨hu.1, hu.2.trans hst⟩) (fun u hu => ?_) ?_ (congrArg Prod.snd h0)
  · exact ⟨x.2, 1, one_pos, fun w _ => ⟨rfl, by module⟩, fun w _ => ⟨rfl, by module⟩,
      Or.inl ⟨rfl, hfree u hu⟩⟩
  · simp [← h0]

/-- An orbit can be continued to negative times by a free flight. -/
theorem exit_back {x : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν} {t s₁ : ℝ} (hs₁ : 0 < s₁)
    (ht : 0 ≤ t) (horb : M.OrbitOf (Icc 0 t) q v x)
    (hfree : ∀ u ∈ Icc (-s₁) 0, M.UStrict (x.1 + u • x.2)) :
    ∃ q' v' : ℝ → Conf ι ν, (∀ u ∈ Icc (-s₁) t, M.RegularAt q' v' u) ∧
      (∀ u, 0 ≤ u → q' u = q u ∧ v' u = v u) ∧ ∀ u ≤ 0, q' u = x.1 + u • x.2 ∧ v' u = x.2 := by
  obtain ⟨hreg, h0⟩ := horb
  rw [regularOn_iff] at hreg
  subst h0
  set q' : ℝ → Conf ι ν := fun u => if u < 0 then q 0 + u • v 0 else q u with hq'
  set v' : ℝ → Conf ι ν := fun u => if u < 0 then v 0 else v u with hv'
  have hneg : ∀ u < 0, q' u = q 0 + u • v 0 ∧ v' u = v 0 := fun u hu => by simp [hq', hv', hu]
  have hpos : ∀ u, 0 ≤ u → q' u = q u ∧ v' u = v u := fun u hu => by
    simp [hq', hv', not_lt.2 hu]
  obtain ⟨hq0, hv0⟩ := hpos 0 le_rfl
  refine ⟨q', v', fun u hu => ?_, hpos, fun u hu => ?_⟩
  · rcases lt_trichotomy u 0 with h | h | h
    · obtain ⟨h1, h2⟩ := hneg u h
      refine ⟨v 0, -u, by linarith, fun w hw => ?_, fun w hw => ?_, Or.inl ⟨h2, ?_⟩⟩
      · obtain ⟨h3, h4⟩ := hneg w (hw.2.trans h)
        exact ⟨h4, by rw [h3, h1]; module⟩
      · obtain ⟨h3, h4⟩ := hneg w (by linarith [hw.2])
        exact ⟨by rw [h4, h2], by rw [h3, h1, h2]; module⟩
      · rw [h1]
        exact hfree u ⟨hu.1, h.le⟩
    · subst h
      obtain ⟨vm, ε, hε, -, h2, -⟩ := hreg 0 ⟨le_rfl, ht⟩
      refine ⟨v 0, ε, hε, fun w hw => ?_, fun w hw => ?_, Or.inl ⟨hv0, ?_⟩⟩
      · obtain ⟨h3, h4⟩ := hneg w hw.2
        exact ⟨h4, by rw [h3, hq0, sub_zero]⟩
      · obtain ⟨h3, h4⟩ := hpos w hw.1
        obtain ⟨h5, h6⟩ := h2 w hw
        exact ⟨by rw [h4, h5, hv0], by rw [h3, h6, hq0, hv0]⟩
      · rw [hq0]
        simpa using hfree 0 ⟨by linarith, le_rfl⟩
    · exact coma_regularAt_congr (hreg u ⟨h.le, hu.2⟩) h (lt_add_one u) fun w hw => hpos w hw.1.le
  · rcases hu.eq_or_lt with rfl | h
    · rw [hq0, hv0]
      simp
    · exact hneg u h

/-- An orbit seen with another clock, a common translation and a common drift. -/
theorem exit_move {x : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν} {t t' s₁ r g : ℝ} (hs₁ : 0 < s₁)
    (hst : s₁ ≤ t) (horb : M.OrbitOf (Icc 0 t) q v x)
    (hfree : ∀ u ∈ Icc (-s₁) s₁, M.UStrict (x.1 + u • x.2)) (hr : 0 < r) (hg : |g| ≤ s₁)
    (ht' : r * t' + g ≤ t) {h D : Conf ι ν} (hh : NoncNull M h) (hD : NoncNull M D) :
    ∃ q' v' : ℝ → Conf ι ν, M.OrbitOf (Icc 0 t') q' v' (x.1 + g • x.2 + h, r • x.2 + D) ∧
      ∀ u, 0 ≤ r * u + g → q' u = q (r * u + g) + (h + u • D) ∧ v' u = r • v (r * u + g) + D := by
  obtain ⟨hg1, hg2⟩ := abs_le.1 hg
  obtain ⟨q₁, v₁, h1, h2, h3⟩ := exit_back hs₁ (hs₁.le.trans hst) horb
    fun u hu => hfree u ⟨hu.1, hu.2.trans hs₁.le⟩
  have h4 : q₁ g = x.1 + g • x.2 ∧ v₁ g = x.2 := by
    rcases le_total g 0 with h | h
    · exact h3 g h
    · obtain ⟨h5, h6⟩ := h2 g h
      obtain ⟨h7, h8⟩ := exit_free horb hst (fun u hu => hfree u ⟨by linarith [hu.1], hu.2⟩) g
        ⟨h, hg2⟩
      exact ⟨h5.trans h7, h6.trans h8⟩
  refine ⟨fun u => q₁ (r * u + g) + (h + u • D), fun u => r • v₁ (r * u + g) + D, ⟨?_, ?_⟩,
    fun u hu => ?_⟩
  · refine (regularOn_iff _ _ _).2 fun u hu => ?_
    have h5 : M.RegularAt q₁ v₁ (r * u + g) := by
      refine h1 _ ⟨?_, ?_⟩
      · have := mul_nonneg hr.le hu.1
        linarith
      · have := mul_le_mul_of_nonneg_left hu.2 hr.le
        linarith
    exact exit_drift hh hD (Tran.regularAt_affine hr h5)
  · simp only [mul_zero, zero_add, zero_smul, add_zero, h4]
  · obtain ⟨h5, h6⟩ := h2 _ hu
    simp only [h5, h6]
    exact ⟨trivial, trivial⟩

theorem exit_end_mem (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), V ∈ M.velSpace →
    (endState q V s l).1 - q ∈ M.velSpace := by
  induction l with
  | nil =>
    intro q V s hV
    simp only [endState, add_sub_cancel_left]
    exact M.velSpace.smul_mem _ hV
  | cons a l ih =>
    intro q V s hV
    have h1 := ih (q + s • V) (a.1.out (q + s • V) V) a.2 (out_mem a.1 _ hV)
    have h2 := M.velSpace.add_mem h1 (M.velSpace.smul_mem s hV)
    simp only [endState]
    convert h2 using 1
    abel

/-- The change of the position along an orbit without a common drift. -/
theorem exit_orbit_mem {q v : ℝ → Conf ι ν} {t : ℝ} (ht : 0 < t)
    (hreg : M.IsURegularTrajectoryOn (Icc 0 t) q v) (h0 : M.UStrict (q 0)) (h1 : M.UStrict (q t))
    (hV : v 0 ∈ M.velSpace) : q t - q 0 ∈ M.velSpace := by
  obtain ⟨s, l, -, hF, -, hE, -⟩ := exists_follows_of_regular ht hreg ((ustrict_iff _).1 h0).2
    ((ustrict_iff _).1 h1).2
  have h2 := exit_end_mem l (q 0) (v 0) s hV
  rwa [hE] at h2

/-- A state with a regular orbit up to `t` that ends in the interior. -/
theorem exit_regularTo {x : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν} {t : ℝ} (ht : 0 < t)
    (horb : M.OrbitOf (Icc 0 t) q v x) (h0 : M.UStrict x.1) (h1 : M.UStrict (q t)) :
    x ∈ M.regularTo t := by
  obtain ⟨hreg, rfl⟩ := horb
  obtain ⟨s, l, -, hF, hT, -, -⟩ := exists_follows_of_regular ht hreg ((ustrict_iff _).1 h0).2
    ((ustrict_iff _).1 h1).2
  exact ⟨h0, s, l, hF, hT⟩

/-- Every state of the domain of the two-point coordinates has a regular orbit. -/
theorem exit_orbit {x : Conf ι ν × Conf ι ν} {t : ℝ} (hx : x ∈ M.regularTo t) :
    ∃ q v : ℝ → Conf ι ν, M.OrbitOf (Icc 0 t) q v x ∧ M.UStrict (q t) := by
  obtain ⟨h0, s, l, hF, rfl⟩ := hx
  obtain ⟨q, v, h1, h2, h3, h4⟩ := exists_trajectory_of_follows h0 hF
  refine ⟨q, v, ⟨h1, Prod.ext h2 h3⟩, ?_⟩
  have h5 := hF.stab_strict_end
  rwa [← h4] at h5

/-! ### Translations and windows -/

theorem exit_follows_translate {g : Conf ι ν} (hg : g ∈ M.utranslations)
    (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    ∃ l' : List (M.Contact × ℝ), Follows (q + g) V s l' ∧ totalTime s l' = totalTime s l ∧
      tangentMap (q + g) V s l' = tangentMap q V s l := by
  obtain ⟨f, hf⟩ := Tran.exists_contact_perm hg
  have hstr : ∀ q, M.UStrict q → M.UStrict (q + g) := fun q => Tran.ustrict_translation hg
  have hrel : ∀ c q, (f.symm c).rel (q + g) = c.rel q := fun c q => by
    rw [(hf (f.symm c) q).2, f.apply_symm_apply]
  have he : ∀ c, (f.symm c).e = c.e := fun c => by
    rw [← (hf (f.symm c) 0).1, f.apply_symm_apply]
  induction l with
  | nil =>
    rintro q V s ⟨h1, h2⟩
    refine ⟨[], ⟨h1, fun u hu => ?_⟩, rfl, rfl⟩
    rw [add_right_comm]
    exact hstr _ (h2 u hu)
  | cons a l ih =>
    rintro q V s ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨l', h6, h7, h8⟩ := ih _ _ _ h5
    have hpos : q + g + s • V = q + s • V + g := add_right_comm _ _ _
    have hout : ∀ W, (f.symm a.1).out (q + s • V + g) W = a.1.out (q + s • V) W := fun W => by
      rw [Contact.out, hrel, he, Contact.out]
    have htan : (f.symm a.1).tangent (q + s • V + g) V = a.1.tangent (q + s • V) V := by
      simp only [Contact.tangent, Contact.kick, Contact.contactVar, Contact.hitVar, hrel, he]
    refine ⟨(f.symm a.1, a.2) :: l', ⟨h1, fun u hu => ?_, ⟨?_, fun d hd => ?_⟩, ?_, ?_⟩, ?_, ?_⟩
    · rw [add_right_comm]
      exact hstr _ (h2 u hu)
    · rw [hpos, hrel]
      exact h3.1
    · rw [hpos, (hf d _).2]
      exact h3.2 (f d) fun h9 => hd (by rw [← h9, f.symm_apply_apply])
    · rw [hpos, hrel, he]
      exact h4
    · change Follows (q + g + s • V) ((f.symm a.1).out (q + g + s • V) V) a.2 l'
      rw [hpos, hout]
      exact h6
    · rw [totalTime_cons, totalTime_cons]
      simp only
      rw [h7]
    · simp only [tangentMap]
      rw [hpos, hout, h8, htan]

theorem exit_isFree_iff (q : ℝ → Conf ι ν) (t : ℝ) :
    M.IsFree q t ↔ ∀ c : M.Contact, ‖c.rel (q t)‖ ≠ 2 * M.radius :=
  ⟨fun h c hc => h c.e c.n ((c.uactive_iff _).2 hc),
    fun h e n ha => h ⟨e, n, ha.1⟩ ((Contact.uactive_iff ⟨e, n, ha.1⟩ _).1 ha)⟩

/-- The window bound does not change under translations of the unfolded torus. -/
theorem exit_window_translate {κ θ L τ : ℝ} {q v : ℝ → Conf ι ν} {g : Conf ι ν}
    (hg : g ∈ M.utranslations)
    (h : M.WindowBound κ θ L (fun u => q (τ + u) + g) (fun u => v (τ + u)) 0) :
    M.WindowBound κ θ L q v τ := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨f, hf⟩ := Tran.exists_contact_perm hg
  have hfree : ∀ x : ℝ, M.IsFree (fun u => q (τ + u) + g) x → M.IsFree q (τ + x) := by
    intro x hx
    rw [exit_isFree_iff] at hx ⊢
    intro c hc
    refine hx (f.symm c) ?_
    rw [(hf _ _).2, f.apply_symm_apply]
    exact hc
  refine ⟨by simpa using hfree 0 h1, by simpa using hfree _ h2, fun A hA p hp u hu hpV huV => ?_⟩
  refine h3 A ?_ p hp u hu (by simpa using hpV) (by simpa using huV)
  obtain ⟨s, l, hF, hT, rfl⟩ := hA
  obtain ⟨l', h4, h5, h6⟩ := exit_follows_translate hg l _ _ _ hF
  refine ⟨s, l', ?_, h5.trans hT, ?_⟩
  · simpa [shift] using h4
  · simpa [shift] using h6.symm

section Orbit

/-! ### Counting visits -/

/-- The number of the elements of `S` among `1, ..., k`. -/
@[expose] noncomputable def cnt (S : Set ℕ) (k : ℕ) : ℕ := {i : ℕ | 1 ≤ i ∧ i ≤ k ∧ i ∈ S}.ncard

theorem cnt_finite (S : Set ℕ) (k : ℕ) : {i : ℕ | 1 ≤ i ∧ i ≤ k ∧ i ∈ S}.Finite :=
  (finite_Icc 1 k).subset fun _ hi => ⟨hi.1, hi.2.1⟩

theorem cnt_zero (S : Set ℕ) : cnt S 0 = 0 := by
  unfold cnt
  rw [show {i : ℕ | 1 ≤ i ∧ i ≤ 0 ∧ i ∈ S} = ∅ from by ext i; simp; omega, ncard_empty]

theorem cnt_succ_of_notMem {S : Set ℕ} {k : ℕ} (h : k + 1 ∉ S) : cnt S (k + 1) = cnt S k := by
  unfold cnt
  congr 1
  ext i
  simp only [mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, ?_, h3⟩
    rcases h2.eq_or_lt with rfl | h4
    · exact absurd h3 h
    · omega
  · rintro ⟨h1, h2, h3⟩
    exact ⟨h1, by omega, h3⟩

theorem cnt_add_le (S : Set ℕ) (j n : ℕ) : cnt S (j + n) ≤ cnt S j + n := by
  unfold cnt
  have h1 : {i : ℕ | 1 ≤ i ∧ i ≤ j + n ∧ i ∈ S} ⊆
      {i : ℕ | 1 ≤ i ∧ i ≤ j ∧ i ∈ S} ∪ ↑(Finset.Icc (j + 1) (j + n)) := by
    rintro i ⟨h1, h2, h3⟩
    rcases le_or_gt i j with h | h
    · exact Or.inl ⟨h1, h, h3⟩
    · exact Or.inr (by rw [Finset.mem_coe, Finset.mem_Icc]; omega)
  refine (ncard_le_ncard h1 ((cnt_finite S j).union (Finset.finite_toSet _))).trans
    ((ncard_union_le _ _).trans ?_)
  rw [ncard_coe_finset, Nat.card_Icc]
  omega

theorem cnt_le (S : Set ℕ) (k : ℕ) : cnt S k ≤ k := by
  have := cnt_add_le S 0 k
  rwa [cnt_zero, Nat.zero_add] at this

/-- The last visit. -/
theorem cnt_last (S : Set ℕ) (j : ℕ) : ∃ i ≤ j, (i = 0 ∨ 1 ≤ i ∧ i ∈ S) ∧ cnt S i = cnt S j := by
  induction j with
  | zero => exact ⟨0, le_rfl, Or.inl rfl, rfl⟩
  | succ j ih =>
    by_cases h : j + 1 ∈ S
    · exact ⟨j + 1, le_rfl, Or.inr ⟨by omega, h⟩, rfl⟩
    · obtain ⟨i, h1, h2, h3⟩ := ih
      exact ⟨i, by omega, h2, by rw [h3, cnt_succ_of_notMem h]⟩

/-! ### Contraction along one orbit -/

/-- A tangent vector `(p, w)` along a regular orbit up to the time `t` that fixes the final position
and does not change the speed. -/
structure Focus (M : Model ι ν) (q v : ℝ → Conf ι ν) (t : ℝ) (p w : Conf ι ν) : Prop where
  pos : 0 < t
  reg : M.IsURegularTrajectoryOn (Icc 0 t) q v
  start : M.UStrict (q 0)
  final : M.UStrict (q t)
  vel : v 0 ∈ M.velSpace
  memp : p ∈ M.velSpace
  memw : w ∈ M.velSpace
  perp : M.massInner w (v 0) = 0
  foc : ∀ A, M.IsTangent q v t A → (A (p, w)).1 = 0

variable {q v : ℝ → Conf ι ν} {t : ℝ} {p w : Conf ι ν}

theorem Focus.exists_tangent (h : Focus M q v t p w) {u : ℝ} (hu : 0 < u) (hut : u ≤ t)
    (hs : M.UStrict (q u)) : ∃ A, M.IsTangent q v u A := by
  obtain ⟨s, l, -, hF, hT, -, -⟩ := exists_follows_of_regular hu
    (fun r hr => h.reg r ⟨hr.1, hr.2.trans hut⟩) ((ustrict_iff _).1 h.start).2
    ((ustrict_iff _).1 hs).2
  exact ⟨_, s, l, hF, hT, rfl⟩

theorem Focus.pairing_nonpos (h : Focus M q v t p w) {u : ℝ} (hut : u < t)
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v u A) :
    M.massInner (A (p, w)).1 (A (p, w)).2 ≤ 0 := by
  obtain ⟨B, hB⟩ := h.exists_tangent h.pos le_rfl h.final
  have h0 := h.foc B hB
  obtain ⟨s, l, hF, rfl, rfl⟩ := hA
  obtain ⟨s', l', hF', rfl, rfl⟩ := hB
  obtain ⟨r, k, hk, hcomp⟩ := exists_rest l _ _ _ _ _ hF hF' hut
  rw [hcomp] at h0
  have h1 := tangentMap_monotone k _ _ _ hk (tangentMap (q 0) (v 0) s l (p, w))
  rw [h0, mInner_zero_left] at h1
  have h2 := mul_nonneg hk.pos.le
    (mInner_self_nonneg (M := M) (tangentMap (q 0) (v 0) s l (p, w)).2)
  linarith

theorem Focus.norm_mono (h : Focus M q v t p w) {u u' : ℝ} (huu : u ≤ u') (hut : u' < t)
    {A A' : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v u A)
    (hA' : M.IsTangent q v u' A') : M.massNorm (A' (p, w)).1 ≤ M.massNorm (A (p, w)).1 := by
  rcases huu.eq_or_lt with rfl | huu
  · rw [hA.stab_unique hA']
  have h0 := h.pairing_nonpos hut hA'
  obtain ⟨s, l, hF, rfl, rfl⟩ := hA
  obtain ⟨s', l', hF', rfl, rfl⟩ := hA'
  obtain ⟨r, k, hk, hcomp⟩ := exists_rest l _ _ _ _ _ hF hF' huu
  rw [hcomp] at h0 ⊢
  exact Real.sqrt_le_sqrt (Model.norm_fst_le k _ _ _ hk _ _ h0)

theorem Focus.norm_le (h : Focus M q v t p w) {u : ℝ} (hut : u < t)
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v u A) :
    M.massNorm (A (p, w)).1 ≤ M.massNorm p := by
  have h0 := h.pairing_nonpos hut hA
  obtain ⟨s, l, hF, rfl, rfl⟩ := hA
  exact Real.sqrt_le_sqrt (Model.norm_fst_le l _ _ _ hF _ _ h0)

theorem Focus.perp_pos (h : Focus M q v t p w) : M.massInner p (v 0) = 0 := by
  obtain ⟨B, hB⟩ := h.exists_tangent h.pos le_rfl h.final
  have h0 := h.foc B hB
  obtain ⟨s, l, hF, rfl, rfl⟩ := hB
  have h1 := (pairing_velocity l _ _ _ hF p w h.perp).1
  rw [h0, mInner_zero_left] at h1
  exact h1.symm

/-- The spatial part is contracted over a window. -/
theorem Focus.window (h : Focus M q v t p w) {κ θ₀ L τ : ℝ} (hL : 0 < L) (hτ : 0 < τ)
    (hτt : τ + L < t) (hw : M.WindowBound κ θ₀ L q v τ)
    {A A' : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v τ A)
    (hA' : M.IsTangent q v (τ + L) A') :
    M.massNorm (A' (p, w)).1 ≤ θ₀ * M.massNorm (A (p, w)).1 := by
  obtain ⟨h1, h2, h3⟩ := hw
  have hneg := h.pairing_nonpos hτt hA'
  have hsh : M.IsURegularTrajectoryOn (Icc 0 L) (shift q τ) (shift v τ) :=
    rate_shift h.reg hτ.le hτt.le
  have hmem := hA.stab_mem h.memp h.memw
  obtain ⟨s', l', -, hF', hT', -, -⟩ := exists_follows_of_regular hL hsh
    (by rw [stab_shift_zero]; exact h1) h2
  have hB : M.IsTangent (shift q τ) (shift v τ) L
      (tangentMap (shift q τ 0) (shift v τ 0) s' l') := ⟨s', l', hF', hT', rfl⟩
  obtain ⟨s, l, hF, rfl, rfl⟩ := hA
  have hE := hF.stab_endState_eq (fun r hr => h.reg r ⟨hr.1, by linarith [hr.2]⟩) h.start
  have hpv := pairing_velocity l _ _ _ hF p w h.perp
  rw [hE] at hpv
  simp only at hpv
  rw [stab_shift_zero, stab_shift_zero] at hF'
  have hF'' : Follows (endState (q 0) (v 0) s l).1 (endState (q 0) (v 0) s l).2 s' l' := by
    rw [hE]
    exact hF'
  obtain ⟨r, k, hk, hkT, hkA⟩ := Follows.stab_append l _ _ _ _ _ hF hF''
  have h4 : M.IsTangent q v (totalTime s l + L) (tangentMap (q 0) (v 0) r k) :=
    ⟨r, k, hk, by rw [hkT, hT'], rfl⟩
  rw [hA'.stab_unique h4, hkA, LinearMap.comp_apply, hE] at hneg ⊢
  have h5 := (h3 _ hB _ hmem.1 _ hmem.2 (hpv.1.trans h.perp_pos) hpv.2).2
  rw [stab_shift_zero, stab_shift_zero] at h5
  exact h5 hneg

/-- Every visit to the set of the states with a window contributes a factor. -/
theorem Focus.contract (h : Focus M q v t p w) {κ θ L h' : ℝ} {m₀ : ℕ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hL : 0 < L) (hh' : 0 < h') (hm₀ : L ≤ m₀ * h') {S : Set ℕ}
    (hS : ∀ i ∈ S, 1 ≤ i → i * h' + L < t → M.WindowBound κ (θ ^ m₀) L q v (i * h')) (k : ℕ) :
    ∀ u, k * h' + L ≤ u → u < t → ∀ A, M.IsTangent q v u A →
      M.massNorm (A (p, w)).1 ≤ θ ^ cnt S k * M.massNorm p := by
  have hp0 : 0 ≤ M.massNorm p := rate_massNorm_nonneg p
  have hreg := (regularOn_iff _ _ _).1 h.reg
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    intro u hku hut A hA
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · rw [cnt_zero, pow_zero, one_mul]
      exact h.norm_le hut hA
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    by_cases hkS : j + 1 ∈ S
    swap
    · rw [cnt_succ_of_notMem hkS]
      refine ih j (by omega) u ?_ hut A hA
      push_cast at hku
      linarith
    set τ : ℝ := ((j + 1 : ℕ) : ℝ) * h' with hτ
    have hτ0 : 0 < τ := by positivity
    have hm0 : m₀ ≠ 0 := by
      rintro rfl
      rw [Nat.cast_zero, zero_mul] at hm₀
      linarith
    have hθ0 := hθ.1.le
    have hτt : τ + L < t := hku.trans_lt hut
    have hw := hS _ hkS (by omega) hτt
    have hs1 : M.UStrict (q τ) :=
      comi_strict_of_not_hit (hreg τ ⟨hτ0.le, by linarith⟩) fun ⟨e, n, hen⟩ => hw.1 e n hen
    have hs2 : M.UStrict (q (τ + L)) :=
      comi_strict_of_not_hit (hreg _ ⟨by linarith, hτt.le⟩) fun ⟨e, n, hen⟩ => hw.2.1 e n hen
    obtain ⟨A₁, hA₁⟩ := h.exists_tangent hτ0 (by linarith) hs1
    obtain ⟨A₂, hA₂⟩ := h.exists_tangent (by linarith) hτt.le hs2
    have h1 := h.norm_mono hku hut hA₂ hA
    have h2 := h.window hL hτ0 hτt hw hA₁ hA₂
    refine (h1.trans h2).trans ?_
    rcases le_or_gt (j + 1) m₀ with hj | hj
    · have h3 := h.norm_le (by linarith) hA₁
      have h4 : θ ^ m₀ ≤ θ ^ cnt S (j + 1) :=
        pow_le_pow_of_le_one hθ0 hθ.2.le ((cnt_le S _).trans hj)
      exact mul_le_mul h4 h3 (rate_massNorm_nonneg _) (by positivity)
    · have h3 := ih (j + 1 - m₀) (by omega) τ (by
        rw [Nat.cast_sub hj.le, hτ, sub_mul]
        linarith) (by linarith) A₁ hA₁
      have h4 : cnt S (j + 1) ≤ m₀ + cnt S (j + 1 - m₀) := by
        have := cnt_add_le S (j + 1 - m₀) m₀
        rw [Nat.sub_add_cancel hj.le] at this
        omega
      calc θ ^ m₀ * M.massNorm (A₁ (p, w)).1
          ≤ θ ^ m₀ * (θ ^ cnt S (j + 1 - m₀) * M.massNorm p) := by gcongr
        _ = θ ^ (m₀ + cnt S (j + 1 - m₀)) * M.massNorm p := by rw [pow_add, mul_assoc]
        _ ≤ θ ^ cnt S (j + 1) * M.massNorm p :=
            mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hθ0 hθ.2.le h4) hp0

/-- The contraction at any time, with the loss of the last incomplete window. -/
theorem Focus.contract' (h : Focus M q v t p w) {κ θ L h' : ℝ} {m₀ : ℕ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hL : 0 < L) (hh' : 0 < h') (hm₀ : L ≤ m₀ * h') {S : Set ℕ}
    (hS : ∀ i ∈ S, 1 ≤ i → i * h' + L < t → M.WindowBound κ (θ ^ m₀) L q v (i * h')) (k : ℕ)
    {u : ℝ} (hu : k * h' ≤ u) (hut : u < t)
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v u A) :
    M.massNorm (A (p, w)).1 ≤ (θ ^ m₀)⁻¹ * θ ^ cnt S k * M.massNorm p := by
  have hp0 : 0 ≤ M.massNorm p := rate_massNorm_nonneg p
  have hθ0 := hθ.1
  have hm : 0 < θ ^ m₀ := by positivity
  rcases le_or_gt k m₀ with hk | hk
  · refine (h.norm_le hut hA).trans (le_mul_of_one_le_left hp0 ?_)
    rw [inv_mul_eq_div, one_le_div hm]
    exact pow_le_pow_of_le_one hθ0.le hθ.2.le ((cnt_le S _).trans hk)
  · refine (h.contract hθ hL hh' hm₀ hS (k - m₀) u ?_ hut A hA).trans ?_
    · rw [Nat.cast_sub hk.le, sub_mul]
      linarith
    · refine mul_le_mul_of_nonneg_right ?_ hp0
      rw [inv_mul_eq_div, le_div_iff₀ hm, ← pow_add]
      refine pow_le_pow_of_le_one hθ0.le hθ.2.le ?_
      have := cnt_add_le S (k - m₀) m₀
      rwa [Nat.sub_add_cancel hk.le] at this

end Orbit

/-! ### The end of a lift -/

/-- A lift of a segment that cannot be continued up to the length `ε`, although its velocity is bounded,
converges to a point outside of the domain. -/
theorem exit_lift_end {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {Ψ : E → E} {Ω : Set E} (hΩ : IsOpen Ω) (hΨ : ContDiffOn ℝ 2 Ψ Ω)
    (hdet : ∀ x ∈ Ω, (fderiv ℝ Ψ x).det ≠ 0) {a x₀ y : E} {ρ₀ K ε : ℝ} (hε : 0 < ε) (hK : 0 ≤ K)
    (hy : y ∈ Ω) (hyx : dist y x₀ + (K + 1) * ε < ρ₀)
    (hbd : ∀ x ∈ Metric.ball x₀ ρ₀, x ∈ Ω → ∀ ξ, fderiv ℝ Ψ x ξ = a → ‖ξ‖ ≤ K)
    (hno : ¬ ∃ z, LiftsTo Ψ Ω a y z ε) :
    ∃ ℓ ∈ Ioc 0 ε, ∃ c : ℝ → E, c 0 = y ∧ ContinuousOn c (Icc 0 ℓ) ∧
      (∀ s ∈ Ico 0 ℓ, c s ∈ Ω ∧ Ψ (c s) = Ψ y + s • a ∧
        ∃ ξ, fderiv ℝ Ψ (c s) ξ = a ∧ HasDerivWithinAt c ξ (Icc 0 ℓ) s) ∧
      (∀ s ∈ Icc 0 ℓ, c s ∈ Metric.ball x₀ ρ₀) ∧ c ℓ ∉ Ω := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  set A : Set ℝ := {τ | τ ∈ Icc 0 ε ∧ (y, τ) ∈ Flux.dom Ψ Ω a} with hA
  have h0dom : (y, (0 : ℝ)) ∈ Flux.dom Ψ Ω a := by
    refine ⟨le_rfl, y, fun _ => y, continuousOn_const, rfl, rfl, fun s hs => ⟨hy, ?_⟩⟩
    have hs0 : s = 0 := le_antisymm hs.2 hs.1
    simp [hs0]
  have h0A : (0 : ℝ) ∈ A := ⟨⟨le_rfl, hε.le⟩, h0dom⟩
  have hbdd : BddAbove A := ⟨ε, fun τ hτ => hτ.1.2⟩
  set ℓ := sSup A with hℓ
  have hℓ0 : 0 ≤ ℓ := le_csSup hbdd h0A
  have hℓε : ℓ ≤ ε := csSup_le ⟨0, h0A⟩ fun τ hτ => hτ.1.2
  have hℓdom : (y, ℓ) ∉ Flux.dom Ψ Ω a := by
    intro h
    have hlt : ℓ < ε := lt_of_le_of_ne hℓε fun h1 => hno (h1 ▸ h.2)
    have h1 := Flux.dom_nhds hΩ hΨ hdet h univ_mem
    have h2 : Tendsto (fun τ : ℝ => (y, τ)) (𝓝 ℓ) (𝓝 (y, ℓ)) :=
      (by fun_prop : Continuous fun τ : ℝ => (y, τ)).tendsto ℓ
    have h3 : ∀ᶠ τ : ℝ in 𝓝[>] ℓ, (0 ≤ τ → (y, τ) ∈ Flux.dom Ψ Ω a) ∧ τ ∈ Ioo ℓ ε := by
      filter_upwards [(h2.eventually h1).filter_mono nhdsWithin_le_nhds, Ioo_mem_nhdsGT hlt] with τ
        h4 h5 using ⟨fun h6 => (h4 h6).1, h5⟩
    obtain ⟨τ, h4, h5⟩ := h3.exists
    exact absurd (le_csSup hbdd ⟨⟨hℓ0.trans h5.1.le, h5.2.le⟩, h4 (hℓ0.trans h5.1.le)⟩)
      (not_le.2 h5.1)
  have hℓpos : 0 < ℓ := lt_of_le_of_ne hℓ0 fun h => hℓdom (h ▸ h0dom)
  have hdom : ∀ s ∈ Ico 0 ℓ, (y, s) ∈ Flux.dom Ψ Ω a := by
    intro s hs
    obtain ⟨τ, hτ, hsτ⟩ := exists_lt_of_lt_csSup ⟨0, h0A⟩ hs.2
    obtain ⟨-, -, z, hz⟩ := hτ
    obtain ⟨z', h1, -⟩ := Flux.lifts_split hs.1 hsτ.le hz
    exact ⟨hs.1, z', h1⟩
  set c₁ : ℝ → E := fun s => Flux.fl Ψ Ω a (y, s) with hc₁
  have hspec : ∀ s ∈ Ico 0 ℓ, c₁ s ∈ Ω ∧ Ψ (c₁ s) = Ψ y + s • a := by
    intro s hs
    obtain ⟨c, h1, h2, h3, h4⟩ := Flux.fl_spec (hdom s hs)
    have h5 := h4 s ⟨hs.1, le_rfl⟩
    simp only at h3
    rw [h3] at h5
    exact h5
  have hc₁0 : c₁ 0 = y := by
    obtain ⟨c, h1, h2, h3, h4⟩ := Flux.fl_spec h0dom
    simp only at h2 h3
    rw [hc₁]
    simp only
    rw [← h3, h2]
  have hcont : ContinuousOn c₁ (Ico 0 ℓ) :=
    (Flux.fl_continuousOn hΩ hΨ hdet).comp (by fun_prop) fun s hs => hdom s hs
  have hder : ∀ s ∈ Ico 0 ℓ, ∃ ξ, fderiv ℝ Ψ (c₁ s) ξ = a ∧ HasDerivWithinAt c₁ ξ (Icc 0 ℓ) s ∧
      HasDerivWithinAt c₁ ξ (Ici s) s := by
    intro s hs
    obtain ⟨τ, h1, h2⟩ := exists_between hs.2
    have hsub : Icc 0 τ ⊆ Ico 0 ℓ := fun r hr => ⟨hr.1, hr.2.trans_lt h2⟩
    obtain ⟨ξ, h3, h4⟩ := Twop.lift_hasDerivWithinAt hΩ hΨ hdet (hcont.mono hsub)
      (fun r hr => hspec r (hsub hr)) (s := s) ⟨hs.1, h1.le⟩
    refine ⟨ξ, h3, h4.mono_of_mem_nhdsWithin ?_, h4.mono_of_mem_nhdsWithin ?_⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h1)] with r h5 h6
        using ⟨h5.1, h6.le⟩
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds h1)] with r h5 h6
        using ⟨hs.1.trans h5, h6.le⟩
  choose! ξ hξ1 hξ2 hξ3 using hder
  have hnear : ∀ s ∈ Ico 0 ℓ, ‖c₁ s - y‖ ≤ (K + 1) * s := by
    intro s hs
    refine image_norm_le_of_norm_deriv_right_lt_deriv_boundary (f := fun r => c₁ r - y) (f' := ξ)
      (a := 0) (b := s) ?_ ?_ (B := fun r => (K + 1) * r) (B' := fun _ => K + 1) ?_ ?_ ?_
      ⟨hs.1, le_rfl⟩
    · have h1 : Icc 0 s ⊆ Ico 0 ℓ := fun r hr => ⟨hr.1, hr.2.trans_lt hs.2⟩
      exact (hcont.mono h1).sub continuousOn_const
    · intro r hr
      exact (hξ3 r ⟨hr.1, hr.2.trans hs.2⟩).sub_const y
    · simp [hc₁0]
    · intro r
      simpa using (hasDerivAt_id r).const_mul (K + 1)
    · intro r hr h1
      have hr' : r ∈ Ico 0 ℓ := ⟨hr.1, hr.2.trans hs.2⟩
      refine (hbd (c₁ r) ?_ (hspec r hr').1 _ (hξ1 r hr')).trans_lt (lt_add_one K)
      rw [Metric.mem_ball]
      have h2 : dist (c₁ r) y ≤ (K + 1) * ε := by
        rw [dist_eq_norm, h1]
        have := hr'.2.le.trans hℓε
        gcongr
      linarith [dist_triangle (c₁ r) y x₀]
  have hball : ∀ s ∈ Ico 0 ℓ, dist (c₁ s) y ≤ (K + 1) * ε := by
    intro s hs
    rw [dist_eq_norm]
    refine (hnear s hs).trans ?_
    have := hs.2.le.trans hℓε
    gcongr
  have hbound : ∀ s ∈ Ico 0 ℓ, ‖ξ s‖ ≤ K := fun s hs => by
    refine hbd (c₁ s) ?_ (hspec s hs).1 _ (hξ1 s hs)
    rw [Metric.mem_ball]
    linarith [dist_triangle (c₁ s) y x₀, hball s hs]
  have hlip : ∀ r ∈ Ico 0 ℓ, ∀ s ∈ Ico 0 ℓ, ‖c₁ s - c₁ r‖ ≤ K * ‖s - r‖ := fun r hr s hs =>
    (convex_Ico 0 ℓ).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun x hx => (hξ2 x hx).mono Ico_subset_Icc_self) hbound hr hs
  obtain ⟨P, hP⟩ : ∃ P, Tendsto c₁ (𝓝[<] ℓ) (𝓝 P) := by
    refine CompleteSpace.complete (Metric.cauchy_iff.2 ⟨inferInstance, fun δ hδ => ?_⟩)
    have h1 : max 0 (ℓ - δ / (2 * (K + 1))) < ℓ := max_lt hℓpos (by
      have : 0 < δ / (2 * (K + 1)) := by positivity
      linarith)
    refine ⟨c₁ '' Ioo (max 0 (ℓ - δ / (2 * (K + 1)))) ℓ, image_mem_map (Ioo_mem_nhdsLT h1), ?_⟩
    rintro _ ⟨r, hr, rfl⟩ _ ⟨s, hs, rfl⟩
    have hr0 : r ∈ Ico 0 ℓ := ⟨(le_max_left _ _).trans hr.1.le, hr.2⟩
    have hs0 : s ∈ Ico 0 ℓ := ⟨(le_max_left _ _).trans hs.1.le, hs.2⟩
    have h2 := (le_max_right _ _).trans_lt hr.1
    have h3 := (le_max_right _ _).trans_lt hs.1
    rw [dist_eq_norm]
    refine (hlip s hs0 r hr0).trans_lt ?_
    have h4 : ‖r - s‖ ≤ δ / (2 * (K + 1)) := by
      rw [Real.norm_eq_abs, abs_le]
      constructor <;> linarith [hr.2, hs.2]
    calc K * ‖r - s‖ ≤ (K + 1) * (δ / (2 * (K + 1))) := by gcongr; linarith
      _ = δ / 2 := by field_simp
      _ < δ := by linarith
  have hIoo : ∀ᶠ s in 𝓝[<] ℓ, s ∈ Ico 0 ℓ := by
    filter_upwards [Ioo_mem_nhdsLT hℓpos] with s hs using ⟨hs.1.le, hs.2⟩
  have hPy : dist P y ≤ (K + 1) * ε :=
    le_of_tendsto (hP.dist tendsto_const_nhds) (hIoo.mono hball)
  have hdiff : Icc 0 ℓ \ {ℓ} = Ico 0 ℓ := by
    ext s
    simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ico]
    exact ⟨fun h => ⟨h.1.1, lt_of_le_of_ne h.1.2 h.2⟩, fun h => ⟨⟨h.1, h.2.le⟩, h.2.ne⟩⟩
  have hne : ∀ s ∈ Ico 0 ℓ, Function.update c₁ ℓ P s = c₁ s := fun s hs =>
    Function.update_of_ne hs.2.ne _ _
  have hcc : ContinuousOn (Function.update c₁ ℓ P) (Icc 0 ℓ) := by
    rw [continuousOn_update_iff, hdiff]
    refine ⟨hcont, fun _ => hP.mono_left (nhdsWithin_mono _ fun s hs => hs.2)⟩
  refine ⟨ℓ, ⟨hℓpos, hℓε⟩, Function.update c₁ ℓ P, ?_, hcc, fun s hs => ?_, fun s hs => ?_, ?_⟩
  · rw [hne 0 ⟨le_rfl, hℓpos⟩, hc₁0]
  · rw [hne s hs]
    refine ⟨(hspec s hs).1, (hspec s hs).2, ξ s, hξ1 s hs, ?_⟩
    refine (hξ2 s hs).congr_of_eventuallyEq ?_ (hne s hs)
    filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hs.2)] with r h5 h6
      using hne r ⟨h5.1, h6⟩
  · rw [Metric.mem_ball]
    rcases hs.2.eq_or_lt with rfl | h
    · rw [Function.update_self]
      linarith [dist_triangle P y x₀]
    · rw [hne s ⟨hs.1, h⟩]
      linarith [dist_triangle (c₁ s) y x₀, hball s ⟨hs.1, h⟩]
  · rw [Function.update_self]
    intro hPΩ
    have h1 : Tendsto (fun s => Ψ (c₁ s)) (𝓝[<] ℓ) (𝓝 (Ψ P)) :=
      ((hΨ.contDiffAt (hΩ.mem_nhds hPΩ)).continuousAt.tendsto).comp hP
    have h2 : Tendsto (fun s : ℝ => Ψ y + s • a) (𝓝[<] ℓ) (𝓝 (Ψ y + ℓ • a)) :=
      ((by fun_prop : Continuous fun s : ℝ => Ψ y + s • a).tendsto ℓ).mono_left nhdsWithin_le_nhds
    have h3 : Ψ P = Ψ y + ℓ • a := tendsto_nhds_unique h1
      (h2.congr' (hIoo.mono fun s hs => (hspec s hs).2.symm))
    refine hℓdom ⟨hℓ0, P, Function.update c₁ ℓ P, hcc, by rw [hne 0 ⟨le_rfl, hℓpos⟩, hc₁0],
      Function.update_self _ _ _, fun s hs => ?_⟩
    rcases hs.2.eq_or_lt with h | h
    · simp only at h
      rw [h, Function.update_self]
      exact ⟨hPΩ, h3⟩
    · rw [hne s ⟨hs.1, h⟩]
      exact hspec s ⟨hs.1, h⟩

section Curves

variable [Nonempty ι]

/-! ### Curves of states with a fixed final position -/

/-- The derivative of a curve of states whose final position is fixed. -/
theorem exit_foc_of_const {t : ℝ} (ht : 0 < t) {X : ℝ → Conf ι ν × Conf ι ν} {τ : ℝ} (hτ : 0 < τ)
    {Q : Conf ι ν} (hX : ∀ s ∈ Icc 0 τ, X s ∈ M.regularTo t ∧ twoPoint M t (X s) = ((X s).1, Q - (X s).1))
    {s : ℝ} (hs : s ∈ Icc 0 τ) {ξ : Conf ι ν × Conf ι ν} (hd : HasDerivWithinAt X ξ (Icc 0 τ) s) :
    fderiv ℝ (twoPoint M t) (X s) ξ = (ξ.1, -ξ.1) := by
  obtain ⟨hopen, hsmooth, -, -⟩ := twoPoint_props (M := M) ht
  have h1 : HasFDerivAt (twoPoint M t) (fderiv ℝ (twoPoint M t) (X s)) (X s) :=
    ((hsmooth.contDiffAt (hopen.mem_nhds (hX s hs).1)).differentiableAt two_ne_zero).hasFDerivAt
  have h2 : HasDerivWithinAt (fun r => twoPoint M t (X r)) (fderiv ℝ (twoPoint M t) (X s) ξ)
      (Icc 0 τ) s := h1.comp_hasDerivWithinAt s hd
  have h3 : HasDerivWithinAt (fun r => (X r).1) ξ.1 (Icc 0 τ) s := hd.fst
  have h4 : HasDerivWithinAt (fun r => ((X r).1, Q - (X r).1)) (ξ.1, -ξ.1) (Icc 0 τ) s :=
    h3.prodMk (h3.const_sub Q)
  have h5 := h4.congr (fun r hr => (hX r hr).2) (hX s hs).2
  exact (uniqueDiffOn_Icc hτ s hs).eq_deriv _ h2 h5

/-- Along a curve of states whose final position is fixed no position in between moves faster than the
initial one. -/
theorem exit_disp {t : ℝ} (ht : 0 < t) {X ξ : ℝ → Conf ι ν × Conf ι ν} {τ m : ℝ} (hτ : 0 ≤ τ)
    (hl : ∀ s ∈ Icc 0 τ, X s ∈ M.regularTo t)
    (hder : ∀ s ∈ Icc 0 τ, HasDerivWithinAt X (ξ s) (Icc 0 τ) s)
    (hfoc : ∀ s ∈ Icc 0 τ, fderiv ℝ (twoPoint M t) (X s) (ξ s) = ((ξ s).1, -(ξ s).1))
    (hm : ∀ s ∈ Icc 0 τ, M.massNorm (ξ s).1 ≤ m) {q v : ℝ → ℝ → Conf ι ν}
    (hw : ∀ s ∈ Icc 0 τ, M.OrbitOf (Icc 0 t) (q s) (v s) (X s)) :
    ∀ u ∈ Icc 0 t, M.massNorm (q τ u - q 0 u) ≤ m * τ := by
  intro u hu
  have hττ : τ ∈ Icc 0 τ := ⟨hτ, le_rfl⟩
  have hm0 : 0 ≤ m := (rate_massNorm_nonneg _).trans (hm τ hττ)
  -- the local estimates on both sides
  have hloc : ∀ s ∈ Icc 0 τ, ∀ C > m,
      (∀ᶠ r in 𝓝[Ioc s τ] s, M.massNorm (q r u - q s u) ≤ C * (r - s)) ∧
      ∀ᶠ r in 𝓝[Ico 0 s] s, M.massNorm (q r u - q s u) ≤ C * (s - r) := by
    intro s hs C hC
    have hC' : M.massNorm (ξ s).1 < C := (hm s hs).trans_lt hC
    have hslope := hasDerivWithinAt_iff_tendsto_slope.1 (hder s hs)
    have hcs : Tendsto X (𝓝[Icc 0 τ] s) (𝓝 (X s)) := (hder s hs).continuousWithinAt
    constructor
    · have hsub : Ioc s τ ⊆ Icc 0 τ \ {s} := fun r hr =>
        ⟨⟨hs.1.trans hr.1.le, hr.2⟩, hr.1.ne'⟩
      have h1 := Twop.lift_local ht (hl s hs) (hfoc s hs) (hw s hs) (𝓕 := 𝓝[Ioc s τ] s)
        (h := fun r => r - s) (x := X)
        (by filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.2 hr.1)
        (hcs.mono_left (nhdsWithin_mono _ (hsub.trans sdiff_subset))) (σ := 1) (by simp)
        (by
          rw [one_smul]
          exact hslope.mono_left (nhdsWithin_mono _ hsub)) hC'
      filter_upwards [h1, self_mem_nhdsWithin] with r hr hr'
      exact hr _ _ (hw r (hsub hr').1) u hu
    · have hsub : Ico 0 s ⊆ Icc 0 τ \ {s} := fun r hr =>
        ⟨⟨hr.1, hr.2.le.trans hs.2⟩, hr.2.ne⟩
      have h1 := Twop.lift_local ht (hl s hs) (hfoc s hs) (hw s hs) (𝓕 := 𝓝[Ico 0 s] s)
        (h := fun r => s - r) (x := X)
        (by filter_upwards [self_mem_nhdsWithin] with r hr using sub_pos.2 hr.2)
        (hcs.mono_left (nhdsWithin_mono _ (hsub.trans sdiff_subset))) (σ := -1) (by simp)
        (by
          have h2 := (hslope.mono_left (nhdsWithin_mono _ hsub)).neg
          rw [neg_one_smul]
          refine h2.congr fun r => ?_
          rw [slope_def_module, ← neg_smul, ← inv_neg, neg_sub]) hC'
      filter_upwards [h1, self_mem_nhdsWithin] with r hr hr'
      exact hr _ _ (hw r (hsub hr').1) u hu
  -- the displacement as a function on the segment
  set f : ℝ → ℝ := fun s => M.massNorm (q s u - q 0 u) with hf
  have hlip : ∀ r s, |f r - f s| ≤ M.massNorm (q r u - q s u) := by
    have h1 : ∀ r s, f r - f s ≤ M.massNorm (q r u - q s u) := fun r s => by
      have := rate_massNorm_add_le (M := M) (q r u - q s u) (q s u - q 0 u)
      rw [sub_add_sub_cancel] at this
      simp only [hf]
      linarith
    intro r s
    rw [abs_le]
    refine ⟨?_, h1 r s⟩
    have h2 := h1 s r
    rw [← coma_massNorm_neg, neg_sub] at h2
    linarith
  have hfc : ContinuousOn f (Icc 0 τ) := by
    intro s hs
    obtain ⟨h1, h2⟩ := hloc s hs (m + 1) (by linarith)
    have h3 : ∀ᶠ r in 𝓝[Icc 0 τ] s, |f r - f s| ≤ (m + 1) * |r - s| := by
      have hsplit : Icc 0 τ ⊆ Ico 0 s ∪ ({s} ∪ Ioc s τ) := by
        intro r hr
        rcases lt_trichotomy r s with h | h | h
        · exact Or.inl ⟨hr.1, h⟩
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr ⟨h, hr.2⟩)
      refine Filter.Eventually.filter_mono (nhdsWithin_mono _ hsplit) ?_
      rw [nhdsWithin_union, nhdsWithin_union, eventually_sup, eventually_sup]
      refine ⟨?_, ?_, ?_⟩
      · filter_upwards [h2, self_mem_nhdsWithin] with r hr hr'
        rw [abs_of_neg (sub_neg.2 hr'.2), neg_sub]
        exact (hlip r s).trans hr
      · rw [nhdsWithin_singleton]
        simp
      · filter_upwards [h1, self_mem_nhdsWithin] with r hr hr'
        rw [abs_of_pos (sub_pos.2 hr'.1)]
        exact (hlip r s).trans hr
    have h4 : Tendsto (fun r => (m + 1) * |r - s|) (𝓝[Icc 0 τ] s) (𝓝 0) := by
      have : Continuous fun r : ℝ => (m + 1) * |r - s| := by fun_prop
      have h5 := this.tendsto s
      simp only [sub_self, abs_zero, mul_zero] at h5
      exact h5.mono_left nhdsWithin_le_nhds
    rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
    exact squeeze_zero' (Eventually.of_forall fun r => dist_nonneg) h3 h4
  have hmain : ∀ δ > (0 : ℝ), f τ ≤ (m + δ) * τ := by
    intro δ hδ
    refine image_le_of_liminf_slope_right_lt_deriv_boundary' (f' := fun _ => m) hfc
      (B := fun s => (m + δ) * s) (B' := fun _ => m + δ) ?_ ?_ (by fun_prop)
      ?_ (fun _ _ _ => by linarith) hττ
    · intro s hs r hr
      refine Eventually.frequently ?_
      obtain ⟨r', hr1, hr2⟩ := exists_between hr
      have h1 := (hloc s ⟨hs.1, hs.2.le⟩ r' hr1).1
      rw [nhdsWithin_Ioc_eq_nhdsGT hs.2] at h1
      filter_upwards [h1, self_mem_nhdsWithin] with z hz hz'
      have hzs : 0 < z - s := sub_pos.2 hz'
      rw [slope_def_field, div_lt_iff₀ hzs]
      calc f z - f s ≤ |f z - f s| := le_abs_self _
        _ ≤ r' * (z - s) := (hlip z s).trans hz
        _ < r * (z - s) := by gcongr
    · simp only [hf, mul_zero, sub_self, rate_massNorm_zero, le_refl]
    · intro s _
      simpa using ((hasDerivAt_id s).const_mul (m + δ)).hasDerivWithinAt
  refine le_of_forall_pos_le_add fun δ hδ => ?_
  have h1 := hmain (δ / (τ + 1)) (by positivity)
  have h2 : δ / (τ + 1) * τ ≤ δ := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  calc f τ ≤ (m + δ / (τ + 1)) * τ := h1
    _ = m * τ + δ / (τ + 1) * τ := by ring
    _ ≤ m * τ + δ := by linarith

end Curves

/-! ### Families of orbits with a fixed final position -/

/-- Orbits up to the time `t` with a common final position, whose initial states form a curve of length
`ℓ`; along the curve the speed does not change and the positions move at most with the speed `m`. -/
structure Fan (M : Model ι ν) (t ℓ m : ℝ) (X ξ : ℝ → M.LState) (q v : ℝ → ℝ → Conf ι ν) :
    Prop where
  pos : 0 < t
  len : 0 < ℓ
  orb : ∀ s ∈ Ico 0 ℓ, M.Through (Icc 0 t) (q s) (v s) (X s)
  start : ∀ s ∈ Ico 0 ℓ, M.UStrict (X s).1
  final : ∀ s ∈ Ico 0 ℓ, M.UStrict (q s t)
  fix : ∀ s ∈ Ico 0 ℓ, q s t = q 0 t
  der : ∀ s ∈ Ico 0 ℓ, HasDerivWithinAt X (ξ s) (Icc 0 ℓ) s
  memp : ∀ s ∈ Ico 0 ℓ, (ξ s).1 ∈ M.velSpace
  bound : ∀ s ∈ Ico 0 ℓ, M.massNorm (ξ s).1 ≤ m
  perp : ∀ s ∈ Ico 0 ℓ, M.massInner (ξ s).2.1 (X s).2.1 = 0

section Fan

variable [Nonempty ι] {t ℓ m : ℝ} {X ξ : ℝ → M.LState} {q v : ℝ → ℝ → Conf ι ν}

theorem Fan.orbit (h : Fan M t ℓ m X ξ q v) {s : ℝ} (hs : s ∈ Ico 0 ℓ) :
    M.OrbitOf (Icc 0 t) (q s) (v s) ((X s).1, (X s).2.1) :=
  ⟨(h.orb s hs).1, Prod.ext (h.orb s hs).2.1 (h.orb s hs).2.2⟩

theorem Fan.deriv_pair (h : Fan M t ℓ m X ξ q v) {s : ℝ} (hs : s ∈ Ico 0 ℓ) :
    HasDerivWithinAt (fun r => (((X r).1, (X r).2.1) : Conf ι ν × Conf ι ν))
      ((ξ s).1, (ξ s).2.1) (Icc 0 ℓ) s := by
  have h1 := h.der s hs
  exact h1.fst.prodMk (M.velSpace.subtypeL.hasFDerivAt.comp_hasDerivWithinAt s h1.snd)

theorem Fan.mem (h : Fan M t ℓ m X ξ q v) {s : ℝ} (hs : s ∈ Ico 0 ℓ) :
    (((X s).1, (X s).2.1) : Conf ι ν × Conf ι ν) ∈ M.regularTo t :=
  exit_regularTo h.pos (h.orbit hs) (h.start s hs) (h.final s hs)

theorem Fan.coord (h : Fan M t ℓ m X ξ q v) {s : ℝ} (hs : s ∈ Ico 0 ℓ) :
    fderiv ℝ (twoPoint M t) ((X s).1, (X s).2.1) ((ξ s).1, (ξ s).2.1) = ((ξ s).1, -(ξ s).1) := by
  obtain ⟨τ, h1, h2⟩ := exists_between hs.2
  have hsub : Icc 0 τ ⊆ Ico 0 ℓ := fun r hr => ⟨hr.1, hr.2.trans_lt h2⟩
  refine exit_foc_of_const (X := fun r => ((X r).1, (X r).2.1)) (Q := q 0 t) h.pos
    (hs.1.trans_lt h1) (fun r hr => ⟨h.mem (hsub hr), ?_⟩) ⟨hs.1, h1.le⟩
    ((h.deriv_pair hs).mono fun r hr => ⟨hr.1, hr.2.trans h2.le⟩)
  obtain ⟨-, -, -, h3⟩ := twoPoint_props (M := M) h.pos
  rw [(h3 _ (h.mem (hsub hr)) _ _ (h.orbit (hsub hr))).1, h.fix r (hsub hr)]

theorem Fan.focus (h : Fan M t ℓ m X ξ q v) {s : ℝ} (hs : s ∈ Ico 0 ℓ) :
    Focus M (q s) (v s) t (ξ s).1 (ξ s).2.1 := by
  obtain ⟨h1, h2, h3⟩ := h.orb s hs
  refine ⟨h.pos, h1, by rw [h2]; exact h.start s hs, h.final s hs, by rw [h3]; exact (X s).2.2,
    h.memp s hs, (ξ s).2.2, by rw [h3]; exact h.perp s hs, fun A hA => ?_⟩
  obtain ⟨-, -, -, h4⟩ := twoPoint_props (M := M) h.pos
  have h5 := (h4 _ (h.mem hs) _ _ (h.orbit hs)).2 A hA ((ξ s).1, (ξ s).2.1)
  rw [h.coord hs, Prod.mk.injEq] at h5
  have h6 := h5.2
  simp only at h6
  rw [eq_sub_iff_add_eq, neg_add_cancel] at h6
  exact h6.symm

/-- The positions of the orbits of the family at all times. -/
theorem Fan.near_zero (h : Fan M t ℓ m X ξ q v) {s : ℝ} (hs : s ∈ Ico 0 ℓ) :
    ∀ u ∈ Icc 0 t, M.massNorm (q s u - q 0 u) ≤ m * s := by
  have hsub : Icc 0 s ⊆ Ico 0 ℓ := fun r hr => ⟨hr.1, hr.2.trans_lt hs.2⟩
  exact exit_disp h.pos (X := fun r => ((X r).1, (X r).2.1)) (ξ := fun r => ((ξ r).1, (ξ r).2.1))
    hs.1 (fun r hr => h.mem (hsub hr))
    (fun r hr => (h.deriv_pair (hsub hr)).mono fun x hx => ⟨hx.1, hx.2.trans hs.2.le⟩)
    (fun r hr => h.coord (hsub hr)) (fun r hr => h.bound r (hsub hr)) fun r hr => h.orbit (hsub hr)

/-- The positions of the orbits of the family after a time at which all of them are free. -/
theorem Fan.near_from (h : Fan M t ℓ m X ξ q v) {τ₀ m' : ℝ} (h0 : 0 < τ₀) (ht : τ₀ < t)
    (hstr : ∀ s ∈ Ico 0 ℓ, M.UStrict (q s τ₀))
    (hm : ∀ s ∈ Ico 0 ℓ, ∀ A, M.IsTangent (q s) (v s) τ₀ A →
      M.massNorm (A ((ξ s).1, (ξ s).2.1)).1 ≤ m') {s : ℝ} (hs : s ∈ Ico 0 ℓ) :
    ∀ u ∈ Icc τ₀ t, M.massNorm (q s u - q 0 u) ≤ m' * s := by
  intro u hu
  rcases hs.1.eq_or_lt with rfl | hs0
  · simp [rate_massNorm_zero]
  have hsub : Icc 0 s ⊆ Ico 0 ℓ := fun r hr => ⟨hr.1, hr.2.trans_lt hs.2⟩
  have ht' : 0 < t - τ₀ := sub_pos.2 ht
  set Z : ℝ → Conf ι ν × Conf ι ν := fun r => (q r τ₀, v r τ₀) with hZ
  have horb : ∀ r ∈ Icc 0 s, M.OrbitOf (Icc 0 (t - τ₀)) (shift (q r) τ₀) (shift (v r) τ₀) (Z r) :=
    fun r hr => ⟨rate_shift (h.orb r (hsub hr)).1 h0.le (by linarith), by
      rw [stab_shift_zero, stab_shift_zero]⟩
  have hfin : ∀ r, shift (q r) τ₀ (t - τ₀) = q r t := fun r => by
    rw [shift, add_sub_cancel]
  have hmem : ∀ r ∈ Icc 0 s, Z r ∈ M.regularTo (t - τ₀) := fun r hr =>
    exit_regularTo ht' (horb r hr) (hstr r (hsub hr)) (by rw [hfin]; exact h.final r (hsub hr))
  have hder : ∀ r ∈ Icc 0 s, ∃ ζ, HasDerivWithinAt Z ζ (Icc 0 s) r ∧ M.massNorm ζ.1 ≤ m' := by
    intro r hr
    obtain ⟨h1, h2, h3⟩ := h.orb r (hsub hr)
    obtain ⟨A, F, hA, hF, -, hev⟩ := rate_state h1 (by rw [h2]; exact h.start r (hsub hr))
      ⟨h0, ht.le⟩ (hstr r (hsub hr))
    rw [h2, h3] at hF hev
    refine ⟨A ((ξ r).1, (ξ r).2.1), ?_, hm r (hsub hr) A hA⟩
    have h4 : HasDerivWithinAt (fun x => (((X x).1, (X x).2.1) : Conf ι ν × Conf ι ν))
        ((ξ r).1, (ξ r).2.1) (Icc 0 s) r :=
      (h.deriv_pair (hsub hr)).mono fun x hx => ⟨hx.1, hx.2.trans hs.2.le⟩
    have h5 : HasDerivWithinAt (fun x => F ((X x).1, (X x).2.1)) (A ((ξ r).1, (ξ r).2.1))
        (Icc 0 s) r := by
      have h6 := HasFDerivAt.comp_hasDerivWithinAt
        (f := fun x => (((X x).1, (X x).2.1) : Conf ι ν × Conf ι ν)) r hF h4
      exact h6
    refine h5.congr_of_eventuallyEq_of_mem ?_ hr
    filter_upwards [h4.continuousWithinAt.tendsto.eventually hev, self_mem_nhdsWithin] with x h6 h7
    exact h6 _ _ (h.orb x (hsub h7)).1 (h.orbit (hsub h7)).2
  choose! ζ hζ1 hζ2 using hder
  have hfoc : ∀ r ∈ Icc 0 s, fderiv ℝ (twoPoint M (t - τ₀)) (Z r) (ζ r) = ((ζ r).1, -(ζ r).1) := by
    intro r hr
    refine exit_foc_of_const (Q := q 0 t) ht' hs0 (fun x hx => ⟨hmem x hx, ?_⟩) hr (hζ1 r hr)
    obtain ⟨-, -, -, h3⟩ := twoPoint_props (M := M) ht'
    rw [(h3 _ (hmem x hx) _ _ (horb x hx)).1, hfin, h.fix x (hsub hx)]
  have h6 := exit_disp ht' (q := fun r => shift (q r) τ₀) (v := fun r => shift (v r) τ₀) hs0.le hmem
    hζ1 hfoc hζ2 horb (u - τ₀) ⟨by linarith [hu.1], by linarith [hu.2]⟩
  simp only [shift, add_sub_cancel] at h6
  exact h6

/-- The positions of the orbits of the family after the visits with a window. -/
theorem Fan.fine (h : Fan M t ℓ m X ξ q v) {κ θ L h' : ℝ} {m₀ : ℕ} (hθ : θ ∈ Ioo (0 : ℝ) 1)
    (hL : 0 < L) (hh' : 0 < h') (hm₀ : L ≤ m₀ * h') {S : Set ℕ}
    (hS : ∀ i ∈ S, 1 ≤ i → i * h' < t → ∀ s ∈ Ico 0 ℓ, M.UStrict (q s (i * h')))
    (hW : ∀ i ∈ S, 1 ≤ i → i * h' + L < t → ∀ s ∈ Ico 0 ℓ,
      M.WindowBound κ (θ ^ m₀) L (q s) (v s) (i * h')) (j : ℕ) {a : ℝ} (haj : j * h' ≤ a)
    (hat : a < t) {s : ℝ} (hs : s ∈ Ico 0 ℓ) :
    ∀ u ∈ Icc a t, M.massNorm (q s u - q 0 u) ≤ (θ ^ m₀)⁻¹ * θ ^ cnt S j * m * ℓ := by
  intro u hu
  have hθ0 := hθ.1
  have hm : 0 < θ ^ m₀ := by positivity
  have hm1 : θ ^ m₀ ≤ 1 := pow_le_one₀ hθ0.le hθ.2.le
  have hmm : 0 ≤ m := (rate_massNorm_nonneg _).trans (h.bound s hs)
  obtain ⟨i, hij, hi, hcnt⟩ := cnt_last S j
  rw [← hcnt]
  have hih : (i : ℝ) * h' ≤ a := by
    refine le_trans ?_ haj
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    gcongr
  rcases hi with rfl | ⟨hi, hiS⟩
  · have h1 := h.near_zero hs u ⟨by
      rw [Nat.cast_zero, zero_mul] at hih
      exact hih.trans hu.1, hu.2⟩
    refine h1.trans ?_
    rw [cnt_zero, pow_zero, mul_one, mul_assoc]
    calc m * s ≤ m * ℓ := by gcongr; exact hs.2.le
      _ ≤ (θ ^ m₀)⁻¹ * (m * ℓ) :=
        le_mul_of_one_le_left (mul_nonneg hmm h.len.le) ((one_le_inv₀ hm).2 hm1)
  · have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
    have hit : (i : ℝ) * h' < t := hih.trans_lt hat
    have h1 := h.near_from (m' := (θ ^ m₀)⁻¹ * θ ^ cnt S i * m) (by positivity) hit
      (hS i hiS hi hit) (fun r hr A hA => ?_) hs u ⟨hih.trans hu.1, hu.2⟩
    · refine h1.trans ?_
      have := hs.2.le
      gcongr
    · refine ((h.focus hr).contract' hθ hL hh' hm₀ (fun k hk hk1 hkt => hW k hk hk1 hkt r hr) i
        le_rfl hit hA).trans ?_
      have := h.bound r hr
      gcongr

/-- A bound for the positions passes to the orbit of the limit of the initial states. -/
theorem Fan.limit (h : Fan M t ℓ m X ξ q v) {x : M.LState} (hX : Tendsto X (𝓝[<] ℓ) (𝓝 x))
    (hx : M.UStrict x.1) {qp vp : ℝ → Conf ι ν} {t₁ : ℝ} (ht₁ : 0 < t₁) (ht₁t : t₁ ≤ t)
    (hp : M.Through (Icc 0 t₁) qp vp x) {u : ℝ} (hu : u ∈ Icc 0 t₁) {y : Conf ι ν} {b : ℝ}
    (hb : ∀ s ∈ Ico 0 ℓ, M.massNorm (q s u - y) ≤ b) : M.massNorm (qp u - y) ≤ b := by
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have h1 := hX.eventually (Rate.orbit_continuity hx ht₁ hp hε)
  obtain ⟨s, ⟨q', v', h2, h3⟩, h4⟩ := (h1.and (Ioo_mem_nhdsLT h.len)).exists
  have hs : s ∈ Ico 0 ℓ := ⟨h4.1.le, h4.2⟩
  have h5 := (coma_unique h2 (coma_through_mono (h.orb s hs) (Icc_subset_Icc_right ht₁t)) u hu).1
  have h6 := h3 u hu
  rw [h5, ← coma_massNorm_neg, neg_sub] at h6
  have h7 := coma_massNorm_sub_le (M := M) (qp u) (q s u) y
  linarith [hb s hs]

end Fan

/-! ### Orbits near a visit -/

/-- When an orbit visits a neighbourhood of a state with a window, all orbits whose positions stay near
have a window at the time of the visit. -/
theorem exit_near_visit {x₀ : M.LState} {R s₀ L κ θ₀ C t η τ : ℝ} (hs₀ : 0 < s₀) (hL : 0 < L)
    (hC : 0 < C) (hCn : ∀ x : Conf ι ν, ‖x‖ ≤ C * M.massNorm x)
    (hfree : ∀ x ∈ Metric.ball x₀ R, ∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1))
    (hwin : ∀ x ∈ Metric.ball x₀ R, ∀ q v, M.Through (Icc 0 L) q v x → M.WindowBound κ θ₀ L q v 0)
    {q v q' v' : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Icc 0 t) q v)
    (hreg' : M.IsURegularTrajectoryOn (Icc 0 t) q' v') (hV' : v' 0 ∈ M.velSpace)
    (hnear : ∀ u ∈ Icc 0 t, M.massNorm (q' u - q u) ≤ η) {g : Conf ι ν}
    (hg : g ∈ M.utranslations) (hτ : 0 < τ) (hτt : τ ≤ t) (hV : v τ ∈ M.velSpace)
    (hvis : ((q τ + g, ⟨v τ, hV⟩) : M.LState) ∈ Metric.ball x₀ (R / 2))
    (hη : C * η * (1 + 2 / min s₀ L) < R / 2) :
    M.UStrict (q' τ) ∧ (τ + L ≤ t → M.WindowBound κ θ₀ L q' v' τ) := by
  set s₁ := min s₀ L with hs₁
  have hs₁0 : 0 < s₁ := lt_min hs₀ hL
  have hη0 : 0 ≤ η := (rate_massNorm_nonneg _).trans (hnear τ ⟨hτ.le, hτt⟩)
  have hCη : 0 ≤ C * η := by positivity
  have hCη1 : C * η < R / 2 := by
    refine lt_of_le_of_lt (le_mul_of_one_le_right hCη ?_) hη
    have : 0 < 2 / s₁ := by positivity
    linarith
  have hback : ∀ x : Conf ι ν, M.UStrict (x + g) → M.UStrict x := fun x hx => by
    have := Tran.ustrict_translation (M.utranslations.neg_mem hg) hx
    rwa [add_neg_cancel_right] at this
  have key : ∀ y : Conf ι ν, M.massNorm (y - q τ) ≤ η → ∀ u ∈ Icc 0 s₀,
      M.UStrict (y + u • v τ) := by
    intro y hy u hu
    refine hback _ ?_
    rw [add_right_comm]
    refine hfree (y + g, ⟨v τ, hV⟩) ?_ u hu
    have h1 : dist ((y + g, ⟨v τ, hV⟩) : M.LState) (q τ + g, ⟨v τ, hV⟩) ≤ C * η := by
      rw [Prod.dist_eq]
      refine max_le ?_ (by simpa using hCη)
      simp only
      rw [dist_add_right, dist_eq_norm]
      exact (hCn _).trans (by gcongr)
    have h2 := Metric.mem_ball.1 hvis
    rw [Metric.mem_ball]
    linarith [dist_triangle ((y + g, ⟨v τ, hV⟩) : M.LState) (q τ + g, ⟨v τ, hV⟩) x₀]
  have h0 : M.UStrict (q' τ) := by
    have := key (q' τ) (hnear τ ⟨hτ.le, hτt⟩) 0 ⟨le_rfl, hs₀.le⟩
    rwa [zero_smul, add_zero] at this
  refine ⟨h0, fun hτL => ?_⟩
  have hs₁t : τ + s₁ ≤ t := by linarith [min_le_right s₀ L]
  have hs₁s : s₁ ≤ s₀ := min_le_left _ _
  have hself : M.massNorm (q τ - q τ) ≤ η := by
    rw [sub_self, rate_massNorm_zero]
    exact hη0
  have hq0 : M.UStrict (q τ) := by
    have := key (q τ) hself 0 ⟨le_rfl, hs₀.le⟩
    rwa [zero_smul, add_zero] at this
  have hfl := rate_flight hreg hτ.le hq0 (S := s₁)
    (fun u hu => key (q τ) hself u ⟨hu.1.le, hu.2.le.trans hs₁s⟩) hs₁t
  have hstr : ∀ u ∈ Icc 0 s₁, M.UStrict (q' (τ + u)) := by
    intro u hu
    have h1 := key (q' (τ + u) - u • v τ) ?_ u ⟨hu.1, hu.2.trans hs₁s⟩
    · rwa [sub_add_cancel] at h1
    · have h2 := hnear (τ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [hfl u hu] at h2
      rwa [show q' (τ + u) - u • v τ - q τ = q' (τ + u) - (q τ + u • v τ) by abel]
  have hregA := (regularOn_iff _ _ _).1 hreg'
  have hend := (comi_flight_end (q := q') (v := v') (a := τ) (b := τ + s₁) (by linarith)
    (fun u hu => hregA u ⟨by linarith [hu.1], by linarith [hu.2]⟩) (fun u hu => by
      have := hstr (u - τ) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [add_sub_cancel] at this
      exact comi_not_hit_of_strict this)).1
  rw [add_sub_cancel_left] at hend
  have hvel : M.massNorm (v' τ - v τ) ≤ 2 / s₁ * η := by
    refine comi_affine hs₁0 (hnear τ ⟨hτ.le, hτt⟩) ?_
    rw [← hend, ← hfl s₁ ⟨hs₁0.le, le_rfl⟩]
    exact hnear _ ⟨by linarith, hs₁t⟩
  have hV1 : v' τ ∈ M.velSpace := (comi_speed hτ (fun u hu => hregA u ⟨hu.1, hu.2.trans hτt⟩) hV'
    (comi_not_hit_of_strict h0)).1
  have hball : ((q' τ + g, ⟨v' τ, hV1⟩) : M.LState) ∈ Metric.ball x₀ R := by
    have h1 : dist ((q' τ + g, ⟨v' τ, hV1⟩) : M.LState) (q τ + g, ⟨v τ, hV⟩) ≤
        C * η * (1 + 2 / s₁) := by
      have h2 : 0 ≤ C * η * (2 / s₁) := by positivity
      rw [Prod.dist_eq, mul_add, mul_one]
      refine max_le ?_ ?_
      · simp only
        rw [dist_add_right, dist_eq_norm]
        have := (hCn (q' τ - q τ)).trans
          (mul_le_mul_of_nonneg_left (hnear τ ⟨hτ.le, hτt⟩) hC.le)
        linarith
      · rw [Subtype.dist_eq, dist_eq_norm]
        have := (hCn (v' τ - v τ)).trans (mul_le_mul_of_nonneg_left hvel hC.le)
        simp only
        calc _ ≤ C * (2 / s₁ * η) := this
          _ = C * η * (2 / s₁) := by ring
          _ ≤ _ := by linarith
    have h2 := Metric.mem_ball.1 hvis
    rw [Metric.mem_ball]
    linarith [dist_triangle ((q' τ + g, ⟨v' τ, hV1⟩) : M.LState) (q τ + g, ⟨v τ, hV⟩) x₀]
  refine exit_window_translate hg (hwin _ hball _ _ ⟨(regularOn_iff _ _ _).2 fun u hu => ?_, ?_, ?_⟩)
  · exact Tran.regularAt_translation hg
      (comi_regularAt_shift (hregA _ ⟨by linarith [hu.1], by linarith [hu.2]⟩))
  · simp
  · simp

/-! ### Removing the common drift and fixing the speed -/

variable (M) in
/-- The common part of a vector, as a linear map. -/
@[expose] noncomputable def nul : Conf ι ν →L[ℝ] Conf ι ν :=
  LinearMap.toContinuousLinearMap
    { toFun := noncShift M
      map_add' := fun V W => by
        have := noncShift_add_smul (M := M) 1 V W
        rwa [one_smul, one_smul] at this
      map_smul' := fun a V => by
        have h0 : noncShift M (0 : Conf ι ν) = 0 := noncShift_eq_zero M.velSpace.zero_mem
        have := noncShift_add_smul (M := M) a V 0
        rwa [add_zero, h0, add_zero] at this }

theorem nul_apply (V : Conf ι ν) : nul M V = noncShift M V := rfl

theorem nul_null (V : Conf ι ν) : NoncNull M (nul M V) := noncNull_shift V

theorem nul_nul (V : Conf ι ν) : nul M (nul M V) = nul M V := noncShift_shift V

theorem nul_of_mem {V : Conf ι ν} (h : V ∈ M.velSpace) : nul M V = 0 := noncShift_eq_zero h

theorem nul_perp {V : Conf ι ν} (h : V ∈ M.velSpace) (W : Conf ι ν) :
    M.massInner V (nul M W) = 0 := by
  have h1 : M.massInner V (nul M W) = ∑ s, (∑ i, M.mass i * V i s) *
      (if s ∈ M.box then 0 else (∑ j, M.mass j * W j s) / ∑ j, M.mass j) := by
    unfold massInner
    simp_rw [PiLp.inner_apply, nul_apply, noncShift_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => ?_
    simp only [RCLike.inner_apply, conj_trivial]
    ring
  rw [h1]
  refine Finset.sum_eq_zero fun s _ => ?_
  by_cases hs : s ∈ M.box
  · simp [hs]
  · rw [h s hs, zero_mul]

theorem nul_mem_utranslations (V : Conf ι ν) : nul M V ∈ M.utranslations := by
  refine ⟨fun s hs i => ⟨0, ?_⟩, fun s hs => ⟨(∑ j, M.mass j * V j s) / ∑ j, M.mass j, fun i =>
    ⟨0, ?_⟩⟩⟩
  · rw [nul_apply, noncShift_apply]
    simp [hs]
  · rw [nul_apply, noncShift_apply]
    simp [hs]

section Rest

variable [Nonempty ι]

theorem internal_eq (V : Conf ι ν) : (M.internal V : Conf ι ν) = V - nul M V := exit_internal V

variable (M) in
/-- The projection to the velocity space along the common drifts, as a linear map. -/
@[expose] noncomputable def inL : Conf ι ν →L[ℝ] M.velSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := M.internal
      map_add' := fun V W => Subtype.ext (by
        rw [Submodule.coe_add, internal_eq, internal_eq, internal_eq, map_add]
        abel)
      map_smul' := fun a V => Subtype.ext (by
        rw [RingHom.id_apply, Submodule.coe_smul, internal_eq, internal_eq, map_smul, smul_sub]) }

theorem inL_apply (V : Conf ι ν) : inL M V = M.internal V := rfl

theorem internal_of_mem {V : Conf ι ν} (h : V ∈ M.velSpace) : M.internal V = ⟨V, h⟩ :=
  Subtype.ext (by rw [internal_eq, nul_of_mem h, sub_zero])

theorem speed_eq (x : Conf ι ν × Conf ι ν) : M.speed x = M.massNorm (M.internal x.2 : Conf ι ν) :=
  rfl

/-- The orbit of a state, seen without the common drift and with another speed, with the same clock at
the time `t`. -/
theorem exit_rest_orbit {x : Conf ι ν × Conf ι ν} {t s₀ E G : ℝ} (hs₀ : 0 < s₀) (hst : s₀ ≤ t)
    (hx : x ∈ M.regularTo t) (hfree : ∀ u ∈ Icc (-s₀) s₀, M.UStrict (x.1 + u • x.2)) (hE : 0 < E)
    (hG : |G| ≤ s₀) (hEG : E * t + G = t) {b : Conf ι ν} (hbb : nul M b = b) :
    ∃ q' v' : ℝ → Conf ι ν,
      M.Through (Icc 0 t) q' v' (x.1 + G • (M.internal x.2 : Conf ι ν) - b, E • M.internal x.2) ∧
      M.UStrict (x.1 + G • (M.internal x.2 : Conf ι ν) - b) ∧ M.UStrict (q' t) ∧
      q' t = ((twoPoint M t x).2 + x.1) - nul M ((twoPoint M t x).2 + x.1) + nul M (x.1 - b) := by
  have ht : 0 < t := hs₀.trans_le hst
  have hb : NoncNull M b := hbb ▸ nul_null b
  obtain ⟨q, v, horb, hend⟩ := exit_orbit hx
  obtain ⟨-, -, -, h1⟩ := twoPoint_props (M := M) ht
  have h2 := (h1 x hx q v horb).1
  have hQ : (twoPoint M t x).2 + x.1 = q t := by
    rw [h2]
    simp
  set D := nul M x.2 with hD
  have hDn : NoncNull M D := nul_null _
  have hh : NoncNull M ((-G) • D + (-1 : ℝ) • b) :=
    noncNull_add (noncNull_smul _ hDn) (noncNull_smul _ hb)
  obtain ⟨q', v', h3, h4⟩ := exit_move (t' := t) hs₀ hst horb hfree hE hG hEG.le hh
    (noncNull_smul (-E) hDn)
  have h5 := (h4 t (by rw [hEG]; exact ht.le)).1
  rw [hEG] at h5
  have hpos : x.1 + G • x.2 + ((-G) • D + (-1 : ℝ) • b) =
      x.1 + G • (M.internal x.2 : Conf ι ν) - b := by
    rw [internal_eq]
    module
  have hvel : E • x.2 + (-E) • D = ((E • M.internal x.2 : M.velSpace) : Conf ι ν) := by
    rw [Submodule.coe_smul, internal_eq]
    module
  rw [hpos, hvel] at h3
  have hstart : M.UStrict (x.1 + G • (M.internal x.2 : Conf ι ν) - b) := by
    rw [← hpos]
    exact (nonc_ustrict_add _ hh).2 (hfree G (abs_le.1 hG))
  have hfin : M.UStrict (q' t) := by
    rw [h5]
    exact (nonc_ustrict_add _ (noncNull_add hh (noncNull_smul _ (noncNull_smul _ hDn)))).2 hend
  have hq0 := congrArg Prod.fst h3.2
  have hv0 := congrArg Prod.snd h3.2
  simp only at hq0 hv0
  refine ⟨q', v', ⟨h3.1, hq0, hv0⟩, hstart, hfin, ?_⟩
  have h6 := nul_of_mem (exit_orbit_mem ht h3.1 (by rw [hq0]; exact hstart) hfin
    (by rw [hv0]; exact (E • M.internal x.2).2))
  rw [map_sub, sub_eq_zero, hq0] at h6
  have h7 : nul M (q' t) = nul M (x.1 - b) := by
    rw [h6, map_sub, map_add, map_smul, nul_of_mem (M.internal x.2).2, smul_zero, add_zero, map_sub]
  have h8 : q' t - nul M (q' t) = q t - nul M (q t) := by
    rw [h5]
    simp only [map_add, map_smul, hbb, hD, nul_nul]
    abel
  rw [hQ, ← h7, ← h8]
  abel

/-- The way back: when the orbit without the drift is regular up to `t`, so is the original one. -/
theorem exit_rest_back {x : Conf ι ν × Conf ι ν} {t s₀ E G : ℝ} (hs₀ : 0 < s₀) (hst : s₀ ≤ t)
    (hfree : ∀ u ∈ Icc (-s₀) s₀, M.UStrict (x.1 + u • x.2)) (hE : 1 / 4 ≤ E) (hE' : E ≤ 4)
    (hG : |G| ≤ s₀ / 32) (hEG : E * t + G = t) {b : Conf ι ν} (hb : NoncNull M b)
    {q v : ℝ → Conf ι ν}
    (h : M.Through (Icc 0 t) q v
      (x.1 + G • (M.internal x.2 : Conf ι ν) - b, E • M.internal x.2)) (hend : M.UStrict (q t)) :
    x ∈ M.regularTo t := by
  have ht : 0 < t := hs₀.trans_le hst
  have hE0 : 0 < E := by linarith
  have hEi : E⁻¹ ≤ 4 := by
    rw [inv_le_comm₀ hE0 (by norm_num)]
    linarith
  obtain ⟨hG1, hG2⟩ := abs_le.1 hG
  have hDn : NoncNull M (nul M x.2) := nul_null _
  have horb : M.OrbitOf (Icc 0 t) q v (x.1 + G • (M.internal x.2 : Conf ι ν) - b,
      E • (M.internal x.2 : Conf ι ν)) := ⟨h.1, Prod.ext h.2.1 h.2.2⟩
  have hclk : E⁻¹ * t + -(E⁻¹ * G) = t := by
    have h0 : t - G = E * t := by linarith
    calc E⁻¹ * t + -(E⁻¹ * G) = E⁻¹ * (t - G) := by ring
      _ = t := by rw [h0, inv_mul_cancel_left₀ hE0.ne']
  -- the first flight
  have hfl : ∀ u ∈ Icc (-(s₀ / 8)) (s₀ / 8), M.UStrict (x.1 + G • (M.internal x.2 : Conf ι ν) - b +
      u • E • (M.internal x.2 : Conf ι ν)) := by
    intro u hu
    have h3 : x.1 + G • (M.internal x.2 : Conf ι ν) - b + u • E • (M.internal x.2 : Conf ι ν) =
        x.1 + (G + u * E) • x.2 + ((-(G + u * E)) • nul M x.2 + (-1 : ℝ) • b) := by
      rw [internal_eq]
      module
    rw [h3]
    refine (nonc_ustrict_add _ (noncNull_add (noncNull_smul _ hDn) (noncNull_smul _ hb))).2
      (hfree _ ⟨?_, ?_⟩)
    · nlinarith [hu.1, hu.2]
    · nlinarith [hu.1, hu.2]
  have hg : |(-(E⁻¹ * G))| ≤ s₀ / 8 := by
    rw [abs_neg, abs_mul, abs_of_pos (inv_pos.2 hE0)]
    calc E⁻¹ * |G| ≤ 4 * (s₀ / 32) := by gcongr
      _ = s₀ / 8 := by ring
  obtain ⟨q', v', h1, h2⟩ := exit_move (t' := t) (s₁ := s₀ / 8) (r := E⁻¹) (g := -(E⁻¹ * G))
    (by positivity) (by linarith) horb hfl (inv_pos.2 hE0) hg hclk.le hb hDn
  have h3 := (h2 t (by rw [hclk]; exact ht.le)).1
  rw [hclk] at h3
  have h5 : M.UStrict (q' t) := by
    rw [h3]
    exact (nonc_ustrict_add _ (noncNull_add hb (noncNull_smul _ hDn))).2 hend
  have h6 : (x.1 + G • (M.internal x.2 : Conf ι ν) - b +
      (-(E⁻¹ * G)) • E • (M.internal x.2 : Conf ι ν) + b,
      E⁻¹ • E • (M.internal x.2 : Conf ι ν) + nul M x.2) = x := by
    refine Prod.ext ?_ ?_
    · have h7 : -(E⁻¹ * G) * E = -G := by field_simp
      simp only
      rw [smul_smul, h7]
      module
    · simp only
      rw [smul_smul, inv_mul_cancel₀ hE0.ne', one_smul, internal_eq]
      abel
  rw [h6] at h1
  refine exit_regularTo ht h1 ?_ h5
  simpa using hfree 0 ⟨by linarith, hs₀.le⟩

/-- The derivative of the mass norm along a curve. -/
theorem exit_norm_deriv {V : ℝ → Conf ι ν} {V' : Conf ι ν} {J : Set ℝ} {s n : ℝ}
    (hV : HasDerivWithinAt V V' J s) (hn : M.massNorm (V s) = n) (hn0 : 0 < n) :
    HasDerivWithinAt (fun r => M.massNorm (V r)) (M.massInner (V s) V' / n) J s := by
  have h1 : ∀ i, HasDerivWithinAt (fun r => V r i) (V' i) J s := hasDerivWithinAt_pi.1 hV
  have h2 : HasDerivWithinAt (fun r => M.massInner (V r) (V r)) (2 * M.massInner (V s) V') J s := by
    have h3 := HasDerivWithinAt.fun_sum (u := Finset.univ)
      fun i _ => ((h1 i).inner ℝ (h1 i)).const_mul (M.mass i)
    refine h3.congr_deriv ?_
    unfold massInner
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_comm (V s i) (V' i)]
    ring
  have h4 : M.massInner (V s) (V s) = n ^ 2 := by rw [← rate_massNorm_sq, hn]
  have h5 := h2.sqrt (by rw [h4]; positivity)
  rw [h4, Real.sqrt_sq hn0.le, mul_div_mul_left _ _ two_ne_zero] at h5
  exact h5

/-- The derivatives of the speed factor and of the shift of the clock along a curve of states with a
fixed final position. -/
theorem exit_rest_deriv {t σ : ℝ} (ht : 0 < t) (hσ : 0 < σ) {c : ℝ → Conf ι ν × Conf ι ν}
    {J : Set ℝ} {s : ℝ} {ζ : Conf ι ν × Conf ι ν} (hc : HasDerivWithinAt c ζ J s) {n : ℝ}
    (hn : M.massNorm (M.internal (c s).2 : Conf ι ν) = n) (hn0 : 0 < n)
    (hpair : M.massInner ζ.1 (M.internal (c s).2 : Conf ι ν) +
      t * M.massInner ζ.2 (M.internal (c s).2 : Conf ι ν) = 0) :
    ∃ G' : ℝ, |G'| ≤ σ * M.massNorm ζ.1 / n ^ 2 ∧
      HasDerivWithinAt (fun r => t * (1 - σ / M.massNorm (M.internal (c r).2 : Conf ι ν))) G' J s ∧
      HasDerivWithinAt (fun r => σ / M.massNorm (M.internal (c r).2 : Conf ι ν)) (-(G' / t)) J s ∧
      M.massInner (((-(G' / t)) • M.internal (c s).2 + (σ / n) • M.internal ζ.2 : M.velSpace) :
        Conf ι ν) (M.internal (c s).2 : Conf ι ν) = 0 := by
  have h1 : HasDerivWithinAt (fun r => (M.internal (c r).2 : Conf ι ν)) (M.internal ζ.2 : Conf ι ν)
      J s := by
    have h0 := (inL M).hasFDerivAt.comp_hasDerivWithinAt s hc.snd
    exact M.velSpace.subtypeL.hasFDerivAt.comp_hasDerivWithinAt s h0
  have h5 := exit_norm_deriv h1 hn hn0
  generalize hV : M.internal (c s).2 = V at *
  have h4 : M.massInner (V : Conf ι ν) (M.internal ζ.2 : Conf ι ν) =
      M.massInner ζ.2 (V : Conf ι ν) := by
    rw [internal_eq ζ.2, mInner_sub_right, nul_perp V.2, sub_zero, mInner_comm]
  rw [h4] at h5
  set β := M.massInner ζ.2 (V : Conf ι ν) with hβ
  have h6 : HasDerivWithinAt (fun r => σ / M.massNorm (M.internal (c r).2 : Conf ι ν))
      (-(σ * β / n ^ 3)) J s := by
    have h7 := (hasDerivWithinAt_const s J σ).fun_div h5 (by rw [hV, hn]; exact hn0.ne')
    refine h7.congr_deriv ?_
    rw [hV, hn]
    field_simp
    ring
  refine ⟨t * (σ * β / n ^ 3), ?_, ?_, ?_, ?_⟩
  · have h7 : t * β = -M.massInner ζ.1 (V : Conf ι ν) := by linarith
    have h8 : |M.massInner ζ.1 (V : Conf ι ν)| ≤ M.massNorm ζ.1 * n := by
      rw [rate_mInner_eq, rate_massNorm_eq, ← hn, rate_massNorm_eq]
      exact abs_real_inner_le_norm _ _
    have h9 : t * (σ * β / n ^ 3) = -(σ * M.massInner ζ.1 (V : Conf ι ν) / n ^ 3) := by
      rw [show t * (σ * β / n ^ 3) = σ * (t * β) / n ^ 3 by ring, h7]
      ring
    rw [h9, abs_neg, abs_div, abs_mul, abs_of_pos hσ, abs_of_pos (by positivity : 0 < n ^ 3),
      div_le_div_iff₀ (by positivity) (by positivity)]
    calc σ * |M.massInner ζ.1 (V : Conf ι ν)| * n ^ 2 ≤ σ * (M.massNorm ζ.1 * n) * n ^ 2 := by gcongr
      _ = σ * M.massNorm ζ.1 * n ^ 3 := by ring
  · have h7 := (h6.const_sub 1).const_mul t
    rw [neg_neg] at h7
    exact h7
  · refine h6.congr_deriv ?_
    field_simp
  · rw [Submodule.coe_add, Submodule.coe_smul, Submodule.coe_smul, mInner_add_left,
      mInner_smul_left, mInner_smul_left, mInner_comm (M.internal ζ.2 : Conf ι ν), h4,
      ← rate_massNorm_sq, hn]
    field_simp
    ring

end Rest

/-! ### The family of orbits along a lift that ends too early -/

theorem exit_free_start {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1) :
    ∃ s₀ ∈ Ioc (0 : ℝ) 1, ∀ᶠ x in 𝓝 x₀, ∀ u ∈ Icc (-s₀) s₀, M.UStrict (x.1 + u • x.2) := by
  obtain ⟨s₁, hs₁, -, h1⟩ := rate_free_start (V₀ := x₀.2) hx
  obtain ⟨s₂, hs₂, -, h2⟩ := rate_free_start (V₀ := -x₀.2) hx
  have h3 : Tendsto (fun x : Conf ι ν × Conf ι ν => (x.1, -x.2)) (𝓝 x₀) (𝓝 (x₀.1, -x₀.2)) :=
    (by fun_prop : Continuous fun x : Conf ι ν × Conf ι ν => (x.1, -x.2)).tendsto x₀
  refine ⟨min (min s₁ s₂) 1, ⟨by positivity, min_le_right _ _⟩, ?_⟩
  filter_upwards [h1, h3.eventually h2] with x h4 h5 u hu
  have h6 : min (min s₁ s₂) 1 ≤ s₁ := (min_le_left _ _).trans (min_le_left _ _)
  have h7 : min (min s₁ s₂) 1 ≤ s₂ := (min_le_left _ _).trans (min_le_right _ _)
  rcases le_total 0 u with h | h
  · exact h4 u ⟨h, hu.2.trans h6⟩
  · have h8 := h5 (-u) ⟨by linarith, by linarith [hu.1]⟩
    rwa [neg_smul_neg] at h8

/-- Tangent vectors with a given spatial part that fix the final position are bounded. -/
theorem exit_focus_bound [Nonempty ι] {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1)
    {p : Conf ι ν} (hp : p ≠ 0) :
    ∃ ρ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ t ≥ (1 : ℝ), ∀ x ∈ Metric.ball x₀ ρ, x ∈ M.regularTo t →
      ∀ ξ : Conf ι ν × Conf ι ν, fderiv ℝ (twoPoint M t) x ξ = (p, -p) →
        M.massNorm ξ.2 ≤ r⁻¹ := by
  let φ : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((M.massForm (-p)).comp (LinearMap.fst ℝ _ _) + (M.massForm p).comp (LinearMap.snd ℝ _ _))
  have hφ : ∀ ξ, φ ξ = M.massInner (-p) ξ.1 + M.massInner p ξ.2 := fun ξ => by
    change M.massForm (-p) ξ.1 + M.massForm p ξ.2 = _
    rw [massForm_apply, massForm_apply]
  obtain ⟨ρ, hρ, r, hr, h⟩ := focusing_rate (M := M) (φ := φ) hx φ.contDiff.contDiffAt
    (z := -p) (w := p) (fun ξ => by rw [φ.fderiv, hφ]) (by
      rw [stab_neg_left]
      linarith [mInner_self_pos (M := M) hp])
  exact ⟨ρ, hρ, r, hr, fun t ht x hx' hxt ξ hξ => (h t ht x hx' hxt ξ hξ).2⟩

/-- The component along the velocity of a tangent vector that fixes the final position. -/
theorem exit_focus_pair [Nonempty ι] {x : Conf ι ν × Conf ι ν} {t : ℝ} (hx : x ∈ M.regularTo t)
    {p : Conf ι ν} {ξ : Conf ι ν × Conf ι ν} (h : fderiv ℝ (twoPoint M t) x ξ = (p, -p)) :
    ξ.1 = p ∧ M.massInner ξ.1 (M.internal x.2 : Conf ι ν) +
      t * M.massInner ξ.2 (M.internal x.2 : Conf ι ν) = 0 := by
  obtain ⟨h0, s, l, hF, rfl⟩ := hx
  obtain ⟨L, hL, hL'⟩ := Twop.hasFDerivAt_twoPoint h0 hF
  rw [hL.fderiv, hL', Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  refine ⟨h1, ?_⟩
  have h3 : (tangentMap x.1 x.2 s l (ξ.1, ξ.2)).1 = 0 := by
    have : (tangentMap x.1 x.2 s l ξ).1 = 0 := by
      rw [sub_eq_iff_eq_add] at h2
      rw [h2, h1, neg_add_cancel]
    exact this
  have hN : NoncNull M ((-1 : ℝ) • nul M x.2) := noncNull_smul _ (nul_null _)
  have h4 := exit_pair l x.1 x.2 s hF _ hN ξ.1 ξ.2
  rw [h3, mInner_zero_left] at h4
  rw [internal_eq, sub_eq_add_neg, ← neg_one_smul ℝ (nul M x.2)]
  exact h4.symm

theorem internal_norm_le [Nonempty ι] (w : Conf ι ν) :
    M.massNorm (M.internal w : Conf ι ν) ≤ M.massNorm w := by
  have h1 : M.massInner (M.internal w : Conf ι ν) (M.internal w : Conf ι ν) =
      M.massInner (M.internal w : Conf ι ν) w := by
    nth_rewrite 2 [internal_eq w]
    rw [mInner_sub_right, nul_perp (M.internal w).2, sub_zero]
  have h2 := rate_mInner_le (M := M) (M.internal w : Conf ι ν) w
  rw [← h1, ← rate_massNorm_sq, sq] at h2
  rcases (rate_massNorm_nonneg (M := M) (M.internal w : Conf ι ν)).eq_or_lt with h | h
  · rw [← h]
    exact rate_massNorm_nonneg _
  · exact le_of_mul_le_mul_left h2 h

set_option maxHeartbeats 1000000 in
/-- The lift of a segment that ends too early gives a family of orbits without a common drift, with a
constant speed and a common final position, whose limit has no regular orbit up to the horizon. -/
theorem exit_exists_fan [Nonempty ι] {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1)
    (hE : M.speed x₀ = 1) {p : Conf ι ν} (hp : p ≠ 0) :
    ∃ m > (0 : ℝ), ∀ R > (0 : ℝ), ∃ ρ > (0 : ℝ), ∀ t ≥ (1 : ℝ), ∀ y ∈ Metric.ball x₀ ρ,
      y ∈ M.regularTo t → ∀ ε ∈ Ioo 0 ρ,
        (¬ ∃ z, LiftsTo (twoPoint M t) (M.regularTo t) (p, -p) y z ε) →
        ∃ ℓ ∈ Ioc 0 ε, ∃ X ξ q v, Fan M t ℓ m X ξ q v ∧ X 0 = M.restState y ∧
          (∀ s ∈ Icc 0 ℓ, X s ∈ Metric.ball (M.restState x₀) R) ∧
          Tendsto X (𝓝[<] ℓ) (𝓝 (X ℓ)) ∧ ¬ ∃ q' v', M.Through (Icc 0 t) q' v' (X ℓ) := by
  obtain ⟨s₀, ⟨hs₀, hs₀1⟩, hfree⟩ := exit_free_start hx
  obtain ⟨ρ₁, hρ₁, r, hr, hbound⟩ := exit_focus_bound hx hp
  obtain ⟨C, hC, hCn⟩ := coma_norm_le M
  have hncont : Continuous fun x : Conf ι ν × Conf ι ν => M.massNorm (M.internal x.2 : Conf ι ν) :=
    rate_continuous_massNorm.comp (continuous_subtype_val.comp ((inL M).continuous.comp
      continuous_snd))
  have hspeed : ∀ᶠ x in 𝓝 x₀, M.massNorm (M.internal x.2 : Conf ι ν) ∈ Ioo (1 / 2 : ℝ) 2 := by
    refine hncont.continuousAt.eventually (isOpen_Ioo.mem_nhds ?_)
    change M.speed x₀ ∈ _
    rw [hE]
    norm_num
  obtain ⟨ρ₂, hρ₂, hball⟩ := Metric.eventually_nhds_iff_ball.1 (hfree.and hspeed)
  set π : ℝ := M.massNorm p with hπ
  have hπ0 : 0 ≤ π := rate_massNorm_nonneg _
  set K : ℝ := C * π + C * r⁻¹ with hK
  have hK0 : 0 ≤ K := by positivity
  refine ⟨π + 8 * π * r⁻¹ + 16 * π + 1, by positivity, fun R hR => ?_⟩
  -- the states of the family as a continuous function
  set Φ : (Conf ι ν × Conf ι ν) × ℝ × ℝ × Conf ι ν → M.LState := fun w =>
    (w.1.1 + w.2.1 • (M.internal w.1.2 : Conf ι ν) - w.2.2.2, w.2.2.1 • M.internal w.1.2) with hΦ
  have hΦc : Continuous Φ := by
    have h1 : Continuous fun w : (Conf ι ν × Conf ι ν) × ℝ × ℝ × Conf ι ν => M.internal w.1.2 :=
      (inL M).continuous.comp (by fun_prop)
    exact ((by fun_prop : Continuous fun w : (Conf ι ν × Conf ι ν) × ℝ × ℝ × Conf ι ν =>
      w.1.1).add ((by fun_prop : Continuous fun w : (Conf ι ν × Conf ι ν) × ℝ × ℝ × Conf ι ν =>
      w.2.1).smul (continuous_subtype_val.comp h1)) |>.sub (by fun_prop)).prodMk
      ((by fun_prop : Continuous fun w : (Conf ι ν × Conf ι ν) × ℝ × ℝ × Conf ι ν =>
      w.2.2.1).smul h1)
  have hΦ0 : Φ (x₀, 0, 1, 0) = M.restState x₀ := by
    simp [hΦ, restState]
  obtain ⟨ρ₃, hρ₃, hΦball⟩ := Metric.continuousAt_iff.1 hΦc.continuousAt R hR
  rw [hΦ0] at hΦball
  set a : Conf ι ν := nul M p with ha
  set δ₀ : ℝ := min (min ρ₁ ρ₂) ρ₃ with hδ₀
  have hδ₀0 : 0 < δ₀ := by positivity
  set δ : ℝ := min δ₀ (s₀ / 32) with hδ
  have hδ0 : 0 < δ := by positivity
  set T : ℝ := K + 3 + 8 * π + ‖a‖ with hT
  have hT0 : 0 < T := by positivity
  set ρ : ℝ := min 1 (δ / T) with hρ
  have hρ0 : 0 < ρ := by positivity
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hTρ : (K + 3 + 8 * π + ‖a‖) * ρ ≤ δ := by
    have h1 : ρ ≤ δ / T := min_le_right _ _
    rw [le_div_iff₀ hT0] at h1
    linarith
  have hδδ₀ : δ ≤ δ₀ := min_le_left _ _
  have hδs : δ ≤ s₀ / 32 := min_le_right _ _
  have hδ3 : δ₀ ≤ ρ₃ := min_le_right _ _
  have hKρ : 0 ≤ K * ρ := by positivity
  have hπρ : 0 ≤ 8 * π * ρ := by positivity
  have haρ : 0 ≤ ‖a‖ * ρ := by positivity
  refine ⟨ρ, hρ0, fun t ht y hy hyt ε hε hno => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hst : s₀ ≤ t := hs₀1.trans ht
  obtain ⟨hopen, hsmooth, hjac, -⟩ := twoPoint_props (M := M) ht0
  have hdet : ∀ x ∈ M.regularTo t, (fderiv ℝ (twoPoint M t) x).det ≠ 0 := fun z hz h0 => by
    have := hjac z hz
    rw [h0, abs_zero] at this
    exact this.1.ne this.2
  have hsub₁ : ∀ x ∈ Metric.ball x₀ δ₀, x ∈ Metric.ball x₀ ρ₁ := fun x hx' =>
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_left _ _)) hx'
  have hsub₂ : ∀ x ∈ Metric.ball x₀ δ₀, x ∈ Metric.ball x₀ ρ₂ := fun x hx' =>
    Metric.ball_subset_ball ((min_le_left _ _).trans (min_le_right _ _)) hx'
  obtain ⟨ℓ, hℓ, c, hc0, hcc, hc, hcball, hcℓ⟩ := exit_lift_end (x₀ := x₀) (ρ₀ := δ₀) (K := K)
    hopen hsmooth hdet hε.1 hK0 hyt (by
      have h1 := Metric.mem_ball.1 hy
      have h2 : (K + 1) * ε ≤ (K + 1) * ρ := by
        have := hε.2.le
        gcongr
      nlinarith) (fun x hx' hxt ξ hξ => by
      have h1 := hbound t ht x (hsub₁ x hx') hxt ξ hξ
      have h2 := (exit_focus_pair hxt hξ).1
      rw [Prod.norm_def]
      refine max_le ?_ ?_
      · rw [h2]
        have h3 : 0 ≤ C * r⁻¹ := by positivity
        linarith [hCn p]
      · have h3 : ‖ξ.2‖ ≤ C * r⁻¹ := (hCn ξ.2).trans (by gcongr)
        have h4 : 0 ≤ C * π := by positivity
        linarith) hno
  have hℓ0 : 0 < ℓ := hℓ.1
  have hℓρ : ℓ < ρ := hℓ.2.trans_lt hε.2
  -- the speed and the change of the clock
  set n : ℝ → ℝ := fun s => M.massNorm (M.internal (c s).2 : Conf ι ν) with hn
  have hnI : ∀ s ∈ Icc 0 ℓ, n s ∈ Ioo (1 / 2 : ℝ) 2 := fun s hs =>
    (hball _ (hsub₂ _ (hcball s hs))).2
  have hcfree : ∀ s ∈ Icc 0 ℓ, ∀ u ∈ Icc (-s₀) s₀, M.UStrict ((c s).1 + u • (c s).2) :=
    fun s hs => (hball _ (hsub₂ _ (hcball s hs))).1
  have h0ℓ : (0 : ℝ) ∈ Icc 0 ℓ := ⟨le_rfl, hℓ0.le⟩
  have hℓℓ : ℓ ∈ Icc 0 ℓ := ⟨hℓ0.le, le_rfl⟩
  set σ : ℝ := n 0 with hσ
  have hσI : σ ∈ Ioo (1 / 2 : ℝ) 2 := hnI 0 h0ℓ
  have hσ0 : 0 < σ := by linarith [hσI.1]
  set E : ℝ → ℝ := fun s => σ / n s with hEdef
  set G : ℝ → ℝ := fun s => t * (1 - σ / n s) with hGdef
  have hEG : ∀ s, E s * t + G s = t := fun s => by simp only [hEdef, hGdef]; ring
  have hEI : ∀ s ∈ Icc 0 ℓ, 1 / 4 ≤ E s ∧ E s ≤ 4 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hnI s hs
    have h3 : 0 < n s := by linarith
    simp only [hEdef]
    rw [le_div_iff₀ h3, div_le_iff₀ h3]
    constructor <;> linarith [hσI.1, hσI.2]
  have hsub : ∀ s ∈ Ico 0 ℓ, s ∈ Icc 0 ℓ := fun s hs => ⟨hs.1, hs.2.le⟩
  choose! ζ hζ1 hζ2 using fun s hs => (hc s hs).2.2
  have hζp : ∀ s ∈ Ico 0 ℓ, (ζ s).1 = p := fun s hs =>
    (exit_focus_pair (hc s hs).1 (hζ1 s hs)).1
  have hder : ∀ s ∈ Ico 0 ℓ, ∃ G' : ℝ, |G'| ≤ 8 * π ∧
      HasDerivWithinAt G G' (Icc 0 ℓ) s ∧ HasDerivWithinAt E (-(G' / t)) (Icc 0 ℓ) s ∧
      M.massInner (((-(G' / t)) • M.internal (c s).2 + E s • M.internal (ζ s).2 : M.velSpace) :
        Conf ι ν) (M.internal (c s).2 : Conf ι ν) = 0 := by
    intro s hs
    obtain ⟨h1, h2⟩ := hnI s (hsub s hs)
    have h3 : 0 < n s := by linarith
    obtain ⟨G', h4, h5, h6, h7⟩ := exit_rest_deriv ht0 hσ0 (hζ2 s hs) (n := n s) rfl h3
      (exit_focus_pair (hc s hs).1 (hζ1 s hs)).2
    refine ⟨G', h4.trans ?_, h5, h6, h7⟩
    rw [hζp s hs, div_le_iff₀ (by positivity)]
    have h8 : (1 / 4 : ℝ) ≤ n s ^ 2 := by nlinarith
    calc σ * π ≤ 2 * π := by gcongr; exact hσI.2.le
      _ = 8 * π * (1 / 4) := by ring
      _ ≤ 8 * π * n s ^ 2 := by gcongr
  choose! G' hG'1 hG'2 hG'3 hG'4 using hder
  have hnc : ContinuousOn n (Icc 0 ℓ) := hncont.comp_continuousOn hcc
  have hnne : ∀ s ∈ Icc 0 ℓ, n s ≠ 0 := fun s hs => by linarith [(hnI s hs).1]
  have hEc : ContinuousOn E (Icc 0 ℓ) := continuousOn_const.div hnc hnne
  have hGc : ContinuousOn G (Icc 0 ℓ) := continuousOn_const.mul (continuousOn_const.sub hEc)
  have hE0 : E 0 = 1 := div_self hσ0.ne'
  have hG0 : G 0 = 0 := by
    simp only [hGdef]
    rw [show σ / n 0 = 1 from hE0, sub_self, mul_zero]
  have hGb : ∀ s ∈ Icc 0 ℓ, |G s| ≤ 8 * π * s := by
    intro s hs
    refine image_norm_le_of_norm_deriv_right_le_deriv_boundary (f := G) (f' := G') (a := 0) (b := ℓ)
      hGc (fun x hx' => (hG'2 x hx').mono_of_mem_nhdsWithin ?_) (B := fun s => 8 * π * s)
      (B' := fun _ => 8 * π) (by simp [hG0]) (fun x => ?_) (fun x hx' => hG'1 x hx') hs
    · filter_upwards [self_mem_nhdsWithin, nhdsWithin_le_nhds (Iio_mem_nhds hx'.2)] with z h5 h6
        using ⟨hx'.1.trans h5, h6.le⟩
    · simpa using (hasDerivAt_id x).const_mul (8 * π)
  have hGρ : ∀ s ∈ Icc 0 ℓ, |G s| ≤ 8 * π * ρ := fun s hs =>
    (hGb s hs).trans (by have := hs.2.trans hℓρ.le; gcongr)
  -- the family
  have hba : ∀ s : ℝ, nul M (s • a) = s • a := fun s => by rw [map_smul, ha, nul_nul]
  set X : ℝ → M.LState := fun s =>
    ((c s).1 + G s • (M.internal (c s).2 : Conf ι ν) - s • a, E s • M.internal (c s).2) with hX
  have horb : ∀ s ∈ Ico 0 ℓ, ∃ q' v' : ℝ → Conf ι ν, M.Through (Icc 0 t) q' v' (X s) ∧
      M.UStrict (X s).1 ∧ M.UStrict (q' t) ∧
      q' t = ((twoPoint M t y).2 + y.1) - nul M ((twoPoint M t y).2 + y.1) + nul M y.1 := by
    intro s hs
    have hsI := hsub s hs
    obtain ⟨q', v', h1, h2, h3, h4⟩ := exit_rest_orbit (E := E s) (G := G s) (b := s • a) hs₀ hst
      (hc s hs).1 (hcfree s hsI) (by linarith [(hEI s hsI).1])
      ((hGρ s hsI).trans (by nlinarith)) (hEG s) (hba s)
    refine ⟨q', v', h1, h2, h3, h4.trans ?_⟩
    have h5 := (hc s hs).2.1
    have h6 : (c s).1 = y.1 + s • p := congrArg Prod.fst h5
    have h7 : (twoPoint M t (c s)).2 = (twoPoint M t y).2 + s • -p := congrArg Prod.snd h5
    have h8 : (twoPoint M t (c s)).2 + (c s).1 = (twoPoint M t y).2 + y.1 := by
      rw [h6, h7]
      module
    rw [h8, h6]
    congr 1
    rw [map_sub, map_add, map_smul, hba, ha]
    abel
  choose! q v hq1 hq2 hq3 hq4 using horb
  set ξ : ℝ → M.LState := fun s =>
    ((M.internal p : Conf ι ν) + (G s • (M.internal (ζ s).2 : Conf ι ν) +
      G' s • (M.internal (c s).2 : Conf ι ν)),
      E s • M.internal (ζ s).2 + (-(G' s / t)) • M.internal (c s).2) with hξ
  have hXder : ∀ s ∈ Ico 0 ℓ, HasDerivWithinAt X (ξ s) (Icc 0 ℓ) s := by
    intro s hs
    have h1 : HasDerivWithinAt (fun r => M.internal (c r).2) (M.internal (ζ s).2) (Icc 0 ℓ) s :=
      (inL M).hasFDerivAt.comp_hasDerivWithinAt s (hζ2 s hs).snd
    have h2 : HasDerivWithinAt (fun r => (M.internal (c r).2 : Conf ι ν))
        (M.internal (ζ s).2 : Conf ι ν) (Icc 0 ℓ) s :=
      M.velSpace.subtypeL.hasFDerivAt.comp_hasDerivWithinAt s h1
    have h3 : HasDerivWithinAt (fun r : ℝ => r • a) ((1 : ℝ) • a) (Icc 0 ℓ) s :=
      (hasDerivWithinAt_id s _).smul_const a
    have h0 : HasDerivWithinAt (fun r => (c r).1) (ζ s).1 (Icc 0 ℓ) s := (hζ2 s hs).fst
    have h4 : HasDerivWithinAt (fun r => (c r).1 + G r • (M.internal (c r).2 : Conf ι ν) - r • a)
        ((ζ s).1 + (G s • (M.internal (ζ s).2 : Conf ι ν) +
          G' s • (M.internal (c s).2 : Conf ι ν)) - (1 : ℝ) • a) (Icc 0 ℓ) s :=
      (h0.fun_add ((hG'2 s hs).fun_smul h2)).fun_sub h3
    have h5 : HasDerivWithinAt (fun r => E r • M.internal (c r).2)
        (E s • M.internal (ζ s).2 + (-(G' s / t)) • M.internal (c s).2) (Icc 0 ℓ) s :=
      (hG'3 s hs).fun_smul h1
    refine (HasDerivWithinAt.prodMk h4 h5).congr_deriv ?_
    refine Prod.ext ?_ rfl
    simp only [hξ]
    rw [hζp s hs, internal_eq p, one_smul]
    abel
  have hfan : Fan M t ℓ (π + 8 * π * r⁻¹ + 16 * π + 1) X ξ q v := by
    refine ⟨ht0, hℓ0, hq1, hq2, hq3, fun s hs => ?_, hXder, fun s hs => ?_, fun s hs => ?_,
      fun s hs => ?_⟩
    · rw [hq4 s hs, hq4 0 ⟨le_rfl, hℓ0⟩]
    · exact M.velSpace.add_mem (M.internal p).2 (M.velSpace.add_mem
        (M.velSpace.smul_mem _ (M.internal _).2) (M.velSpace.smul_mem _ (M.internal _).2))
    · have hsI := hsub s hs
      have h1 := hbound t ht _ (hsub₁ _ (hcball s hsI)) (hc s hs).1 _ (hζ1 s hs)
      have h2 : M.massNorm (G s • (M.internal (ζ s).2 : Conf ι ν)) ≤ 8 * π * r⁻¹ := by
        rw [rate_massNorm_smul]
        refine mul_le_mul ((hGρ s hsI).trans ?_) ((internal_norm_le _).trans h1)
          (rate_massNorm_nonneg _) (by positivity)
        exact mul_le_of_le_one_right (by positivity) hρ1
      have h3 : M.massNorm (G' s • (M.internal (c s).2 : Conf ι ν)) ≤ 8 * π * 2 := by
        rw [rate_massNorm_smul]
        exact mul_le_mul (hG'1 s hs) (hnI s hsI).2.le (rate_massNorm_nonneg _) (by positivity)
      have h4 := rate_massNorm_add_le (M := M) (M.internal p : Conf ι ν)
        (G s • (M.internal (ζ s).2 : Conf ι ν) + G' s • (M.internal (c s).2 : Conf ι ν))
      have h5 := rate_massNorm_add_le (M := M) (G s • (M.internal (ζ s).2 : Conf ι ν))
        (G' s • (M.internal (c s).2 : Conf ι ν))
      have h6 := internal_norm_le (M := M) p
      simp only [hξ]
      linarith
    · have h1 := hG'4 s hs
      rw [add_comm] at h1
      have h2 : ((X s).2 : Conf ι ν) = E s • (M.internal (c s).2 : Conf ι ν) := rfl
      rw [h2, mInner_smul_right]
      simp only [hξ]
      rw [h1, mul_zero]
  have hXball : ∀ s ∈ Icc 0 ℓ, X s ∈ Metric.ball (M.restState x₀) R := by
    intro s hs
    have h1 : X s = Φ (c s, G s, E s, s • a) := rfl
    rw [h1, Metric.mem_ball]
    apply hΦball
    have h2 : |G s| < ρ₃ := (hGρ s hs).trans_lt (by nlinarith)
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq]
    refine max_lt ((Metric.mem_ball.1 (hcball s hs)).trans_le hδ3) (max_lt ?_ (max_lt ?_ ?_))
    · simp only
      rw [Real.dist_eq, sub_zero]
      exact h2
    · simp only
      rw [Real.dist_eq]
      have h3 : G s = t * (1 - E s) := rfl
      have h4 : |E s - 1| ≤ |G s| := by
        rw [h3, abs_mul, abs_of_pos ht0, abs_sub_comm]
        exact le_mul_of_one_le_left (abs_nonneg _) ht
      exact h4.trans_lt h2
    · simp only
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hs.1]
      have h3 : s * ‖a‖ ≤ ρ * ‖a‖ := by
        have := hs.2.trans hℓρ.le
        gcongr
      nlinarith
  have hXc : ContinuousOn X (Icc 0 ℓ) := by
    have h1 : ContinuousOn (fun s => (c s, G s, E s, s • a)) (Icc 0 ℓ) :=
      hcc.prodMk (hGc.prodMk (hEc.prodMk (by fun_prop)))
    exact hΦc.comp_continuousOn h1
  have hXlim : Tendsto X (𝓝[<] ℓ) (𝓝 (X ℓ)) := by
    refine (hXc ℓ hℓℓ).mono_left (nhdsWithin_le_of_mem ?_)
    filter_upwards [Ioo_mem_nhdsLT hℓ0] with s hs using ⟨hs.1.le, hs.2.le⟩
  refine ⟨ℓ, hℓ, X, ξ, q, v, hfan, ?_, hXball, hXlim, ?_⟩
  · simp only [hX]
    rw [hG0, hE0, hc0]
    simp [restState]
  · rintro ⟨q', v', hthr⟩
    have hGs : |G ℓ| ≤ s₀ / 32 := (hGρ ℓ hℓℓ).trans (by nlinarith)
    have hstart : M.UStrict (X ℓ).1 := by
      have hN : NoncNull M ((-(G ℓ)) • nul M (c ℓ).2 + (-ℓ) • a) :=
        noncNull_add (noncNull_smul _ (nul_null _)) (noncNull_smul _ (nul_null _))
      have h1 : (X ℓ).1 = (c ℓ).1 + G ℓ • (c ℓ).2 + ((-(G ℓ)) • nul M (c ℓ).2 + (-ℓ) • a) := by
        simp only [hX]
        rw [internal_eq]
        module
      rw [h1]
      exact (nonc_ustrict_add _ hN).2 (hcfree ℓ hℓℓ _ (abs_le.1 (hGs.trans (by linarith))))
    have h1 := hfan.limit hXlim hstart ht0 le_rfl hthr (u := t) ⟨ht0.le, le_rfl⟩ (y := q 0 t)
      (b := 0) fun s hs => by rw [hfan.fix s hs, sub_self, rate_massNorm_zero]
    have h2 : q' t = q 0 t := by
      have h3 := hCn (q' t - q 0 t)
      have h4 : ‖q' t - q 0 t‖ ≤ 0 := h3.trans (mul_nonpos_of_nonneg_of_nonpos hC.le h1)
      exact sub_eq_zero.1 (norm_le_zero_iff.1 h4)
    exact hcℓ (exit_rest_back hs₀ hst (hcfree ℓ hℓℓ) (hEI ℓ hℓℓ).1 (hEI ℓ hℓℓ).2 hGs (hEG ℓ)
      (noncNull_smul ℓ (nul_null p)) hthr (by rw [h2]; exact hfan.final 0 ⟨le_rfl, hℓ0⟩))

/-! ### Good neighbourhoods of a state with a sufficient window -/

/-- Near a state with a sufficient window all states have speeds near one, a first free flight and a
window with the same constants. -/
theorem exit_good_ball [Nonempty ι] {x₀ : Conf ι ν × Conf ι ν} (hx : M.UStrict x₀.1)
    (hE : M.speed x₀ = 1) (hw : M.HasWindow x₀) :
    ∃ κ : ℝ, ∃ θ₀ ∈ Ioo (0 : ℝ) 1, ∃ L > (0 : ℝ), ∃ s₀ ∈ Ioc (0 : ℝ) 1, ∃ R > (0 : ℝ),
      ∀ x ∈ Metric.ball (M.restState x₀) R, M.massNorm x.2.1 ∈ Ioo (1 / 2 : ℝ) 2 ∧
        (∀ u ∈ Icc 0 s₀, M.UStrict (x.1 + u • x.2.1)) ∧
        ∀ q v, M.Through (Icc 0 L) q v x → M.WindowBound κ θ₀ L q v 0 := by
  have hne : (M.restState x₀).2 ≠ 0 := by
    intro h0
    have h1 : M.speed x₀ = M.massNorm ((M.restState x₀).2 : Conf ι ν) := rfl
    rw [h0, hE, Submodule.coe_zero, rate_massNorm_zero] at h1
    exact one_ne_zero h1
  have hint : M.restState x₀ ∈ M.interiorStates := ⟨hx, hne⟩
  obtain ⟨s, l, hF, hN⟩ := hw
  have hrel : Rfam.SameRel M x₀.2 (M.internal x₀.2 : Conf ι ν) := fun e => by
    rw [internal_eq, map_sub, nul_null x₀.2 e, sub_zero]
  obtain ⟨hF', hword⟩ := Rfam.follows_congr l x₀.1 x₀.2 x₀.1 (M.internal x₀.2 : Conf ι ν) s
    (fun _ => rfl) hrel hF
  rw [hword, Rfam.neutral_congr _ _ _ hrel] at hN
  obtain ⟨κ, -, θ₀, hθ₀, hwin⟩ := eventually_windowBound (x₀ := M.restState x₀) hint hF' rfl hN
  obtain ⟨s₀, hs₀, hfree⟩ := exit_free_start (x₀ := (x₀.1, (M.internal x₀.2 : Conf ι ν))) hx
  have hcoe : Tendsto (fun x : M.LState => ((x.1, x.2.1) : Conf ι ν × Conf ι ν))
      (𝓝 (M.restState x₀)) (𝓝 (x₀.1, (M.internal x₀.2 : Conf ι ν))) :=
    (by fun_prop : Continuous fun x : M.LState => ((x.1, x.2.1) : Conf ι ν × Conf ι ν)).tendsto
      (M.restState x₀)
  have hspeed : ∀ᶠ x : M.LState in 𝓝 (M.restState x₀), M.massNorm x.2.1 ∈ Ioo (1 / 2 : ℝ) 2 := by
    have h1 : Continuous fun x : M.LState => M.massNorm x.2.1 :=
      rate_continuous_massNorm.comp (by fun_prop)
    refine h1.continuousAt.eventually (isOpen_Ioo.mem_nhds ?_)
    change M.speed x₀ ∈ _
    rw [hE]
    norm_num
  obtain ⟨R, hR, hball⟩ := Metric.eventually_nhds_iff_ball.1
    (hspeed.and ((hcoe.eventually hfree).and hwin))
  refine ⟨κ, θ₀, hθ₀, totalTime s l, hF'.totalTime_pos, s₀, hs₀, R, hR, fun x hx' => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hball x hx'
  exact ⟨h1, fun u hu => h2 u ⟨by linarith [hu.1, hs₀.1], hu.2⟩, h3⟩

/-- The states whose phase point has a representative near a given state. -/
theorem exit_isOpen_nbhd (x₀ : M.LState) (r : ℝ) :
    IsOpen {z : M.UPhase | ∃ q : Conf ι ν, M.uproj q = z.1 ∧ ((q, z.2) : M.LState) ∈
      Metric.ball x₀ r} := by
  have h1 : {z : M.UPhase | ∃ q : Conf ι ν, M.uproj q = z.1 ∧ ((q, z.2) : M.LState) ∈
      Metric.ball x₀ r} = (Prod.map M.uproj id) '' Metric.ball x₀ r := by
    ext ⟨a, b⟩
    constructor
    · rintro ⟨q, h1, h2⟩
      exact ⟨(q, b), h2, Prod.ext h1 rfl⟩
    · rintro ⟨⟨q, b'⟩, h1, h2⟩
      obtain ⟨h3, h4⟩ := Prod.mk.inj h2
      simp only [id] at h4
      subst h4
      exact ⟨q, h3, h1⟩
  rw [h1]
  exact (QuotientAddGroup.isOpenMap_coe.prodMap IsOpenMap.id) _ Metric.isOpen_ball

/-! ### The orbit of a state with an arbitrary total momentum -/

/-- The orbit of a state is the orbit without the common drift plus the drift. -/
theorem exit_add_drift [Nonempty ι] {y : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν} {t : ℝ}
    (h : M.Through (Icc 0 t) q v (M.restState y)) :
    M.OrbitOf (Icc 0 t) (fun u => q u + u • nul M y.2) (fun u => v u + nul M y.2) y := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨(regularOn_iff _ _ _).2 fun u hu => ?_, Prod.ext ?_ ?_⟩
  · have h4 := exit_drift (h := 0) (D := nul M y.2) (fun e => map_zero _) (nul_null _)
      ((regularOn_iff _ _ _).1 h1 u hu)
    simpa using h4
  · simp [h2, restState]
  · simp only [h3, restState]
    rw [internal_eq]
    abel

/-- The states along the orbit in terms of the path length. -/
theorem exit_afterPath [Nonempty ι] {y : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν} {t : ℝ}
    (h : M.Through (Icc 0 t) q v (M.restState y)) (hy : M.UStrict y.1) {u : ℝ} (hu : 0 < u)
    (hut : u ≤ t) (hs : M.UStrict (q u)) :
    M.AfterPath (u * M.speed y) y (q u + u • nul M y.2, v u + nul M y.2) := by
  obtain ⟨h1, h2⟩ := exit_add_drift h
  have hs' : M.UStrict (q u + u • nul M y.2) :=
    (nonc_ustrict_add _ (noncNull_smul _ (nul_null _))).2 hs
  have hq0 := congrArg Prod.fst h2
  have hv0 := congrArg Prod.snd h2
  simp only at hq0 hv0
  obtain ⟨s, l, -, hF, hT, hE, -⟩ := exists_follows_of_regular hu
    (fun r hr => h1 r ⟨hr.1, hr.2.trans hut⟩)
    (by simp only [hq0]; exact ((ustrict_iff _).1 hy).2) ((ustrict_iff _).1 hs').2
  simp only [hq0, hv0] at hF hE
  exact ⟨s, l, hF, by rw [hT], hE⟩

/-- Conversely every state along the orbit is given by the orbit without the common drift. -/
theorem exit_afterPath_eq [Nonempty ι] {y z : Conf ι ν × Conf ι ν} {q v : ℝ → Conf ι ν} {t : ℝ}
    (h : M.Through (Icc 0 t) q v (M.restState y)) (hy : M.UStrict y.1) (hσ : 0 < M.speed y) {u : ℝ}
    (hut : u ≤ t) (hz : M.AfterPath (u * M.speed y) y z) :
    z = (q u + u • nul M y.2, v u + nul M y.2) := by
  obtain ⟨s, l, hF, hT, hE⟩ := hz
  have hT' : totalTime s l = u := mul_right_cancel₀ hσ.ne' hT
  obtain ⟨h1, h2⟩ := exit_add_drift h
  have hq0 := congrArg Prod.fst h2
  have hv0 := congrArg Prod.snd h2
  simp only at hq0 hv0
  have h3 := Follows.stab_endState_eq (q := fun u => q u + u • nul M y.2)
    (v := fun u => v u + nul M y.2) (s := s) (l := l)
    (fun r hr => h1 r ⟨hr.1, hr.2.trans (hT'.le.trans hut)⟩) (by simp only [hq0]; exact hy)
    (by simp only [hq0, hv0]; exact hF)
  simp only [hq0, hv0] at h3
  rw [← hE, h3, hT']

end Tools

/-! ### The estimate near the singularity -/

section Main

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {ν : ℕ} {M : Model ι ν}

set_option maxHeartbeats 1000000 in
/-- When the lift of a segment from a state `y` near a state with a sufficient window ends before the
length `ε`, the orbit of `y` comes near a state that runs into a singularity soon, within a distance
that is a multiple of `ε`, contracted by a factor for each visit to a set `U` before that time. -/
theorem exit_near_singular (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {N₀ : ℕ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) {x₀ : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x₀.1) (hE : M.speed x₀ = 1) (hw : M.HasWindow x₀) (p : Conf ι ν) :
    ∃ U : Set M.UPhase, IsOpen U ∧ M.toPhase (M.restState x₀) ∈ U ∧ ∃ θ ∈ Ioo (0 : ℝ) 1,
      ∃ h > (0 : ℝ), ∃ C > (0 : ℝ), ∃ N : ℕ, ∃ ℓ₀ > (0 : ℝ), ∃ ℓ₁ : ℝ, ∃ ρ > (0 : ℝ),
        ∀ t ≥ (1 : ℝ), ∀ y ∈ Metric.ball x₀ ρ, y ∈ M.regularTo t → ∀ ε ∈ Ioo 0 ρ,
          (¬ ∃ z, LiftsTo (twoPoint M t) (M.regularTo t) (p, -p) y z ε) →
          ∃ k : ℕ, 1 ≤ k ∧ k * h ≤ t * M.speed y ∧ ∃ z, M.AfterPath (k * h) y z ∧
            ∃ b, M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
              dist z b ≤ C * ε * θ ^ M.pathVisits U h k y := by
  obtain ⟨κ, θ₀, hθ₀, L, hL, s₀, ⟨hs₀, hs₀1⟩, R, hR, hgood⟩ := exit_good_ball hx hE hw
  obtain ⟨Cn, hCn0, hCn⟩ := coma_norm_le M
  obtain ⟨Δ, hΔ, ε₁, hε₁, N, ℓ₀, hℓ₀, ℓ₁, C₁, hC₁, hcommon⟩ :=
    common_free_interval (M := M) hε₀ hcoll hs₀ one_pos
  set h : ℝ := Δ / 4 with hh
  have hh0 : 0 < h := by positivity
  -- the number of steps that contain a window
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (L / (h / 2))
  have hm₀0 : m₀ ≠ 0 := by
    rintro rfl
    have : 0 < L / (h / 2) := by positivity
    rw [Nat.cast_zero] at hm₀
    linarith
  have hm₀L : L ≤ m₀ * (h / 2) := by
    rw [div_lt_iff₀ (by positivity)] at hm₀
    exact hm₀.le
  set θ : ℝ := θ₀ ^ ((m₀ : ℝ)⁻¹) with hθdef
  have hθpow : θ ^ m₀ = θ₀ := Real.rpow_inv_natCast_pow hθ₀.1.le hm₀0
  have hθ : θ ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.rpow_pos_of_pos hθ₀.1 _, Real.rpow_lt_one hθ₀.1.le hθ₀.2 (by positivity)⟩
  set U : Set M.UPhase := {z | ∃ q : Conf ι ν, M.uproj q = z.1 ∧ ((q, z.2) : M.LState) ∈
    Metric.ball (M.restState x₀) (R / 4)} with hU
  have hx₀U : M.toPhase (M.restState x₀) ∈ U := by
    refine ⟨x₀.1, rfl, ?_⟩
    have h1 : M.toUnitSpeed (M.internal x₀.2) = M.internal x₀.2 := by
      unfold toUnitSpeed
      rw [← speed_eq, hE, inv_one, one_smul]
    change ((x₀.1, M.toUnitSpeed (M.internal x₀.2)) : M.LState) ∈ _
    rw [h1]
    exact Metric.mem_ball_self (by positivity)
  by_cases hp : p = 0
  · -- the constant lift
    refine ⟨U, exit_isOpen_nbhd _ _, hx₀U, θ, hθ, h, hh0, 1, one_pos, N, ℓ₀, hℓ₀, ℓ₁, 1, one_pos,
      fun t _ y _ hyt ε hε hno => absurd ⟨y, fun _ => y, continuousOn_const, rfl, rfl,
        fun s _ => ⟨hyt, ?_⟩⟩ hno⟩
    subst hp
    simp
  obtain ⟨m, hm, hfan⟩ := exit_exists_fan hx hE hp
  obtain ⟨ρ₁, hρ₁, hfan⟩ := hfan (R / 2) (by positivity)
  have hspeedc : Continuous fun y : Conf ι ν × Conf ι ν => M.speed y :=
    rate_continuous_massNorm.comp (continuous_subtype_val.comp ((inL M).continuous.comp
      continuous_snd))
  obtain ⟨ρ₂, hρ₂, hspeed⟩ := Metric.continuousAt_iff.1 (hspeedc.continuousAt (x := x₀))
    (min (R / (4 * Cn)) (1 / 2)) (by positivity)
  set W : ℝ := Cn * m * (1 + 2 / min s₀ L) with hW
  have hs₁0 : 0 < min s₀ L := lt_min hs₀ hL
  have hW0 : 0 < W := by positivity
  set ρ : ℝ := min (min ρ₁ ρ₂) (R / 4 / W) with hρ
  have hρ0 : 0 < ρ := by positivity
  refine ⟨U, exit_isOpen_nbhd _ _, hx₀U, θ, hθ, h, hh0,
    Cn * (1 + 8 / Δ) * ((θ₀ * θ)⁻¹ * m), by have := hθ.1; have := hθ₀.1; positivity, N, ℓ₀, hℓ₀,
    ℓ₁, ρ, hρ0, fun t ht y hy hyt ε hε hno => ?_⟩
  have ht0 : 0 < t := one_pos.trans_le ht
  have hρ1 : ρ ≤ ρ₁ := (min_le_left _ _).trans (min_le_left _ _)
  have hρ2 : ρ ≤ ρ₂ := (min_le_left _ _).trans (min_le_right _ _)
  obtain ⟨ℓ, hℓ, X, ξ, q, v, hF, hX0, hXball, hXlim, hno'⟩ := hfan t ht y
    (Metric.ball_subset_ball hρ1 hy) hyt ε ⟨hε.1, hε.2.trans_le hρ1⟩ hno
  have hℓ0 := hF.len
  have h0ℓ : (0 : ℝ) ∈ Ico 0 ℓ := ⟨le_rfl, hℓ0⟩
  have hℓℓ : ℓ ∈ Icc 0 ℓ := ⟨hℓ0.le, le_rfl⟩
  have hXR : ∀ s ∈ Icc 0 ℓ, X s ∈ Metric.ball (M.restState x₀) R := fun s hs =>
    Metric.ball_subset_ball (by linarith) (hXball s hs)
  -- the speed of `y`
  set σ : ℝ := M.speed y with hσ
  have hσ1 : |σ - 1| < min (R / (4 * Cn)) (1 / 2) := by
    have := hspeed (Metric.mem_ball.1 (Metric.ball_subset_ball hρ2 hy))
    rwa [hE, Real.dist_eq] at this
  have hσ2 := abs_lt.1 (hσ1.trans_le (min_le_right _ _))
  have hσ0 : 0 < σ := by linarith [hσ2.1]
  set h' : ℝ := h / σ with hh'
  have hh'0 : 0 < h' := by positivity
  have hh'1 : h' ≤ Δ / 2 := by
    rw [hh', div_le_iff₀ hσ0]
    nlinarith [hσ2.1]
  have hh'2 : h / 2 ≤ h' := by
    rw [hh', div_le_div_iff₀ two_pos hσ0]
    nlinarith [hσ2.2]
  have hm₀' : L ≤ m₀ * h' := hm₀L.trans (by gcongr)
  have hstep : ∀ i : ℕ, (i : ℝ) * h = (i * h') * σ := fun i => by
    rw [hh']
    field_simp
  -- the first singular time of the limit state
  have hℓfree := (hgood _ (hXR ℓ hℓℓ)).2.1
  obtain ⟨t₀, ht₀, ⟨qp, vp, hpthr⟩, hpno⟩ := coma_first hs₀ (hs₀1.trans ht) hℓfree hno'
  have hℓstrict : M.UStrict (X ℓ).1 := by simpa using hℓfree 0 ⟨le_rfl, hs₀.le⟩
  have horb0 := hF.orb 0 h0ℓ
  -- the bound along the orbit of the limit state
  have hlim : ∀ u ∈ Ico 0 t₀, ∀ b : ℝ, (∀ s ∈ Ico 0 ℓ, M.massNorm (q s u - q 0 u) ≤ b) →
      M.massNorm (qp u - q 0 u) ≤ b := by
    intro u hu b hb
    have h1 : 0 < (u + t₀) / 2 := by linarith [hu.1, hs₀.trans ht₀.1]
    have h2 : (u + t₀) / 2 < t₀ := by linarith [hu.2]
    exact hF.limit hXlim hℓstrict h1 (h2.le.trans ht₀.2)
      (coma_through_mono hpthr fun r hr => ⟨hr.1, hr.2.trans_lt h2⟩) ⟨hu.1, by linarith [hu.2]⟩ hb
  have hcoarse : ∀ s ∈ Ico 0 ℓ, ∀ u ∈ Icc 0 t, M.massNorm (q s u - q 0 u) ≤ m * ε :=
    fun s hs u hu => (hF.near_zero hs u hu).trans (by
      have := hs.2.le.trans hℓ.2
      gcongr)
  -- a common free interval
  have hstates : ∀ z ∈ ({X ℓ, X 0, X 0} : Set M.LState), 1 / 2 ≤ M.massNorm z.2.1 ∧
      M.massNorm z.2.1 ≤ 2 * 1 ∧ ∀ u ∈ Icc 0 s₀, M.UStrict (z.1 + u • z.2.1) := by
    have key : ∀ s ∈ Icc 0 ℓ, 1 / 2 ≤ M.massNorm (X s).2.1 ∧ M.massNorm (X s).2.1 ≤ 2 * 1 ∧
        ∀ u ∈ Icc 0 s₀, M.UStrict ((X s).1 + u • (X s).2.1) := fun s hs => by
      obtain ⟨h1, h2, -⟩ := hgood _ (hXR s hs)
      exact ⟨h1.1.le, by linarith [h1.2], h2⟩
    rintro z (rfl | rfl | rfl)
    · exact key ℓ hℓℓ
    · exact key 0 ⟨le_rfl, hℓ0.le⟩
    · exact key 0 ⟨le_rfl, hℓ0.le⟩
  have hthr0 : M.Through (Icc 0 (t₀ - ε₁)) (q 0) (v 0) (X 0) :=
    coma_through_mono horb0 (Icc_subset_Icc_right (by linarith [hε₁.1, ht₀.2]))
  obtain ⟨a, ha0, haΔ, hfree⟩ := hcommon (X ℓ) (X 0) (X 0) qp vp (q 0) (v 0) (q 0) (v 0) t₀ (m * ε)
    hstates ht₀.1 hpthr hpno hthr0 hthr0 fun u hu => by
      have hu1 : u < t₀ := by linarith [hu.2, hε₁.1]
      refine ⟨hlim u ⟨hu.1, hu1⟩ _ fun s hs => hcoarse s hs u ⟨hu.1, hu1.le.trans ht₀.2⟩, ?_⟩
      rw [sub_self, rate_massNorm_zero]
      have := hε.1
      positivity
  have haΔ' : a + Δ < t₀ := by linarith [hε₁.1]
  have hat : a < t := by linarith [ht₀.2]
  -- the step in the free interval
  set j : ℕ := ⌊a / h'⌋₊ with hj
  have hj1 : (j : ℝ) * h' ≤ a := by
    rw [← le_div_iff₀ hh'0]
    exact Nat.floor_le (by positivity)
  have hj2 : a < ((j + 1 : ℕ) : ℝ) * h' := by
    rw [← div_lt_iff₀ hh'0]
    push_cast
    exact Nat.lt_floor_add_one _
  set τ : ℝ := ((j + 1 : ℕ) : ℝ) * h' with hτ
  have hτa : τ ≤ a + Δ / 2 := by
    rw [hτ]
    push_cast
    linarith
  have hτ0 : 0 < τ := ha0.trans_lt hj2
  have hτI : τ ∈ Icc a (a + Δ) := ⟨hj2.le, by linarith⟩
  have hτt : τ < t := by linarith [ht₀.2]
  obtain ⟨⟨hVp, hsing⟩, -, -, hstr⟩ := hfree τ hτI
  have hy0 : M.UStrict y.1 := hyt.1
  have hthr : M.Through (Icc 0 t) (q 0) (v 0) (M.restState y) := hX0 ▸ horb0
  have hv00 : v 0 0 ∈ M.velSpace := by rw [horb0.2.2]; exact (X 0).2.2
  have hσv : M.massNorm (v 0 0) = σ := by
    rw [hthr.2.2]
    rfl
  set D : Conf ι ν := nul M y.2 with hD
  have hreg0 := (regularOn_iff _ _ _).1 horb0.1
  -- the visits
  set S : Set ℕ := {i | ∃ y', M.AfterPath (i * h) y y' ∧ M.toPhase (M.restState y') ∈ U} with hS
  have hcntS : ∀ k, M.pathVisits U h k y = cnt S k := fun k => rfl
  have hvisit : ∀ i ∈ S, 1 ≤ i → i * h' < t → ∀ s ∈ Ico 0 ℓ, M.UStrict (q s (i * h')) ∧
      (i * h' + L ≤ t → M.WindowBound κ θ₀ L (q s) (v s) (i * h')) := by
    rintro i ⟨y', hy', hyU⟩ hi hit s hs
    have hi0 : (0 : ℝ) < i := by exact_mod_cast hi
    set u : ℝ := i * h' with hu
    have hu0 : 0 < u := by positivity
    rw [hstep i] at hy'
    have hy'2 := exit_afterPath_eq hthr hy0 hσ0 hit.le hy'
    have hstrict : M.UStrict (q 0 u) := by
      obtain ⟨s', l', hF', -, hE'⟩ := hy'
      have h1 := hF'.stab_strict_end
      rw [hE', hy'2] at h1
      exact (nonc_ustrict_add _ (noncNull_smul u (nul_null y.2))).1 h1
    obtain ⟨hV, hVn⟩ := comi_speed hu0 (fun r hr => hreg0 r ⟨hr.1, hr.2.trans hit.le⟩) hv00
      (comi_not_hit_of_strict hstrict)
    rw [hσv] at hVn
    have hint : M.internal y'.2 = ⟨v 0 u, hV⟩ := Subtype.ext (by
      rw [internal_eq, hy'2]
      simp only
      rw [map_add, nul_of_mem hV, nul_nul]
      abel)
    obtain ⟨g₀, hg₀, hgball⟩ := hyU
    have hg₀' : M.uproj g₀ = M.uproj (q 0 u) := by
      refine hg₀.trans ?_
      change M.uproj y'.1 = _
      rw [hy'2]
      simp only
      rw [← map_smul]
      exact Comp.comp_uproj_add (nul_mem_utranslations _)
    have hg : g₀ - q 0 u ∈ M.utranslations := by
      have := QuotientAddGroup.eq.1 hg₀'.symm
      rwa [neg_add_eq_sub] at this
    have hunit : (M.toPhase (M.restState y')).2 = σ⁻¹ • (⟨v 0 u, hV⟩ : M.velSpace) := by
      change M.toUnitSpeed (M.internal y'.2) = _
      rw [hint]
      unfold toUnitSpeed
      simp only
      rw [hVn]
    rw [hunit] at hgball
    refine exit_near_visit (x₀ := M.restState x₀) (R := R) (s₀ := s₀) (C := Cn) (η := m * ε)
      (g := g₀ - q 0 u) hs₀ hL hCn0 hCn (fun x hx' => (hgood x hx').2.1)
      (fun x hx' => (hgood x hx').2.2) horb0.1 (hF.orb s hs).1
      (by rw [(hF.orb s hs).2.2]; exact (X s).2.2) (hcoarse s hs) hg hu0 hit.le hV ?_ ?_
    · rw [add_sub_cancel]
      have h1 : dist ((g₀, ⟨v 0 u, hV⟩) : M.LState) (g₀, σ⁻¹ • (⟨v 0 u, hV⟩ : M.velSpace)) <
          R / 4 := by
        rw [Prod.dist_eq]
        refine max_lt (by simp only [dist_self]; positivity) ?_
        simp only
        rw [Subtype.dist_eq, dist_eq_norm, Submodule.coe_smul]
        simp only
        have h2 : v 0 u - σ⁻¹ • v 0 u = (1 - σ⁻¹) • v 0 u := by module
        have h3 : |1 - σ⁻¹| * σ = |σ - 1| := by
          rw [← abs_of_pos hσ0, ← abs_mul, abs_of_pos hσ0]
          congr 1
          field_simp
        rw [h2, norm_smul, Real.norm_eq_abs]
        have h4 := hCn (v 0 u)
        rw [hVn] at h4
        have h5 := hσ1.trans_le (min_le_left _ _)
        rw [lt_div_iff₀ (by positivity)] at h5
        calc |1 - σ⁻¹| * ‖v 0 u‖ ≤ |1 - σ⁻¹| * (Cn * σ) := by gcongr
          _ = Cn * |σ - 1| := by rw [← h3]; ring
          _ < R / 4 := by linarith
      have h2 := Metric.mem_ball.1 hgball
      rw [Metric.mem_ball]
      linarith [dist_triangle ((g₀, ⟨v 0 u, hV⟩) : M.LState)
        (g₀, σ⁻¹ • (⟨v 0 u, hV⟩ : M.velSpace)) (M.restState x₀)]
    · have h1 : ε < R / 4 / W := hε.2.trans_le (min_le_right _ _)
      rw [lt_div_iff₀ hW0] at h1
      have h2 : Cn * (m * ε) * (1 + 2 / min s₀ L) = ε * W := by rw [hW]; ring
      rw [h2]
      linarith
  have hfine := fun s hs => hF.fine (κ := κ) (θ := θ) (L := L) (m₀ := m₀) (S := S) hθ hL hh'0 hm₀'
    (fun i hi hi1 hit s hs => (hvisit i hi hi1 hit s hs).1)
    (fun i hi hi1 hit s hs => by
      rw [hθpow]
      exact (hvisit i hi hi1 (by linarith) s hs).2 hit.le) j hj1 hat (s := s) hs
  rw [hθpow] at hfine
  have hθ00 := hθ₀.1
  have hθ0 := hθ.1
  set B : ℝ := θ₀⁻¹ * θ ^ cnt S j * m * ε with hB
  have hB0 : 0 ≤ B := by have := hε.1; positivity
  have hnear : ∀ u ∈ Icc a (a + Δ), M.massNorm (qp u - q 0 u) ≤ B := fun u hu =>
    hlim u ⟨ha0.trans hu.1, hu.2.trans_lt haΔ'⟩ _ fun s hs =>
      (hfine s hs u ⟨hu.1, by linarith [hu.2, ht₀.2]⟩).trans (by
        have := hℓ.2
        rw [hB]
        gcongr)
  -- the velocities in the free interval
  have hregp := (regularOn_iff _ _ _).1 hpthr.1
  have hflp := comi_flight (q := qp) (v := vp) (a := τ) (d := a + Δ)
    (fun u hu => hregp u ⟨by linarith [hu.1], by linarith [hu.2]⟩) fun u hu => by
      obtain ⟨⟨_, h1⟩, -⟩ := hfree u ⟨by linarith [hu.1], hu.2.le⟩
      exact comi_not_hit_of_strict h1.1.1
  have hfl0 := comi_flight (q := q 0) (v := v 0) (a := τ) (d := a + Δ)
    (fun u hu => hreg0 u ⟨by linarith [hu.1], by linarith [hu.2, ht₀.2]⟩) fun u hu =>
      comi_not_hit_of_strict (hfree u ⟨by linarith [hu.1], hu.2.le⟩).2.2.2
  have hvel := comi_near_velocity (Δ := Δ / 4) (by positivity) (by linarith) hflp hfl0
    (fun u hu => hnear u ⟨by linarith [hu.1], by linarith [hu.2]⟩) τ ⟨le_rfl, by linarith⟩
  -- the final states
  have hkσ : ((j + 1 : ℕ) : ℝ) * h = τ * σ := hstep (j + 1)
  refine ⟨j + 1, by omega, ?_, (q 0 τ + τ • D, v 0 τ + D), ?_, (qp τ + τ • D, vp τ + D), ?_, ?_⟩
  · rw [hkσ]
    gcongr
  · rw [hkσ]
    exact exit_afterPath hthr hy0 hτ0 hτt.le hstr
  · have h1 := Retu.retu_singularSoon_move hsing (nul_mem_utranslations (τ • y.2)) one_pos
    have h2 : M.internal (vp τ + D) = ⟨vp τ, hVp⟩ := Subtype.ext (by
      rw [internal_eq, map_add, nul_of_mem hVp, hD, nul_nul]
      abel)
    rw [one_smul, map_smul] at h1
    change ((qp τ + τ • D, M.internal (vp τ + D)) : M.LState) ∈ _
    rw [h2]
    exact h1
  · have h1 : θ ^ cnt S j ≤ θ⁻¹ * θ ^ cnt S (j + 1) := by
      rw [inv_mul_eq_div, le_div_iff₀ hθ0, ← pow_succ]
      exact pow_le_pow_of_le_one hθ0.le hθ.2.le (cnt_add_le S j 1)
    have h2 : B ≤ (θ₀ * θ)⁻¹ * m * ε * θ ^ cnt S (j + 1) := by
      have := hε.1
      calc B ≤ θ₀⁻¹ * (θ⁻¹ * θ ^ cnt S (j + 1)) * m * ε := by rw [hB]; gcongr
        _ = _ := by rw [mul_inv]; ring
    have h3 : dist ((q 0 τ + τ • D, v 0 τ + D) : Conf ι ν × Conf ι ν) (qp τ + τ • D, vp τ + D) ≤
        Cn * (1 + 8 / Δ) * B := by
      have h4 : 0 ≤ Cn * (8 / Δ) * B := by positivity
      have h5 : 0 ≤ Cn * B := by positivity
      have h6 : Cn * (1 + 8 / Δ) * B = Cn * B + Cn * (8 / Δ) * B := by ring
      rw [dist_comm, Prod.dist_eq, h6]
      refine max_le ?_ ?_
      · simp only
        rw [dist_add_right, dist_eq_norm]
        have := (hCn (qp τ - q 0 τ)).trans (mul_le_mul_of_nonneg_left (hnear τ hτI) hCn0.le)
        linarith
      · simp only
        rw [dist_add_right, dist_eq_norm]
        have := (hCn (vp τ - v 0 τ)).trans (mul_le_mul_of_nonneg_left hvel hCn0.le)
        have h7 : Cn * (2 / (Δ / 4) * B) = Cn * (8 / Δ) * B := by
          field_simp
          ring
        linarith
    rw [hcntS]
    refine h3.trans ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans (le_of_eq ?_))
    ring

end Main

end Exit

alias exit_near_singular := Exit.exit_near_singular

end Model

end HardBallsBox
