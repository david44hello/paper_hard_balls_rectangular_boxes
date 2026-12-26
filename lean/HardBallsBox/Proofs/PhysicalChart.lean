-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.VirtualSpace
public import HardBallsBox.Proofs.VirtualKernel
public import HardBallsBox.Proofs.Slopes
public import HardBallsBox.Proofs.Neutral

/-!
# The physical chart of the states that follow given contacts

A state that follows the contacts `cs` has at every hit a transverse incoming contact at distance
`2 r`. From this one fact follow the analyticity of its virtual point, the identification of the
neutral spaces, the variational equations in the initial frame, the equality of the ranges of the
physical and of the virtual endpoint map, and the linear shift of the hit times under a neutral
translation of the position.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology Module
open scoped BigOperators ContDiff

namespace Model


variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {n : ℕ}

namespace Phys

/-! ### The recursions along the hits -/

theorem sum_filter_lt_succ {β : Type*} [AddCommMonoid β] (f : Fin n → β) {k : ℕ} (hk : k < n) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < k + 1), f r =
      (∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < k), f r) + f ⟨k, hk⟩ := by
  have h : Finset.univ.filter (fun r : Fin n => (r : ℕ) < k + 1) =
      insert ⟨k, hk⟩ (Finset.univ.filter (fun r : Fin n => (r : ℕ) < k)) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
    omega
  rw [h, Finset.sum_insert (by simp), add_comm]

theorem sum_filter_lt_zero {β : Type*} [AddCommMonoid β] (f : Fin n → β) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < 0), f r = 0 := by simp

theorem nstate_succ (cs : Fin n → M.Contact) (x : Conf ι ν × Conf ι ν) {k : ℕ} (hk : k < n) :
    nstate cs x (k + 1) = (cs ⟨k, hk⟩).hitState (nstate cs x k) := by
  rw [nstate, dite_eq_left hk]

theorem vframe_succ (es : Fin n → M.Symbol) (f : Fin n → EuclideanSpace ℝ (Fin ν)) {k : ℕ}
    (hk : k < n) (w : Conf ι ν) :
    vframe es f (k + 1) w = (es ⟨k, hk⟩).refl (‖f ⟨k, hk⟩‖⁻¹ • f ⟨k, hk⟩) (vframe es f k w) := by
  rw [vframe, dite_eq_left hk]; rfl

theorem nstate_shift (cs : Fin (n + 1) → M.Contact) (x : Conf ι ν × Conf ι ν) (k : ℕ) :
    nstate cs x (k + 1) = nstate (fun i => cs i.succ) ((cs 0).hitState x) k := by
  induction k with
  | zero => rw [nstate_succ _ _ (Nat.succ_pos n)]; rfl
  | succ k ih =>
    by_cases hk : k < n
    · rw [nstate_succ _ _ (Nat.succ_lt_succ hk), ih, nstate_succ _ _ hk]; rfl
    · rw [nstate, dite_eq_right (by omega), ih, nstate, dite_eq_right hk]

theorem vframe_shift (es : Fin (n + 1) → M.Symbol) (f : Fin (n + 1) → EuclideanSpace ℝ (Fin ν))
    (k : ℕ) (w : Conf ι ν) :
    vframe es f (k + 1) w =
      vframe (fun i => es i.succ) (fun i => f i.succ) k ((es 0).refl (‖f 0‖⁻¹ • f 0) w) := by
  induction k with
  | zero => rw [vframe_succ _ _ (Nat.succ_pos n)]; rfl
  | succ k ih =>
    by_cases hk : k < n
    · rw [vframe_succ _ _ (Nat.succ_lt_succ hk), ih, vframe_succ _ _ hk]; rfl
    · rw [vframe, dite_eq_right (by omega), ih, vframe, dite_eq_right hk]

theorem mem_vneutral {es : Fin n → M.Symbol} {z : VPoint ι ν n} {k : ℕ} {y : Conf ι ν} :
    y ∈ vneutral es z k ↔ y ∈ M.velSpace ∧ ∀ i : Fin n, (i : ℕ) < k →
      (es i).relVel (vframe es z.2 i y) ∈ Submodule.span ℝ {(es i).relVel (vvel es z i)} := by
  simp only [vneutral, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.comp_apply]

/-! ### The hits of a state that follows the contacts -/

/-- The configuration at the hit `i`. -/
@[expose] noncomputable def hpos (cs : Fin n → M.Contact) (x : Conf ι ν × Conf ι ν) (i : Fin n) :
    Conf ι ν :=
  (nstate cs x i).1 + (cs i).hitTime (nstate cs x i) • (nstate cs x i).2

/-- Every flight has positive length and ends in a transverse incoming hit. -/
@[expose] def Hits (cs : Fin n → M.Contact) (x : Conf ι ν × Conf ι ν) : Prop :=
  ∀ i : Fin n, 0 < (cs i).hitTime (nstate cs x i) ∧ ‖(cs i).rel (hpos cs x i)‖ = 2 * M.radius ∧
    inner ℝ ((cs i).rel (hpos cs x i)) ((cs i).e.relVel (nstate cs x i).2) < 0

theorem nrel_eq (cs : Fin n → M.Contact) (x : Conf ι ν × Conf ι ν) (i : Fin n) :
    nrel cs x i = (cs i).rel (hpos cs x i) := rfl

theorem hpos_succ (cs : Fin (n + 1) → M.Contact) (x : Conf ι ν × Conf ι ν) (i : Fin n) :
    hpos cs x i.succ = hpos (fun i => cs i.succ) ((cs 0).hitState x) i := by
  unfold hpos
  rw [Fin.val_succ, nstate_shift]

theorem hitState_eq {c : M.Contact} {q V : Conf ι ν} {s : ℝ}
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) :
    c.hitState (q, V) = (q + s • V, c.out (q + s • V) V) := by
  rw [Contact.hitState, c.hitTime_eq h h']

theorem hits_of_follows (l : List (M.Contact × ℝ)) : ∀ {n : ℕ} (cs : Fin n → M.Contact)
    (q V : Conf ι ν) (s : ℝ), Follows q V s l → l.map Prod.fst = List.ofFn cs → Hits cs (q, V) := by
  induction l with
  | nil =>
    intro n cs q V s _ hl i
    have h1 := congrArg List.length hl
    simp only [List.map_nil, List.length_nil, List.length_ofFn] at h1
    exact absurd i.2 (by omega)
  | cons a l ih =>
    intro n cs q V s hF hl
    obtain ⟨hs, _, h1, h2, h3⟩ := hF
    cases n with
    | zero => simp at hl
    | succ n =>
      rw [List.ofFn_succ, List.map_cons, List.cons.injEq] at hl
      obtain ⟨h4, h5⟩ := hl
      rw [h4] at h1 h2 h3
      have h6 := ih (fun i => cs i.succ) _ _ _ h3 h5
      have h7 := (cs 0).hitTime_eq h1.1 h2
      intro i
      refine Fin.cases ?_ (fun j => ?_) i
      · have h8 : hpos cs (q, V) 0 = q + s • V := by
          change q + (cs 0).hitTime (q, V) • V = _
          rw [h7]
        rw [h8]
        refine ⟨?_, h1.1, h2⟩
        change 0 < (cs 0).hitTime (q, V)
        rw [h7]; exact hs
      · have h8 := h6 j
        rw [hpos_succ, Fin.val_succ, nstate_shift, hitState_eq h1.1 h2]
        exact h8

theorem FollowsWord.hits {cs : Fin n → M.Contact} {x : Conf ι ν × Conf ι ν}
    (h : FollowsWord cs x) : Hits cs x := by
  obtain ⟨_, s, l, h1, h2⟩ := h
  exact hits_of_follows l cs x.1 x.2 s h1 h2

section Hits

variable {cs : Fin n → M.Contact} {x : Conf ι ν × Conf ι ν}

theorem nstate_succ' (cs : Fin n → M.Contact) (x : Conf ι ν × Conf ι ν) (i : Fin n) :
    nstate cs x (i + 1) = (hpos cs x i, (cs i).out (hpos cs x i) (nstate cs x i).2) :=
  nstate_succ cs x i.2

theorem Hits.unit (h : Hits cs x) (i : Fin n) :
    ‖nrel cs x i‖⁻¹ • nrel cs x i = (2 * M.radius)⁻¹ • (cs i).rel (hpos cs x i) := by
  rw [nrel_eq, (h i).2.1]

/-- One step of the frames is the outgoing map of the contact. -/
theorem Hits.vframe_succ (h : Hits cs x) (i : Fin n) (w : Conf ι ν) :
    vframe (fun i => (cs i).e) (nrel cs x) (i + 1) w =
      (cs i).out (hpos cs x i) (vframe (fun i => (cs i).e) (nrel cs x) i w) := by
  rw [Phys.vframe_succ _ _ i.2]
  change (cs i).e.refl (‖nrel cs x i‖⁻¹ • nrel cs x i) _ = _
  rw [h.unit i]; rfl

/-- The virtual velocities are the velocities of the state. -/
theorem Hits.vvel_eq (h : Hits cs x) : ∀ k ≤ n,
    vvel (fun i => (cs i).e) (pmap cs x) k = (nstate cs x k).2 := by
  intro k
  induction k with
  | zero => intro _; rfl
  | succ k ih =>
    intro hk
    have h1 := h.vframe_succ ⟨k, hk⟩ x.2
    have h2 := ih (by omega)
    change vframe (fun i => (cs i).e) (nrel cs x) (k + 1) x.2 = _
    change vframe (fun i => (cs i).e) (nrel cs x) k x.2 = _ at h2
    refine h1.trans ?_
    rw [h2]
    exact (congrArg Prod.snd (nstate_succ' cs x ⟨k, hk⟩)).symm

theorem Hits.nrel_ne (h : Hits cs x) (i : Fin n) : nrel cs x i ≠ 0 := by
  have hr := M.radius_pos
  rw [← norm_pos_iff, nrel_eq, (h i).2.1]; positivity

theorem Hits.vgood (h : Hits cs x) (k : ℕ) : VGood (fun i => (cs i).e) (pmap cs x) k := by
  intro i _
  refine ⟨h.nrel_ne i, ?_⟩
  rw [h.vvel_eq i i.2.le]
  exact (h i).2.2.ne

/-! ### Smoothness -/

theorem contDiffAt_rel (c : M.Contact) {f : Conf ι ν × Conf ι ν → Conf ι ν}
    (hf : ContDiffAt ℝ ω f x) : ContDiffAt ℝ ω (fun y => c.rel (f y)) x :=
  ((relL c.e).contDiff.contDiffAt.comp x hf).sub contDiffAt_const

theorem contDiffAt_relVel (c : M.Contact) {f : Conf ι ν × Conf ι ν → Conf ι ν}
    (hf : ContDiffAt ℝ ω f x) : ContDiffAt ℝ ω (fun y => c.e.relVel (f y)) x :=
  (relL c.e).contDiff.contDiffAt.comp x hf

theorem contDiffAt_out (c : M.Contact) {f g : Conf ι ν × Conf ι ν → Conf ι ν}
    (hf : ContDiffAt ℝ ω f x) (hg : ContDiffAt ℝ ω g x) :
    ContDiffAt ℝ ω (fun y => c.out (f y) (g y)) x := by
  have h1 := contDiffAt_rel c hf
  have h2 := (contDiffAt_const (c := 2 / (2 * M.radius) ^ 2)).mul
    (h1.inner ℝ (contDiffAt_relVel c hg))
  have h3 : ContDiffAt ℝ ω (fun y => c.e.lift (c.rel (f y))) x :=
    (liftL c.e).contDiff.contDiffAt.comp x h1
  refine (hg.sub (h2.smul h3)).congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  exact c.out_eq _ _

theorem contDiffAt_hitTime (c : M.Contact) {z : Conf ι ν × Conf ι ν}
    (h : ‖c.rel (z.1 + c.hitTime z • z.2)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (z.1 + c.hitTime z • z.2)) (c.e.relVel z.2) < 0) :
    ContDiffAt ℝ ω c.hitTime z := by
  have h1 := contDiffAt_rel c (contDiffAt_fst (p := z))
  have h2 := contDiffAt_relVel c (contDiffAt_snd (p := z))
  have hU : c.e.relVel z.2 ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at h'; exact lt_irrefl _ h'
  have hd : inner ℝ (c.rel z.1) (c.e.relVel z.2) ^ 2 -
      ‖c.e.relVel z.2‖ ^ 2 * (‖c.rel z.1‖ ^ 2 - (2 * M.radius) ^ 2) ≠ 0 := by
    rw [c.disc_eq h]; exact pow_ne_zero 2 h'.ne
  have h3 := h1.inner ℝ h2
  have h4 := h2.norm_sq ℝ
  have h5 := h1.norm_sq ℝ
  have h6 := (h3.neg.sub (((h3.pow 2).sub (h4.mul (h5.sub contDiffAt_const))).sqrt hd)).div h4
    (by positivity)
  exact h6.congr_of_eventuallyEq (Eventually.of_forall fun y => c.hitTime_def y)

theorem contDiffAt_hitState (c : M.Contact) {z : Conf ι ν × Conf ι ν}
    (h : ‖c.rel (z.1 + c.hitTime z • z.2)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (z.1 + c.hitTime z • z.2)) (c.e.relVel z.2) < 0) :
    ContDiffAt ℝ ω c.hitState z := by
  have h1 := (contDiffAt_fst (𝕜 := ℝ) (p := z)).add
    ((contDiffAt_hitTime c h h').smul contDiffAt_snd)
  exact h1.prodMk (contDiffAt_out c h1 contDiffAt_snd)

theorem Hits.contDiffAt_nstate (h : Hits cs x) : ∀ k ≤ n,
    ContDiffAt ℝ ω (fun y => nstate cs y k) x := by
  intro k
  induction k with
  | zero => intro _; exact contDiffAt_id
  | succ k ih =>
    intro hk
    have h1 := h ⟨k, hk⟩
    have h2 : ContDiffAt ℝ ω (fun y => (cs ⟨k, hk⟩).hitState (nstate cs y k)) x :=
      ContDiffAt.comp (g := (cs ⟨k, hk⟩).hitState) x (contDiffAt_hitState _ h1.2.1 h1.2.2)
        (ih (by omega))
    exact h2.congr_of_eventuallyEq (Eventually.of_forall fun y => nstate_succ cs y hk)

theorem Hits.contDiffAt_pmap (h : Hits cs x) : ContDiffAt ℝ ω (pmap cs) x := by
  refine contDiffAt_snd.prodMk (contDiffAt_pi.2 fun i => ?_)
  have h1 := h.contDiffAt_nstate i i.2.le
  have h2 := (contDiffAt_hitTime _ (h i).2.1 (h i).2.2).comp x h1
  exact contDiffAt_rel (cs i) ((contDiffAt_fst.comp x h1).add (h2.smul (contDiffAt_snd.comp x h1)))

/-! ### The hit times -/

theorem Hits.ntime_pos (h : Hits cs x) (i : Fin n) : 0 < ntime cs x i :=
  Finset.sum_pos (fun k _ => (h k).1) ⟨i, by simp⟩

theorem Hits.ntime_strictMono (h : Hits cs x) : StrictMono (ntime cs x) := by
  intro i j hij
  refine Finset.sum_lt_sum_of_subset (i := j) (Finset.Iic_subset_Iic.2 hij.le) (by simp)
    (by simpa using hij) (h j).1 fun k _ _ => (h k).1.le

/-- The time of the hit `k - 1`, with the value `0` for `k = 0`. -/
@[expose] noncomputable def htime (cs : Fin n → M.Contact) (x : Conf ι ν × Conf ι ν) (k : ℕ) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < k), (cs r).hitTime (nstate cs x r)

theorem ntime_eq (cs : Fin n → M.Contact) (x : Conf ι ν × Conf ι ν) (i : Fin n) :
    ntime cs x i = htime cs x (i + 1) := by
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext r
  simp only [Finset.mem_Iic, Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]
  omega

theorem htime_succ (cs : Fin n → M.Contact) (x : Conf ι ν × Conf ι ν) (i : Fin n) :
    htime cs x (i + 1) = htime cs x i + (cs i).hitTime (nstate cs x i) :=
  sum_filter_lt_succ _ i.2

end Hits

variable (cs : Fin n → M.Contact)

/-- The states that follow given contacts form an open set. -/
theorem isOpen_followsWord : IsOpen {x : Conf ι ν × Conf ι ν | FollowsWord cs x} := by
  rw [isOpen_iff_mem_nhds]
  rintro ⟨q, V⟩ ⟨h0, s, l, hF, hl⟩
  obtain ⟨F, _, _, h1⟩ := follows_persist_strict hF h0
  filter_upwards [h1] with z hz
  obtain ⟨h2, s', l', h3, h4, _⟩ := hz
  exact ⟨h2, s', l', h4, h3.trans hl⟩

/-- The virtual point is an analytic function of the state, all hits are transverse, the relative
positions have length `2 r`, the hit times are positive and increasing. -/
theorem pmap_props {x : Conf ι ν × Conf ι ν} (h : FollowsWord cs x) :
    AnalyticAt ℝ (pmap cs) x ∧ VGood (fun i => (cs i).e) (pmap cs x) n ∧
    (∀ i, ‖nrel cs x i‖ = 2 * M.radius ∧ inner ℝ (nrel cs x i)
      ((cs i).e.relVel (vvel (fun i => (cs i).e) (pmap cs x) i)) < 0) ∧
    (∀ i, 0 < ntime cs x i) ∧ StrictMono (ntime cs x) ∧
    ∀ k ≤ n, vvel (fun i => (cs i).e) (pmap cs x) k = (nstate cs x k).2 := by
  have hH := FollowsWord.hits h
  refine ⟨hH.contDiffAt_pmap.analyticAt, hH.vgood n, fun i => ⟨(hH i).2.1, ?_⟩, hH.ntime_pos,
    hH.ntime_strictMono, hH.vvel_eq⟩
  rw [hH.vvel_eq i i.2.le]
  exact (hH i).2.2

theorem mem_neutral_wordOf (l : List (M.Contact × ℝ)) : ∀ {n : ℕ} (cs : Fin n → M.Contact)
    (q V : Conf ι ν) (s : ℝ), Follows q V s l → l.map Prod.fst = List.ofFn cs → ∀ y,
    (y ∈ Word.neutral (wordOf q V s l) V ↔ y ∈ M.velSpace ∧ ∀ i : Fin n,
      (cs i).e.relVel (vframe (fun i => (cs i).e) (nrel cs (q, V)) i y) ∈
        Submodule.span ℝ {(cs i).e.relVel (nstate cs (q, V) i).2}) := by
  induction l with
  | nil =>
    intro n cs q V s _ hl y
    have h1 := congrArg List.length hl
    simp only [List.map_nil, List.length_nil, List.length_ofFn] at h1
    exact ⟨fun h => ⟨h, fun i => absurd i.2 (by omega)⟩, fun h => h.1⟩
  | cons a l ih =>
    intro n cs q V s hF hl y
    have hH := hits_of_follows _ cs q V s hF hl
    obtain ⟨hs, _, h1, h2, h3⟩ := hF
    cases n with
    | zero => simp at hl
    | succ n =>
      rw [List.ofFn_succ, List.map_cons, List.cons.injEq] at hl
      obtain ⟨h4, h5⟩ := hl
      rw [h4] at h1 h2 h3
      have h6 := ih (fun i => cs i.succ) _ _ _ h3 h5
      have h8 : hpos cs (q, V) 0 = q + s • V := by
        change q + (cs 0).hitTime (q, V) • V = _
        rw [(cs 0).hitTime_eq h1.1 h2]
      have h9 : ∀ w : Conf ι ν, (cs 0).e.refl (‖nrel cs (q, V) 0‖⁻¹ • nrel cs (q, V) 0) w =
          (cs 0).out (q + s • V) w := fun w => by rw [hH.unit 0, h8]; rfl
      have h10 : ∀ i : Fin n, nrel cs (q, V) i.succ =
          nrel (fun i => cs i.succ) (q + s • V, (cs 0).out (q + s • V) V) i := fun i => by
        rw [nrel_eq, nrel_eq, hpos_succ, hitState_eq h1.1 h2]
      rw [wordOf, Word.mem_neutral_cons]
      simp only [h4]
      rw [Fin.forall_fin_succ]
      change _ ∧ _ ∧ (cs 0).out (q + s • V) y ∈ Word.neutral _ ((cs 0).out (q + s • V) V) ↔ _
      rw [h6]
      have h11 : ∀ i : Fin n,
          vframe (fun i => (cs i).e) (nrel cs (q, V)) (i.succ : Fin (n + 1)) y =
          vframe (fun i => (cs i.succ).e)
            (nrel (fun i => cs i.succ) (q + s • V, (cs 0).out (q + s • V) V)) i
            ((cs 0).out (q + s • V) y) := fun i => by
        rw [Fin.val_succ, vframe_shift, h9, funext h10]
      have h12 : ∀ i : Fin n, nstate cs (q, V) (i.succ : Fin (n + 1)) =
          nstate (fun i => cs i.succ) (q + s • V, (cs 0).out (q + s • V) V) i := fun i => by
        rw [Fin.val_succ, nstate_shift, hitState_eq h1.1 h2]
      simp only [h11, h12]
      constructor
      · rintro ⟨a1, a2, -, a4⟩; exact ⟨a1, a2, a4⟩
      · rintro ⟨a1, a2, a4⟩; exact ⟨a1, a2, out_mem _ _ a1, a4⟩

/-- For a state that follows the contacts `cs` the virtual neutral space is the neutral space of its
word. -/
theorem vneutral_pmap {x : Conf ι ν × Conf ι ν} (h : FollowsWord cs x) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) (hl : l.map Prod.fst = List.ofFn cs) :
    vneutral (fun i => (cs i).e) (pmap cs x) n = Word.neutral (wordOf x.1 x.2 s l) x.2 := by
  have hH := FollowsWord.hits h
  ext y
  rw [mem_vneutral, mem_neutral_wordOf l cs x.1 x.2 s hF hl y]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [hH.vvel_eq i i.2.le]
  exact ⟨fun h1 => h1 i.2, fun h1 _ => h1⟩

/-! ### The neutral shift -/

/-- The state of the shifted start after `j` hits, where `d 0 = 0` and `d (j + 1)` is the
coefficient of the hit `j`. -/
theorem nstate_neutral_shift {x : Conf ι ν × Conf ι ν} (hH : Hits cs x) {k : ℕ} (hk : k ≤ n)
    (y : Conf ι ν) (d : ℕ → ℝ) (hd0 : d 0 = 0)
    (hd : ∀ i : Fin n, (i : ℕ) < k →
      (cs i).e.relVel (vframe (fun i => (cs i).e) (nrel cs x) i y) =
        d (i + 1) • (cs i).e.relVel (nstate cs x i).2) (s : ℝ) :
    ∀ j ≤ k, nstate cs (x.1 + s • y, x.2) j = ((nstate cs x j).1 +
        s • (vframe (fun i => (cs i).e) (nrel cs x) j y - d j • (nstate cs x j).2),
          (nstate cs x j).2) ∧
      htime cs (x.1 + s • y, x.2) j = htime cs x j - s * d j ∧
      ∀ i : Fin n, (i : ℕ) < j → nrel cs (x.1 + s • y, x.2) i = nrel cs x i := by
  intro j
  induction j with
  | zero =>
    intro _
    refine ⟨?_, ?_, fun i hi => absurd hi (by omega)⟩
    · rw [hd0, zero_smul, sub_zero]; rfl
    · rw [hd0, mul_zero, sub_zero]
      unfold htime
      rw [sum_filter_lt_zero, sum_filter_lt_zero]
  | succ j ih =>
    intro hj
    obtain ⟨h1, h2, h3⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) = j := ⟨⟨j, by omega⟩, rfl⟩
    subst hi
    obtain ⟨-, a1, a2⟩ := hH i
    set Q := (nstate cs x i).1 with hQ
    set V := (nstate cs x i).2 with hV
    set G := vframe (fun i => (cs i).e) (nrel cs x) i y with hG
    set τ := (cs i).hitTime (nstate cs x i) with hτ
    have hp : hpos cs x i = Q + τ • V := rfl
    have hz : (cs i).e.relVel (G - d (i + 1) • V) = 0 := by
      rw [map_sub, map_smul, hd i (by omega), sub_self]
    -- the shifted flight reaches the same relative position
    have key : Q + s • (G - d i • V) + (τ - s * (d (i + 1) - d i)) • V =
        hpos cs x i + s • (G - d (i + 1) • V) := by rw [hp]; module
    have hrel : (cs i).rel (hpos cs x i + s • (G - d (i + 1) • V)) = (cs i).rel (hpos cs x i) := by
      rw [(cs i).rel_add_smul, hz, smul_zero, add_zero]
    have ht : (cs i).hitTime (nstate cs (x.1 + s • y, x.2) i) = τ - s * (d (i + 1) - d i) := by
      rw [h1]
      refine (cs i).hitTime_eq ?_ ?_
      · rw [key, hrel, a1]
      · rw [key, hrel]; exact a2
    have hp' : hpos cs (x.1 + s • y, x.2) i = hpos cs x i + s • (G - d (i + 1) • V) := by
      rw [← key, hpos, ht, h1]
    have hr : nrel cs (x.1 + s • y, x.2) i = nrel cs x i := by
      rw [nrel_eq, nrel_eq, hp', hrel]
    have hout : ∀ w, (cs i).out (hpos cs (x.1 + s • y, x.2) i) w = (cs i).out (hpos cs x i) w :=
      fun w => by rw [Contact.out_eq, Contact.out_eq, hp', hrel]
    refine ⟨?_, ?_, fun r hr' => ?_⟩
    · rw [nstate_succ', nstate_succ', hout, hH.vframe_succ]
      have h4 : (cs i).out (hpos cs x i) (G - d (i + 1) • V) = G - d (i + 1) • V := by
        rw [Contact.out_eq, hz, inner_zero_right, mul_zero, zero_smul, sub_zero]
      have h5 : (cs i).out (hpos cs x i) (G - d (i + 1) • V) =
          (cs i).out (hpos cs x i) G - d (i + 1) • (cs i).out (hpos cs x i) V := by
        simp only [Contact.out, map_sub, map_smul]
      rw [h1]
      refine Prod.ext ?_ rfl
      change hpos cs (x.1 + s • y, x.2) i = hpos cs x i +
        s • ((cs i).out (hpos cs x i) G - d (i + 1) • (cs i).out (hpos cs x i) V)
      rw [← h5, h4, hp']
    · rw [htime_succ, htime_succ, h2, ht]; ring
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hr' with h4 | h4
      · exact h3 r h4
      · rw [Fin.ext h4]; exact hr

/-- A translation of the position by a neutral vector of the first `k` hits keeps the directions of
these hits and shifts their times linearly. -/
theorem neutral_shift {x : Conf ι ν × Conf ι ν} (h : FollowsWord cs x) {k : ℕ} (hk : k ≤ n)
    {y : Conf ι ν} (hy : y ∈ vneutral (fun i => (cs i).e) (pmap cs x) k) :
    ∃ c : Fin n → ℝ, (∀ i : Fin n, (i : ℕ) < k →
        (cs i).e.relVel (vframe (fun i => (cs i).e) (nrel cs x) i y) =
          c i • (cs i).e.relVel (vvel (fun i => (cs i).e) (pmap cs x) i)) ∧
      ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i : Fin n, (i : ℕ) < k →
        nrel cs (x.1 + s • y, x.2) i = nrel cs x i ∧
        ntime cs (x.1 + s • y, x.2) i = ntime cs x i - s * c i := by
  have hH := FollowsWord.hits h
  have h1 : ∀ i : Fin n, ∃ a : ℝ, (i : ℕ) < k →
      (cs i).e.relVel (vframe (fun i => (cs i).e) (nrel cs x) i y) =
        a • (cs i).e.relVel (vvel (fun i => (cs i).e) (pmap cs x) i) := by
    intro i
    by_cases hi : (i : ℕ) < k
    · obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 ((mem_vneutral.1 hy).2 i hi)
      exact ⟨a, fun _ => ha.symm⟩
    · exact ⟨0, fun h => absurd h hi⟩
  choose c hc using h1
  refine ⟨c, hc, Eventually.of_forall fun s i hi => ?_⟩
  set d : ℕ → ℝ := fun j => if hj : 0 < j ∧ j - 1 < n then c ⟨j - 1, hj.2⟩ else 0 with hd
  have hd1 : ∀ i : Fin n, d (i + 1) = c i := fun i => by
    simp only [hd, Nat.add_sub_cancel]
    rw [dite_eq_left ⟨Nat.succ_pos _, i.2⟩]
  have h2 := nstate_neutral_shift cs hH hk y d (by simp [hd]) (fun i hi => by
    rw [hd1, hc i hi, hH.vvel_eq i i.2.le]) s (i + 1) hi
  refine ⟨h2.2.2 i (Nat.lt_succ_self _), ?_⟩
  rw [ntime_eq, ntime_eq, h2.2.1, hd1]

/-! ### The variational equations -/

section Variation

variable {cs} {x : Conf ι ν × Conf ι ν}

theorem kick_flow (c : M.Contact) (q V : Conf ι ν) (h : inner ℝ (c.rel q) (c.e.relVel V) ≠ 0) :
    c.kick q V V = 0 := by
  refine kick_eq_zero c q V V ?_
  rw [Contact.contactVar_apply, c.hitVar_self q V h]; module

theorem Hits.frame_inv (h : Hits cs x) (k : ℕ) (w : Conf ι ν) :
    vframeInv (fun i => (cs i).e) (nrel cs x) k (vframe (fun i => (cs i).e) (nrel cs x) k w) = w ∧
      vframe (fun i => (cs i).e) (nrel cs x) k (vframeInv (fun i => (cs i).e) (nrel cs x) k w) = w :=
  have h1 := vframe_props (fun i => (cs i).e)
    (show ∀ r : Fin n, (r : ℕ) < k → nrel cs x r ≠ 0 from fun r _ => h.nrel_ne r)
  ⟨h1.2.1 w, h1.2.2.1 w⟩

/-- The curvature operator in the initial frame is the kick of the contact. -/
theorem Hits.vframe_vtheta (h : Hits cs x) (i : Fin n) (p : Conf ι ν) :
    vframe (fun i => (cs i).e) (nrel cs x) (i + 1) (vtheta (fun i => (cs i).e) (pmap cs x) i p) =
      (cs i).kick (hpos cs x i) (nstate cs x i).2 (vframe (fun i => (cs i).e) (nrel cs x) i p) := by
  change vframe _ _ (i + 1) (vframeInv _ (nrel cs x) (i + 1) ((cs i).e.kickAt (nrel cs x i)
    (vvel (fun i => (cs i).e) (pmap cs x) i) (vframe _ _ i p))) = _
  rw [(h.frame_inv _ _).2, h.vvel_eq i i.2.le]
  rfl

/-- The variations of the position and of the velocity in the initial frame: the position at the
time of the hit `k - 1`, the velocity after this hit. -/
@[expose] noncomputable def pvar (cs : Fin n → M.Contact) (x ξ : Conf ι ν × Conf ι ν) :
    ℕ → Conf ι ν × Conf ι ν
  | 0 => ξ
  | k + 1 => if h : k < n then
      ((pvar cs x ξ k).1 + (cs ⟨k, h⟩).hitTime (nstate cs x k) • (pvar cs x ξ k).2,
        (pvar cs x ξ k).2 + vtheta (fun i => (cs i).e) (pmap cs x) ⟨k, h⟩
          ((pvar cs x ξ k).1 + (cs ⟨k, h⟩).hitTime (nstate cs x k) • (pvar cs x ξ k).2))
      else pvar cs x ξ k

theorem pvar_succ (ξ : Conf ι ν × Conf ι ν) (i : Fin n) :
    pvar cs x ξ (i + 1) =
      ((pvar cs x ξ i).1 + (cs i).hitTime (nstate cs x i) • (pvar cs x ξ i).2,
        (pvar cs x ξ i).2 + vtheta (fun i => (cs i).e) (pmap cs x) i
          ((pvar cs x ξ i).1 + (cs i).hitTime (nstate cs x i) • (pvar cs x ξ i).2)) := by
  rw [pvar, dite_eq_left i.2]

/-- The derivative of the state after `k` hits, up to a multiple of the flow direction. -/
theorem Hits.hasFDerivAt_nstate (h : Hits cs x) : ∀ k ≤ n,
    ∃ L : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν),
      HasFDerivAt (fun y => nstate cs y k) L x ∧ ∀ ξ, ∃ a : ℝ,
        L ξ = (vframe (fun i => (cs i).e) (nrel cs x) k (pvar cs x ξ k).1 + a • (nstate cs x k).2,
          vframe (fun i => (cs i).e) (nrel cs x) k (pvar cs x ξ k).2) := by
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨ContinuousLinearMap.id ℝ _, hasFDerivAt_id x, fun ξ => ⟨0, ?_⟩⟩
    rw [zero_smul, add_zero]; rfl
  | succ k ih =>
    intro hk
    obtain ⟨L, hL, hLξ⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    subst hi
    obtain ⟨-, a1, a2⟩ := h i
    obtain ⟨Lσ, LH, -, hLH, hLH'⟩ := (cs i).hasFDerivAt_hitState (q := (nstate cs x i).1)
      (V := (nstate cs x i).2) (s := (cs i).hitTime (nstate cs x i)) a1 a2
    refine ⟨LH.comp L, ?_, fun ξ => ?_⟩
    · have h1 : HasFDerivAt (fun y => (cs i).hitState (nstate cs y i)) (LH.comp L) x :=
        HasFDerivAt.comp (g := (cs i).hitState) x hLH hL
      exact h1.congr_of_eventuallyEq (Eventually.of_forall fun y => nstate_succ cs y i.2)
    · obtain ⟨a, ha⟩ := hLξ ξ
      refine ⟨a + Lσ (L ξ), ?_⟩
      change LH (L ξ) = _
      rw [hLH']
      generalize Lσ (L ξ) = b
      rw [ha, freeMap_apply, Contact.tangent_apply, nstate_succ', pvar_succ, h.vframe_succ,
        h.vframe_succ, map_add (vframe _ _ (i : ℕ)) (pvar cs x ξ i).2]
      set P := (pvar cs x ξ i).1
      set U := (pvar cs x ξ i).2
      set τ := (cs i).hitTime (nstate cs x i)
      set V := (nstate cs x i).2
      have e1 : vframe (fun i => (cs i).e) (nrel cs x) i P + a • V +
          τ • vframe (fun i => (cs i).e) (nrel cs x) i U =
          vframe (fun i => (cs i).e) (nrel cs x) i (P + τ • U) + a • V := by
        rw [map_add, map_smul]; abel
      have e2 : ∀ u w : Conf ι ν, (cs i).out (hpos cs x i) (u + w) =
          (cs i).out (hpos cs x i) u + (cs i).out (hpos cs x i) w := fun u w => map_add _ u w
      have e3 : ∀ (r : ℝ) (w : Conf ι ν), (cs i).out (hpos cs x i) (r • w) =
          r • (cs i).out (hpos cs x i) w := fun r w => map_smul _ r w
      have e4 := h.vframe_vtheta i (P + τ • U)
      rw [h.vframe_succ] at e4
      change ((cs i).out (hpos cs x i) _, _ + (cs i).kick (hpos cs x i) V _) +
        b • ((cs i).out (hpos cs x i) V, (0 : Conf ι ν)) = _
      rw [e1, e2, e2, e3, e4, map_add ((cs i).kick _ _), map_smul ((cs i).kick _ _),
        kick_flow (cs i) _ V a2.ne]
      refine Prod.ext ?_ ?_
      · change _ + a • _ + b • _ = _ + (a + b) • _
        rw [add_smul, add_assoc]
      · change _ + (_ + a • 0) + b • 0 = _ + _
        rw [smul_zero, smul_zero, add_zero, add_zero]
        rfl

/-- The derivative of the virtual velocity along the states that follow the contacts. -/
theorem fderiv_vvel_pmap (h : FollowsWord cs x) {k : ℕ} (hk : k ≤ n) (ξ : Conf ι ν × Conf ι ν) :
    fderiv ℝ (fun x => vvel (fun i => (cs i).e) (pmap cs x) k) x ξ =
      vframe (fun i => (cs i).e) (nrel cs x) k (pvar cs x ξ k).2 := by
  obtain ⟨L, hL, hLξ⟩ := (FollowsWord.hits h).hasFDerivAt_nstate k hk
  have h1 : HasFDerivAt (fun y => (nstate cs y k).2)
      ((ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν)).comp L) x :=
    HasFDerivAt.comp (g := Prod.snd) x hasFDerivAt_snd hL
  have h2 : (fun y => vvel (fun i => (cs i).e) (pmap cs y) k) =ᶠ[𝓝 x]
      fun y => (nstate cs y k).2 := by
    filter_upwards [(isOpen_followsWord cs).mem_nhds h] with y hy
    exact (FollowsWord.hits hy).vvel_eq k hk
  rw [(h1.congr_of_eventuallyEq h2).fderiv]
  obtain ⟨a, ha⟩ := hLξ ξ
  change (L ξ).2 = _
  rw [ha]

/-- The recursion of the variations in closed form. -/
theorem pvar_eq (ξ : Conf ι ν × Conf ι ν) : ∀ k ≤ n,
    (pvar cs x ξ k).2 = ξ.2 + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < k),
      vtheta (fun i => (cs i).e) (pmap cs x) r (pvar cs x ξ (r + 1)).1 ∧
    (pvar cs x ξ k).1 = ξ.1 + htime cs x k • ξ.2 +
      ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < k), (htime cs x k - ntime cs x r) •
        vtheta (fun i => (cs i).e) (pmap cs x) r (pvar cs x ξ (r + 1)).1 := by
  intro k
  induction k with
  | zero =>
    intro _
    rw [sum_filter_lt_zero, sum_filter_lt_zero, htime, sum_filter_lt_zero, zero_smul, add_zero,
      add_zero, add_zero]
    exact ⟨rfl, rfl⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    subst hi
    have h3 : (pvar cs x ξ (i + 1)).2 = (pvar cs x ξ i).2 +
        vtheta (fun i => (cs i).e) (pmap cs x) i (pvar cs x ξ (i + 1)).1 := by rw [pvar_succ]
    have h4 : (pvar cs x ξ (i + 1)).1 = (pvar cs x ξ i).1 +
        (cs i).hitTime (nstate cs x i) • (pvar cs x ξ i).2 := by rw [pvar_succ]
    constructor
    · rw [h3, h1, sum_filter_lt_succ _ i.2, add_assoc]
    · rw [sum_filter_lt_succ _ i.2]
      change _ = _ + (_ + (htime cs x (i + 1) - ntime cs x i) • _)
      rw [ntime_eq cs x i, sub_self, zero_smul, add_zero, h4, h1, h2, htime_succ]
      set τ := (cs i).hitTime (nstate cs x i)
      have h5 : ∀ g : Fin n → Conf ι ν,
          ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < i),
            (htime cs x i + τ - ntime cs x r) • g r =
          (∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < i),
            (htime cs x i - ntime cs x r) • g r) +
            τ • ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < i), g r := fun g => by
        rw [Finset.smul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun r _ => by module
      rw [h5]
      module

end Variation

/-- The variational equations in the initial frame: the hit `i` adds the impulse `Θ_i p_i`, where
`p_i` is the variation of the position at the time of the hit. -/
theorem variational {x : Conf ι ν × Conf ι ν} (h : FollowsWord cs x) (ξ : Conf ι ν × Conf ι ν) :
    ∃ η : Fin n → Conf ι ν,
      (∀ i, η i = vtheta (fun i => (cs i).e) (pmap cs x) i (ξ.1 + ntime cs x i • ξ.2 +
        ∑ r ∈ Finset.Iio i, (ntime cs x i - ntime cs x r) • η r)) ∧
      ∀ k ≤ n, fderiv ℝ (fun x => vvel (fun i => (cs i).e) (pmap cs x) k) x ξ =
        vframe (fun i => (cs i).e) (nrel cs x) k (ξ.2 + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < k), η r) := by
  refine ⟨fun r => vtheta (fun i => (cs i).e) (pmap cs x) r (pvar cs x ξ (r + 1)).1, fun i => ?_,
    fun k hk => ?_⟩
  · have h1 := (pvar_eq (cs := cs) (x := x) ξ (i + 1) i.2).2
    rw [sum_filter_lt_succ _ i.2] at h1
    change _ = _ + (_ + (htime cs x (i + 1) - ntime cs x i) • _) at h1
    rw [ntime_eq cs x i, sub_self, zero_smul, add_zero, ← ntime_eq cs x i] at h1
    have h2 : Finset.Iio i = Finset.univ.filter (fun r : Fin n => (r : ℕ) < i) := by
      ext r; simp only [Finset.mem_Iio, Finset.mem_filter, Finset.mem_univ, true_and, Fin.lt_def]
    simp only
    rw [h2, ← h1]
  · rw [fderiv_vvel_pmap h hk, (pvar_eq (cs := cs) (x := x) ξ k hk).1]

/-! ### The range of the endpoint map -/

section Range

variable {cs} {x : Conf ι ν × Conf ι ν}

/-- The gain of the pairing at a hit. -/
theorem Hits.theta_pair (h : Hits cs x) (i : Fin n) (p : Conf ι ν) :
    M.massInner (vtheta (fun i => (cs i).e) (pmap cs x) i p) p =
      M.massInner ((cs i).out (hpos cs x i) (vframe (fun i => (cs i).e) (nrel cs x) i p))
        ((cs i).kick (hpos cs x i) (nstate cs x i).2
          (vframe (fun i => (cs i).e) (nrel cs x) i p)) := by
  have h1 := vframe_props (fun i => (cs i).e)
    (show ∀ r : Fin n, (r : ℕ) < i + 1 → nrel cs x r ≠ 0 from fun r _ => h.nrel_ne r)
  rw [← h.vframe_vtheta, ← h.vframe_succ, h1.1, mInner_comm]

theorem Hits.theta_nonneg (h : Hits cs x) (i : Fin n) (p : Conf ι ν) :
    0 ≤ M.massInner (vtheta (fun i => (cs i).e) (pmap cs x) i p) p := by
  rw [h.theta_pair]
  exact kick_nonneg _ _ _ _ (h i).2.1 (h i).2.2

/-- Without a gain of the pairing there is no kick and the relative projection is a multiple of the
relative velocity. -/
theorem Hits.theta_zero (h : Hits cs x) (i : Fin n) (p : Conf ι ν)
    (h0 : M.massInner (vtheta (fun i => (cs i).e) (pmap cs x) i p) p ≤ 0) :
    vtheta (fun i => (cs i).e) (pmap cs x) i p = 0 ∧
      (cs i).e.relVel (vframe (fun i => (cs i).e) (nrel cs x) i p) ∈
        Submodule.span ℝ {(cs i).e.relVel (nstate cs x i).2} := by
  rw [h.theta_pair] at h0
  have h1 := contactVar_eq_zero_of_kick _ _ _ _ (h i).2.1 (h i).2.2 h0
  refine ⟨?_, (contactVar_eq_zero_iff _ _ _ _ (h i).2.2.ne).1 h1⟩
  have h2 := h.vframe_vtheta i p
  rw [kick_eq_zero _ _ _ _ h1] at h2
  rw [← (h.frame_inv (i + 1) (vtheta (fun i => (cs i).e) (pmap cs x) i p)).1, h2, map_zero]

/-- For a pure position variation the pairing is nonnegative, and it vanishes only for a variation
that is never kicked. -/
theorem Hits.pvar_pairing (h : Hits cs x) (p : Conf ι ν) : ∀ k ≤ n,
    0 ≤ M.massInner (pvar cs x (p, 0) k).1 (pvar cs x (p, 0) k).2 ∧
    (M.massInner (pvar cs x (p, 0) k).1 (pvar cs x (p, 0) k).2 ≤ 0 →
      pvar cs x (p, 0) k = (p, 0) ∧ ∀ i : Fin n, (i : ℕ) < k →
        (cs i).e.relVel (vframe (fun i => (cs i).e) (nrel cs x) i p) ∈
          Submodule.span ℝ {(cs i).e.relVel (nstate cs x i).2}) := by
  intro k
  induction k with
  | zero =>
    intro _
    have h1 : pvar cs x (p, 0) 0 = (p, 0) := rfl
    rw [h1]
    exact ⟨(mInner_zero_right p).ge, fun _ => ⟨rfl, fun i hi => absurd hi (by omega)⟩⟩
  | succ k ih =>
    intro hk
    obtain ⟨h1, h2⟩ := ih (by omega)
    obtain ⟨i, hi⟩ : ∃ i : Fin n, (i : ℕ) = k := ⟨⟨k, hk⟩, rfl⟩
    subst hi
    rw [pvar_succ]
    simp only
    generalize pvar cs x (p, 0) i = y at h1 h2 ⊢
    obtain ⟨P, U⟩ := y
    simp only at h1 h2 ⊢
    set τ := (cs i).hitTime (nstate cs x i) with hτ
    have h3 := mul_nonneg (h i).1.le (mInner_self_nonneg (M := M) U)
    rw [← hτ] at h3
    have h4 := h.theta_nonneg i (P + τ • U)
    have h5 : M.massInner (P + τ • U)
        (U + vtheta (fun i => (cs i).e) (pmap cs x) i (P + τ • U)) =
        M.massInner P U + τ * M.massInner U U +
          M.massInner (vtheta (fun i => (cs i).e) (pmap cs x) i (P + τ • U)) (P + τ • U) := by
      rw [mInner_add_right, mInner_comm (P + τ • U) (vtheta _ _ _ _), mInner_add_left P,
        mInner_smul_left]
    rw [h5]
    refine ⟨by positivity, fun h6 => ?_⟩
    obtain ⟨h7, h8⟩ := h2 (by linarith)
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h7
    rw [smul_zero, add_zero] at h4 h6 ⊢
    obtain ⟨h9, h10⟩ := h.theta_zero i P (by
      rw [mInner_zero_right, mInner_zero_right] at h6; linarith)
    refine ⟨by rw [h9, add_zero], fun r hr => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hr with h11 | h11
    · exact h8 r h11
    · rw [Fin.ext h11]; exact h10

end Range

/-- The physical endpoint map has the same range of derivatives as the virtual one. -/
theorem range_vend_pmap {x : Conf ι ν × Conf ι ν} (h : FollowsWord cs x) {k : ℕ} (hk : k ≤ n) :
    LinearMap.range (fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) k) x).toLinearMap =
      LinearMap.range (fderiv ℝ (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z k)
        (pmap cs x)).toLinearMap := by
  have hH := FollowsWord.hits h
  have hg := hH.vgood k
  have hv : DifferentiableAt ℝ (fun z : VPoint ι ν n => vvel (fun i => (cs i).e) z k)
      (pmap cs x) :=
    (contDiffAt_vvel (N := 1) _ fun i hi => (hg i hi).1).differentiableAt one_ne_zero
  have hd : DifferentiableAt ℝ (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z k)
      (pmap cs x) := differentiableAt_fst.prodMk hv
  have hp : DifferentiableAt ℝ (pmap cs) x := hH.contDiffAt_pmap.analyticAt.differentiableAt
  have hc : fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) k) x =
      (fderiv ℝ (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z k) (pmap cs x)).comp
        (fderiv ℝ (pmap cs) x) := fderiv_comp x hd hp
  have hle : LinearMap.range
      (fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) k) x).toLinearMap ≤
      LinearMap.range (fderiv ℝ (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z k)
        (pmap cs x)).toLinearMap := by
    rw [hc]
    rintro _ ⟨ξ, rfl⟩
    exact ⟨_, rfl⟩
  have hD : ∀ ξ : Conf ι ν × Conf ι ν,
      fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) k) x ξ =
        (ξ.2, vframe (fun i => (cs i).e) (nrel cs x) k (pvar cs x ξ k).2) := by
    intro ξ
    have h1 : DifferentiableAt ℝ (fun y => vvel (fun i => (cs i).e) (pmap cs y) k) x :=
      DifferentiableAt.comp (g := fun z : VPoint ι ν n => vvel (fun i => (cs i).e) z k) x hv hp
    have h2 : HasFDerivAt (fun x => vend (fun i => (cs i).e) (pmap cs x) k)
        ((ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν)).prod
          (fderiv ℝ (fun y => vvel (fun i => (cs i).e) (pmap cs y) k) x)) x :=
      hasFDerivAt_snd.prodMk h1.hasFDerivAt
    rw [h2.fderiv, ← fderiv_vvel_pmap h hk ξ]
    rfl
  refine Submodule.eq_of_le_of_finrank_le hle ?_
  -- the derivative on the variations with a position part in `𝒵`
  set D := (fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) k) x).toLinearMap with hDdef
  set T : (M.velSpace × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν) :=
    D ∘ₗ (M.velSpace.subtype.prodMap LinearMap.id) with hT
  have hTa : ∀ a : M.velSpace × Conf ι ν, T a =
      (a.2, vframe (fun i => (cs i).e) (nrel cs x) k (pvar cs x (a.1, a.2) k).2) := fun a => hD _
  have hker : ∀ a ∈ LinearMap.ker T,
      a.2 = 0 ∧ (a.1 : Conf ι ν) ∈ vneutral (fun i => (cs i).e) (pmap cs x) k := by
    rintro ⟨p, w⟩ ha
    rw [LinearMap.mem_ker, hTa] at ha
    obtain ⟨h1, h2⟩ := Prod.mk.inj ha
    simp only at h1 h2
    subst h1
    refine ⟨rfl, mem_vneutral.2 ⟨p.2, ?_⟩⟩
    have h3 := (hH.frame_inv k (pvar cs x (p, 0) k).2).1
    rw [h2, map_zero] at h3
    have h4 := ((hH.pvar_pairing p k hk).2 (by rw [← h3, mInner_zero_right])).2
    intro i hi
    rw [hH.vvel_eq i i.2.le]
    exact h4 i hi
  have h1 := T.finrank_range_add_finrank_ker
  rw [Module.finrank_prod] at h1
  have h2 : finrank ℝ (LinearMap.range T) ≤ finrank ℝ (LinearMap.range D) :=
    Submodule.finrank_mono (LinearMap.range_comp_le_range _ _)
  have h3 : finrank ℝ (LinearMap.ker T) ≤
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) k) := by
    refine LinearMap.finrank_le_finrank_of_injective (f := LinearMap.codRestrict _
      (M.velSpace.subtype ∘ₗ LinearMap.fst ℝ M.velSpace (Conf ι ν) ∘ₗ (LinearMap.ker T).subtype)
      fun a => (hker a.1 a.2).2) ?_
    intro a b hab
    have h4 : ((a.1.1 : M.velSpace) : Conf ι ν) = (b.1.1 : M.velSpace) := by
      have h5 := congrArg Subtype.val hab
      exact h5
    refine Subtype.ext (Prod.ext (Subtype.ext h4) ?_)
    rw [(hker a.1 a.2).1, (hker b.1 b.2).1]
  have h4 := finrank_range_vend (fun i => (cs i).e) hg
  omega


end Phys

alias isOpen_followsWord := Phys.isOpen_followsWord
alias pmap_props := Phys.pmap_props
alias vneutral_pmap := Phys.vneutral_pmap
alias range_vend_pmap := Phys.range_vend_pmap
alias neutral_shift := Phys.neutral_shift
alias variational := Phys.variational

end Model

end HardBallsBox
