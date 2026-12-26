-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.MultipleSingularities
public import HardBallsBox.Proofs.WallTransport

/-!
# Singular trajectories and rich blocks under changes of the speed and translations

Rescaling the velocity changes only the clock of a trajectory, and a translation of the unfolded
torus permutes the contacts and keeps their symbols. So neither changes the number and the type of
the singularities of a state, or the rich blocks of its trajectories.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

namespace Inva

/-! ### The symbols of an orbit do not depend on the speed -/

theorem reflect_smul (e v : Conf ι ν) (c : ℝ) : M.reflect e (c • v) = c • M.reflect e v := by
  unfold reflect
  rw [mInner_smul_left]
  module

theorem symbolsOn_scale_subset {q v : ℝ → Conf ι ν} {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    M.symbolsOn (Ioc a b) (fun t => q (k * t)) (fun t => k • v (k * t)) ⊆
      M.symbolsOn (Ioc (k * a) (k * b)) q v := by
  rintro e ⟨t, ht, vm, ⟨ε, hε, hvm⟩, n, h1, h2, h3⟩
  have hk' := inv_pos.2 hk
  refine ⟨k * t, ⟨mul_lt_mul_of_pos_left ht.1 hk, mul_le_mul_of_nonneg_left ht.2 hk.le⟩, k⁻¹ • vm,
    ⟨k * ε, mul_pos hk hε, fun u hu => ?_⟩, n, h1, ?_, ?_⟩
  · have e1 : k * (k⁻¹ * u) = u := mul_inv_cancel_left₀ hk.ne' u
    have h4 := hvm (k⁻¹ * u) ⟨by
      rw [← mul_lt_mul_iff_right₀ hk, e1, mul_sub]; exact hu.1, by
      rw [← mul_lt_mul_iff_right₀ hk, e1]; exact hu.2⟩
    simp only [e1] at h4
    rw [← h4, inv_smul_smul₀ hk.ne']
  · rw [mInner_smul_left]
    exact mul_neg_of_pos_of_neg hk' h2
  · rw [reflect_smul, ← h3, inv_smul_smul₀ hk.ne']

theorem symbolsOn_scale {q v : ℝ → Conf ι ν} {k : ℝ} (hk : 0 < k) (a b : ℝ) :
    M.symbolsOn (Ioc a b) (fun t => q (k * t)) (fun t => k • v (k * t)) =
      M.symbolsOn (Ioc (k * a) (k * b)) q v := by
  refine (symbolsOn_scale_subset hk a b).antisymm ?_
  have h := symbolsOn_scale_subset (M := M) (q := fun t => q (k * t)) (v := fun t => k • v (k * t))
    (inv_pos.2 hk) (k * a) (k * b)
  simpa only [mul_inv_cancel_left₀ hk.ne', inv_mul_cancel_left₀ hk.ne', inv_smul_smul₀ hk.ne']
    using h

theorem richForward_of_scale {q v : ℝ → Conf ι ν} {k : ℝ} (hk : 0 < k)
    (h : M.RichForward (fun t => q (k * t)) (fun t => k • v (k * t))) : M.RichForward q v := by
  intro a
  obtain ⟨b, hb, h1⟩ := h (k⁻¹ * a)
  rw [symbolsOn_scale hk, mul_inv_cancel_left₀ hk.ne'] at h1
  refine ⟨k * b, ?_, h1⟩
  have h2 := mul_lt_mul_of_pos_left hb hk
  rwa [mul_inv_cancel_left₀ hk.ne'] at h2

theorem richBackward_of_scale {q v : ℝ → Conf ι ν} {k : ℝ} (hk : 0 < k)
    (h : M.RichBackward (fun t => q (k * t)) (fun t => k • v (k * t))) : M.RichBackward q v := by
  intro b
  obtain ⟨a, ha, h1⟩ := h (k⁻¹ * b)
  rw [symbolsOn_scale hk, mul_inv_cancel_left₀ hk.ne'] at h1
  refine ⟨k * a, ?_, h1⟩
  have h2 := mul_lt_mul_of_pos_left ha hk
  rwa [mul_inv_cancel_left₀ hk.ne'] at h2

/-! ### Translations of the unfolded torus -/

theorem urel_eq (e : M.Symbol) (q : Conf ι ν) (n : Fin ν → ℤ) :
    M.urel q e.i e.j e.ε n = e.relVel q - M.shiftVec n := by
  ext s
  simp [urel, relVel_apply, shiftVec]

/-- A translation shifts the lattice label of every contact and keeps the normals. -/
theorem exists_shift {h : Conf ι ν} (hh : h ∈ M.utranslations) :
    ∃ k : M.Symbol → Fin ν → ℤ, ∀ (e : M.Symbol) (q : Conf ι ν) (n : Fin ν → ℤ),
      M.urel (q + h) e.i e.j e.ε n = M.urel q e.i e.j e.ε (n - k e) := by
  choose k hk using Tran.relVel_translation (M := M) hh
  refine ⟨k, fun e q n => ?_⟩
  rw [urel_eq, urel_eq, map_add, hk]
  ext s
  simp [shiftVec]
  ring

theorem symbolsOn_translation_subset {h : Conf ι ν} (hh : h ∈ M.utranslations) (I : Set ℝ)
    (q v : ℝ → Conf ι ν) : M.symbolsOn I q v ⊆ M.symbolsOn I (fun t => q t + h) v := by
  obtain ⟨k, hk⟩ := exists_shift (M := M) hh
  rintro e ⟨t, ht, vm, hvm, n, h1, h2, h3⟩
  have hact : ∀ e' n', M.UActive (q t + h) e' n' ↔ M.UActive (q t) e' (n' - k e') := by
    intro e' n'
    unfold UActive
    rw [hk]
  have hnor : M.unormal (q t + h) e (n + k e) = M.unormal (q t) e n := by
    unfold unormal
    rw [hk, add_sub_cancel_right]
  refine ⟨t, ht, vm, hvm, n + k e, fun e' n' => ?_, ?_, ?_⟩
  · change M.UActive (q t + h) e' n' ↔ _
    rw [hact, h1]
    refine and_congr_right fun he => ?_
    subst he
    exact sub_eq_iff_eq_add
  · change M.massInner vm (M.unormal (q t + h) e (n + k e)) < 0
    rw [hnor]; exact h2
  · change v t = M.reflect (M.unormal (q t + h) e (n + k e)) vm
    rw [hnor]; exact h3

theorem symbolsOn_translation {h : Conf ι ν} (hh : h ∈ M.utranslations) (I : Set ℝ)
    (q v : ℝ → Conf ι ν) : M.symbolsOn I (fun t => q t + h) v = M.symbolsOn I q v := by
  refine subset_antisymm ?_ (symbolsOn_translation_subset hh I q v)
  have h1 := symbolsOn_translation_subset (M.utranslations.neg_mem hh) I (fun t => q t + h) v
  simpa only [add_neg_cancel_right] using h1

theorem richForward_of_translation {h : Conf ι ν} (hh : h ∈ M.utranslations) {q v : ℝ → Conf ι ν}
    (H : M.RichForward (fun t => q t + h) v) : M.RichForward q v := by
  intro a
  obtain ⟨b, hb, h1⟩ := H a
  rw [symbolsOn_translation hh] at h1
  exact ⟨b, hb, h1⟩

theorem richBackward_of_translation {h : Conf ι ν} (hh : h ∈ M.utranslations) {q v : ℝ → Conf ι ν}
    (H : M.RichBackward (fun t => q t + h) v) : M.RichBackward q v := by
  intro b
  obtain ⟨a, ha, h1⟩ := H b
  rw [symbolsOn_translation hh] at h1
  exact ⟨a, ha, h1⟩

section Contacts

variable {h : Conf ι ν} {f : M.Contact ≃ M.Contact}
  (hf : ∀ c q, (f c).e = c.e ∧ c.rel (q + h) = (f c).rel q)

include hf

theorem only_translation {c : M.Contact} {q : Conf ι ν} (H : (f c).Only q) : c.Only (q + h) := by
  refine ⟨by rw [(hf c q).2]; exact H.1, fun c' hc' => ?_⟩
  rw [(hf c' q).2]
  exact H.2 _ (f.injective.ne hc')

theorem out_translation (c : M.Contact) (q V : Conf ι ν) :
    c.out (q + h) V = (f c).out q V := by
  unfold Contact.out
  rw [(hf c q).2, (hf c q).1]

theorem inner_translation (c : M.Contact) (q V : Conf ι ν) :
    inner ℝ (c.rel (q + h)) (c.e.relVel V) = inner ℝ ((f c).rel q) ((f c).e.relVel V) := by
  rw [(hf c q).2, (hf c q).1]

theorem altOut_translation (c c' : M.Contact) (q V : Conf ι ν) (m : ℕ) :
    altOut c c' (q + h) V m = altOut (f c) (f c') q V m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    change (if Even m then c else c').out (q + h) (altOut c c' (q + h) V m) =
      (if Even m then f c else f c').out q (altOut (f c) (f c') q V m)
    rw [ih, out_translation hf, apply_ite f]

theorem alternating_translation (c c' : M.Contact) (q V : Conf ι ν) (k : ℕ) :
    inner ℝ ((if Even k then c else c').rel (q + h))
        ((if Even k then c else c').e.relVel (altOut c c' (q + h) V k)) =
      inner ℝ ((if Even k then f c else f c').rel q)
        ((if Even k then f c else f c').e.relVel (altOut (f c) (f c') q V k)) := by
  rw [inner_translation hf, altOut_translation hf, apply_ite f]

theorem simple_translation {q V : Conf ι ν} (H : M.SimpleSingular q V) :
    M.SimpleSingular (q + h) V := by
  rcases H with ⟨c, h1, h2, h3⟩ | ⟨c₁, c₂, h1, h2, h3, h4, h5, h6, h7⟩
  · obtain ⟨d, rfl⟩ := f.surjective c
    refine Or.inl ⟨d, only_translation hf h1, ?_, ?_⟩
    · rw [inner_translation hf]; exact h2
    · rw [← (hf d q).1]; exact h3
  · obtain ⟨d₁, rfl⟩ := f.surjective c₁
    obtain ⟨d₂, rfl⟩ := f.surjective c₂
    refine Or.inr ⟨d₁, d₂, fun h0 => h1 (congrArg f h0), ?_, ?_, fun c hc hc' => ?_, ?_, ?_, ?_⟩
    · rw [(hf d₁ q).2]; exact h2
    · rw [(hf d₂ q).2]; exact h3
    · rw [(hf c q).2]; exact h4 _ (f.injective.ne hc) (f.injective.ne hc')
    · rw [(hf d₁ q).2, (hf d₂ q).2, ← (hf d₁ q).1, ← (hf d₂ q).1]; exact h5
    · rw [inner_translation hf]; exact h6
    · rw [inner_translation hf]; exact h7

theorem branch_translation {q V V' : Conf ι ν} (H : M.IsBranch q V V') :
    M.IsBranch (q + h) V V' := by
  obtain ⟨h1, h2, h3⟩ := H
  refine ⟨simple_translation hf h1, simple_translation hf h2, ?_⟩
  rcases h3 with ⟨h3, c, hc⟩ | ⟨c, c', m, hne, hc, hc', hm, h4, hlt⟩
  · obtain ⟨d, rfl⟩ := f.surjective c
    exact Or.inl ⟨h3, d, only_translation hf hc⟩
  · obtain ⟨d, rfl⟩ := f.surjective c
    obtain ⟨d', rfl⟩ := f.surjective c'
    refine Or.inr ⟨d, d', m, fun h0 => hne (congrArg f h0), ?_, ?_, hm, ?_, fun k hk => ?_⟩
    · rw [(hf d q).2]; exact hc
    · rw [(hf d' q).2]; exact hc'
    · rw [altOut_translation hf]; exact h4
    · rw [alternating_translation hf]; exact hlt k hk

theorem noTangency_translation {q V : Conf ι ν} (H : M.NoInternalTangency q V) :
    M.NoInternalTangency (q + h) V := by
  intro c c' hne hc hc'
  rw [(hf c q).2] at hc
  rw [(hf c' q).2] at hc'
  obtain ⟨m, hm, h1, h2⟩ := H (f c) (f c') (f.injective.ne hne) hc hc'
  refine ⟨m, hm, ?_, fun k hk => ?_⟩
  · rw [altOut_translation hf]; exact simple_translation hf h1
  · rw [alternating_translation hf]; exact h2 k hk

end Contacts

theorem isSingularTrajectory_translation {h : Conf ι ν} (hh : h ∈ M.utranslations)
    {q v : ℝ → Conf ι ν} {t₀ : ℝ} (H : M.IsSingularTrajectory q v t₀) :
    M.IsSingularTrajectory (fun t => q t + h) v t₀ := by
  obtain ⟨f, hf⟩ := Tran.exists_contact_perm (M := M) hh
  obtain ⟨h1, h2, V, ε, hε, h3, h4, h5⟩ := H
  rw [regularOn_iff] at h1 h2
  refine ⟨(regularOn_iff _ _ _).2 fun t ht => Tran.regularAt_translation hh (h1 t ht),
    (regularOn_iff _ _ _).2 fun t ht => Tran.regularAt_translation hh (h2 t ht), V, ε, hε,
    fun u hu => ⟨(h3 u hu).1, ?_⟩, fun u hu => ⟨(h4 u hu).1, ?_⟩, branch_translation hf h5⟩
  · simp only [(h3 u hu).2]; abel
  · simp only [(h4 u hu).2]; abel

/-- The property of having at most one singularity is invariant under translations. -/
theorem atMostOne_translation {h : Conf ι ν} (hh : h ∈ M.utranslations) {x : M.LState}
    (H : M.AtMostOneSingularity x) : M.AtMostOneSingularity ((x.1 + h, x.2) : M.LState) := by
  obtain ⟨f, hf⟩ := Tran.exists_contact_perm (M := M) hh
  obtain ⟨g, hg⟩ := Tran.exists_contact_perm (M := M) (M.utranslations.neg_mem hh)
  have hback : ∀ {q V V' : Conf ι ν}, M.IsBranch (q + h) V V' → M.IsBranch q V V' := by
    intro q V V' hb
    simpa only [add_neg_cancel_right] using branch_translation hg hb
  have hz : ∀ {q v : ℝ → Conf ι ν}, (q 0, v 0) = (x.1, x.2.1) →
      ((q 0 + h, v 0) : Conf ι ν × Conf ι ν) = (x.1 + h, x.2.1) := by
    intro q v h0
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    rw [h1, h2]
  rcases H with ⟨q, v, hreg, h0⟩ | ⟨q, v, t₀, hs, h0, hf', hp, hn, hn'⟩
  · rw [regularOn_iff] at hreg
    exact Or.inl ⟨fun s => q s + h, v, (regularOn_iff _ _ _).2 fun t ht =>
      Tran.regularAt_translation hh (hreg t ht), hz h0⟩
  refine Or.inr ⟨fun s => q s + h, v, t₀, isSingularTrajectory_translation hh hs, hz h0,
    fun ht V V' hV hb => ?_, fun ht V hb => ?_, fun ht V hV => ?_, fun ht => ?_⟩
  · obtain ⟨q₂, v₂, b1, b2, b3⟩ := hf' ht V V' hV (hback hb)
    exact ⟨fun s => q₂ s + h, v₂, isSingularTrajectory_translation hh b1, hz b2, b3⟩
  · obtain ⟨q₂, v₂, b1, b2, b3⟩ := hp ht V (hback hb)
    exact ⟨fun s => q₂ s + h, v₂, isSingularTrajectory_translation hh b1, hz b2, b3⟩
  · exact noTangency_translation hf (hn ht V hV)
  · exact noTangency_translation hf (hn' ht)

end Inva

end Model

end HardBallsBox
