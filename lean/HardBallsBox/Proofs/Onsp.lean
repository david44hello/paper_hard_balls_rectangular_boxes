-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.Mass

/-!
# The orthogonal non-splitting property

For three or more balls the normal spaces of a set of collision symbols do not split orthogonally
exactly when the collision graph is connected and parity-unbalanced along every axis with walls.
For two balls the exceptions are the antipodal pairs of parities.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : ℕ} {M : Model ι ν}

/-- On a connected collision graph that is unbalanced along every axis with walls, the only vector
of `𝒵` with vanishing relative projections is zero. -/
theorem relVel_eq_zero_of_connected (T : Set M.Symbol) (hconn : M.SymbolsConnected T)
    (hbal : ∀ s ∈ M.box, ¬ M.ParityBalanced T s) (w : Conf ι ν) (hw : w ∈ M.velSpace)
    (h : ∀ e ∈ T, e.relVel w = 0) : w = 0 := by
  have h1 : ∀ e ∈ T, ∀ s, w e.i s = ((e.ε s : ℤ) : ℝ) * w e.j s := fun e he s => by
    have := congrArg (fun x : EuclideanSpace ℝ (Fin ν) => x s) (h e he)
    simp only [relVel_apply] at this
    exact sub_eq_zero.1 this
  funext a
  ext s
  by_cases hs : s ∈ M.box
  · by_contra hne
    change w a s ≠ 0 at hne
    have habs : ∀ b, |w b s| = |w a s| := by
      intro b
      induction hconn a b with
      | refl => rfl
      | tail _ hbc ih =>
        obtain ⟨e, he, h2⟩ := hbc
        have h3 : |w e.i s| = |w e.j s| := by
          rw [h1 e he s, abs_mul]
          rcases Int.units_eq_one_or (e.ε s) with h | h <;> simp [h]
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← h3, ih]
        · rw [h3, ih]
    have hb0 : ∀ b, w b s ≠ 0 := fun b hb => by
      have := habs b; rw [hb, abs_zero] at this; exact hne (abs_eq_zero.1 this.symm)
    refine hbal s hs ⟨fun b => if 0 < w b s then 1 else -1, fun e he => ?_⟩
    have h2 := h1 e he s
    have h3 := hb0 e.i
    have h4 := hb0 e.j
    rcases lt_or_gt_of_ne h3 with h3 | h3 <;> rcases lt_or_gt_of_ne h4 with h4 | h4 <;>
      rcases Int.units_eq_one_or (e.ε s) with h5 | h5 <;>
      simp only [h5, Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul]
        at h2 <;>
      first
      | (exfalso; linarith)
      | simp [h5, h3, h4, not_lt.2 h3.le, not_lt.2 h4.le]
      | simp [h5, h3, h4, not_lt.2 h3.le]
      | simp [h5, h3, h4, not_lt.2 h4.le]
      | simp [h5, h3, h4]
  · have hconst : ∀ b, w b s = w a s := by
      intro b
      induction hconn a b with
      | refl => rfl
      | tail _ hbc ih =>
        obtain ⟨e, he, h2⟩ := hbc
        have h3 : w e.i s = w e.j s := by rw [h1 e he s, e.parity s hs]; simp
        rcases h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← h3, ih]
        · rw [h3, ih]
    have h2 := hw s hs
    simp only [hconst, ← Finset.sum_mul] at h2
    have h3 : 0 < ∑ i, M.mass i := Finset.sum_pos (fun i _ => M.mass_pos i) ⟨a, Finset.mem_univ a⟩
    exact (mul_eq_zero.1 h2).resolve_left h3.ne'

/-- A vector of `𝒵` that is orthogonal to all normal spaces and is supported on one axis gives a
splitting. -/
theorem not_hasONSP_of_axis (hν : 2 ≤ ν) (T : Set M.Symbol) {a b : ι} (hab : a ≠ b) (s₀ : Fin ν)
    (w : Conf ι ν) (hw : w ∈ M.velSpace) (hw0 : w ≠ 0) (hs : ∀ i s, s ≠ s₀ → w i s = 0)
    (h : ∀ e ∈ T, e.relVel w = 0) : ¬ M.HasONSP T := by
  intro hT
  obtain ⟨t, ht⟩ : ∃ t : Fin ν, t ≠ s₀ := by
    have : Nontrivial (Fin ν) := Fin.nontrivial_iff_two_le.2 hν
    exact exists_ne s₀
  let e₀ : M.Symbol := ⟨a, b, fun _ => 1, hab, fun _ _ => rfl⟩
  have hperp : e₀.gen t ∈ M.massOrtho (Submodule.span ℝ {w}) := by
    refine ⟨gen_mem_velSpace e₀ t, fun x hx => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx
    rw [mInner_smul_right, mInner_comm, mInner_gen, hs _ _ ht, hs _ _ ht]; simp
  refine hT ⟨M.massOrtho (Submodule.span ℝ {w}), Submodule.span ℝ {w}, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0; rw [h0] at hperp; exact gen_ne_zero e₀ t ((Submodule.mem_bot ℝ).1 hperp)
  · rwa [Ne, Submodule.span_singleton_eq_bot]
  · apply le_antisymm
    · refine sup_le (fun u hu => hu.1) ?_
      rw [Submodule.span_singleton_le_iff_mem]; exact hw
    · intro u hu
      obtain ⟨c, hc, h1⟩ := M.exists_decomp (Submodule.span ℝ {w}) u
      have hcw : c ∈ M.velSpace :=
        (Submodule.span_singleton_le_iff_mem _ _).2 hw hc
      rw [← sub_add_cancel u c]
      exact Submodule.add_mem_sup ⟨M.velSpace.sub_mem hu hcw, h1⟩ hc
  · exact fun u hu x hx => hu.2 x hx
  · intro e he
    left
    intro x hx
    refine ⟨normalSpace_le e hx, fun y hy => ?_⟩
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
    rw [mInner_smul_right, mInner_comm, (relVel_eq_zero_iff e w).1 (h e he) x hx, mul_zero]

/-- A vertex signing that balances an axis with walls gives a vector orthogonal to all normal
spaces. -/
theorem exists_vector_of_balanced (T : Set M.Symbol) (a : ι) {s₀ : Fin ν} (hs₀ : s₀ ∈ M.box)
    (hbal : M.ParityBalanced T s₀) : ∃ w : Conf ι ν, w ∈ M.velSpace ∧ w ≠ 0 ∧
      (∀ i s, s ≠ s₀ → w i s = 0) ∧ ∀ e ∈ T, e.relVel w = 0 := by
  obtain ⟨σ, hσ⟩ := hbal
  refine ⟨fun i => EuclideanSpace.single s₀ ((σ i : ℤ) : ℝ), fun s hs => ?_, fun h => ?_,
    fun i s hs => by simp [PiLp.single_apply, hs], fun e he => ?_⟩
  · have : s ≠ s₀ := fun h => hs (h ▸ hs₀)
    simp [PiLp.single_apply, this]
  · have := congrArg (fun x : EuclideanSpace ℝ (Fin ν) => x s₀) (congrFun h a)
    rcases Int.units_eq_one_or (σ a) with h' | h' <;> simp [PiLp.single_apply, h'] at this
  · ext s
    rw [relVel_apply]
    by_cases hs : s = s₀
    · subst hs
      rw [hσ e he]
      rcases Int.units_eq_one_or (σ e.i) with h | h <;>
        rcases Int.units_eq_one_or (σ e.j) with h' | h' <;> simp [PiLp.single_apply, h, h']
    · simp [PiLp.single_apply, hs]

variable (M)

set_option maxHeartbeats 800000 in
/-- **Theorem 3.1 (1).** -/
theorem hasONSP_iff (hν : 2 ≤ ν) (hN : 3 ≤ Fintype.card ι) (T : Set M.Symbol) :
    M.HasONSP T ↔ M.SymbolsConnected T ∧ ∀ s ∈ M.box, ¬ M.ParityBalanced T s := by
  constructor
  · intro hT
    constructor
    · by_contra hconn
      unfold SymbolsConnected at hconn
      push Not at hconn
      obtain ⟨a, b, hab⟩ := hconn
      set V : Set ι := {c | Relation.ReflTransGen
        (fun u w => ∃ e ∈ T, (e.i = u ∧ e.j = w) ∨ (e.i = w ∧ e.j = u)) a c} with hV
      have haV : a ∈ V := Relation.ReflTransGen.refl
      have hbV : b ∉ V := hab
      have hne : a ≠ b := fun h => hab (h ▸ Relation.ReflTransGen.refl)
      have hsplit : ∀ e ∈ T, (e.i ∈ V ↔ e.j ∈ V) := fun e he =>
        ⟨fun h => Relation.ReflTransGen.tail h ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩,
          fun h => Relation.ReflTransGen.tail h ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩⟩
      classical
      by_cases hbox : ∃ s₀, s₀ ∉ M.box
      · -- the difference of the mean velocities of the two parts, along a periodic axis
        obtain ⟨s₀, hs₀⟩ := hbox
        set m₁ := ∑ i, if i ∈ V then M.mass i else 0 with hm₁
        set m₂ := ∑ i, if i ∈ V then 0 else M.mass i with hm₂
        have h1 : 0 < m₁ := Finset.sum_pos' (fun i _ => by
          split_ifs <;> [exact (M.mass_pos i).le; exact le_rfl])
          ⟨a, Finset.mem_univ a, by rw [ite_eq_left haV]; exact M.mass_pos a⟩
        have h2 : 0 < m₂ := Finset.sum_pos' (fun i _ => by
          split_ifs <;> [exact le_rfl; exact (M.mass_pos i).le])
          ⟨b, Finset.mem_univ b, by rw [ite_eq_right hbV]; exact M.mass_pos b⟩
        refine not_hasONSP_of_axis hν T hne s₀
          (fun i => EuclideanSpace.single s₀ (if i ∈ V then m₁⁻¹ else -m₂⁻¹)) ?_ ?_ ?_ ?_ hT
        · intro s hs
          by_cases h : s = s₀
          · subst h
            have h3 : ∀ i, M.mass i * (EuclideanSpace.single s (if i ∈ V then m₁⁻¹ else -m₂⁻¹) :
                EuclideanSpace ℝ (Fin ν)) s =
                (if i ∈ V then M.mass i else 0) * m₁⁻¹ - (if i ∈ V then 0 else M.mass i) * m₂⁻¹ := by
              intro i
              by_cases hi : i ∈ V <;> simp [PiLp.single_apply, hi]
            rw [Finset.sum_congr rfl fun i _ => h3 i, Finset.sum_sub_distrib, ← Finset.sum_mul,
              ← Finset.sum_mul, ← hm₁, ← hm₂, mul_inv_cancel₀ h1.ne', mul_inv_cancel₀ h2.ne',
              sub_self]
          · simp [PiLp.single_apply, h]
        · intro h
          have := congrArg (fun x : EuclideanSpace ℝ (Fin ν) => x s₀) (congrFun h a)
          simp [PiLp.single_apply, haV, h1.ne'] at this
        · intro i s hs; simp [PiLp.single_apply, hs]
        · intro e he
          ext s
          rw [relVel_apply]
          by_cases h : s = s₀
          · subst h
            have h3 := hsplit e he
            by_cases hi : e.i ∈ V
            · simp [PiLp.single_apply, hi, h3.1 hi, e.parity s hs₀]
            · have hj : e.j ∉ V := fun h => hi (h3.2 h)
              simp [PiLp.single_apply, hi, hj, e.parity s hs₀]
          · simp [PiLp.single_apply, h]
      · -- all axes have walls: the velocities supported on the two parts
        push Not at hbox
        have hZ : ∀ u : Conf ι ν, u ∈ M.velSpace := fun u s hs => (hs (hbox s)).elim
        let B₁ : Submodule ℝ (Conf ι ν) :=
          { carrier := {u | ∀ i ∉ V, u i = 0}
            zero_mem' := fun i _ => rfl
            add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
            smul_mem' := fun c x hx i hi => by simp [hx i hi] }
        let B₂ : Submodule ℝ (Conf ι ν) :=
          { carrier := {u | ∀ i ∈ V, u i = 0}
            zero_mem' := fun i _ => rfl
            add_mem' := fun {x y} hx hy i hi => by simp [hx i hi, hy i hi]
            smul_mem' := fun c x hx i hi => by simp [hx i hi] }
        set s₀ : Fin ν := ⟨0, by omega⟩
        have hone : (EuclideanSpace.single s₀ (1 : ℝ) : EuclideanSpace ℝ (Fin ν)) ≠ 0 := by
          intro h; have := congrArg (fun x : EuclideanSpace ℝ (Fin ν) => x s₀) h
          simp [PiLp.single_apply] at this
        refine hT ⟨B₁, B₂, ?_, ?_, ?_, ?_, ?_⟩
        · intro h
          have h1 : (Pi.single a (EuclideanSpace.single s₀ (1 : ℝ)) : Conf ι ν) ∈ B₁ :=
            fun i hi => Pi.single_eq_of_ne (by rintro rfl; exact hi haV) _
          rw [h, Submodule.mem_bot] at h1
          exact hone (by simpa using congrFun h1 a)
        · intro h
          have h1 : (Pi.single b (EuclideanSpace.single s₀ (1 : ℝ)) : Conf ι ν) ∈ B₂ :=
            fun i hi => Pi.single_eq_of_ne (by rintro rfl; exact hbV hi) _
          rw [h, Submodule.mem_bot] at h1
          exact hone (by simpa using congrFun h1 b)
        · apply le_antisymm (fun u _ => hZ u)
          intro u _
          refine Submodule.mem_sup.2 ⟨fun i => if i ∈ V then u i else 0, fun i hi => by simp [hi],
            fun i => if i ∈ V then 0 else u i, fun i hi => by simp [hi], ?_⟩
          funext i; by_cases hi : i ∈ V <;> simp [hi]
        · intro u hu w hw
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i ∈ V
          · rw [hw i hi, inner_zero_right, mul_zero]
          · rw [hu i hi, inner_zero_left, mul_zero]
        · intro e he
          have h3 := hsplit e he
          by_cases hi : e.i ∈ V
          · left
            rw [Symbol.normalSpace, Submodule.span_le]
            rintro _ ⟨s, rfl⟩ i hiV
            have h4 : i ≠ e.i := fun h => hiV (h ▸ hi)
            have h5 : i ≠ e.j := fun h => hiV (h ▸ h3.1 hi)
            simp [Symbol.gen, h4, h5]
          · right
            rw [Symbol.normalSpace, Submodule.span_le]
            rintro _ ⟨s, rfl⟩ i hiV
            have h4 : i ≠ e.i := fun h => hi (h ▸ hiV)
            have h5 : i ≠ e.j := fun h => hi (h3.2 (h ▸ hiV))
            simp [Symbol.gen, h4, h5]
    · intro s hs hbal
      obtain ⟨a, b, hab⟩ : ∃ a b : ι, a ≠ b :=
        Fintype.exists_pair_of_one_lt_card (by omega)
      obtain ⟨w, h1, h2, h3, h4⟩ := exists_vector_of_balanced T a hs hbal
      exact not_hasONSP_of_axis hν T hab s w h1 h2 h3 h4 hT
  · rintro ⟨hconn, hbal⟩ ⟨B₁, B₂, h1, h2, hsup, horth, hT⟩
    set s₀ : Fin ν := ⟨0, by omega⟩
    -- symbols that share exactly one ball do not lie in different parts
    have hshare : ∀ e e' : M.Symbol, e.normalSpace ≤ B₁ → e'.normalSpace ≤ B₂ →
        ¬ ((e.i = e'.i ∧ e.j ≠ e'.j) ∨ (e.i = e'.j ∧ e.j ≠ e'.i) ∨ (e.j = e'.i ∧ e.i ≠ e'.j) ∨
          (e.j = e'.j ∧ e.i ≠ e'.i)) := fun e e' he he' h =>
      mInner_gen_ne_zero e e' s₀ h (horth _ (he (gen_mem e s₀)) _ (he' (gen_mem e' s₀)))
    -- no ball is touched by symbols of both parts
    have hvertex : ∀ e ∈ T, ∀ e' ∈ T, e.normalSpace ≤ B₁ → e'.normalSpace ≤ B₂ →
        ¬ (e.i = e'.i ∨ e.i = e'.j ∨ e.j = e'.i ∨ e.j = e'.j) := by
      intro e _ e' _ hB hB' h
      have h3 := hshare e e' hB hB'
      have hpar : (e.i = e'.i ∧ e.j = e'.j) ∨ (e.i = e'.j ∧ e.j = e'.i) := by
        push Not at h3
        rcases h with h | h | h | h
        · exact Or.inl ⟨h, h3.1 h⟩
        · exact Or.inr ⟨h, h3.2.1 h⟩
        · exact Or.inr ⟨h3.2.2.1 h, h⟩
        · exact Or.inl ⟨h3.2.2.2 h, h⟩
      -- a third symbol leaves the common pair
      obtain ⟨c, hc⟩ : ∃ c, c ∉ ({e.i, e.j} : Finset ι) := by
        by_contra hcon
        push Not at hcon
        have h4 : Finset.univ ⊆ ({e.i, e.j} : Finset ι) := fun c _ => hcon c
        have h5 := (Finset.card_le_card h4).trans Finset.card_le_two
        rw [Finset.card_univ] at h5
        omega
      have hleave : ∀ x, Relation.ReflTransGen
          (fun u w => ∃ e ∈ T, (e.i = u ∧ e.j = w) ∨ (e.i = w ∧ e.j = u)) e.i x →
          x ∉ ({e.i, e.j} : Finset ι) → ∃ f ∈ T,
          (f.i ∈ ({e.i, e.j} : Finset ι) ∧ f.j ∉ ({e.i, e.j} : Finset ι)) ∨
          (f.j ∈ ({e.i, e.j} : Finset ι) ∧ f.i ∉ ({e.i, e.j} : Finset ι)) := by
        intro x hx
        induction hx with
        | refl => intro h; exact (h (by simp)).elim
        | @tail y z _ hyz ih =>
          intro hz
          by_cases hy : y ∈ ({e.i, e.j} : Finset ι)
          · obtain ⟨f, hf, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hyz
            · exact ⟨f, hf, Or.inl ⟨hy, hz⟩⟩
            · exact ⟨f, hf, Or.inr ⟨hy, hz⟩⟩
          · exact ih hy
      obtain ⟨f, hf, hf'⟩ := hleave c (hconn e.i c) hc
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hf'
      rcases hT f hf with hfB | hfB
      · refine hshare f e' hfB hB' ?_
        rcases hpar with ⟨p1, p2⟩ | ⟨p1, p2⟩ <;> rw [p1, p2] at hf'
        · rcases hf' with ⟨q1 | q1, q2, q3⟩ | ⟨q1 | q1, q2, q3⟩
          · exact Or.inl ⟨q1, q3⟩
          · exact Or.inr (Or.inl ⟨q1, q2⟩)
          · exact Or.inr (Or.inr (Or.inl ⟨q1, q3⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨q1, q2⟩))
        · rcases hf' with ⟨q1 | q1, q2, q3⟩ | ⟨q1 | q1, q2, q3⟩
          · exact Or.inr (Or.inl ⟨q1, q3⟩)
          · exact Or.inl ⟨q1, q2⟩
          · exact Or.inr (Or.inr (Or.inr ⟨q1, q3⟩))
          · exact Or.inr (Or.inr (Or.inl ⟨q1, q2⟩))
      · refine hshare e f hB hfB ?_
        rcases hf' with ⟨q1 | q1, q2, q3⟩ | ⟨q1 | q1, q2, q3⟩
        · exact Or.inl ⟨q1.symm, fun h => q3 h.symm⟩
        · exact Or.inr (Or.inr (Or.inl ⟨q1.symm, fun h => q2 h.symm⟩))
        · exact Or.inr (Or.inl ⟨q1.symm, fun h => q3 h.symm⟩)
        · exact Or.inr (Or.inr (Or.inr ⟨q1.symm, fun h => q2 h.symm⟩))
    -- one part contains no normal space, and is then orthogonal to all of them
    have hzero : ∀ B : Submodule ℝ (Conf ι ν), B ≤ M.velSpace →
        (∀ e ∈ T, ∀ u ∈ B, ∀ x ∈ e.normalSpace, M.massInner u x = 0) → B = ⊥ := by
      intro B hB h
      rw [Submodule.eq_bot_iff]
      exact fun u hu => relVel_eq_zero_of_connected T hconn hbal u (hB hu) fun e he =>
        (relVel_eq_zero_iff e u).2 (h e he u hu)
    have hB1 : B₁ ≤ M.velSpace := hsup ▸ le_sup_left
    have hB2 : B₂ ≤ M.velSpace := hsup ▸ le_sup_right
    by_cases hE1 : ∃ e ∈ T, e.normalSpace ≤ B₁
    · by_cases hE2 : ∃ e ∈ T, e.normalSpace ≤ B₂
      · obtain ⟨e, he, heB⟩ := hE1
        obtain ⟨e', he', heB'⟩ := hE2
        have key : ∀ x, Relation.ReflTransGen
            (fun u w => ∃ e ∈ T, (e.i = u ∧ e.j = w) ∨ (e.i = w ∧ e.j = u)) e.i x →
            ∃ f ∈ T, f.normalSpace ≤ B₁ ∧ (f.i = x ∨ f.j = x) := by
          intro x hx
          induction hx with
          | refl => exact ⟨e, he, heB, Or.inl rfl⟩
          | @tail y z _ hyz ih =>
            obtain ⟨f, hf, hfB, hfy⟩ := ih
            obtain ⟨g, hg, hgyz⟩ := hyz
            rcases hT g hg with h | h
            · exact ⟨g, hg, h, by rcases hgyz with ⟨_, h⟩ | ⟨h, _⟩ <;> simp [h]⟩
            · refine (hvertex f hf g hg hfB h ?_).elim
              rcases hgyz with ⟨h3, _⟩ | ⟨_, h3⟩ <;> rcases hfy with h4 | h4 <;> simp [h3, h4]
        obtain ⟨f, hf, hfB, hfx⟩ := key e'.i (hconn e.i e'.i)
        exact hvertex f hf e' he' hfB heB' (by rcases hfx with h | h <;> simp [h])
      · push Not at hE2
        exact h2 (hzero B₂ hB2 fun e he u hu x hx => by
          rw [mInner_comm]
          exact horth x (((hT e he).resolve_right (hE2 e he)) hx) u hu)
    · push Not at hE1
      exact h1 (hzero B₁ hB1 fun e he u hu x hx =>
        horth u hu x (((hT e he).resolve_left (hE1 e he)) hx))

/-! ### Two balls -/

variable {M}

/-- With two balls a nonempty collision graph is connected. -/
theorem symbolsConnected_of_two (hN : Fintype.card ι = 2) {T : Set M.Symbol} (hT : T.Nonempty) :
    M.SymbolsConnected T := by
  obtain ⟨e, he⟩ := hT
  have hall : ∀ x : ι, x = e.i ∨ x = e.j := by
    intro x
    by_contra h
    push Not at h
    have h1 : ({x, e.i, e.j} : Finset ι).card ≤ 2 := hN ▸ Finset.card_le_univ _
    rw [Finset.card_eq_three.2 ⟨x, e.i, e.j, h.1, h.2, e.ne, rfl⟩] at h1
    omega
  intro a b
  rcases hall a with rfl | rfl <;> rcases hall b with rfl | rfl
  · exact Relation.ReflTransGen.refl
  · exact Relation.ReflTransGen.single ⟨e, he, Or.inl ⟨rfl, rfl⟩⟩
  · exact Relation.ReflTransGen.single ⟨e, he, Or.inr ⟨rfl, rfl⟩⟩
  · exact Relation.ReflTransGen.refl

variable (M)

/-- **Theorem 3.1 (2)**, spanning. -/
theorem iSup_normalSpace_eq_iff (hν : 2 ≤ ν) (hN : Fintype.card ι = 2) (T : Set M.Symbol) :
    (⨆ e ∈ T, e.normalSpace) = M.velSpace ↔
      (∀ s ∈ M.box, ¬ M.ParityBalanced T s) ∧ (M.box ≠ Finset.univ → T.Nonempty) := by
  obtain ⟨a, b, hab⟩ : ∃ a b : ι, a ≠ b := Fintype.exists_pair_of_one_lt_card (by omega)
  have s₀ : Fin ν := ⟨0, by omega⟩
  constructor
  · intro hspan
    refine ⟨fun s hs hbal => ?_, fun _ => ?_⟩
    · obtain ⟨w, h1, h2, -, h4⟩ := exists_vector_of_balanced T a hs hbal
      have h5 : ∀ x ∈ ⨆ e ∈ T, e.normalSpace, M.massInner w x = 0 := by
        have h6 : (⨆ e ∈ T, e.normalSpace) ≤ LinearMap.ker (M.massForm w) :=
          iSup₂_le fun e he x hx => (relVel_eq_zero_iff e w).1 (h4 e he) x hx
        exact fun x hx => h6 hx
      rw [hspan] at h5
      exact h2 (mInner_self_eq_zero.1 (h5 w h1))
    · by_contra hT
      rw [Set.not_nonempty_iff_eq_empty] at hT
      subst hT
      let e₀ : M.Symbol := ⟨a, b, fun _ => 1, hab, fun _ _ => rfl⟩
      have h1 := gen_mem_velSpace e₀ s₀
      rw [← hspan] at h1
      simp only [Set.mem_empty_iff_false, iSup_false, iSup_bot, Submodule.mem_bot] at h1
      exact gen_ne_zero e₀ s₀ h1
  · rintro ⟨hbal, hne⟩
    have hT : T.Nonempty := by
      by_cases hbox : M.box = Finset.univ
      · by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        exact hbal s₀ (by rw [hbox]; exact Finset.mem_univ _) ⟨fun _ => 1, by simp [h]⟩
      · exact hne hbox
    have hle : (⨆ e ∈ T, e.normalSpace) ≤ M.velSpace := iSup₂_le fun e _ => normalSpace_le e
    refine le_antisymm hle fun u hu => ?_
    obtain ⟨c, hc, h⟩ := M.exists_decomp (⨆ e ∈ T, e.normalSpace) u
    have h1 := relVel_eq_zero_of_connected T (symbolsConnected_of_two hN hT) hbal (u - c)
      (M.velSpace.sub_mem hu (hle hc)) fun e he => (relVel_eq_zero_iff e _).2 fun x hx =>
        h x (le_iSup₂ (f := fun e (_ : e ∈ T) => e.normalSpace) e he hx)
    rwa [sub_eq_zero.1 h1]

/-- **Theorem 3.1 (2)**, the failure of the orthogonal non-splitting property. -/
theorem not_hasONSP_iff (hν : 2 ≤ ν) (hN : Fintype.card ι = 2) (T : Set M.Symbol)
    (hspan : (⨆ e ∈ T, e.normalSpace) = M.velSpace) :
    ¬ M.HasONSP T ↔ M.box = Finset.univ ∧ (∀ i j, M.mass i = M.mass j) ∧
      ∃ ε₀ : Fin ν → ℤˣ, ∀ e ∈ T, e.ε = ε₀ ∨ e.ε = -ε₀ := by
  have s₀ : Fin ν := ⟨0, by omega⟩
  obtain ⟨a, b, hab⟩ : ∃ a b : ι, a ≠ b := Fintype.exists_pair_of_one_lt_card (by omega)
  have hall : ∀ x : ι, x = a ∨ x = b := by
    intro x
    by_contra h
    push Not at h
    have h1 : ({x, a, b} : Finset ι).card ≤ 2 := hN ▸ Finset.card_le_univ _
    rw [Finset.card_eq_three.2 ⟨x, a, b, h.1, h.2, hab, rfl⟩] at h1
    omega
  -- the relative projection of a generator of another symbol, for either orientation
  have hinner : ∀ (e : M.Symbol) (w : Conf ι ν) (s : Fin ν),
      (e.relVel w s = 0 ↔ w a s = ((e.ε s : ℤ) : ℝ) * w b s) := by
    intro e w s
    have hsq := sign_sq e s
    rw [relVel_apply, sub_eq_zero]
    rcases hall e.i with hi | hi <;> rcases hall e.j with hj | hj
    · exact (e.ne (hi.trans hj.symm)).elim
    · rw [hi, hj]
    · rw [hi, hj]
      constructor <;> intro h
      · rw [h, ← mul_assoc, hsq, one_mul]
      · rw [h, ← mul_assoc, hsq, one_mul]
    · exact (e.ne (hi.trans hj.symm)).elim
  -- the reference symbols
  have hma := M.mass_pos a
  have hmb := M.mass_pos b
  let R : (ε : Fin ν → ℤˣ) → M.IsParity ε → M.Symbol := fun ε h => ⟨a, b, ε, hab, h⟩
  have hsame : ∀ e : M.Symbol, e.normalSpace = (R e.ε e.parity).normalSpace := by
    intro e
    have hiff : ∀ w, e.relVel w = 0 ↔ (R e.ε e.parity).relVel w = 0 := by
      intro w
      constructor <;> intro h <;> ext s
      · exact (hinner (R e.ε e.parity) w s).2 ((hinner e w s).1 (by rw [h]; rfl))
      · exact (hinner e w s).2 ((hinner (R e.ε e.parity) w s).1 (by rw [h]; rfl))
    have key : ∀ e e' : M.Symbol, (∀ w, e.relVel w = 0 ↔ e'.relVel w = 0) →
        e.normalSpace ≤ e'.normalSpace := by
      intro e e' h x hx
      obtain ⟨c, hc, h1⟩ := M.exists_decomp e'.normalSpace x
      have h2 := (relVel_eq_zero_iff e (x - c)).1 ((h _).2 ((relVel_eq_zero_iff e' _).2 h1)) x hx
      have h3 : M.massInner (x - c) (x - c) = 0 := by
        rw [mInner_sub_right, h2, h1 c hc, sub_zero]
      rwa [sub_eq_zero.1 (mInner_self_eq_zero.1 h3)]
    exact le_antisymm (key _ _ hiff) (key _ _ fun w => (hiff w).symm)
  have hgen : ∀ (ε ε' : Fin ν → ℤˣ) (h : M.IsParity ε) (h' : M.IsParity ε') (s t : Fin ν),
      M.massInner ((R ε h).gen s) ((R ε' h').gen t) = if t = s then
        (M.mass a)⁻¹ + ((ε s : ℤ) : ℝ) * ((ε' s : ℤ) : ℝ) * (M.mass b)⁻¹ else 0 := by
    intro ε ε' h h' s t
    rw [mInner_gen]
    change (R ε h).gen s a t - ((ε' t : ℤ) : ℝ) * (R ε h).gen s b t = _
    have g1 : (R ε h).gen s a = (M.mass a)⁻¹ • EuclideanSpace.single s (1 : ℝ) := by
      change (Pi.single a _ - Pi.single b _ : Conf ι ν) a = _
      simp [Pi.single_eq_of_ne hab]
      rfl
    have g2 : (R ε h).gen s b =
        -((((ε s : ℤ) : ℝ) * (M.mass b)⁻¹) • EuclideanSpace.single s (1 : ℝ)) := by
      change (Pi.single a _ - Pi.single b _ : Conf ι ν) b = _
      simp [Pi.single_eq_of_ne hab.symm]
      rfl
    rw [g1, g2]
    by_cases hts : t = s
    · subst hts; simp [PiLp.single_apply]; ring
    · simp [PiLp.single_apply, hts]
  constructor
  · intro hns
    rw [HasONSP, not_not] at hns
    obtain ⟨B₁, B₂, h1, h2, hsup, horth, hT⟩ := hns
    have hself : ∀ B : Submodule ℝ (Conf ι ν), (∀ u ∈ B, ∀ w ∈ B, M.massInner u w = 0) → B = ⊥ :=
      fun B h => (Submodule.eq_bot_iff _).2 fun u hu => mInner_self_eq_zero.1 (h u hu u hu)
    obtain ⟨e₂, he₂, hB₂⟩ : ∃ e ∈ T, e.normalSpace ≤ B₂ := by
      by_contra hcon
      push Not at hcon
      have h3 : M.velSpace ≤ B₁ := hspan ▸ iSup₂_le fun e he => (hT e he).resolve_right (hcon e he)
      have h4 : B₂ ≤ B₁ := (le_sup_right.trans hsup.le).trans h3
      exact h2 (hself B₂ fun u hu w hw => horth u (h4 hu) w hw)
    obtain ⟨e₁, he₁, hB₁⟩ : ∃ e ∈ T, e.normalSpace ≤ B₁ := by
      by_contra hcon
      push Not at hcon
      have h3 : M.velSpace ≤ B₂ := hspan ▸ iSup₂_le fun e he => (hT e he).resolve_left (hcon e he)
      have h4 : B₁ ≤ B₂ := (le_sup_left.trans hsup.le).trans h3
      exact h1 (hself B₁ fun u hu w hw => horth u hu w (h4 hw))
    -- orthogonal normal spaces have opposite parities and equal masses
    have hopp : ∀ e e' : M.Symbol, e.normalSpace ≤ B₁ → e'.normalSpace ≤ B₂ →
        M.mass a = M.mass b ∧ e'.ε = -e.ε := by
      intro e e' he he'
      have h3 : ∀ s, (M.mass a)⁻¹ + ((e.ε s : ℤ) : ℝ) * ((e'.ε s : ℤ) : ℝ) * (M.mass b)⁻¹ = 0 := by
        intro s
        have h4 := horth _ (he (hsame e ▸ gen_mem (R e.ε e.parity) s)) _
          (he' (hsame e' ▸ gen_mem (R e'.ε e'.parity) s))
        rwa [hgen, ite_eq_left rfl] at h4
      have h5 : ∀ s, M.mass a = M.mass b ∧ e'.ε s = -e.ε s := by
        intro s
        have h6 := h3 s
        rcases Int.units_eq_one_or (e.ε s) with p | p <;>
          rcases Int.units_eq_one_or (e'.ε s) with p' | p' <;> rw [p, p'] at h6 ⊢ <;>
          simp only [Units.val_one, Units.val_neg, Int.cast_one, Int.cast_neg, one_mul, mul_one,
            neg_mul, mul_neg, neg_neg] at h6 ⊢
        · exfalso; have : 0 < (M.mass a)⁻¹ + (M.mass b)⁻¹ := by positivity
          linarith
        · exact ⟨inv_injective (by linarith), trivial⟩
        · exact ⟨inv_injective (by linarith), trivial⟩
        · exfalso; have : 0 < (M.mass a)⁻¹ + (M.mass b)⁻¹ := by positivity
          linarith
      exact ⟨(h5 s₀).1, funext fun s => (h5 s).2⟩
    obtain ⟨hm, hε⟩ := hopp e₁ e₂ hB₁ hB₂
    refine ⟨?_, ?_, e₁.ε, fun e he => ?_⟩
    · refine Finset.eq_univ_iff_forall.2 fun s => ?_
      by_contra hs
      have h3 := congrFun hε s
      rw [e₂.parity s hs, Pi.neg_apply, e₁.parity s hs] at h3
      exact absurd h3 (by decide)
    · intro i j
      rcases hall i with rfl | rfl <;> rcases hall j with rfl | rfl <;> simp [hm]
    · rcases hT e he with h | h
      · left
        have h3 := (hopp e e₂ h hB₂).2
        rw [hε] at h3
        exact (neg_injective h3).symm
      · right; exact (hopp e₁ e hB₁ h).2
  · rintro ⟨hbox, hm, ε₀, hε⟩ hO
    have hpar : ∀ ε : Fin ν → ℤˣ, M.IsParity ε := fun ε s hs =>
      (hs (by rw [hbox]; exact Finset.mem_univ s)).elim
    refine hO ⟨(R ε₀ (hpar _)).normalSpace, (R (-ε₀) (hpar _)).normalSpace, ?_, ?_, ?_, ?_, ?_⟩
    · intro h; exact gen_ne_zero _ s₀ ((Submodule.eq_bot_iff _).1 h _ (gen_mem _ s₀))
    · intro h; exact gen_ne_zero _ s₀ ((Submodule.eq_bot_iff _).1 h _ (gen_mem _ s₀))
    · refine le_antisymm (sup_le (normalSpace_le _) (normalSpace_le _)) ?_
      rw [← hspan]
      refine iSup₂_le fun e he => ?_
      rw [hsame e]
      rcases hε e he with h | h
      · simp only [h]; exact le_sup_left
      · simp only [h]; exact le_sup_right
    · have hzero : ∀ s t, M.massInner ((R ε₀ (hpar _)).gen s) ((R (-ε₀) (hpar _)).gen t) = 0 := by
        intro s t
        rw [hgen]
        split_ifs
        · rw [hm b a, Pi.neg_apply]
          rcases Int.units_eq_one_or (ε₀ s) with p | p <;> simp [p]
        · rfl
      intro u hu w hw
      have h3 : (R (-ε₀) (hpar _)).normalSpace ≤ LinearMap.ker (M.massForm u) := by
        rw [Symbol.normalSpace, Submodule.span_le]
        rintro _ ⟨t, rfl⟩
        change M.massInner u _ = 0
        rw [mInner_comm]
        have h4 : (R ε₀ (hpar _)).normalSpace ≤
            LinearMap.ker (M.massForm ((R (-ε₀) (hpar _)).gen t)) := by
          rw [Symbol.normalSpace, Submodule.span_le]
          rintro _ ⟨s, rfl⟩
          change M.massInner _ _ = 0
          rw [mInner_comm]; exact hzero s t
        exact h4 hu
      exact h3 hw
    · intro e he
      rw [hsame e]
      rcases hε e he with h | h
      · left; simp only [h]; exact le_rfl
      · right; simp only [h]; exact le_rfl

end Model

end HardBallsBox
