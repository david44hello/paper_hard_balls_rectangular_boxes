-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Neutral
public import HardBallsBox.Proofs.Mass

/-!
# Relative lifts, Gram operators and the duality of neutral spaces

The lift of a relative vector is the adjoint of the relative projection up to the reduced mass.
This gives the reflection formula, the three cases of the Gram operators, the splitting of the
neutral space at the last hit, and the orthogonal duality for the neutral space of a word.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open Set
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : ℕ} {M : Model ι ν}

/-! ### Lifts and reflections -/

/-- Lemma 6.1 (1). -/
theorem Symbol.lift_relVel (e : M.Symbol) :
    (∀ w ∈ M.velSpace, e.relVel w = 0 ↔ ∀ x ∈ e.normalSpace, M.massInner w x = 0) ∧
    (∀ z, e.lift z ∈ e.normalSpace) ∧ (∀ z, e.relVel (e.lift z) = z) ∧
    (∀ w, ∀ x ∈ e.normalSpace, M.massInner (w - e.lift (e.relVel w)) x = 0) ∧
    ∀ u w, M.massInner u (e.lift (e.relVel w)) = e.redMass * inner ℝ (e.relVel u) (e.relVel w) := by
  refine ⟨fun w _ => relVel_eq_zero_iff e w, lift_mem e, relVel_lift' e, fun w => ?_,
    fun u w => mInner_lift e u _⟩
  rw [← relVel_eq_zero_iff, map_sub, relVel_lift', sub_self]

theorem refl_apply (e : M.Symbol) (ω : EuclideanSpace ℝ (Fin ν)) (w : Conf ι ν) :
    e.refl ω w = w - (2 * inner ℝ ω (e.relVel w)) • e.lift ω := by
  change w + e.lift (e.relVel w - (2 * inner ℝ ω (e.relVel w)) • ω - e.relVel w) = _
  rw [sub_sub_cancel_left, map_neg, map_smul, ← sub_eq_add_neg]

theorem relVel_refl (e : M.Symbol) (ω : EuclideanSpace ℝ (Fin ν)) (w : Conf ι ν) :
    e.relVel (e.refl ω w) = rho ω (e.relVel w) := by
  rw [refl_apply, map_sub, map_smul, relVel_lift']; rfl

theorem rho_rho {ω : EuclideanSpace ℝ (Fin ν)} (hω : ‖ω‖ = 1) (z : EuclideanSpace ℝ (Fin ν)) :
    rho ω (rho ω z) = z := by
  change z - (2 * inner ℝ ω z) • ω - (2 * inner ℝ ω (z - (2 * inner ℝ ω z) • ω)) • ω = z
  rw [inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hω]
  module

theorem refl_refl (e : M.Symbol) {ω : EuclideanSpace ℝ (Fin ν)} (hω : ‖ω‖ = 1) (w : Conf ι ν) :
    e.refl ω (e.refl ω w) = w := by
  have h : e.refl ω w = w + e.lift (rho ω (e.relVel w) - e.relVel w) := rfl
  change e.refl ω w + e.lift (rho ω (e.relVel (e.refl ω w)) - e.relVel (e.refl ω w)) = w
  rw [relVel_refl, rho_rho hω, h, add_assoc, ← map_add]
  simp

theorem mInner_refl_left (e : M.Symbol) (ω : EuclideanSpace ℝ (Fin ν)) (u w : Conf ι ν) :
    M.massInner (e.refl ω u) w = M.massInner u (e.refl ω w) := by
  rw [refl_apply, refl_apply, mInner_sub_left, mInner_sub_right, mInner_smul_left,
    mInner_smul_right, mInner_comm (e.lift ω) w, mInner_lift, mInner_lift,
    real_inner_comm ω (e.relVel w), real_inner_comm ω (e.relVel u)]
  ring

theorem refl_mem_velSpace (e : M.Symbol) (ω : EuclideanSpace ℝ (Fin ν)) {w : Conf ι ν}
    (hw : w ∈ M.velSpace) : e.refl ω w ∈ M.velSpace := by
  rw [refl_apply]
  exact M.velSpace.sub_mem hw (M.velSpace.smul_mem _ (normalSpace_le e (lift_mem e ω)))

/-- Lemma 6.1 (2): the reflection in the unit vector of the mass metric over a unit collision
normal `ω`. -/
theorem Symbol.refl_eq (e : M.Symbol) (ω : EuclideanSpace ℝ (Fin ν)) (hω : ‖ω‖ = 1) :
    M.massNorm (e.lift ω) = √e.redMass ∧
    (∀ w, e.refl ω w = M.reflect ((√e.redMass)⁻¹ • e.lift ω) w) ∧
    (∀ w, e.relVel w = 0 → e.refl ω w = w) ∧
    (∀ w, e.relVel (e.refl ω w) = rho ω (e.relVel w)) ∧
    (∀ w, e.refl ω (e.refl ω w) = w) ∧
    (∀ u w, M.massInner (e.refl ω u) (e.refl ω w) = M.massInner u w) ∧
    ∀ w ∈ M.velSpace, e.refl ω w ∈ M.velSpace := by
  refine ⟨?_, fun w => ?_, fun w hw => ?_, relVel_refl e ω, refl_refl e hω, fun u w => ?_,
    fun w hw => refl_mem_velSpace e ω hw⟩
  · rw [massNorm, mInner_lift, relVel_lift', real_inner_self_eq_norm_sq, hω]; simp
  · have h1 : (√e.redMass)⁻¹ * (√e.redMass)⁻¹ * e.redMass = 1 := by
      rw [← mul_inv, Real.mul_self_sqrt (redMass_pos' e).le, inv_mul_cancel₀ (redMass_pos' e).ne']
    rw [refl_apply, reflect, mInner_smul_right, mInner_lift, smul_smul,
      real_inner_comm ω (e.relVel w)]
    congr 2
    linear_combination -(2 * inner ℝ ω (e.relVel w)) * h1
  · rw [refl_apply, hw, inner_zero_right, mul_zero, zero_smul, sub_zero]
  · rw [mInner_refl_left, refl_refl e hω]

/-! ### Gram operators -/

theorem lift_apply (e : M.Symbol) (z : EuclideanSpace ℝ (Fin ν)) (a : ι) (t : Fin ν) :
    e.lift z a t = (if a = e.i then e.redMass / M.mass e.i * z t else 0) -
      (if a = e.j then ((e.ε t : ℤ) : ℝ) * (e.redMass / M.mass e.j) * z t else 0) := by
  have h1 : e.lift z a t = e.redMass * ∑ s, z s * e.gen s a t := by
    change (e.redMass • ∑ s, z s • e.gen s) a t = _
    simp only [Pi.smul_apply, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have h2 : ∀ s, e.gen s a t = if t = s then
      (if a = e.i then (M.mass e.i)⁻¹ else 0) -
        (if a = e.j then ((e.ε t : ℤ) : ℝ) * (M.mass e.j)⁻¹ else 0) else 0 := by
    intro s
    simp only [Symbol.gen, Pi.sub_apply, PiLp.sub_apply]
    by_cases h : t = s
    · subst h
      rw [ite_eq_left rfl]
      congr 1
      · by_cases h : a = e.i
        · subst h; simp
        · simp [h]
      · by_cases h : a = e.j
        · subst h; simp
        · simp [h]
    · rw [ite_eq_right h]
      have h3 : ∀ (b : ι) (c : ℝ),
          (Pi.single b (c • EuclideanSpace.single s (1 : ℝ)) : Conf ι ν) a t = 0 := by
        intro b c
        by_cases hb : a = b
        · subst hb; simp [h]
        · simp [hb]
      rw [h3, h3, sub_zero]
  rw [h1]
  simp only [h2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  split_ifs <;> ring

/-- Lemma 6.1 (3): disjoint pairs. -/
theorem Symbol.gram_disjoint (a b : M.Symbol)
    (h : a.i ≠ b.i ∧ a.i ≠ b.j ∧ a.j ≠ b.i ∧ a.j ≠ b.j) (z : EuclideanSpace ℝ (Fin ν)) :
    b.relVel (a.lift z) = 0 := by
  ext s
  rw [relVel_apply, lift_apply, lift_apply, ite_eq_right h.1.symm, ite_eq_right h.2.2.1.symm,
    ite_eq_right h.2.1.symm, ite_eq_right h.2.2.2.symm]
  simp

/-- Lemma 6.1 (3): distinct pairs that share the ball `p`. -/
theorem Symbol.gram_shared (a b : M.Symbol) (p : ι) (ha : p = a.i ∨ p = a.j)
    (hb : p = b.i ∨ p = b.j) (h : ({a.i, a.j} : Set ι) ∩ {b.i, b.j} = {p}) :
    ∃ σ : Fin ν → ℤˣ, ∀ z s,
      b.relVel (a.lift z) s = ((σ s : ℤ) : ℝ) * (a.redMass / M.mass p) * z s := by
  have h' : ∀ x, (x = a.i ∨ x = a.j) → (x = b.i ∨ x = b.j) → x = p := fun x h1 h2 => by
    have : x ∈ ({a.i, a.j} : Set ι) ∩ {b.i, b.j} := ⟨h1, h2⟩
    rwa [h] at this
  have na := a.ne
  have nb := b.ne
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have h1 : b.j ≠ a.i := by rw [← ha, hb]; exact nb.symm
    have h2 : b.j ≠ a.j := fun h2 => h1 ((h' _ (.inr h2) (.inr rfl)).trans ha)
    have h3 : b.i = a.i := hb.symm.trans ha
    refine ⟨fun _ => 1, fun z s => ?_⟩
    simp only [relVel_apply, lift_apply, h1, h2, h3, ha, na, ite_true, ite_false]
    push_cast
    ring
  · have h1 : b.i ≠ a.i := by rw [← ha, hb]; exact nb
    have h2 : b.i ≠ a.j := fun h2 => h1 ((h' _ (.inr h2) (.inl rfl)).trans ha)
    have h3 : b.j = a.i := hb.symm.trans ha
    refine ⟨fun s => -b.ε s, fun z s => ?_⟩
    simp only [relVel_apply, lift_apply, h1, h2, h3, ha, na, ite_true, ite_false]
    push_cast
    ring
  · have h1 : b.j ≠ a.j := by rw [← ha, hb]; exact nb.symm
    have h2 : b.j ≠ a.i := fun h2 => h1 ((h' _ (.inl h2) (.inr rfl)).trans ha)
    have h3 : b.i = a.j := hb.symm.trans ha
    refine ⟨fun s => -a.ε s, fun z s => ?_⟩
    simp only [relVel_apply, lift_apply, h1, h2, h3, ha, na.symm, ite_true, ite_false]
    push_cast
    ring
  · have h1 : b.i ≠ a.j := by rw [← ha, hb]; exact nb
    have h2 : b.i ≠ a.i := fun h2 => h1 ((h' _ (.inl h2) (.inl rfl)).trans ha)
    have h3 : b.j = a.j := hb.symm.trans ha
    refine ⟨fun s => b.ε s * a.ε s, fun z s => ?_⟩
    simp only [relVel_apply, lift_apply, h1, h2, h3, ha, na.symm, ite_true, ite_false]
    push_cast
    ring

/-- Lemma 6.1 (3): the same pair. -/
theorem Symbol.gram_same (a b : M.Symbol) (hi : a.i = b.i) (hj : a.j = b.j)
    (z : EuclideanSpace ℝ (Fin ν)) (s : Fin ν) :
    b.relVel (a.lift z) s = if a.ε s = b.ε s then z s else
      (M.mass a.j - M.mass a.i) / (M.mass a.i + M.mass a.j) * z s := by
  have mi := M.mass_pos a.i
  have mj := M.mass_pos a.j
  rw [relVel_apply, lift_apply, lift_apply, ← hi, ← hj, ite_eq_left rfl, ite_eq_right a.ne,
    ite_eq_right a.ne.symm, ite_eq_left rfl]
  unfold Symbol.redMass
  split_ifs with h
  · have h4 := sign_sq b s
    rw [h]
    field_simp
    linear_combination (M.mass a.i * z s) * h4
  · have h4 : ((b.ε s : ℤ) : ℝ) * ((a.ε s : ℤ) : ℝ) = -1 := by
      rcases Int.units_eq_one_or (a.ε s) with h1 | h1 <;>
        rcases Int.units_eq_one_or (b.ε s) with h2 | h2 <;> simp_all
    field_simp
    linear_combination (M.mass a.i * z s) * h4

/-! ### Words -/

theorem Word.map_append (w w' : M.Word) (u : Conf ι ν) :
    Word.map (w ++ w') u = Word.map w' (Word.map w u) := by
  induction w generalizing u with
  | nil => rfl
  | cons a w ih => exact ih _

theorem Word.map_mem_velSpace (w : M.Word) {u : Conf ι ν} (hu : u ∈ M.velSpace) :
    Word.map w u ∈ M.velSpace := by
  induction w generalizing u with
  | nil => exact hu
  | cons a w ih => exact ih (refl_mem_velSpace a.1 a.2 hu)

theorem Word.mem_neutral_cons {a : M.Symbol × EuclideanSpace ℝ (Fin ν)} {w : M.Word}
    {V u : Conf ι ν} : u ∈ Word.neutral (a :: w) V ↔
      u ∈ M.velSpace ∧ a.1.relVel u ∈ Submodule.span ℝ {a.1.relVel V} ∧
        a.1.refl a.2 u ∈ Word.neutral w (a.1.refl a.2 V) :=
  and_assoc

theorem Word.neutral_le (w : M.Word) (V : Conf ι ν) : Word.neutral w V ≤ M.velSpace := by
  cases w with
  | nil => exact le_rfl
  | cons a w => exact fun u hu => (Word.mem_neutral_cons.1 hu).1

theorem Word.self_mem_neutral (w : M.Word) {V : Conf ι ν} (hV : V ∈ M.velSpace) :
    V ∈ Word.neutral w V := by
  induction w generalizing V with
  | nil => exact hV
  | cons a w ih =>
    exact Word.mem_neutral_cons.2
      ⟨hV, Submodule.mem_span_singleton_self _, ih (refl_mem_velSpace a.1 a.2 hV)⟩

/-- One more hit adds one more condition on the transported vector. -/
theorem Word.mem_neutral_append {w : M.Word} {e : M.Symbol} {ω : EuclideanSpace ℝ (Fin ν)}
    {V u : Conf ι ν} : u ∈ Word.neutral (w ++ [(e, ω)]) V ↔
      u ∈ Word.neutral w V ∧
        e.relVel (Word.map w u) ∈ Submodule.span ℝ {e.relVel (Word.map w V)} := by
  induction w generalizing V u with
  | nil =>
    rw [List.nil_append, Word.mem_neutral_cons]
    exact ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, refl_mem_velSpace e ω h.1⟩⟩
  | cons a w ih =>
    rw [List.cons_append, Word.mem_neutral_cons, Word.mem_neutral_cons, ih, and_assoc, and_assoc]
    rfl

theorem Word.nonzeroRel_append {w : M.Word} {e : M.Symbol} {ω : EuclideanSpace ℝ (Fin ν)}
    {V : Conf ι ν} (h : Word.NonzeroRel (w ++ [(e, ω)]) V) : e.relVel (Word.map w V) ≠ 0 := by
  induction w generalizing V with
  | nil => exact h.1
  | cons a w ih => exact ih h.2

/-- Lemma 6.2 (1): the splitting of the neutral space at the last hit. Here `N` is the image of the
neutral space of the prefix `w`, and `K₀ = N ∩ A_e`. -/
theorem Word.neutral_append_singleton (w : M.Word) (e : M.Symbol) (ω : EuclideanSpace ℝ (Fin ν))
    (hw : Word.IsUnit w) (hω : ‖ω‖ = 1) (V : Conf ι ν) (hV : V ∈ M.velSpace)
    (hne : Word.NonzeroRel (w ++ [(e, ω)]) V) :
    let K₀ := (Word.neutral w V).map (Word.map w) ⊓ e.generator
    (Word.neutral (w ++ [(e, ω)]) V).map (Word.map w) = K₀ ⊔ Submodule.span ℝ {Word.map w V} ∧
    (Word.neutral (w ++ [(e, ω)]) V).map (Word.map (w ++ [(e, ω)])) =
      K₀ ⊔ Submodule.span ℝ {Word.map (w ++ [(e, ω)]) V} ∧
    Disjoint K₀ (Submodule.span ℝ {Word.map w V}) ∧
    Disjoint K₀ (Submodule.span ℝ {Word.map (w ++ [(e, ω)]) V}) := by
  intro K₀
  have h0 := Word.nonzeroRel_append hne
  have hmap : Word.map (w ++ [(e, ω)]) = e.refl ω ∘ₗ Word.map w :=
    LinearMap.ext fun u => Word.map_append w _ u
  have hker : ∀ x ∈ K₀, e.relVel x = 0 := fun x hx => hx.2.2
  have key : (Word.neutral (w ++ [(e, ω)]) V).map (Word.map w) =
      K₀ ⊔ Submodule.span ℝ {Word.map w V} := by
    apply le_antisymm
    · rintro _ ⟨u, hu, rfl⟩
      obtain ⟨h1, h2⟩ := Word.mem_neutral_append.1 hu
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
      refine Submodule.mem_sup.2 ⟨Word.map w (u - c • V), ⟨⟨_, ?_, rfl⟩, ?_, ?_⟩,
        c • Word.map w V, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _), ?_⟩
      · exact Submodule.sub_mem _ h1 (Submodule.smul_mem _ _ (Word.self_mem_neutral w hV))
      · exact Word.map_mem_velSpace w
          (M.velSpace.sub_mem (Word.neutral_le w V h1) (M.velSpace.smul_mem _ hV))
      · change e.relVel (Word.map w (u - c • V)) = 0
        rw [map_sub, map_sub, map_smul, map_smul, hc, sub_self]
      · rw [map_sub, map_smul, sub_add_cancel]
    · refine sup_le ?_ ?_
      · rintro _ ⟨⟨u, hu, rfl⟩, hu'⟩
        refine ⟨u, Word.mem_neutral_append.2 ⟨hu, ?_⟩, rfl⟩
        rw [show e.relVel (Word.map w u) = 0 from hu'.2]
        exact Submodule.zero_mem _
      · rw [Submodule.span_singleton_le_iff_mem]
        exact ⟨V, Word.self_mem_neutral _ hV, rfl⟩
  have hdisj : ∀ x, e.relVel x ≠ 0 → Disjoint K₀ (Submodule.span ℝ {x}) := by
    intro x hx
    rw [Submodule.disjoint_def]
    intro y hy hy'
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy'
    have h1 := hker _ hy
    rw [map_smul] at h1
    rw [(smul_eq_zero.1 h1).resolve_right hx, zero_smul]
  refine ⟨key, ?_, hdisj _ h0, hdisj _ ?_⟩
  · rw [hmap, Submodule.map_comp, key, Submodule.map_sup, Submodule.map_span, image_singleton]
    congr 1
    have hfix : ∀ x ∈ K₀, e.refl ω x = x := fun x hx =>
      (Symbol.refl_eq e ω hω).2.2.1 x (hker x hx)
    apply le_antisymm
    · rintro _ ⟨x, hx, rfl⟩
      rw [hfix x hx]; exact hx
    · exact fun x hx => ⟨x, hx, hfix x hx⟩
  · rw [hmap, LinearMap.comp_apply, relVel_refl]
    intro h1
    apply h0
    rw [← rho_rho hω (e.relVel (Word.map w V)), h1, map_zero]

theorem Word.dualSum_le (w : M.Word) (V : Conf ι ν) : Word.dualSum w V ≤ M.velSpace := by
  induction w generalizing V with
  | nil => exact bot_le
  | cons a w ih =>
    refine sup_le (inf_le_left.trans (normalSpace_le a.1)) ?_
    rintro _ ⟨x, hx, rfl⟩
    exact refl_mem_velSpace a.1 a.2 (ih _ hx)

/-- A vector is a multiple of `y` when it is orthogonal to all vectors orthogonal to `y`. -/
theorem mem_span_singleton_iff_inner (x y : EuclideanSpace ℝ (Fin ν)) :
    x ∈ Submodule.span ℝ {y} ↔ ∀ z, inner ℝ y z = 0 → inner ℝ x z = 0 := by
  rw [← Submodule.orthogonal_orthogonal (Submodule.span ℝ {y}), Submodule.mem_orthogonal']
  simp only [Submodule.mem_orthogonal_singleton_iff_inner_right]

/-- The condition at one hit in terms of the normal space. -/
theorem relVel_mem_span_iff (e : M.Symbol) {V : Conf ι ν} (u : Conf ι ν) :
    e.relVel u ∈ Submodule.span ℝ {e.relVel V} ↔
      ∀ x ∈ e.normalSpace ⊓ M.massOrtho (Submodule.span ℝ {V}), M.massInner u x = 0 := by
  have hμ := (redMass_pos' e).ne'
  rw [mem_span_singleton_iff_inner]
  constructor
  · rintro h x ⟨hx, hx'⟩
    rw [normalSpace_eq_range] at hx
    obtain ⟨z, rfl⟩ := hx
    have h1 := hx'.2 V (Submodule.mem_span_singleton_self V)
    rw [mInner_comm, mInner_lift] at h1
    rw [mInner_lift, h z ((mul_eq_zero.1 h1).resolve_left hμ), mul_zero]
  · intro h z hz
    have h1 : M.massInner u (e.lift z) = 0 := by
      refine h _ ⟨lift_mem e z, normalSpace_le e (lift_mem e z), fun b hb => ?_⟩
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hb
      rw [mInner_smul_right, mInner_comm, mInner_lift, hz, mul_zero, mul_zero]
    rw [mInner_lift] at h1
    exact (mul_eq_zero.1 h1).resolve_left hμ

/-- The neutral space is the orthogonal complement of the dual sum. -/
theorem Word.neutral_eq_massOrtho (w : M.Word) (V : Conf ι ν) :
    Word.neutral w V = M.massOrtho (Word.dualSum w V) := by
  induction w generalizing V with
  | nil =>
    ext u
    refine ⟨fun hu => ⟨hu, fun b hb => ?_⟩, fun hu => hu.1⟩
    rw [(Submodule.mem_bot ℝ).1 hb, mInner_zero_right]
  | cons a w ih =>
    ext u
    rw [Word.mem_neutral_cons, ih, relVel_mem_span_iff, mem_massOrtho, mem_massOrtho]
    constructor
    · rintro ⟨h1, h2, -, h3⟩
      refine ⟨h1, fun b hb => ?_⟩
      obtain ⟨x, hx, _, ⟨y, hy, rfl⟩, rfl⟩ := Submodule.mem_sup.1 hb
      rw [mInner_add_right, h2 x hx, ← mInner_refl_left, h3 y hy, add_zero]
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun x hx => h2 x (Submodule.mem_sup_left hx), refl_mem_velSpace a.1 a.2 h1,
        fun y hy => ?_⟩
      rw [mInner_refl_left]
      exact h2 _ (Submodule.mem_sup_right ⟨y, hy, rfl⟩)

/-- Lemma 6.2 (2): the exact orthogonal duality for a suffix word. -/
theorem Word.massOrtho_neutral (w : M.Word) (hw : Word.IsUnit w) (V : Conf ι ν)
    (hV : V ∈ M.velSpace) (hne : Word.NonzeroRel w V) :
    M.massOrtho (Word.neutral w V) = Word.dualSum w V := by
  rw [Word.neutral_eq_massOrtho, massOrtho_massOrtho (Word.dualSum_le w V)]

/-- Lemma 6.2 (2), the rank criterion: the neutral space of the suffix meets `K₀ ⊕ ℝ V` in
dimension at least two exactly when the projections to `K₀` of the spaces of the duality do not
span `K₀`, that is, when some nonzero vector of `K₀` is orthogonal to all of them. -/
theorem Word.two_le_finrank_iff (w : M.Word) (hw : Word.IsUnit w) (V : Conf ι ν)
    (hV : V ∈ M.velSpace) (hne : Word.NonzeroRel w V) (K₀ : Submodule ℝ (Conf ι ν))
    (hK : K₀ ≤ M.velSpace) (hVK : V ∉ K₀) :
    2 ≤ Module.finrank ℝ ↥((K₀ ⊔ Submodule.span ℝ {V}) ⊓ Word.neutral w V) ↔
      ∃ u ∈ K₀, u ≠ 0 ∧ ∀ x ∈ Word.dualSum w V, M.massInner u x = 0 := by
  have hVN := Word.self_mem_neutral w hV
  have hN : ∀ u ∈ K₀, (u ∈ Word.neutral w V ↔ ∀ x ∈ Word.dualSum w V, M.massInner u x = 0) :=
    fun u hu => by
      rw [Word.neutral_eq_massOrtho, mem_massOrtho]
      exact and_iff_right (hK hu)
  constructor
  · intro h
    by_contra hcon
    push Not at hcon
    have h1 : (K₀ ⊔ Submodule.span ℝ {V}) ⊓ Word.neutral w V ≤ Submodule.span ℝ {V} := by
      rintro x ⟨hx, hx'⟩
      obtain ⟨u, hu, y, hy, rfl⟩ := Submodule.mem_sup.1 hx
      obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hy
      have hu' : u ∈ Word.neutral w V := by
        have := Submodule.sub_mem _ hx' (Submodule.smul_mem _ c hVN)
        rwa [add_sub_cancel_right] at this
      have hu0 : u = 0 := by
        by_contra hu0
        obtain ⟨x, hx, hne'⟩ := hcon u hu hu0
        exact hne' ((hN u hu).1 hu' x hx)
      rw [hu0, zero_add]; exact hy
    have h2 := Submodule.finrank_mono h1
    have h3 : Module.finrank ℝ (Submodule.span ℝ {V}) = 1 :=
      finrank_span_singleton fun h0 => hVK (h0 ▸ K₀.zero_mem)
    omega
  · rintro ⟨u, hu, hu0, hx⟩
    have hli : LinearIndependent ℝ ![u, V] := by
      rw [LinearIndependent.pair_iff' hu0]
      intro c hc
      exact hVK (hc ▸ K₀.smul_mem c hu)
    have h1 : Submodule.span ℝ (range ![u, V]) ≤
        (K₀ ⊔ Submodule.span ℝ {V}) ⊓ Word.neutral w V := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      fin_cases k
      · exact ⟨Submodule.mem_sup_left hu, (hN u hu).2 hx⟩
      · exact ⟨Submodule.mem_sup_right (Submodule.mem_span_singleton_self V), hVN⟩
    have h2 := Submodule.finrank_mono h1
    rwa [finrank_span_eq_card hli, Fintype.card_fin] at h2

end Model

end HardBallsBox
