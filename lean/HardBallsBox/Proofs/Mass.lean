-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Neutral

/-!
# The mass inner product and the normal spaces

Bilinearity and positivity of the mass inner product, orthogonal decompositions, and the adjoint
relation between the lift and the relative projection of a collision symbol.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {ν : ℕ} {M : Model ι ν}

theorem mInner_comm (u w : Conf ι ν) : M.massInner u w = M.massInner w u := by
  unfold massInner; exact Finset.sum_congr rfl fun i _ => by rw [real_inner_comm]

theorem mInner_add_left (u u' w : Conf ι ν) :
    M.massInner (u + u') w = M.massInner u w + M.massInner u' w := by
  simp [massInner, inner_add_left, mul_add, Finset.sum_add_distrib]

theorem mInner_smul_left (c : ℝ) (u w : Conf ι ν) :
    M.massInner (c • u) w = c * M.massInner u w := by
  simp only [massInner, Pi.smul_apply, real_inner_smul_left, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

variable (M) in
/-- The mass inner product as a bilinear form. -/
@[expose] noncomputable def massForm : LinearMap.BilinForm ℝ (Conf ι ν) :=
  LinearMap.mk₂ ℝ M.massInner mInner_add_left mInner_smul_left
    (fun u w w' => by rw [mInner_comm, mInner_add_left, mInner_comm w, mInner_comm w'])
    (fun c u w => by rw [mInner_comm, mInner_smul_left, mInner_comm w]; rfl)

theorem massForm_apply (u w : Conf ι ν) : M.massForm u w = M.massInner u w := by
  unfold massForm; rfl

theorem mInner_add_right (u w w' : Conf ι ν) :
    M.massInner u (w + w') = M.massInner u w + M.massInner u w' := by
  rw [mInner_comm, mInner_add_left, mInner_comm w, mInner_comm w']

theorem mInner_smul_right (c : ℝ) (u w : Conf ι ν) :
    M.massInner u (c • w) = c * M.massInner u w := by
  rw [mInner_comm, mInner_smul_left, mInner_comm w]

theorem mInner_sub_left (u u' w : Conf ι ν) :
    M.massInner (u - u') w = M.massInner u w - M.massInner u' w := by
  rw [← massForm_apply, map_sub, LinearMap.sub_apply, massForm_apply, massForm_apply]

theorem mInner_sub_right (u w w' : Conf ι ν) :
    M.massInner u (w - w') = M.massInner u w - M.massInner u w' := by
  rw [mInner_comm, mInner_sub_left, mInner_comm w, mInner_comm w']

@[simp] theorem mInner_zero_left (w : Conf ι ν) : M.massInner 0 w = 0 := by simp [massInner]

@[simp] theorem mInner_zero_right (w : Conf ι ν) : M.massInner w 0 = 0 := by simp [massInner]

theorem mInner_self_nonneg (u : Conf ι ν) : 0 ≤ M.massInner u u :=
  Finset.sum_nonneg fun i _ => mul_nonneg (M.mass_pos i).le real_inner_self_nonneg

theorem mInner_self_eq_zero {u : Conf ι ν} : M.massInner u u = 0 ↔ u = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [h, mInner_zero_left]⟩
  funext i
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
    mul_nonneg (M.mass_pos i).le real_inner_self_nonneg).1 h i (Finset.mem_univ i)
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 h2).resolve_left (M.mass_pos i).ne')

theorem mInner_self_pos {u : Conf ι ν} (hu : u ≠ 0) : 0 < M.massInner u u :=
  lt_of_le_of_ne (mInner_self_nonneg u) fun h => hu (mInner_self_eq_zero.1 h.symm)

/-- Orthogonal projection to a subspace, in the mass metric. -/
theorem exists_decomp (M : Model ι ν) (W : Submodule ℝ (Conf ι ν)) (u : Conf ι ν) :
    ∃ b ∈ W, ∀ x ∈ W, M.massInner (u - b) x = 0 := by
  have hrefl : M.massForm.IsRefl := fun x y h => by
    rw [massForm_apply] at h ⊢; rw [mInner_comm]; exact h
  have hdisj : Disjoint W (M.massForm.orthogonal W) := by
    rw [Submodule.disjoint_def]
    intro x hx hx'
    have := LinearMap.BilinForm.mem_orthogonal_iff.1 hx' x hx
    exact mInner_self_eq_zero.1 this
  have hcompl := (LinearMap.BilinForm.isCompl_orthogonal_iff_disjoint hrefl).2 hdisj
  have hu : u ∈ W ⊔ M.massForm.orthogonal W := by rw [hcompl.sup_eq_top]; trivial
  obtain ⟨b, hb, b', hb', rfl⟩ := Submodule.mem_sup.1 hu
  refine ⟨b, hb, fun x hx => ?_⟩
  have := LinearMap.BilinForm.mem_orthogonal_iff.1 hb' x hx
  rw [add_sub_cancel_left, mInner_comm]
  exact this

theorem mem_massOrtho {B : Submodule ℝ (Conf ι ν)} {u : Conf ι ν} :
    u ∈ M.massOrtho B ↔ u ∈ M.velSpace ∧ ∀ b ∈ B, M.massInner u b = 0 := Iff.rfl

/-- The double orthogonal complement in `𝒵`. -/
theorem massOrtho_massOrtho {B : Submodule ℝ (Conf ι ν)} (hB : B ≤ M.velSpace) :
    M.massOrtho (M.massOrtho B) = B := by
  apply le_antisymm
  · rintro u ⟨hu, hu'⟩
    obtain ⟨b, hb, h⟩ := M.exists_decomp B u
    have h1 : u - b ∈ M.massOrtho B := ⟨M.velSpace.sub_mem hu (hB hb), h⟩
    have h2 := hu' _ h1
    have h3 : M.massInner (u - b) (u - b) = 0 := by
      rw [mInner_sub_left, h2, mInner_comm, h b hb, sub_zero]
    have := sub_eq_zero.1 (mInner_self_eq_zero.1 h3)
    rwa [this]
  · intro b hb
    exact ⟨hB hb, fun x hx => by rw [mInner_comm]; exact hx.2 b hb⟩

/-! ### Symbols -/

variable (e : M.Symbol)

theorem sign_sq (s : Fin ν) : ((e.ε s : ℤ) : ℝ) * ((e.ε s : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or (e.ε s) with h | h <;> simp [h]

theorem sign_ne (s : Fin ν) : ((e.ε s : ℤ) : ℝ) ≠ 0 := by
  rcases Int.units_eq_one_or (e.ε s) with h | h <;> simp [h]

theorem mInner_single (i : ι) (x : EuclideanSpace ℝ (Fin ν)) (w : Conf ι ν) :
    M.massInner w (Pi.single i x) = M.mass i * inner ℝ (w i) x := by
  unfold massInner
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same]
  · intro j _ hj; rw [Pi.single_eq_of_ne hj]; simp
  · simp

theorem mInner_gen (w : Conf ι ν) (s : Fin ν) :
    M.massInner w (e.gen s) = w e.i s - ((e.ε s : ℤ) : ℝ) * w e.j s := by
  have hi := (M.mass_pos e.i).ne'
  have hj := (M.mass_pos e.j).ne'
  rw [Symbol.gen, mInner_sub_right, mInner_single, mInner_single, real_inner_smul_right,
    real_inner_smul_right, EuclideanSpace.inner_single_right, EuclideanSpace.inner_single_right]
  simp only [conj_trivial, one_mul]
  field_simp

theorem relVel_apply (w : Conf ι ν) (s : Fin ν) :
    e.relVel w s = w e.i s - ((e.ε s : ℤ) : ℝ) * w e.j s := rfl

theorem gen_mem_velSpace (s : Fin ν) : e.gen s ∈ M.velSpace := by
  intro t ht
  have hε : e.ε t = 1 := e.parity t ht
  have hi := (M.mass_pos e.i).ne'
  have hj := (M.mass_pos e.j).ne'
  have h1 : ∀ a, M.mass a * e.gen s a t =
      (if a = e.i then M.mass a * ((M.mass e.i)⁻¹ * if t = s then 1 else 0) else 0) -
      (if a = e.j then M.mass a * (((e.ε s : ℤ) : ℝ) * (M.mass e.j)⁻¹ * if t = s then 1 else 0)
        else 0) := by
    intro a
    simp only [Symbol.gen, Pi.sub_apply, PiLp.sub_apply, mul_sub]
    congr 1
    · by_cases h : a = e.i
      · subst h; simp [PiLp.single_apply]
      · simp [h]
    · by_cases h : a = e.j
      · subst h; simp [PiLp.single_apply]
      · simp [h]
  rw [Finset.sum_congr rfl fun a _ => h1 a, Finset.sum_sub_distrib, Finset.sum_ite_eq',
    Finset.sum_ite_eq']
  by_cases h : t = s
  · subst h; simp [hε, hi, hj]
  · simp [h]

theorem normalSpace_le : e.normalSpace ≤ M.velSpace := by
  rw [Symbol.normalSpace, Submodule.span_le]
  rintro _ ⟨s, rfl⟩
  exact gen_mem_velSpace e s

theorem gen_mem (s : Fin ν) : e.gen s ∈ e.normalSpace := Submodule.subset_span ⟨s, rfl⟩

theorem gen_ne_zero (s : Fin ν) : e.gen s ≠ 0 := by
  intro h
  have h1 := mInner_gen e (Pi.single e.i (EuclideanSpace.single s (1 : ℝ))) s
  rw [h, mInner_zero_right, Pi.single_eq_same, Pi.single_eq_of_ne e.ne.symm] at h1
  simp [PiLp.single_apply] at h1

theorem redMass_pos' : 0 < e.redMass := by
  unfold Symbol.redMass
  have := M.mass_pos e.i
  have := M.mass_pos e.j
  positivity

/-- The lift is the adjoint of the relative projection, up to the reduced mass. -/
theorem mInner_lift (w : Conf ι ν) (z : EuclideanSpace ℝ (Fin ν)) :
    M.massInner w (e.lift z) = e.redMass * inner ℝ (e.relVel w) z := by
  change M.massInner w (e.redMass • ∑ s, z s • e.gen s) = _
  rw [mInner_smul_right]
  congr 1
  rw [← massForm_apply, map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, massForm_apply, mInner_gen, ← relVel_apply]
  simp

theorem lift_mem (z : EuclideanSpace ℝ (Fin ν)) : e.lift z ∈ e.normalSpace :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ => Submodule.smul_mem _ _ (gen_mem e s))

theorem gen_eq_lift (s : Fin ν) :
    e.gen s = e.lift (e.redMass⁻¹ • EuclideanSpace.single s (1 : ℝ)) := by
  change _ = e.redMass • ∑ t, (e.redMass⁻¹ • EuclideanSpace.single s (1 : ℝ)) t • e.gen t
  rw [Finset.sum_eq_single s]
  · simp [PiLp.single_apply, smul_smul, (redMass_pos' e).ne']
  · intro t _ ht; simp [PiLp.single_apply, ht]
  · simp

theorem normalSpace_eq_range : e.normalSpace = LinearMap.range e.lift := by
  apply le_antisymm
  · rw [Symbol.normalSpace, Submodule.span_le]
    rintro _ ⟨s, rfl⟩
    exact ⟨_, (gen_eq_lift e s).symm⟩
  · rintro _ ⟨z, rfl⟩; exact lift_mem e z

/-- Orthogonality to the normal space means a vanishing relative projection. -/
theorem relVel_eq_zero_iff (w : Conf ι ν) :
    e.relVel w = 0 ↔ ∀ x ∈ e.normalSpace, M.massInner w x = 0 := by
  constructor
  · intro h x hx
    rw [normalSpace_eq_range] at hx
    obtain ⟨z, rfl⟩ := hx
    rw [mInner_lift, h, inner_zero_left, mul_zero]
  · intro h
    ext s
    rw [relVel_apply, ← mInner_gen, h _ (gen_mem e s)]; rfl

theorem relVel_lift' (z : EuclideanSpace ℝ (Fin ν)) : e.relVel (e.lift z) = z := by
  have hi := M.mass_pos e.i
  have hj := M.mass_pos e.j
  have hne := e.ne
  have h1 : ∀ s t, e.gen s e.i t = if t = s then (M.mass e.i)⁻¹ else 0 := by
    intro s t
    simp [Symbol.gen, Pi.single_eq_of_ne hne, PiLp.single_apply]
  have h2 : ∀ s t, e.gen s e.j t =
      if t = s then -(((e.ε s : ℤ) : ℝ) * (M.mass e.j)⁻¹) else 0 := by
    intro s t
    have h3 : e.gen s e.j =
        -((((e.ε s : ℤ) : ℝ) * (M.mass e.j)⁻¹) • EuclideanSpace.single s (1 : ℝ)) := by
      simp [Symbol.gen, Pi.single_eq_of_ne hne.symm]
    rw [h3]
    by_cases h : t = s <;> simp [PiLp.single_apply, h]
  ext t
  change e.lift z e.i t - ((e.ε t : ℤ) : ℝ) * e.lift z e.j t = z t
  have h3 : ∀ a, e.lift z a t = e.redMass * ∑ s, z s * e.gen s a t := by
    intro a
    change (e.redMass • ∑ s, z s • e.gen s) a t = _
    simp only [Pi.smul_apply, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  rw [h3, h3]
  simp only [h1, h2, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  have h4 := sign_sq e t
  unfold Symbol.redMass
  field_simp
  linear_combination (M.mass e.i * z t) * h4

/-- Generators of two symbols that share exactly one ball are not orthogonal along any axis. -/
theorem mInner_gen_ne_zero (e e' : M.Symbol) (s : Fin ν)
    (h : (e.i = e'.i ∧ e.j ≠ e'.j) ∨ (e.i = e'.j ∧ e.j ≠ e'.i) ∨ (e.j = e'.i ∧ e.i ≠ e'.j) ∨
      (e.j = e'.j ∧ e.i ≠ e'.i)) : M.massInner (e.gen s) (e'.gen s) ≠ 0 := by
  have hi := M.mass_pos e.i
  have hj := M.mass_pos e.j
  have hε := sign_ne e s
  have hε' := sign_ne e' s
  have g : ∀ a, e.gen s a s = (if a = e.i then (M.mass e.i)⁻¹ else 0) -
      (if a = e.j then ((e.ε s : ℤ) : ℝ) * (M.mass e.j)⁻¹ else 0) := by
    intro a
    simp only [Symbol.gen, Pi.sub_apply, PiLp.sub_apply]
    congr 1
    · by_cases h : a = e.i
      · subst h; simp [PiLp.single_apply]
      · simp [h]
    · by_cases h : a = e.j
      · subst h; simp [PiLp.single_apply]
      · simp [h]
  rw [mInner_gen, g, g]
  have n1 := e.ne
  have n2 := e'.ne
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [ite_eq_left h1.symm, ite_eq_right (by rw [← h1]; exact n1),
      ite_eq_right (by rw [h1]; exact n2.symm), ite_eq_right h2.symm]
    simp [hi.ne']
  · rw [ite_eq_right (by rw [h1]; exact n2), ite_eq_right h2.symm, ite_eq_left h1.symm,
      ite_eq_right (by rw [← h1]; exact n1)]
    simp [hi.ne', hε']
  · rw [ite_eq_right (by rw [← h1]; exact n1.symm), ite_eq_left h1.symm, ite_eq_right h2.symm,
      ite_eq_right (by rw [h1]; exact n2.symm)]
    simp [hj.ne', hε]
  · rw [ite_eq_right h2.symm, ite_eq_right (by rw [h1]; exact n2),
      ite_eq_right (by rw [← h1]; exact n1.symm), ite_eq_left h1.symm]
    simp [hj.ne', hε, hε']

end Model

end HardBallsBox
