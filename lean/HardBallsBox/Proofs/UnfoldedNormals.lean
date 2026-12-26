-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Words
public import HardBallsBox.Proofs.Folding
public import HardBallsBox.Proofs.Mass
import all HardBallsBox.Proofs.Nondegenerate
import all HardBallsBox.Proofs.Connected

/-!
# Positive independence of the unfolded normals

At a boundary point of the unfolded configuration space the folded configuration is a boundary point
of the configuration space. When the physical normals there are positively independent, some velocity
`u` points strictly into the interior at every active wall and at every active pair (Gordan's
alternative). Multiplying the coordinates of `u` by the signs of an incident sheet gives a velocity
that points strictly out of every active cylinder: away from the folds the pairing with the unfolded
normal is the physical one, and on a fold a second minimizing sheet can only increase it, because the
relative position points towards the wall and `u` points away from it. Hence no nontrivial
nonnegative combination of the unfolded normals vanishes.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

/-! ### Gordan's alternative -/

/-- Gordan's alternative: for a finite family of vectors without nontrivial nonnegative relation
there is a continuous linear functional that is positive on all of them. -/
theorem exists_functional_pos {κ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : Set κ} (hF : F.Finite) (g : κ → E)
    (h : ∀ a : κ →₀ ℝ, (∀ c ∈ a.support, c ∈ F) → (∀ c, 0 ≤ a c) →
      (a.sum fun c x => x • g c) = 0 → a = 0) :
    ∃ f : E →L[ℝ] ℝ, ∀ c ∈ F, 0 < f (g c) := by
  classical
  have h0 : (0 : E) ∉ convexHull ℝ (g '' F) := by
    intro h1
    have h2 : g '' F = (Finsupp.linearCombination ℝ g) ''
        ((fun c => Finsupp.single c (1 : ℝ)) '' F) := by
      rw [image_image]
      simp
    rw [h2, ← LinearMap.image_convexHull] at h1
    obtain ⟨a, ha, h3⟩ := h1
    have h4 : convexHull ℝ ((fun c => Finsupp.single c (1 : ℝ)) '' F) ⊆
        {b : κ →₀ ℝ | (∀ c, 0 ≤ b c) ∧ (∀ c, c ∉ F → b c = 0) ∧
          Finsupp.linearCombination ℝ (fun _ : κ => (1 : ℝ)) b = 1} := by
      refine convexHull_min ?_ ?_
      · rintro _ ⟨c, hc, rfl⟩
        refine ⟨fun d => ?_, fun d hd => ?_, by simp⟩
        · rw [Finsupp.single_apply]; split_ifs <;> norm_num
        · rw [Finsupp.single_eq_of_ne]
          rintro rfl; exact hd hc
      · rintro b ⟨hb1, hb2, hb3⟩ b' ⟨hb1', hb2', hb3'⟩ s t hs ht hst
        refine ⟨fun c => ?_, fun c hc => ?_, ?_⟩
        · have := hb1 c
          have := hb1' c
          simp only [add_apply, smul_apply, smul_eq_mul]
          positivity
        · simp [hb2 c hc, hb2' c hc]
        · rw [map_add, map_smul, map_smul, hb3, hb3']
          simpa using hst
    obtain ⟨h5, h6, h7⟩ := h4 ha
    have h8 : a = 0 := by
      refine h a (fun c hc => ?_) h5 ?_
      · by_contra hcF
        exact Finsupp.mem_support_iff.1 hc (h6 c hcF)
      · rw [← h3, Finsupp.linearCombination_apply]
    rw [h8, map_zero] at h7
    exact zero_ne_one h7
  have hc : IsClosed (convexHull ℝ (g '' F)) := (hF.image g).isClosed_convexHull ℝ
  obtain ⟨f, u, h1, h2⟩ := geometric_hahn_banach_point_closed (convex_convexHull ℝ _) hc h0
  refine ⟨f, fun c hcF => ?_⟩
  have h3 := h2 (g c) (subset_convexHull ℝ _ ⟨c, hcF, rfl⟩)
  rw [map_zero] at h1
  linarith

/-! ### One coordinate on an axis with walls -/

/-- The same sheet up to a shift. -/
theorem fold_term_le_same {a X Y u w : ℝ} (ha : 0 < a) (m : ℤ) (hX : 0 ≤ X ∧ X ≤ a)
    (hY : 0 ≤ Y ∧ Y ≤ a) (hu0 : X = 0 → 0 < u) (hu1 : X = a → u < 0) (hw0 : Y = 0 → 0 < w)
    (hw1 : Y = a → w < 0) (hd : (X - Y + 2 * m * a) ^ 2 = (X - Y) ^ 2) :
    (X - Y) * (u - w) ≤ (X - Y + 2 * m * a) * (u - w) := by
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hd with h | h
  · rw [h]
  have h1 : X - Y = -(m * a) := by linarith
  have h2 : (m : ℝ) ≤ 1 := by
    by_contra hm; push Not at hm; nlinarith
  have h3 : (-1 : ℝ) ≤ m := by
    by_contra hm; push Not at hm; nlinarith
  have h2' : m ≤ 1 := by exact_mod_cast h2
  have h3' : -1 ≤ m := by exact_mod_cast h3
  rw [h]
  interval_cases m
  · push_cast at h1
    have h4 : X = a := by linarith
    have h5 : Y = 0 := by linarith
    have h6 := hu1 h4
    have h7 := hw0 h5
    rw [h4, h5]
    nlinarith
  · push_cast at h1
    have h4 : X - Y = 0 := by linarith
    rw [h4]; simp
  · push_cast at h1
    have h4 : X = 0 := by linarith
    have h5 : Y = a := by linarith
    have h6 := hu0 h4
    have h7 := hw1 h5
    rw [h4, h5]
    nlinarith

/-- The opposite sheet up to a shift. -/
theorem fold_term_le_opposite {a X Y u w : ℝ} (ha : 0 < a) (m : ℤ) (hX : 0 ≤ X ∧ X ≤ a)
    (hY : 0 ≤ Y ∧ Y ≤ a) (hu0 : X = 0 → 0 < u) (hu1 : X = a → u < 0) (hw0 : Y = 0 → 0 < w)
    (hw1 : Y = a → w < 0) (hd : (X + Y + 2 * m * a) ^ 2 = (X - Y) ^ 2) :
    (X - Y) * (u - w) ≤ (X + Y + 2 * m * a) * (u + w) := by
  have hm : ∀ Z : ℝ, 0 ≤ Z ∧ Z ≤ a → Z = -(m * a) → (Z = 0 ∨ Z = a) := by
    intro Z hZ h1
    have h2 : (m : ℝ) ≤ 0 := by
      by_contra hm; push Not at hm; nlinarith
    have h3 : (-1 : ℝ) ≤ m := by
      by_contra hm; push Not at hm; nlinarith
    have h2' : m ≤ 0 := by exact_mod_cast h2
    have h3' : -1 ≤ m := by exact_mod_cast h3
    interval_cases m
    · right; push_cast at h1; linarith
    · left; push_cast at h1; linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.1 hd with h | h
  · rw [h]
    rcases hm Y hY (by linarith) with h1 | h1
    · have := hw0 h1
      rw [h1]; nlinarith
    · have := hw1 h1
      rw [h1]; nlinarith
  · rw [h]
    rcases hm X hX (by linarith) with h1 | h1
    · have := hu0 h1
      rw [h1]; nlinarith
    · have := hu1 h1
      rw [h1]; nlinarith

/-- One coordinate on an axis with walls: when a sign `ε` and a shift `n` attain the folded distance,
the pairing of the relative position with the relative velocity, both unfolded with the signs `σ`,
`τ` of the sheets, is at least the folded pairing. The folded velocities `u`, `w` point away from
the walls that are touched. -/
theorem fold_term_le {a x y X Y u w : ℝ} (ha : 0 < a) (σ τ ε : ℤˣ) (k l n : ℤ)
    (hx : x = ((σ : ℤ) : ℝ) * X + 2 * k * a) (hy : y = ((τ : ℤ) : ℝ) * Y + 2 * l * a)
    (hX : 0 ≤ X ∧ X ≤ a) (hY : 0 ≤ Y ∧ Y ≤ a) (hu0 : X = 0 → 0 < u) (hu1 : X = a → u < 0)
    (hw0 : Y = 0 → 0 < w) (hw1 : Y = a → w < 0)
    (hd : (x - ((ε : ℤ) : ℝ) * y - n * (2 * a)) ^ 2 = (X - Y) ^ 2) :
    (X - Y) * (u - w) ≤ (x - ((ε : ℤ) : ℝ) * y - n * (2 * a)) *
      (((σ : ℤ) : ℝ) * u - ((ε : ℤ) : ℝ) * (((τ : ℤ) : ℝ) * w)) := by
  have hσ := units_mul_self σ
  set m : ℤ := σ * (k - ε * l - n) with hm
  have hmR : (m : ℝ) = ((σ : ℤ) : ℝ) * (k - ((ε : ℤ) : ℝ) * l - n) := by rw [hm]; push_cast; ring
  have h1 : x - ((ε : ℤ) : ℝ) * y - n * (2 * a) = ((σ : ℤ) : ℝ) *
      (X - (((σ * ε * τ : ℤˣ) : ℤ) : ℝ) * Y + 2 * m * a) := by
    rw [hmR, hx, hy]
    push_cast
    linear_combination (((ε : ℤ) : ℝ) * ((τ : ℤ) : ℝ) * Y -
      2 * (k - ((ε : ℤ) : ℝ) * l - n) * a) * hσ
  have h2 : (x - ((ε : ℤ) : ℝ) * y - n * (2 * a)) *
      (((σ : ℤ) : ℝ) * u - ((ε : ℤ) : ℝ) * (((τ : ℤ) : ℝ) * w)) =
      (X - (((σ * ε * τ : ℤˣ) : ℤ) : ℝ) * Y + 2 * m * a) *
        (u - (((σ * ε * τ : ℤˣ) : ℤ) : ℝ) * w) := by
    rw [h1]
    push_cast
    linear_combination (X - ((σ : ℤ) : ℝ) * ((ε : ℤ) : ℝ) * ((τ : ℤ) : ℝ) * Y + 2 * m * a) * u * hσ
  have h3 : (X - (((σ * ε * τ : ℤˣ) : ℤ) : ℝ) * Y + 2 * m * a) ^ 2 = (X - Y) ^ 2 := by
    rw [← hd, h1, mul_pow, sq ((σ : ℤ) : ℝ), hσ, one_mul]
  rw [h2]
  rcases Int.units_eq_one_or (σ * ε * τ) with h | h
  · rw [h] at h3 ⊢
    simp only [Units.val_one, Int.cast_one, one_mul] at h3 ⊢
    exact fold_term_le_same ha m hX hY hu0 hu1 hw0 hw1 h3
  · rw [h] at h3 ⊢
    simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      sub_neg_eq_add] at h3 ⊢
    exact fold_term_le_opposite ha m hX hY hu0 hu1 hw0 hw1 h3

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-! ### An inward velocity at a boundary point -/

/-- Every linear functional is the mass inner product with a vector. -/
theorem exists_massInner_eq (f : Conf ι ν →L[ℝ] ℝ) : ∃ w, ∀ x, M.massInner x w = f x := by
  refine ⟨fun i => (M.mass i)⁻¹ • (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin ν))).symm
    (f.comp (ContinuousLinearMap.single ℝ (fun _ : ι => EuclideanSpace ℝ (Fin ν)) i)),
    fun x => ?_⟩
  have h1 : f x = ∑ i, f (Pi.single i (x i)) := by
    rw [← map_sum, Finset.univ_sum_single]
  rw [h1]
  unfold massInner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ (M.mass_pos i).ne', one_mul,
    real_inner_comm, InnerProductSpace.toDual_symm_apply]
  simp

/-- The class of an admissible configuration with a touching pair is a boundary point. -/
theorem proj_mem_frontier {p : Conf ι ν} (hp : M.Admissible p) {i j : ι} (hij : i ≠ j)
    {n : Fin ν → ℤ} (hn : M.IsShift n) (h : ‖M.rel p i j n‖ = 2 * M.radius) :
    M.proj p ∈ frontier M.confSpace := by
  refine ⟨subset_closure ⟨p, hp, rfl⟩, fun h1 => ?_⟩
  have hc : Continuous (M.proj) := QuotientAddGroup.continuous_mk
  have h2 : p ∈ interior {q : Conf ι ν | M.Admissible q} := by
    refine interior_maximal ?_ (isOpen_interior.preimage hc) h1
    intro p' hp'
    exact M.proj_mem_confSpace.1 (interior_subset hp')
  exact absurd ((M.strict_of_mem_interior h2).2 i j hij n hn) (by rw [h]; exact lt_irrefl _)

/-- At a boundary point of a non-degenerate system some velocity points strictly into the interior
at every constraint of a given finite set of active constraints. -/
theorem exists_inward (hM : M.Nondegenerate) {p : Conf ι ν} (hp : M.proj p ∈ frontier M.confSpace)
    {F : Set (Constraint ι ν)} (hF : F.Finite) (hF' : ∀ c ∈ F, M.Active p c) :
    ∃ u : Conf ι ν, ∀ c ∈ F, 0 < M.gradPair p u c := by
  obtain ⟨f, hf⟩ := exists_functional_pos hF (M.normal p) fun a ha h0 hs =>
    hM p hp a (fun c hc => hF' c (ha c hc)) h0 hs
  obtain ⟨u, hu⟩ := M.exists_massInner_eq f
  refine ⟨u, fun c hc => ?_⟩
  have h1 := hf c hc
  rw [← hu, normal, massInner_smul_left, massInner_grad] at h1
  exact pos_of_mul_pos_right h1 (inv_nonneg.2 (Real.sqrt_nonneg _))

/-! ### The physical pair of an unfolded contact -/

/-- The physical lattice shift of an unfolded one: it is dropped on the axes with walls. -/
def downShift (n : Fin ν → ℤ) : Fin ν → ℤ := fun s => if s ∈ M.box then 0 else n s

theorem isShift_downShift (n : Fin ν → ℤ) : M.IsShift (M.downShift n) := fun s hs => by
  simp [downShift, hs]

variable {M}

theorem Contact.rel_coord (c : M.Contact) (q : Conf ι ν) (s : Fin ν) :
    c.rel q s = q c.e.i s - ((c.e.ε s : ℤ) : ℝ) * q c.e.j s - c.n s * M.period s := rfl

/-- The coordinates of the folded relative position are not larger. -/
theorem abs_rel_foldConf_le (c : M.Contact) (q : Conf ι ν) (s : Fin ν) :
    |M.rel (M.foldConf q) c.e.i c.e.j (M.downShift c.n) s| ≤ |c.rel q s| := by
  rw [rel_apply, c.rel_coord]
  by_cases hs : s ∈ M.box
  · have h := (abs_fold_sub_fold (M.width s) (M.width_pos hs) (q c.e.i s) (q c.e.j s)).2
      ⟨c.e.ε s, c.n s, rfl⟩
    rw [foldConf_box _ _ _ hs, foldConf_box _ _ _ hs]
    simp only [downShift, hs, ite_true, period, Int.cast_zero, zero_mul, sub_zero]
    refine h.trans_eq ?_
    congr 1; ring
  · rw [foldConf_periodic _ _ _ hs, foldConf_periodic _ _ _ hs]
    simp [downShift, hs, period, c.e.parity s hs]

/-- An active unfolded contact folds to an active pair, and every coordinate of the relative position
keeps its absolute value. -/
theorem rel_foldConf_of_active {q : Conf ι ν} (hq : M.UAdmissible q) (c : M.Contact)
    (hc : ‖c.rel q‖ = 2 * M.radius) :
    ‖M.rel (M.foldConf q) c.e.i c.e.j (M.downShift c.n)‖ = 2 * M.radius ∧
      ∀ s, (c.rel q s) ^ 2 = (M.rel (M.foldConf q) c.e.i c.e.j (M.downShift c.n) s) ^ 2 := by
  have h1 := abs_rel_foldConf_le c q
  have h2 := ((admissible_foldConf_iff M q).2 hq).2 c.e.i c.e.j c.e.ne _
    (M.isShift_downShift c.n)
  have h3 := norm_le_of_abs_le h1
  have h4 : ‖M.rel (M.foldConf q) c.e.i c.e.j (M.downShift c.n)‖ = 2 * M.radius :=
    le_antisymm (h3.trans_eq hc) h2
  refine ⟨h4, fun s => ?_⟩
  have h5 : ∑ s, (M.rel (M.foldConf q) c.e.i c.e.j (M.downShift c.n) s) ^ 2 =
      ∑ s, (c.rel q s) ^ 2 := by
    rw [← EuclideanSpace.real_norm_sq_eq, ← EuclideanSpace.real_norm_sq_eq, h4, hc]
  exact ((Finset.sum_eq_sum_iff_of_le fun s _ => sq_le_sq.2 (h1 s)).1 h5 s
    (Finset.mem_univ s)).symm

/-! ### The lifted velocity -/

/-- The pairing of a velocity with the unit normal of a contact. -/
theorem exists_unormal_pairing (c : M.Contact) (q w : Conf ι ν) :
    ∃ g : Conf ι ν, M.massInner w g = inner ℝ (c.rel q) (c.e.relVel w) ∧
      M.unormal q c.e c.n = (M.massNorm g)⁻¹ • g := by
  refine ⟨∑ s, M.urel q c.e.i c.e.j c.e.ε c.n s • c.e.gen s, ?_, rfl⟩
  rw [← massForm_apply, map_sum, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [map_smul, massForm_apply, mInner_gen, smul_eq_mul]
  simp only [RCLike.inner_apply, conj_trivial]
  rw [mul_comm]
  rfl

/-- The signs of an incident sheet. -/
theorem exists_sheet (M : Model ι ν) (q : Conf ι ν) :
    ∃ (σ : ι → Fin ν → ℤˣ) (k : ι → Fin ν → ℤ),
      (∀ i, ∀ s ∈ M.box, q i s =
        ((σ i s : ℤ) : ℝ) * M.foldConf q i s + 2 * k i s * M.width s) ∧
      ∀ i, ∀ s ∉ M.box, σ i s = 1 := by
  have key : ∀ i s, ∃ (e : ℤˣ) (m : ℤ),
      (s ∈ M.box → q i s = ((e : ℤ) : ℝ) * M.foldConf q i s + 2 * m * M.width s) ∧
      (s ∉ M.box → e = 1) := by
    intro i s
    by_cases hs : s ∈ M.box
    · obtain ⟨e, m, h⟩ := exists_eq_fold (M.width_pos hs) (q i s)
      exact ⟨e, m, fun _ => by rw [foldConf_box _ _ _ hs]; exact h, fun h => (h hs).elim⟩
    · exact ⟨1, 0, fun h => (hs h).elim, fun _ => rfl⟩
  choose σ k h1 h2 using key
  exact ⟨σ, k, h1, h2⟩

/-- A velocity that points strictly into the interior at the active walls and at the physical pair of
an active contact, lifted with the signs of an incident sheet, has a positive pairing with the
normal of the contact. -/
theorem inner_lifted_pos {q : Conf ι ν} (hq : M.UAdmissible q) (c : M.Contact)
    (hc : ‖c.rel q‖ = 2 * M.radius) {σ : ι → Fin ν → ℤˣ} {k : ι → Fin ν → ℤ}
    (hσ : ∀ i, ∀ s ∈ M.box, q i s =
      ((σ i s : ℤ) : ℝ) * M.foldConf q i s + 2 * k i s * M.width s)
    (hσ' : ∀ i, ∀ s ∉ M.box, σ i s = 1) {u : Conf ι ν}
    (hu0 : ∀ i, ∀ s ∈ M.box, M.foldConf q i s = 0 → 0 < u i s)
    (hu1 : ∀ i, ∀ s ∈ M.box, M.foldConf q i s = M.width s → u i s < 0)
    (hu : 0 < inner ℝ (M.rel (M.foldConf q) c.e.i c.e.j (M.downShift c.n)) (u c.e.i - u c.e.j)) :
    0 < inner ℝ (c.rel q)
      (c.e.relVel fun i => WithLp.toLp 2 fun s => ((σ i s : ℤ) : ℝ) * u i s) := by
  refine hu.trans_le ?_
  rw [PiLp.inner_apply, PiLp.inner_apply]
  refine Finset.sum_le_sum fun s _ => ?_
  have hd := (rel_foldConf_of_active hq c hc).2 s
  simp only [RCLike.inner_apply, conj_trivial, relVel_apply, PiLp.sub_apply]
  rw [mul_comm, mul_comm (_ - _) (c.rel q s)]
  rw [rel_apply, c.rel_coord] at hd ⊢
  by_cases hs : s ∈ M.box
  · simp only [downShift, hs, ite_true, period, Int.cast_zero, zero_mul, sub_zero] at hd ⊢
    exact fold_term_le (M.width_pos hs) (σ c.e.i s) (σ c.e.j s) (c.e.ε s) (k c.e.i s) (k c.e.j s)
      (c.n s) (hσ _ s hs) (hσ _ s hs) (M.foldConf_walls q _ s hs) (M.foldConf_walls q _ s hs)
      (hu0 _ s hs) (hu1 _ s hs) (hu0 _ s hs) (hu1 _ s hs) hd
  · rw [foldConf_periodic _ _ _ hs, foldConf_periodic _ _ _ hs, hσ' _ s hs, hσ' _ s hs,
      c.e.parity s hs]
    simp [downShift, hs, period]

/-- At a boundary point of the unfolded configuration space of a non-degenerate system, some velocity
points strictly out of all cylinders of a given finite set of active contacts. -/
theorem exists_unfolded_inward (hM : M.Nondegenerate) {q : Conf ι ν} (hq : M.UAdmissible q)
    (A : Finset M.Contact) (hA : ∀ c ∈ A, ‖c.rel q‖ = 2 * M.radius) :
    ∃ w : Conf ι ν, ∀ c ∈ A, 0 < inner ℝ (c.rel q) (c.e.relVel w) := by
  classical
  rcases A.eq_empty_or_nonempty with rfl | ⟨c₀, hc₀⟩
  · exact ⟨0, by simp⟩
  have hp := (admissible_foldConf_iff M q).2 hq
  have hfr : M.proj (M.foldConf q) ∈ frontier M.confSpace :=
    M.proj_mem_frontier hp c₀.e.ne (M.isShift_downShift c₀.n)
      (rel_foldConf_of_active hq c₀ (hA c₀ hc₀)).1
  set F : Set (Constraint ι ν) := {d | M.Active (M.foldConf q) d ∧
    d ∈ (range fun x : ι × Fin ν => Constraint.lowerWall x.1 x.2) ∪
      (range fun x : ι × Fin ν => Constraint.upperWall x.1 x.2) ∪
      (fun c : M.Contact => Constraint.pair c.e.i c.e.j (M.downShift c.n)) '' (A : Set M.Contact)}
    with hF
  have hFfin : F.Finite := (((finite_range _).union (finite_range _)).union
    (A.finite_toSet.image _)).subset fun d hd => hd.2
  obtain ⟨u, hu⟩ := M.exists_inward hM hfr hFfin fun d hd => hd.1
  obtain ⟨σ, k, hσ, hσ'⟩ := exists_sheet M q
  refine ⟨fun i => WithLp.toLp 2 fun s => ((σ i s : ℤ) : ℝ) * u i s, fun c hc => ?_⟩
  refine inner_lifted_pos hq c (hA c hc) hσ hσ' (fun i s hs h => ?_) (fun i s hs h => ?_) ?_
  · exact hu (.lowerWall i s) ⟨⟨hs, h⟩, Or.inl (Or.inl ⟨(i, s), rfl⟩)⟩
  · exact neg_pos.1 (hu (.upperWall i s) ⟨⟨hs, h⟩, Or.inl (Or.inr ⟨(i, s), rfl⟩)⟩)
  · exact hu (.pair c.e.i c.e.j (M.downShift c.n)) ⟨⟨c.lt, M.isShift_downShift c.n,
      (rel_foldConf_of_active hq c (hA c hc)).1⟩, Or.inr ⟨c, hc, rfl⟩⟩

variable (M)

/-- Proposition 2.4 (2), first half: at every boundary point of the unfolded configuration space the
inward unit normals of the active contacts are positively independent. -/
theorem unfolded_nondegenerate (hM : M.Nondegenerate) (q : Conf ι ν) (hq : M.UAdmissible q)
    (a : M.Contact →₀ ℝ) (ha : ∀ c ∈ a.support, ‖c.rel q‖ = 2 * M.radius) (h0 : ∀ c, 0 ≤ a c)
    (hsum : (a.sum fun c x => x • M.unormal q c.e c.n) = 0) : a = 0 := by
  classical
  obtain ⟨w, hw⟩ := exists_unfolded_inward hM hq a.support ha
  have hpos : ∀ c ∈ a.support, 0 < M.massInner w (M.unormal q c.e c.n) := by
    intro c hc
    obtain ⟨g, hg, hn⟩ := exists_unormal_pairing c q w
    have h1 := hw c hc
    rw [← hg] at h1
    have hg0 : g ≠ 0 := by rintro rfl; simp at h1
    rw [hn, mInner_smul_right]
    exact mul_pos (inv_pos.2 (Real.sqrt_pos.2 (mInner_self_pos hg0))) h1
  have h1 : ∑ c ∈ a.support, a c * M.massInner w (M.unormal q c.e c.n) = 0 := by
    have h2 := congrArg (M.massForm w) hsum
    rw [Finsupp.sum, map_sum, map_zero] at h2
    simpa only [map_smul, massForm_apply, smul_eq_mul] using h2
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun c hc =>
    mul_nonneg (h0 c) (hpos c hc).le).1 h1
  ext c
  by_contra hc
  have hcs : c ∈ a.support := Finsupp.mem_support_iff.2 hc
  rcases mul_eq_zero.1 (h2 c hcs) with h | h
  · exact hc h
  · exact (hpos c hcs).ne' h

end Model

end HardBallsBox
