-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.WallBase
public import HardBallsBox.Proofs.TubeMeasure
public import HardBallsBox.Proofs.UnfoldedNormals
public import HardBallsBox.Proofs.Trajectory

/-!
# Incoming singular states that are not simple

An incoming singular state that is not simple satisfies four equations from a countable list of
polynomial functions of the lifted states, with linearly independent differentials: the energy and
three equations `‖y_c‖² = 4 r²`, `α y_c^s + β y_{c'}^s = 0`, `⟨y_c, R_c V⟩ = 0`, where `y_c` is the
relative position of a contact `c` and `R_c V` its relative velocity. Hence these states have
Hausdorff measure zero in the dimension of the singular sections.

Several active contacts of one pair of balls differ, on each axis, only in the sign of the relative
position. If on every axis with a nonzero entry the sign could be reversed without changing the
parities, then two opposite normals would be active, which a non-degenerate system excludes.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

namespace Nons

/-! ### Null sets from a countable list of functions -/

/-- If at every point of `A` the differentials of the functions of a countable list that vanish there
span a space of dimension at least `n`, then `A` is null in every dimension above `dim E - n`. -/
theorem nons_null_of_rank {E K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Countable K] {g : K → E → ℝ}
    (hg : ∀ k, ContDiff ℝ 1 (g k)) {n : ℕ} {A : Set E}
    (hA : ∀ x ∈ A, ∃ φ : Fin n → (E →L[ℝ] ℝ),
      (∀ a, φ a ∈ Submodule.span ℝ {ψ | ∃ k, g k x = 0 ∧ ψ = fderiv ℝ (g k) x}) ∧
        LinearIndependent ℝ φ) {d : ℝ}
    (hd : (Module.finrank ℝ E : ℝ) - n < d) (hd0 : 0 ≤ d) : μH[d] A = 0 := by
  have hf : ∀ j : Fin n → K, ContDiff ℝ 1 fun (x : E) (a : Fin n) => g (j a) x := fun j =>
    contDiff_pi.2 fun a => hg (j a)
  refine hausdorff_null_of_submersions (F := Fin n → ℝ) hf (fun x hx => ?_)
    (by simpa using hd) hd0
  obtain ⟨φ, h1, h2⟩ := hA x hx
  set S : Set (E →L[ℝ] ℝ) := {ψ | ∃ k, g k x = 0 ∧ ψ = fderiv ℝ (g k) x} with hS
  have h3 : n ≤ Module.finrank ℝ (Submodule.span ℝ S) := by
    have h4 : LinearIndependent ℝ fun a => (⟨φ a, h1 a⟩ : Submodule.span ℝ S) :=
      LinearIndependent.of_comp (Submodule.span ℝ S).subtype h2
    simpa using h4.fintype_card_le_finrank
  obtain ⟨f, hf1, -, hf2⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  choose k hk1 hk2 using hf1
  refine ⟨fun a => k (Fin.castLE h3 a), funext fun a => hk1 _, ?_⟩
  have h5 : LinearIndependent ℝ fun a : Fin n => fderiv ℝ (g (k (Fin.castLE h3 a))) x := by
    have := hf2.comp (Fin.castLE h3) (Fin.castLE_injective h3)
    convert this using 2 with a
    exact (hk2 _).symm
  have h6 : fderiv ℝ (fun (x : E) (a : Fin n) => g (k (Fin.castLE h3 a)) x) x =
      ContinuousLinearMap.pi fun a : Fin n => fderiv ℝ (g (k (Fin.castLE h3 a))) x :=
    fderiv_pi fun a => ((hg _).differentiable (by norm_num)) x
  rw [h6]
  by_contra hsurj
  have h7 : LinearMap.range (ContinuousLinearMap.pi fun a : Fin n =>
      fderiv ℝ (g (k (Fin.castLE h3 a))) x).toLinearMap < ⊤ :=
    lt_top_iff_ne_top.2 fun h => hsurj (LinearMap.range_eq_top.1 h)
  obtain ⟨l, hl0, hl⟩ := Submodule.exists_le_ker_of_lt_top _ h7
  apply hl0
  have h8 : ∀ a, l (Pi.single a 1) = 0 := by
    refine Fintype.linearIndependent_iff.1 h5 (fun a => l (Pi.single a 1)) ?_
    ext ξ
    have h9 := hl ⟨ξ, rfl⟩
    rw [LinearMap.mem_ker] at h9
    have h10 := LinearMap.pi_apply_eq_sum_univ l
      ((ContinuousLinearMap.pi fun a : Fin n => fderiv ℝ (g (k (Fin.castLE h3 a))) x) ξ)
    simp only [ContinuousLinearMap.coe_coe] at h9
    rw [h9] at h10
    simp only [sum_apply, smul_apply, smul_eq_mul, zero_apply]
    rw [h10]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [ContinuousLinearMap.coe_pi', smul_eq_mul]
    rw [mul_comm]
    congr 2
    ext b
    simp [Pi.single_apply, eq_comm]
  ext a
  simpa using h8 a

/-- Four functionals are independent when no nontrivial combination vanishes. -/
theorem nons_independent_four {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f₁ f₂ f₃ f₄ : E →L[ℝ] ℝ}
    (h : ∀ a b d e : ℝ, (∀ ξ, a * f₁ ξ + b * f₂ ξ + d * f₃ ξ + e * f₄ ξ = 0) →
      a = 0 ∧ b = 0 ∧ d = 0 ∧ e = 0) : LinearIndependent ℝ ![f₁, f₂, f₃, f₄] := by
  refine Fintype.linearIndependent_iff.2 fun g hg => ?_
  obtain ⟨h1, h2, h3, h4⟩ := h (g 0) (g 1) (g 2) (g 3) fun ξ => by
    have h5 := DFunLike.congr_fun hg ξ
    rw [Fin.sum_univ_four] at h5
    simpa using h5
  intro i
  fin_cases i <;> assumption

/-! ### Coordinates of the relative positions -/

/-- The coordinate `s` of the relative velocity of a symbol as a functional. -/
@[expose] noncomputable def nonsRho (c : M.Contact) (s : Fin ν) : Conf ι ν →L[ℝ] ℝ :=
  (EuclideanSpace.proj s).comp c.e.relVel.toContinuousLinearMap

theorem nonsRho_apply (c : M.Contact) (s : Fin ν) (ξ : Conf ι ν) :
    nonsRho c s ξ = ξ c.e.i s - ((c.e.ε s : ℤ) : ℝ) * ξ c.e.j s := rfl

/-- Half the differential of `‖y_c‖²`. -/
@[expose] noncomputable def nonsPhi (c : M.Contact) (q : Conf ι ν) : Conf ι ν →L[ℝ] ℝ :=
  ∑ s, c.rel q s • nonsRho c s

theorem nonsPhi_apply (c : M.Contact) (q ξ : Conf ι ν) :
    nonsPhi c q ξ = ∑ s, c.rel q s * (ξ c.e.i s - ((c.e.ε s : ℤ) : ℝ) * ξ c.e.j s) := by
  simp only [nonsPhi, sum_apply, smul_apply, smul_eq_mul, nonsRho_apply]

theorem nonsPhi_eq_inner (c : M.Contact) (q ξ : Conf ι ν) :
    nonsPhi c q ξ = inner ℝ (c.rel q) (c.e.relVel ξ) := by
  rw [nonsPhi_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun s _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, relVel_apply]
  ring

/-- The span of the differentials of the functions of the list that vanish at `q`. -/
@[expose] noncomputable def nonsSpan (M : Model ι ν) (q : Conf ι ν) :
    Submodule ℝ (Conf ι ν →L[ℝ] ℝ) :=
  Submodule.span ℝ ({ψ | ∃ c : M.Contact, ‖c.rel q‖ = 2 * M.radius ∧ ψ = nonsPhi c q} ∪
    {ψ | ∃ (c c' : M.Contact) (s : Fin ν) (α β : ℤ), α * c.rel q s + β * c'.rel q s = 0 ∧
      ψ = (α : ℝ) • nonsRho c s + (β : ℝ) • nonsRho c' s})

theorem nonsPhi_mem {c : M.Contact} {q : Conf ι ν} (hc : ‖c.rel q‖ = 2 * M.radius) :
    nonsPhi c q ∈ nonsSpan M q := Submodule.subset_span (Or.inl ⟨c, hc, rfl⟩)

theorem nonsRho_mem {c c' : M.Contact} {q : Conf ι ν} {s : Fin ν} (α β : ℤ)
    (h : α * c.rel q s + β * c'.rel q s = 0) :
    (α : ℝ) • nonsRho c s + (β : ℝ) • nonsRho c' s ∈ nonsSpan M q :=
  Submodule.subset_span (Or.inr ⟨c, c', s, α, β, h, rfl⟩)

/-- Three linearly independent functionals in a subspace. -/
@[expose] def NonsRankThree (W : Submodule ℝ (Conf ι ν →L[ℝ] ℝ)) : Prop :=
  ∃ f₁ ∈ W, ∃ f₂ ∈ W, ∃ f₃ ∈ W, ∀ a b d : ℝ,
    (∀ ξ, a * f₁ ξ + b * f₂ ξ + d * f₃ ξ = 0) → a = 0 ∧ b = 0 ∧ d = 0

/-- The unit vector of the coordinate `s` of the ball `b`. -/
@[expose] noncomputable def nonsUnit (b : ι) (s : Fin ν) : Conf ι ν := fun b' =>
  WithLp.toLp 2 fun t => if b' = b ∧ t = s then (1 : ℝ) else 0

theorem nonsUnit_apply (b b' : ι) (s t : Fin ν) :
    (nonsUnit b s : Conf ι ν) b' t = if b' = b ∧ t = s then (1 : ℝ) else 0 := rfl

/-- The coefficient of the ball `b` in the relative position. -/
@[expose] noncomputable def nonsKappa (c : M.Contact) (b : ι) (s : Fin ν) : ℝ :=
  (if c.e.i = b then 1 else 0) - ((c.e.ε s : ℤ) : ℝ) * (if c.e.j = b then 1 else 0)

theorem nonsRho_unit (c : M.Contact) (b : ι) (s t : Fin ν) :
    nonsRho c t (nonsUnit b s) = if t = s then nonsKappa c b s else 0 := by
  rw [nonsRho_apply, nonsUnit_apply, nonsUnit_apply, nonsKappa]
  by_cases h : t = s
  · subst h; simp
  · simp [h]

theorem nonsPhi_unit (c : M.Contact) (q : Conf ι ν) (b : ι) (s : Fin ν) :
    nonsPhi c q (nonsUnit b s) = c.rel q s * nonsKappa c b s := by
  simp only [nonsPhi, sum_apply, smul_apply, smul_eq_mul, nonsRho_unit]
  rw [Finset.sum_eq_single s]
  · simp
  · intro t _ ht; simp [ht]
  · simp

theorem nons_eps_sq (c : M.Contact) (s : Fin ν) :
    ((c.e.ε s : ℤ) : ℝ) * ((c.e.ε s : ℤ) : ℝ) = 1 := sign_sq c.e s

theorem nonsKappa_i (c : M.Contact) (s : Fin ν) : nonsKappa c c.e.i s = 1 := by
  simp [nonsKappa, c.e.ne.symm]

theorem nonsKappa_j (c : M.Contact) (s : Fin ν) :
    nonsKappa c c.e.j s = -((c.e.ε s : ℤ) : ℝ) := by
  simp [nonsKappa, c.e.ne]

theorem nonsKappa_sq (c : M.Contact) (b : ι) (s : Fin ν) (hb : c.e.i = b ∨ c.e.j = b) :
    nonsKappa c b s ^ 2 = 1 := by
  rcases hb with rfl | rfl
  · rw [nonsKappa_i, one_pow]
  · rw [nonsKappa_j, neg_sq, sq, nons_eps_sq]

theorem nonsKappa_ne (c : M.Contact) (b : ι) (s : Fin ν) (hb : c.e.i = b ∨ c.e.j = b) :
    nonsKappa c b s ≠ 0 := by
  intro h
  have := nonsKappa_sq c b s hb
  rw [h] at this
  norm_num at this

theorem nonsKappa_zero (c : M.Contact) (b : ι) (s : Fin ν) (hb : ¬ (c.e.i = b ∨ c.e.j = b)) :
    nonsKappa c b s = 0 := by
  rw [not_or] at hb
  simp [nonsKappa, hb.1, hb.2]

theorem nons_sum_sq {c : M.Contact} {q : Conf ι ν} (hc : ‖c.rel q‖ = 2 * M.radius) :
    ∑ s, c.rel q s ^ 2 = (2 * M.radius) ^ 2 := by
  rw [← hc, EuclideanSpace.real_norm_sq_eq]

theorem nons_exists_ne {c : M.Contact} {q : Conf ι ν} (hc : ‖c.rel q‖ = 2 * M.radius) :
    ∃ s, c.rel q s ≠ 0 := by
  by_contra h
  push Not at h
  have h1 := nons_sum_sq hc
  have := M.radius_pos
  simp only [h, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero] at h1
  nlinarith

theorem nons_period_pos (M : Model ι ν) (s : Fin ν) : 0 < M.period s := by
  unfold period
  split_ifs with h
  · have := M.width_pos h
    linarith
  · exact M.len_pos s

theorem nons_countable_contact (M : Model ι ν) : Countable M.Contact := by
  have h : Function.Injective fun c : M.Contact => (c.e.i, c.e.j, c.e.ε, c.n) := by
    rintro ⟨⟨i, j, ε, h1, h2⟩, n, h3⟩ ⟨⟨i', j', ε', h1', h2'⟩, n', h3'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl, rfl⟩ := h
    rfl
  exact h.countable

/-- Another axis. -/
theorem nons_exists_axis (hν : 2 ≤ ν) (s : Fin ν) : ∃ t : Fin ν, t ≠ s := by
  have : Nontrivial (Fin ν) := Fin.nontrivial_iff_two_le.2 hν
  exact exists_ne s

/-! ### Contacts of one pair of balls -/

/-- Two contacts of the same pair of balls. -/
@[expose] def NonsSame (c c' : M.Contact) : Prop := c'.e.i = c.e.i ∧ c'.e.j = c.e.j

theorem NonsSame.symm {c c' : M.Contact} (h : NonsSame c c') : NonsSame c' c :=
  ⟨h.1.symm, h.2.symm⟩

theorem NonsSame.trans {c c' c'' : M.Contact} (h : NonsSame c c') (h' : NonsSame c' c'') :
    NonsSame c c'' := ⟨h'.1.trans h.1, h'.2.trans h.2⟩

/-- Different contacts of one pair differ on some axis. -/
theorem nons_exists_label {c c' : M.Contact} (hne : c' ≠ c) (h : NonsSame c c') :
    ∃ s, ¬ (c'.e.ε s = c.e.ε s ∧ c'.n s = c.n s) := by
  by_contra hcon
  push Not at hcon
  apply hne
  obtain ⟨⟨i, j, ε, h1, h2⟩, n, h3⟩ := c
  obtain ⟨⟨i', j', ε', h1', h2'⟩, n', h3'⟩ := c'
  obtain ⟨rfl, rfl⟩ := h
  obtain rfl : ε' = ε := funext fun s => (hcon s).1
  obtain rfl : n' = n := funext fun s => (hcon s).2
  rfl

/-- Two different pairs: the second one has a ball that the first one does not have. -/
theorem nons_exists_ball {c c' : M.Contact} (h : ¬ NonsSame c c') :
    ∃ b, (c'.e.i = b ∨ c'.e.j = b) ∧ ¬ (c.e.i = b ∨ c.e.j = b) := by
  by_contra hcon
  push Not at hcon
  have h1 := hcon _ (Or.inl rfl)
  have h2 := hcon _ (Or.inr rfl)
  have h3 := c.lt
  have h4 := c'.lt
  apply h
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · rw [← h1, ← h2] at h4; exact absurd h4 (lt_irrefl _)
  · exact ⟨h1.symm, h2.symm⟩
  · rw [← h1, ← h2] at h4; exact absurd h4 h3.asymm
  · rw [← h1, ← h2] at h4; exact absurd h4 (lt_irrefl _)

/-- An active contact minimizes the relative position on each axis separately. -/
theorem nons_sq_le {q : Conf ι ν} (hq : M.UAdmissible q) {c c' : M.Contact} (h : NonsSame c c')
    (hc : ‖c.rel q‖ = 2 * M.radius) (s : Fin ν) : c.rel q s ^ 2 ≤ c'.rel q s ^ 2 := by
  have hpar : M.IsParity (Function.update c.e.ε s (c'.e.ε s)) := by
    intro t ht
    by_cases hts : t = s
    · subst hts; rw [Function.update_self]; exact c'.e.parity t ht
    · rw [Function.update_of_ne hts]; exact c.e.parity t ht
  set d : M.Contact := ⟨⟨c.e.i, c.e.j, Function.update c.e.ε s (c'.e.ε s), c.e.ne, hpar⟩,
    Function.update c.n s (c'.n s), c.lt⟩ with hd
  have h1 : d.rel q s = c'.rel q s := by
    rw [Contact.rel_coord, Contact.rel_coord, h.1, h.2]
    simp [hd]
  have h2 : ∀ t, t ≠ s → d.rel q t = c.rel q t := by
    intro t ht
    rw [Contact.rel_coord, Contact.rel_coord]
    simp [hd, ht]
  have h3 := (uadmissible_iff q).1 hq d
  have h4 : ∑ t, (d.rel q t ^ 2 - c.rel q t ^ 2) = d.rel q s ^ 2 - c.rel q s ^ 2 :=
    Finset.sum_eq_single s (fun t _ ht => by rw [h2 t ht, sub_self]) (by simp)
  rw [Finset.sum_sub_distrib, nons_sum_sq hc, ← EuclideanSpace.real_norm_sq_eq, h1] at h4
  have := M.radius_pos
  nlinarith

theorem nons_sq_eq {q : Conf ι ν} (hq : M.UAdmissible q) {c c' : M.Contact} (h : NonsSame c c')
    (hc : ‖c.rel q‖ = 2 * M.radius) (hc' : ‖c'.rel q‖ = 2 * M.radius) (s : Fin ν) :
    c'.rel q s = c.rel q s ∨ c'.rel q s = -c.rel q s :=
  sq_eq_sq_iff_eq_or_eq_neg.1 (le_antisymm (nons_sq_le hq h.symm hc' s) (nons_sq_le hq h hc s))

/-- There are no two active contacts with opposite differentials. -/
theorem nons_not_opposite (hM : M.Nondegenerate) {q : Conf ι ν} (hq : M.UAdmissible q)
    {c c' : M.Contact} (hc : ‖c.rel q‖ = 2 * M.radius) (hc' : ‖c'.rel q‖ = 2 * M.radius) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (h : ∀ ξ, a * nonsPhi c q ξ + b * nonsPhi c' q ξ = 0) :
    a = 0 ∧ b = 0 := by
  classical
  obtain ⟨w, hw⟩ := exists_unfolded_inward hM hq {c, c'} (by
    intro d hd
    rcases Finset.mem_insert.1 hd with rfl | hd
    · exact hc
    · rw [Finset.mem_singleton.1 hd]; exact hc')
  have h1 := hw c (by simp)
  have h2 := hw c' (by simp)
  rw [← nonsPhi_eq_inner] at h1 h2
  have h3 := h w
  have h4 := mul_nonneg ha h1.le
  have h5 := mul_nonneg hb h2.le
  exact ⟨(mul_eq_zero.1 (by linarith : a * nonsPhi c q w = 0)).resolve_right h1.ne',
    (mul_eq_zero.1 (by linarith : b * nonsPhi c' q w = 0)).resolve_right h2.ne'⟩

/-- On some axis with a nonzero entry the sign of the relative position cannot be reversed without a
change of the parity. -/
theorem nons_exists_rigid (hM : M.Nondegenerate) {q : Conf ι ν} (hq : M.UAdmissible q)
    {c : M.Contact} (hc : ‖c.rel q‖ = 2 * M.radius) :
    ∃ r, c.rel q r ≠ 0 ∧ ∀ c' : M.Contact, NonsSame c c' → ‖c'.rel q‖ = 2 * M.radius →
      c'.e.ε r = c.e.ε r → c'.n r = c.n r := by
  by_contra hcon
  push Not at hcon
  have key : ∀ r, ∃ m : ℤ, q c.e.i r - ((c.e.ε r : ℤ) : ℝ) * q c.e.j r - m * M.period r =
      -c.rel q r := by
    intro r
    by_cases h0 : c.rel q r = 0
    · exact ⟨c.n r, by rw [← Contact.rel_coord, h0, neg_zero]⟩
    · obtain ⟨c', h1, h2, h3, h4⟩ := hcon r h0
      refine ⟨c'.n r, ?_⟩
      have h5 : q c.e.i r - ((c.e.ε r : ℤ) : ℝ) * q c.e.j r - c'.n r * M.period r =
          c'.rel q r := by rw [Contact.rel_coord, h1.1, h1.2, h3]
      rw [h5]
      refine (nons_sq_eq hq h1 hc h2 r).resolve_left fun h6 => h4 ?_
      rw [← h5, Contact.rel_coord] at h6
      have h7 : ((c'.n r : ℝ) - c.n r) * M.period r = 0 := by linarith
      have h8 := (mul_eq_zero.1 h7).resolve_right (nons_period_pos M r).ne'
      exact_mod_cast sub_eq_zero.1 h8
  choose m hm using key
  have h1 : (⟨c.e, m, c.lt⟩ : M.Contact).rel q = -c.rel q := by
    ext r
    rw [Contact.rel_coord]
    exact hm r
  have h2 := nons_not_opposite hM hq hc (c' := ⟨c.e, m, c.lt⟩) (by rw [h1, norm_neg, hc])
    zero_le_one zero_le_one (fun ξ => by
      rw [nonsPhi_eq_inner, nonsPhi_eq_inner, h1, inner_neg_left]; ring)
  exact one_ne_zero h2.1

/-- An axis on which two active contacts of a pair differ gives an equation for the coordinates of the
two balls on this axis; if the parities differ, it contains only one of the two coordinates. -/
theorem nons_tie {q : Conf ι ν} (hq : M.UAdmissible q) {c c' : M.Contact} (h : NonsSame c c')
    (hc : ‖c.rel q‖ = 2 * M.radius) (hc' : ‖c'.rel q‖ = 2 * M.radius) {s : Fin ν}
    (hs : ¬ (c'.e.ε s = c.e.ε s ∧ c'.n s = c.n s)) :
    ∃ τ ∈ nonsSpan M q, (∀ b t, t ≠ s → τ (nonsUnit b t) = 0) ∧
      (∀ b, ¬ (c.e.i = b ∨ c.e.j = b) → τ (nonsUnit b s) = 0) ∧
      (∃ b, (c.e.i = b ∨ c.e.j = b) ∧ τ (nonsUnit b s) ≠ 0) ∧
      (c'.e.ε s ≠ c.e.ε s → ∃ b, (c.e.i = b ∨ c.e.j = b) ∧ τ (nonsUnit b s) = 0) ∧
      (c'.e.ε s = c.e.ε s → τ (nonsUnit c.e.i s) = 2 ∧
        τ (nonsUnit c.e.j s) = -2 * ((c.e.ε s : ℤ) : ℝ)) ∧
      (c'.e.ε s ≠ c.e.ε s → (τ (nonsUnit c.e.i s) = 0 ∧
          τ (nonsUnit c.e.j s) = -2 * ((c.e.ε s : ℤ) : ℝ)) ∨
        (τ (nonsUnit c.e.i s) = 2 ∧ τ (nonsUnit c.e.j s) = 0)) := by
  have hi : nonsKappa c' c.e.i s = 1 := by rw [← h.1, nonsKappa_i]
  have hj : nonsKappa c' c.e.j s = -((c'.e.ε s : ℤ) : ℝ) := by rw [← h.2, nonsKappa_j]
  have hi0 := nonsKappa_i c s
  have hj0 := nonsKappa_j c s
  have hε := nons_eps_sq c s
  have hε0 : ((c.e.ε s : ℤ) : ℝ) ≠ 0 := sign_ne c.e s
  have hopp : c'.e.ε s ≠ c.e.ε s → ((c'.e.ε s : ℤ) : ℝ) = -((c.e.ε s : ℤ) : ℝ) := by
    intro hne
    rcases Int.units_eq_one_or (c'.e.ε s) with h1 | h1 <;>
      rcases Int.units_eq_one_or (c.e.ε s) with h2 | h2 <;> simp_all
  have hout : ∀ b, ¬ (c.e.i = b ∨ c.e.j = b) → nonsKappa c b s = 0 ∧ nonsKappa c' b s = 0 :=
    fun b hb => ⟨nonsKappa_zero c b s hb, nonsKappa_zero c' b s (by rw [h.1, h.2]; exact hb)⟩
  rcases nons_sq_eq hq h hc hc' s with h1 | h1
  · have hne : c'.e.ε s ≠ c.e.ε s := by
      intro he
      refine hs ⟨he, ?_⟩
      rw [Contact.rel_coord, Contact.rel_coord, h.1, h.2, he] at h1
      have h7 : ((c'.n s : ℝ) - c.n s) * M.period s = 0 := by linarith
      have h8 := (mul_eq_zero.1 h7).resolve_right (nons_period_pos M s).ne'
      exact_mod_cast sub_eq_zero.1 h8
    have hval : ∀ b t, (((1 : ℤ) : ℝ) • nonsRho c s + ((-1 : ℤ) : ℝ) • nonsRho c' s) (nonsUnit b t) =
        if s = t then nonsKappa c b t - nonsKappa c' b t else 0 := by
      intro b t
      rw [add_apply, smul_apply, smul_apply, nonsRho_unit, nonsRho_unit]
      split_ifs <;> simp [sub_eq_add_neg]
    have hvi : (((1 : ℤ) : ℝ) • nonsRho c s + ((-1 : ℤ) : ℝ) • nonsRho c' s)
        (nonsUnit c.e.i s) = 0 := by rw [hval, ite_eq_left rfl, hi, hi0, sub_self]
    have hvj : (((1 : ℤ) : ℝ) • nonsRho c s + ((-1 : ℤ) : ℝ) • nonsRho c' s)
        (nonsUnit c.e.j s) = -2 * ((c.e.ε s : ℤ) : ℝ) := by
      rw [hval, ite_eq_left rfl, hj, hj0, hopp hne]; ring
    refine ⟨_, nonsRho_mem (c := c) (c' := c') (s := s) 1 (-1) (by rw [h1]; push_cast; ring),
      fun b t ht => ?_, fun b hb => ?_, ⟨c.e.j, Or.inr rfl, ?_⟩, fun _ => ⟨c.e.i, Or.inl rfl, hvi⟩,
      fun he => absurd he hne, fun _ => Or.inl ⟨hvi, hvj⟩⟩
    · rw [hval, ite_eq_right ht.symm]
    · rw [hval, ite_eq_left rfl, (hout b hb).1, (hout b hb).2, sub_self]
    · rw [hvj]; exact mul_ne_zero (by norm_num) hε0
  · have hval : ∀ b t, (((1 : ℤ) : ℝ) • nonsRho c s + ((1 : ℤ) : ℝ) • nonsRho c' s) (nonsUnit b t) =
        if s = t then nonsKappa c b t + nonsKappa c' b t else 0 := by
      intro b t
      rw [add_apply, smul_apply, smul_apply, nonsRho_unit, nonsRho_unit]
      split_ifs <;> simp
    have hvi : (((1 : ℤ) : ℝ) • nonsRho c s + ((1 : ℤ) : ℝ) • nonsRho c' s)
        (nonsUnit c.e.i s) = 2 := by rw [hval, ite_eq_left rfl, hi, hi0]; norm_num
    have hvj : (((1 : ℤ) : ℝ) • nonsRho c s + ((1 : ℤ) : ℝ) • nonsRho c' s)
        (nonsUnit c.e.j s) = -((c.e.ε s : ℤ) : ℝ) - ((c'.e.ε s : ℤ) : ℝ) := by
      rw [hval, ite_eq_left rfl, hj, hj0]; ring
    refine ⟨_, nonsRho_mem (c := c) (c' := c') (s := s) 1 1 (by rw [h1]; push_cast; ring),
      fun b t ht => ?_, fun b hb => ?_, ⟨c.e.i, Or.inl rfl, by rw [hvi]; norm_num⟩,
      fun hne => ⟨c.e.j, Or.inr rfl, by rw [hvj, hopp hne]; ring⟩,
      fun he => ⟨hvi, by rw [hvj, he]; ring⟩,
      fun hne => Or.inr ⟨hvi, by rw [hvj, hopp hne]; ring⟩⟩
    · rw [hval, ite_eq_right ht.symm]
    · rw [hval, ite_eq_left rfl, (hout b hb).1, (hout b hb).2, add_zero]

/-! ### Three independent equations for the position -/

/-- If both coordinates of the two balls on some axis are determined, there is a third equation. -/
theorem nons_rank_axis (hν : 2 ≤ ν) {q : Conf ι ν} {c : M.Contact}
    (hc : ‖c.rel q‖ = 2 * M.radius) {s : Fin ν} {τ τ' : Conf ι ν →L[ℝ] ℝ} (hτ : τ ∈ nonsSpan M q)
    (hτ' : τ' ∈ nonsSpan M q)
    (h0 : ∀ b t, t ≠ s → τ (nonsUnit b t) = 0 ∧ τ' (nonsUnit b t) = 0)
    (hdet : ∀ a b : ℝ, a * τ (nonsUnit c.e.i s) + b * τ' (nonsUnit c.e.i s) = 0 →
      a * τ (nonsUnit c.e.j s) + b * τ' (nonsUnit c.e.j s) = 0 → a = 0 ∧ b = 0) :
    NonsRankThree (nonsSpan M q) := by
  obtain ⟨t, ht⟩ := nons_exists_axis hν s
  obtain ⟨f, hf, hne⟩ : ∃ f ∈ nonsSpan M q, f (nonsUnit c.e.i t) ≠ 0 := by
    by_cases hy : c.rel q t = 0
    · refine ⟨_, nonsRho_mem (c := c) (c' := c) (s := t) 1 0 (by rw [hy]; simp), ?_⟩
      rw [add_apply, smul_apply, smul_apply, nonsRho_unit, nonsKappa_i]
      simp
    · refine ⟨_, nonsPhi_mem hc, ?_⟩
      rw [nonsPhi_unit, nonsKappa_i, mul_one]
      exact hy
  refine ⟨τ, hτ, τ', hτ', f, hf, fun a b d h => ?_⟩
  have h1 := h (nonsUnit c.e.i t)
  rw [(h0 _ t ht).1, (h0 _ t ht).2, mul_zero, mul_zero, add_zero, zero_add] at h1
  have hd := (mul_eq_zero.1 h1).resolve_right hne
  subst hd
  have h2 := hdet a b (by simpa using h (nonsUnit c.e.i s)) (by simpa using h (nonsUnit c.e.j s))
  exact ⟨h2.1, h2.2, rfl⟩

/-- Ties of an active contact with other contacts of its pair on two different axes. -/
theorem nons_rank_two_ties (hM : M.Nondegenerate) {q : Conf ι ν} (hq : M.UAdmissible q)
    {c c' c'' : M.Contact} (hc : ‖c.rel q‖ = 2 * M.radius) (hc' : ‖c'.rel q‖ = 2 * M.radius)
    (hc'' : ‖c''.rel q‖ = 2 * M.radius) (h' : NonsSame c c') (h'' : NonsSame c c'') {s t : Fin ν}
    (hst : s ≠ t) (hs : ¬ (c'.e.ε s = c.e.ε s ∧ c'.n s = c.n s))
    (ht : ¬ (c''.e.ε t = c.e.ε t ∧ c''.n t = c.n t)) : NonsRankThree (nonsSpan M q) := by
  obtain ⟨r, hr0, hr⟩ := nons_exists_rigid hM hq hc
  obtain ⟨τ, hτ, h1, -, ⟨b₁, hb₁, h2⟩, h3, -⟩ := nons_tie hq h' hc hc' hs
  obtain ⟨τ', hτ', h1', -, ⟨b₂, hb₂, h2'⟩, h3', -⟩ := nons_tie hq h'' hc hc'' ht
  obtain ⟨b₀, hb₀, h4, h5⟩ : ∃ b₀, (c.e.i = b₀ ∨ c.e.j = b₀) ∧ τ (nonsUnit b₀ r) = 0 ∧
      τ' (nonsUnit b₀ r) = 0 := by
    by_cases hrs : r = s
    · subst hrs
      obtain ⟨b, hb, h6⟩ := h3 fun he => hs ⟨he, hr c' h' hc' he⟩
      exact ⟨b, hb, h6, h1' b r hst⟩
    · by_cases hrt : r = t
      · subst hrt
        obtain ⟨b, hb, h6⟩ := h3' fun he => ht ⟨he, hr c'' h'' hc'' he⟩
        exact ⟨b, hb, h1 b r hst.symm, h6⟩
      · exact ⟨c.e.i, Or.inl rfl, h1 _ r hrs, h1' _ r hrt⟩
  refine ⟨_, nonsPhi_mem hc, τ, hτ, τ', hτ', fun a b d h => ?_⟩
  have h6 := h (nonsUnit b₀ r)
  rw [h4, h5, mul_zero, mul_zero, add_zero, add_zero, nonsPhi_unit] at h6
  have ha := (mul_eq_zero.1 h6).resolve_right (mul_ne_zero hr0 (nonsKappa_ne c b₀ r hb₀))
  subst ha
  have h7 := h (nonsUnit b₁ s)
  rw [h1' _ s hst, zero_mul, zero_add, mul_zero, add_zero] at h7
  have h8 := h (nonsUnit b₂ t)
  rw [h1 _ t hst.symm, zero_mul, zero_add, mul_zero, zero_add] at h8
  exact ⟨rfl, (mul_eq_zero.1 h7).resolve_right h2, (mul_eq_zero.1 h8).resolve_right h2'⟩

/-- Three active contacts with three different labels on one axis. -/
theorem nons_rank_one_axis (hν : 2 ≤ ν) {q : Conf ι ν} (hq : M.UAdmissible q)
    {c c' c'' : M.Contact} (hc : ‖c.rel q‖ = 2 * M.radius) (hc' : ‖c'.rel q‖ = 2 * M.radius)
    (hc'' : ‖c''.rel q‖ = 2 * M.radius) (h' : NonsSame c c') (h'' : NonsSame c c'') {s : Fin ν}
    (hs : ¬ (c'.e.ε s = c.e.ε s ∧ c'.n s = c.n s)) (he : c'.e.ε s = c.e.ε s)
    (he' : c''.e.ε s ≠ c.e.ε s) : NonsRankThree (nonsSpan M q) := by
  obtain ⟨τ, hτ, h1, -, -, -, h2, -⟩ := nons_tie hq h' hc hc' hs
  obtain ⟨τ', hτ', h1', -, -, -, -, h3⟩ := nons_tie hq h'' hc hc'' fun h => he' h.1
  have hε0 : ((c.e.ε s : ℤ) : ℝ) ≠ 0 := sign_ne c.e s
  refine nons_rank_axis hν hc hτ hτ' (fun b t ht => ⟨h1 b t ht, h1' b t ht⟩) fun a b ha hb => ?_
  rw [(h2 he).1] at ha
  rw [(h2 he).2] at hb
  rcases h3 he' with ⟨h4, h5⟩ | ⟨h4, h5⟩
  · rw [h4] at ha
    rw [h5] at hb
    have ha0 : a = 0 := by linarith
    refine ⟨ha0, ?_⟩
    rw [ha0, zero_mul, zero_add] at hb
    exact (mul_eq_zero.1 hb).resolve_right (mul_ne_zero (by norm_num) hε0)
  · rw [h4] at ha
    rw [h5, mul_zero, add_zero] at hb
    have ha0 := (mul_eq_zero.1 hb).resolve_right (mul_ne_zero (by norm_num) hε0)
    exact ⟨ha0, by rw [ha0] at ha; linarith⟩

/-- Three different active contacts of one pair. -/
theorem nons_rank_same (hν : 2 ≤ ν) (hM : M.Nondegenerate) {q : Conf ι ν} (hq : M.UAdmissible q)
    {c c' c'' : M.Contact} (hc : ‖c.rel q‖ = 2 * M.radius) (hc' : ‖c'.rel q‖ = 2 * M.radius)
    (hc'' : ‖c''.rel q‖ = 2 * M.radius) (h' : NonsSame c c') (h'' : NonsSame c c'') (h₁ : c' ≠ c)
    (h₂ : c'' ≠ c) (h₃ : c'' ≠ c') : NonsRankThree (nonsSpan M q) := by
  obtain ⟨s, hs⟩ := nons_exists_label h₁ h'
  obtain ⟨t, ht⟩ := nons_exists_label h₂ h''
  obtain ⟨u, hu⟩ := nons_exists_label h₃ (h'.symm.trans h'')
  by_cases hst : s = t
  swap
  · exact nons_rank_two_ties hM hq hc hc' hc'' h' h'' hst hs ht
  subst hst
  by_cases hsu : s = u
  swap
  · refine nons_rank_two_ties hM hq hc' hc hc'' h'.symm (h'.symm.trans h'') hsu ?_ hu
    exact fun h => hs ⟨h.1.symm, h.2.symm⟩
  subst hsu
  by_cases he : c'.e.ε s = c.e.ε s
  · by_cases he' : c''.e.ε s = c.e.ε s
    · exfalso
      have key : ∀ d : M.Contact, NonsSame c d → ‖d.rel q‖ = 2 * M.radius →
          ¬ (d.e.ε s = c.e.ε s ∧ d.n s = c.n s) → d.e.ε s = c.e.ε s →
          (d.n s : ℝ) * M.period s = 2 * c.rel q s + c.n s * M.period s := by
        intro d hd hda hdl hde
        rcases nons_sq_eq hq hd hc hda s with h4 | h4
        · exfalso
          refine hdl ⟨hde, ?_⟩
          rw [Contact.rel_coord, Contact.rel_coord, hd.1, hd.2, hde] at h4
          have h7 : ((d.n s : ℝ) - c.n s) * M.period s = 0 := by linarith
          have h8 := (mul_eq_zero.1 h7).resolve_right (nons_period_pos M s).ne'
          exact_mod_cast sub_eq_zero.1 h8
        · rw [Contact.rel_coord, hd.1, hd.2, hde] at h4
          rw [Contact.rel_coord] at h4 ⊢
          linarith
      have h4 := key c' h' hc' hs he
      have h5 := key c'' h'' hc'' ht he'
      refine hu ⟨he'.trans he.symm, ?_⟩
      have h6 := mul_right_cancel₀ (nons_period_pos M s).ne' (h5.trans h4.symm)
      exact_mod_cast h6
    · exact nons_rank_one_axis hν hq hc hc' hc'' h' h'' hs he he'
  · by_cases he' : c''.e.ε s = c.e.ε s
    · exact nons_rank_one_axis hν hq hc hc'' hc' h'' h' ht he' he
    · have he'' : c''.e.ε s = c'.e.ε s := by
        rcases Int.units_eq_one_or (c'.e.ε s) with h1 | h1 <;>
          rcases Int.units_eq_one_or (c.e.ε s) with h2 | h2 <;>
            rcases Int.units_eq_one_or (c''.e.ε s) with h3 | h3 <;> simp_all
      exact nons_rank_one_axis hν hq hc' hc'' hc (h'.symm.trans h'') h'.symm hu he''
        fun h => he h.symm

/-- Two active contacts of one pair and an active contact of another pair. -/
theorem nons_rank_other (hM : M.Nondegenerate) {q : Conf ι ν} (hq : M.UAdmissible q)
    {c c' d : M.Contact} (hc : ‖c.rel q‖ = 2 * M.radius) (hc' : ‖c'.rel q‖ = 2 * M.radius)
    (hd : ‖d.rel q‖ = 2 * M.radius) (h' : NonsSame c c') (h₁ : c' ≠ c) (h₂ : ¬ NonsSame c d) :
    NonsRankThree (nonsSpan M q) := by
  obtain ⟨s, hs⟩ := nons_exists_label h₁ h'
  obtain ⟨k, hk, hk'⟩ := nons_exists_ball h₂
  obtain ⟨t, ht⟩ := nons_exists_ne hd
  obtain ⟨r, hr0, hr⟩ := nons_exists_rigid hM hq hc
  obtain ⟨τ, hτ, h1, h1o, ⟨b₁, hb₁, h2⟩, h3, -⟩ := nons_tie hq h' hc hc' hs
  obtain ⟨b₀, hb₀, h4⟩ : ∃ b₀, (c.e.i = b₀ ∨ c.e.j = b₀) ∧ τ (nonsUnit b₀ r) = 0 := by
    by_cases hrs : r = s
    · subst hrs
      exact h3 fun he => hs ⟨he, hr c' h' hc' he⟩
    · exact ⟨c.e.i, Or.inl rfl, h1 _ r hrs⟩
  refine ⟨_, nonsPhi_mem hc, τ, hτ, _, nonsPhi_mem hd, fun a b e h => ?_⟩
  have h5 := h (nonsUnit k t)
  have h6 : τ (nonsUnit k t) = 0 := by
    by_cases hts : t = s
    · subst hts; exact h1o k hk'
    · exact h1 k t hts
  rw [h6, nonsPhi_unit, nonsPhi_unit, nonsKappa_zero c k t hk', mul_zero, mul_zero, mul_zero,
    add_zero, zero_add] at h5
  have he := (mul_eq_zero.1 h5).resolve_right (mul_ne_zero ht (nonsKappa_ne d k t hk))
  subst he
  have h7 := h (nonsUnit b₀ r)
  rw [h4, nonsPhi_unit, mul_zero, zero_mul, add_zero, add_zero] at h7
  have ha := (mul_eq_zero.1 h7).resolve_right (mul_ne_zero hr0 (nonsKappa_ne c b₀ r hb₀))
  subst ha
  have h8 := h (nonsUnit b₁ s)
  rw [zero_mul, zero_mul, zero_add, add_zero] at h8
  exact ⟨rfl, (mul_eq_zero.1 h8).resolve_right h2, rfl⟩

/-- Active contacts of two different pairs whose relative positions agree up to signs. -/
theorem nons_rank_equal (hν : 2 ≤ ν) {q : Conf ι ν} {c d : M.Contact}
    (hc : ‖c.rel q‖ = 2 * M.radius) (h : ¬ NonsSame c d)
    (hsq : ∀ s, d.rel q s ^ 2 = c.rel q s ^ 2) : NonsRankThree (nonsSpan M q) := by
  obtain ⟨k, hk, hk'⟩ := nons_exists_ball h
  have key : ∀ s, ∃ τ ∈ nonsSpan M q, τ (nonsUnit k s) ≠ 0 ∧ ∀ t, t ≠ s → τ (nonsUnit k t) = 0 := by
    intro s
    have hval : ∀ (β : ℤ) (t : Fin ν), (((1 : ℤ) : ℝ) • nonsRho c s + (β : ℝ) • nonsRho d s)
        (nonsUnit k t) = if s = t then β * nonsKappa d k t else 0 := by
      intro β t
      rw [add_apply, smul_apply, smul_apply, nonsRho_unit, nonsRho_unit, nonsKappa_zero c k t hk']
      split_ifs <;> simp
    have hκ := nonsKappa_ne d k s hk
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 (hsq s) with h1 | h1
    · refine ⟨_, nonsRho_mem (c := c) (c' := d) (s := s) 1 (-1) (by rw [h1]; push_cast; ring), ?_,
        fun t ht => ?_⟩
      · rw [hval, ite_eq_left rfl]; simpa using hκ
      · rw [hval, ite_eq_right ht.symm]
    · refine ⟨_, nonsRho_mem (c := c) (c' := d) (s := s) 1 1 (by rw [h1]; push_cast; ring), ?_,
        fun t ht => ?_⟩
      · rw [hval, ite_eq_left rfl]; simpa using hκ
      · rw [hval, ite_eq_right ht.symm]
  obtain ⟨r, hr⟩ := nons_exists_ne hc
  obtain ⟨t, ht⟩ := nons_exists_axis hν r
  obtain ⟨τ, hτ, h1, h2⟩ := key r
  obtain ⟨τ', hτ', h1', h2'⟩ := key t
  refine ⟨τ, hτ, τ', hτ', _, nonsPhi_mem hc, fun a b e h => ?_⟩
  have h3 := h (nonsUnit k r)
  rw [h2' r ht.symm, nonsPhi_unit, nonsKappa_zero c k r hk', mul_zero, mul_zero, mul_zero, add_zero,
    add_zero] at h3
  have ha := (mul_eq_zero.1 h3).resolve_right h1
  have h4 := h (nonsUnit k t)
  rw [h2 t ht, nonsPhi_unit, nonsKappa_zero c k t hk', mul_zero, mul_zero, mul_zero, add_zero,
    zero_add] at h4
  have hb := (mul_eq_zero.1 h4).resolve_right h1'
  subst ha hb
  have h5 := h (nonsUnit c.e.i r)
  rw [zero_mul, zero_mul, zero_add, zero_add, nonsPhi_unit, nonsKappa_i, mul_one] at h5
  exact ⟨rfl, rfl, (mul_eq_zero.1 h5).resolve_right hr⟩

/-- Active contacts of different pairs with dependent differentials. -/
theorem nons_rank_relation (hν : 2 ≤ ν) {q : Conf ι ν} {c₁ c₂ c₃ : M.Contact}
    (h₁ : ‖c₁.rel q‖ = 2 * M.radius) (h₂ : ‖c₂.rel q‖ = 2 * M.radius) (h₁₂ : ¬ NonsSame c₁ c₂) (h₁₃ : ¬ NonsSame c₁ c₃) {a b d : ℝ}
    (ha : a ≠ 0) (h : ∀ ξ, a * nonsPhi c₁ q ξ + b * nonsPhi c₂ q ξ + d * nonsPhi c₃ q ξ = 0) :
    NonsRankThree (nonsSpan M q) := by
  have hr := M.radius_pos
  -- a ball of the first pair that belongs to at most one of the other two pairs
  have key : ∀ (c c' : M.Contact) (b d : ℝ), ‖c.rel q‖ = 2 * M.radius → ¬ NonsSame c₁ c →
      (∀ ξ, a * nonsPhi c₁ q ξ + b * nonsPhi c q ξ + d * nonsPhi c' q ξ = 0) →
      ∀ x, (c₁.e.i = x ∨ c₁.e.j = x) → ¬ (c'.e.i = x ∨ c'.e.j = x) →
        NonsRankThree (nonsSpan M q) := by
    intro c c' b d hc hne h x hx hx'
    have h4 : ∀ s, a * (c₁.rel q s * nonsKappa c₁ x s) + b * (c.rel q s * nonsKappa c x s) = 0 := by
      intro s
      have := h (nonsUnit x s)
      rwa [nonsPhi_unit, nonsPhi_unit, nonsPhi_unit, nonsKappa_zero c' x s hx', mul_zero, mul_zero,
        add_zero] at this
    by_cases hx2 : c.e.i = x ∨ c.e.j = x
    · have h5 : ∀ s, a ^ 2 * c₁.rel q s ^ 2 = b ^ 2 * c.rel q s ^ 2 := by
        intro s
        have h6 := nonsKappa_sq c₁ x s hx
        have h7 := nonsKappa_sq c x s hx2
        have h8 : (a * (c₁.rel q s * nonsKappa c₁ x s)) ^ 2 =
            (b * (c.rel q s * nonsKappa c x s)) ^ 2 := by
          rw [eq_neg_of_add_eq_zero_left (h4 s), neg_sq]
        calc a ^ 2 * c₁.rel q s ^ 2 = (a * (c₁.rel q s * nonsKappa c₁ x s)) ^ 2 := by
              rw [mul_pow, mul_pow, h6, mul_one]
          _ = b ^ 2 * c.rel q s ^ 2 := by rw [h8, mul_pow, mul_pow, h7, mul_one]
      have h9 : a ^ 2 * (2 * M.radius) ^ 2 = b ^ 2 * (2 * M.radius) ^ 2 := by
        rw [← nons_sum_sq h₁, Finset.mul_sum, nons_sum_sq h₁, ← nons_sum_sq hc, Finset.mul_sum]
        exact Finset.sum_congr rfl fun s _ => h5 s
      have h10 := mul_right_cancel₀ (by positivity : (2 * M.radius) ^ 2 ≠ 0) h9
      refine nons_rank_equal hν h₁ hne fun s => ?_
      have h11 := h5 s
      rw [← h10] at h11
      exact (mul_left_cancel₀ (pow_ne_zero 2 ha) h11).symm
    · exfalso
      obtain ⟨s, hs⟩ := nons_exists_ne h₁
      have h5 := h4 s
      rw [nonsKappa_zero c x s hx2, mul_zero, mul_zero, add_zero] at h5
      exact mul_ne_zero ha (mul_ne_zero hs (nonsKappa_ne c₁ x s hx)) h5
  have h' : ∀ ξ, a * nonsPhi c₁ q ξ + d * nonsPhi c₃ q ξ + b * nonsPhi c₂ q ξ = 0 := fun ξ => by
    linarith [h ξ]
  by_cases hi : c₃.e.i = c₁.e.i ∨ c₃.e.j = c₁.e.i
  · by_cases hj : c₃.e.i = c₁.e.j ∨ c₃.e.j = c₁.e.j
    · exfalso
      have h3 := c₁.lt
      have h4 := c₃.lt
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · rw [← hi, ← hj] at h3; exact lt_irrefl _ h3
      · exact h₁₃ ⟨hi, hj⟩
      · rw [← hi, ← hj] at h3; exact h3.asymm h4
      · rw [← hi, ← hj] at h3; exact lt_irrefl _ h3
    · exact key c₂ c₃ b d h₂ h₁₂ h _ (Or.inr rfl) hj
  · exact key c₂ c₃ b d h₂ h₁₂ h _ (Or.inl rfl) hi

/-- Three different active contacts give three independent equations for the position. -/
theorem nons_rank_three (hν : 2 ≤ ν) (hM : M.Nondegenerate) {q : Conf ι ν} (hq : M.UAdmissible q)
    {c₁ c₂ c₃ : M.Contact} (h₁ : ‖c₁.rel q‖ = 2 * M.radius) (h₂ : ‖c₂.rel q‖ = 2 * M.radius)
    (h₃ : ‖c₃.rel q‖ = 2 * M.radius) (h₁₂ : c₂ ≠ c₁) (h₁₃ : c₃ ≠ c₁) (h₂₃ : c₃ ≠ c₂) :
    NonsRankThree (nonsSpan M q) := by
  by_cases s₁₂ : NonsSame c₁ c₂
  · by_cases s₁₃ : NonsSame c₁ c₃
    · exact nons_rank_same hν hM hq h₁ h₂ h₃ s₁₂ s₁₃ h₁₂ h₁₃ h₂₃
    · exact nons_rank_other hM hq h₁ h₂ h₃ s₁₂ h₁₂ s₁₃
  by_cases s₁₃ : NonsSame c₁ c₃
  · exact nons_rank_other hM hq h₁ h₃ h₂ s₁₃ h₁₃ s₁₂
  by_cases s₂₃ : NonsSame c₂ c₃
  · exact nons_rank_other hM hq h₂ h₃ h₁ s₂₃ h₂₃ fun h => s₁₂ h.symm
  by_contra hcon
  refine hcon ⟨_, nonsPhi_mem h₁, _, nonsPhi_mem h₂, _, nonsPhi_mem h₃, fun a b d h => ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> by_contra h0 <;> apply hcon
  · exact nons_rank_relation hν h₁ h₂ s₁₂ s₁₃ h0 h
  · exact nons_rank_relation (a := b) (b := a) (d := d) hν h₂ h₁ (fun h => s₁₂ h.symm) s₂₃ h0
      fun ξ => by linarith [h ξ]
  · exact nons_rank_relation (a := d) (b := a) (d := b) hν h₃ h₁ (fun h => s₁₃ h.symm)
      (fun h => s₂₃ h.symm) h0 fun ξ => by linarith [h ξ]

/-- Two different active contacts with dependent differentials give three independent equations. -/
theorem nons_rank_dependent (hν : 2 ≤ ν) (hM : M.Nondegenerate) {q : Conf ι ν}
    (hq : M.UAdmissible q) {c c' : M.Contact} (hc : ‖c.rel q‖ = 2 * M.radius)
    (hc' : ‖c'.rel q‖ = 2 * M.radius) (hne : c' ≠ c) {a b : ℝ} (hab : ¬ (a = 0 ∧ b = 0))
    (h : ∀ ξ, a * nonsPhi c q ξ + b * nonsPhi c' q ξ = 0) : NonsRankThree (nonsSpan M q) := by
  have hr := M.radius_pos
  have hsame : NonsSame c c' := by
    by_contra hs
    obtain ⟨k, hk, hk'⟩ := nons_exists_ball hs
    obtain ⟨l, hl, hl'⟩ := nons_exists_ball fun h => hs (NonsSame.symm h)
    obtain ⟨s, hs⟩ := nons_exists_ne hc
    obtain ⟨t, ht⟩ := nons_exists_ne hc'
    have h1 := h (nonsUnit l s)
    have h2 := h (nonsUnit k t)
    rw [nonsPhi_unit, nonsPhi_unit, nonsKappa_zero c' l s hl', mul_zero, mul_zero, add_zero] at h1
    rw [nonsPhi_unit, nonsPhi_unit, nonsKappa_zero c k t hk', mul_zero, mul_zero, zero_add] at h2
    exact hab ⟨(mul_eq_zero.1 h1).resolve_right (mul_ne_zero hs (nonsKappa_ne c l s hl)),
      (mul_eq_zero.1 h2).resolve_right (mul_ne_zero ht (nonsKappa_ne c' k t hk))⟩
  have hi : ∀ s, a * c.rel q s + b * c'.rel q s = 0 := by
    intro s
    have h1 := h (nonsUnit c.e.i s)
    rwa [nonsPhi_unit, nonsPhi_unit, nonsKappa_i, ← hsame.1, nonsKappa_i, mul_one, mul_one] at h1
  have hj : ∀ s, a * (c.rel q s * ((c.e.ε s : ℤ) : ℝ)) +
      b * (c'.rel q s * ((c'.e.ε s : ℤ) : ℝ)) = 0 := by
    intro s
    have h1 := h (nonsUnit c.e.j s)
    rw [nonsPhi_unit, nonsPhi_unit, nonsKappa_j, ← hsame.2, nonsKappa_j] at h1
    linarith
  -- the coefficients are opposite, so that the relative positions are equal
  have h1 : a ^ 2 = b ^ 2 := by
    have h2 : a ^ 2 * (2 * M.radius) ^ 2 = b ^ 2 * (2 * M.radius) ^ 2 := by
      rw [← nons_sum_sq hc, Finset.mul_sum, nons_sum_sq hc, ← nons_sum_sq hc', Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_pow, ← mul_pow, eq_neg_of_add_eq_zero_left (hi s), neg_sq]
    exact mul_right_cancel₀ (by positivity : (2 * M.radius) ^ 2 ≠ 0) h2
  have hba : b = -a := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h1 with h2 | h2
    · exfalso
      subst h2
      rcases le_total 0 a with h3 | h3
      · exact hab (nons_not_opposite hM hq hc hc' h3 h3 h)
      · have h4 := nons_not_opposite hM hq hc hc' (neg_nonneg.2 h3) (neg_nonneg.2 h3)
          fun ξ => by linarith [h ξ]
        exact hab ⟨neg_eq_zero.1 h4.1, neg_eq_zero.1 h4.2⟩
    · linarith
  subst hba
  have ha : a ≠ 0 := fun h0 => hab ⟨h0, by rw [h0, neg_zero]⟩
  have heq : ∀ s, c'.rel q s = c.rel q s := by
    intro s
    have h2 : a * (c.rel q s - c'.rel q s) = 0 := by linarith [hi s]
    linarith [(mul_eq_zero.1 h2).resolve_left ha]
  obtain ⟨s, hs⟩ := nons_exists_label hne hsame
  have hε : c'.e.ε s ≠ c.e.ε s := by
    intro he
    refine hs ⟨he, ?_⟩
    have h2 := heq s
    rw [Contact.rel_coord, Contact.rel_coord, hsame.1, hsame.2, he] at h2
    have h7 : ((c'.n s : ℝ) - c.n s) * M.period s = 0 := by linarith
    have h8 := (mul_eq_zero.1 h7).resolve_right (nons_period_pos M s).ne'
    exact_mod_cast sub_eq_zero.1 h8
  have hopp : ((c'.e.ε s : ℤ) : ℝ) = -((c.e.ε s : ℤ) : ℝ) := by
    rcases Int.units_eq_one_or (c'.e.ε s) with h1 | h1 <;>
      rcases Int.units_eq_one_or (c.e.ε s) with h2 | h2 <;> simp_all
  have hε0 : ((c.e.ε s : ℤ) : ℝ) ≠ 0 := sign_ne c.e s
  have h0 : c.rel q s = 0 := by
    have h2 := hj s
    rw [heq s, hopp] at h2
    have h3 : a * ((c.e.ε s : ℤ) : ℝ) * c.rel q s = 0 := by linarith
    exact (mul_eq_zero.1 h3).resolve_left (mul_ne_zero ha hε0)
  have hval : ∀ (d : M.Contact) (b : ι) (t : Fin ν),
      (((1 : ℤ) : ℝ) • nonsRho d s + ((0 : ℤ) : ℝ) • nonsRho d s) (nonsUnit b t) =
        if s = t then nonsKappa d b t else 0 := by
    intro d b t
    rw [add_apply, smul_apply, smul_apply, nonsRho_unit]
    simp
  refine nons_rank_axis hν hc (s := s)
    (nonsRho_mem (c := c) (c' := c) (s := s) 1 0 (by rw [h0]; simp))
    (nonsRho_mem (c := c') (c' := c') (s := s) 1 0 (by rw [heq s, h0]; simp))
    (fun b t ht => ⟨by rw [hval, ite_eq_right ht.symm], by rw [hval, ite_eq_right ht.symm]⟩)
    fun x y hx hy => ?_
  rw [hval, hval, ite_eq_left rfl, ite_eq_left rfl, nonsKappa_i, ← hsame.1, nonsKappa_i] at hx
  rw [hval, hval, ite_eq_left rfl, ite_eq_left rfl, nonsKappa_j, ← hsame.2, nonsKappa_j, hopp] at hy
  have h2 : (x - y) * ((c.e.ε s : ℤ) : ℝ) = 0 := by linarith
  have h3 := (mul_eq_zero.1 h2).resolve_right hε0
  constructor <;> linarith

/-! ### Singular states that are not simple -/

/-- The pairing of the differential with a velocity is the pairing with the lifted normal. -/
theorem nonsPhi_lift (c : M.Contact) (q ξ : Conf ι ν) :
    M.massInner ξ (c.e.lift (c.rel q)) = c.e.redMass * nonsPhi c q ξ := by
  rw [mInner_lift, nonsPhi_eq_inner, real_inner_comm]

/-- At an incoming singular state that is not simple there are three independent equations for the
position, or two active contacts with independent normals, one of them tangential. -/
theorem nons_singular_cases (hν : 2 ≤ ν) (hM : M.Nondegenerate) {z : Conf ι ν × Conf ι ν}
    (hz : z ∈ M.incomingSingular) (hz' : z ∉ M.incomingSection) :
    NonsRankThree (nonsSpan M z.1) ∨ ∃ c c' : M.Contact, ‖c.rel z.1‖ = 2 * M.radius ∧
      ‖c'.rel z.1‖ = 2 * M.radius ∧ nonsPhi c z.1 z.2 = 0 ∧
      ∀ a b : ℝ, (∀ ξ, a * nonsPhi c z.1 ξ + b * nonsPhi c' z.1 ξ = 0) → a = 0 ∧ b = 0 := by
  obtain ⟨q, V⟩ := z
  obtain ⟨hV, hE, hq, ⟨⟨c, hc⟩, hnot⟩, hin⟩ := hz
  dsimp only at hV hE hq hc hnot hin ⊢
  have hsec : M.SimpleSingular q (-V) → False := by
    intro h
    refine hz' ⟨M.velSpace.neg_mem hV, ?_, h⟩
    change M.kinetic (-V) = 1 / 2
    rw [← hE, kinetic, kinetic, stab_neg_left, stab_neg_right, neg_neg]
  have hadm := (uadmissible_iff q).1 hq
  -- a second active contact
  obtain ⟨c', hc', hne⟩ : ∃ c' : M.Contact, ‖c'.rel q‖ = 2 * M.radius ∧ c' ≠ c := by
    by_contra hcon
    push Not at hcon
    have honly : c.Only q := ⟨hc, fun d hd => lt_of_le_of_ne (hadm d) fun h => hd (hcon d h.symm)⟩
    have h0 : inner ℝ (c.rel q) (c.e.relVel V) = 0 :=
      le_antisymm (hin c hc).1 (not_lt.1 fun h => hnot ⟨c, honly, h⟩)
    refine hsec (Or.inl ⟨c, honly, ?_, ?_⟩)
    · rw [map_neg, inner_neg_right, h0, neg_zero]
    · rw [map_neg]; exact neg_ne_zero.2 (hin c hc).2
  by_cases hind : ∀ a b : ℝ, (∀ ξ, a * nonsPhi c q ξ + b * nonsPhi c' q ξ = 0) → a = 0 ∧ b = 0
  swap
  · push Not at hind
    obtain ⟨a, b, h1, h2⟩ := hind
    exact Or.inl (nons_rank_dependent hν hM hq hc hc' hne (fun h => h2 h.1 h.2) h1)
  by_cases h3 : ∃ d : M.Contact, ‖d.rel q‖ = 2 * M.radius ∧ d ≠ c ∧ d ≠ c'
  · obtain ⟨d, hd, hd1, hd2⟩ := h3
    exact Or.inl (nons_rank_three hν hM hq hc hc' hd hne hd1 hd2)
  push Not at h3
  right
  by_cases h0 : nonsPhi c q V = 0
  · exact ⟨c, c', hc, hc', h0, hind⟩
  by_cases h0' : nonsPhi c' q V = 0
  · exact ⟨c', c, hc', hc, h0', fun a b h => (hind b a fun ξ => by linarith [h ξ]).symm⟩
  exfalso
  rw [nonsPhi_eq_inner] at h0 h0'
  refine hsec (Or.inr ⟨c, c', hne.symm, hc, hc', fun d hd hd' => ?_, ?_, ?_, ?_⟩)
  · exact lt_of_le_of_ne (hadm d) fun h => hd' (h3 d h.symm hd)
  · rw [LinearIndependent.pair_iff]
    intro s t hst
    have hμ := redMass_pos' c.e
    have hμ' := redMass_pos' c'.e
    have h4 := hind (s * c.e.redMass) (t * c'.e.redMass) fun ξ => by
      have h5 := congrArg (M.massInner ξ) hst
      rw [mInner_add_right, mInner_smul_right, mInner_smul_right, nonsPhi_lift, nonsPhi_lift,
        mInner_zero_right] at h5
      linarith
    exact ⟨(mul_eq_zero.1 h4.1).resolve_right hμ.ne', (mul_eq_zero.1 h4.2).resolve_right hμ'.ne'⟩
  · rw [map_neg, inner_neg_right, neg_pos]
    exact lt_of_le_of_ne (hin c hc).1 h0
  · rw [map_neg, inner_neg_right, neg_pos]
    exact lt_of_le_of_ne (hin c' hc').1 h0'

/-! ### The list of functions of the lifted states -/

/-- The labels of the functions. -/
abbrev NonsLabel (M : Model ι ν) : Type _ :=
  M.Contact ⊕ (M.Contact × M.Contact × Fin ν × ℤ × ℤ) ⊕ M.Contact ⊕ Unit

/-- The functions: distances of contacts, linear relations between coordinates of the relative
positions, relative velocities along the contact normal, and the energy. -/
@[expose] noncomputable def nonsFun (M : Model ι ν) : NonsLabel M → M.LState → ℝ
  | .inl c, x => ∑ s, c.rel x.1 s ^ 2 - (2 * M.radius) ^ 2
  | .inr (.inl p), x => p.2.2.2.1 * p.1.rel x.1 p.2.2.1 + p.2.2.2.2 * p.2.1.rel x.1 p.2.2.1
  | .inr (.inr (.inl c)), x => ∑ s, c.rel x.1 s * nonsRho c s x.2.1
  | .inr (.inr (.inr _)), x => ∑ i, ∑ s, M.mass i / 2 * (x.2.1 i s) ^ 2 - 1 / 2

/-- The projection of a lifted state to the position. -/
@[expose] noncomputable def nonsFst (M : Model ι ν) : M.LState →L[ℝ] Conf ι ν :=
  ContinuousLinearMap.fst ℝ _ _

/-- The projection of a lifted state to the velocity. -/
@[expose] noncomputable def nonsSnd (M : Model ι ν) : M.LState →L[ℝ] Conf ι ν :=
  M.velSpace.subtypeL.comp (ContinuousLinearMap.snd ℝ _ _)

/-- A coordinate of a configuration. -/
@[expose] noncomputable def nonsCoord (i : ι) (s : Fin ν) : Conf ι ν →L[ℝ] ℝ :=
  (EuclideanSpace.proj s).comp (ContinuousLinearMap.proj i)

theorem nons_rel_eq (c : M.Contact) (s : Fin ν) (x : M.LState) :
    c.rel x.1 s = ((nonsRho c s).comp (nonsFst M)) x - c.n s * M.period s := rfl

theorem nons_hasFDerivAt_rel (c : M.Contact) (s : Fin ν) (x : M.LState) :
    HasFDerivAt (fun x : M.LState => c.rel x.1 s) ((nonsRho c s).comp (nonsFst M)) x := by
  simp only [nons_rel_eq]
  exact ((nonsRho c s).comp (nonsFst M)).hasFDerivAt.sub_const _

theorem nons_hasFDerivAt_vel (c : M.Contact) (s : Fin ν) (x : M.LState) :
    HasFDerivAt (fun x : M.LState => nonsRho c s x.2.1) ((nonsRho c s).comp (nonsSnd M)) x :=
  ((nonsRho c s).comp (nonsSnd M)).hasFDerivAt

theorem nons_hasFDerivAt_coord (i : ι) (s : Fin ν) (x : M.LState) :
    HasFDerivAt (fun x : M.LState => x.2.1 i s) ((nonsCoord i s).comp (nonsSnd M)) x :=
  ((nonsCoord i s).comp (nonsSnd M)).hasFDerivAt

theorem nons_contDiff_rel (c : M.Contact) (s : Fin ν) :
    ContDiff ℝ 1 fun x : M.LState => c.rel x.1 s := by
  simp only [nons_rel_eq]
  exact ((nonsRho c s).comp (nonsFst M)).contDiff.sub contDiff_const

theorem nons_contDiff (k : NonsLabel M) : ContDiff ℝ 1 (nonsFun M k) := by
  rcases k with c | ⟨c, c', s, α, β⟩ | c | u
  · have h : ContDiff ℝ 1 fun x : M.LState => ∑ s, c.rel x.1 s ^ 2 :=
      ContDiff.sum fun s _ => (nons_contDiff_rel c s).pow 2
    exact h.sub contDiff_const
  · have h : ContDiff ℝ 1 fun x : M.LState => (α : ℝ) * c.rel x.1 s :=
      contDiff_const.mul (nons_contDiff_rel c s)
    have h' : ContDiff ℝ 1 fun x : M.LState => (β : ℝ) * c'.rel x.1 s :=
      contDiff_const.mul (nons_contDiff_rel c' s)
    exact h.add h'
  · exact ContDiff.sum fun s _ => (nons_contDiff_rel c s).mul
      ((nonsRho c s).comp (nonsSnd M)).contDiff
  · have h : ContDiff ℝ 1 fun x : M.LState => ∑ i, ∑ s, M.mass i / 2 * (x.2.1 i s) ^ 2 :=
      ContDiff.sum fun i _ => ContDiff.sum fun s _ =>
        contDiff_const.mul (((nonsCoord i s).comp (nonsSnd M)).contDiff.pow 2)
    exact h.sub contDiff_const

/-- The span of the differentials of the functions that vanish at a lifted state. -/
@[expose] noncomputable def nonsStateSpan (M : Model ι ν) (x : M.LState) :
    Submodule ℝ (M.LState →L[ℝ] ℝ) :=
  Submodule.span ℝ {ψ | ∃ k, nonsFun M k x = 0 ∧ ψ = fderiv ℝ (nonsFun M k) x}

theorem nons_mem_stateSpan {x : M.LState} (k : NonsLabel M) (h0 : nonsFun M k x = 0)
    {ψ : M.LState →L[ℝ] ℝ} (h : HasFDerivAt (nonsFun M k) ψ x) : ψ ∈ nonsStateSpan M x :=
  Submodule.subset_span ⟨k, h0, h.fderiv.symm⟩

/-- The equations for the position are equations for the state. -/
theorem nons_span_le {x : M.LState} {f : Conf ι ν →L[ℝ] ℝ} (hf : f ∈ nonsSpan M x.1) :
    f.comp (nonsFst M) ∈ nonsStateSpan M x := by
  refine Submodule.span_induction (p := fun f _ => f.comp (nonsFst M) ∈ nonsStateSpan M x)
    ?_ ?_ ?_ ?_ hf
  · rintro f (⟨c, hc, rfl⟩ | ⟨c, c', s, α, β, h, rfl⟩)
    · have h1 : HasFDerivAt (nonsFun M (.inl c)) ((2 : ℝ) • (nonsPhi c x.1).comp (nonsFst M)) x := by
        have h2 := (HasFDerivAt.fun_sum fun s (_ : s ∈ Finset.univ) =>
          (nons_hasFDerivAt_rel c s x).pow 2).sub_const ((2 * M.radius) ^ 2)
        refine h2.congr_fderiv ?_
        ext ξ <;>
        · simp only [nonsPhi, ContinuousLinearMap.comp_apply, sum_apply, smul_apply, smul_eq_mul,
            Finset.mul_sum]
          refine Finset.sum_congr rfl fun s _ => ?_
          norm_num
          ring
      have h3 := nons_mem_stateSpan (.inl c) (by
        change ∑ s, c.rel x.1 s ^ 2 - (2 * M.radius) ^ 2 = 0
        rw [nons_sum_sq hc, sub_self]) h1
      have h4 := Submodule.smul_mem _ (2⁻¹ : ℝ) h3
      rwa [smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul] at h4
    · exact nons_mem_stateSpan (.inr (.inl (c, c', s, α, β))) h
        (((nons_hasFDerivAt_rel c s x).const_mul (α : ℝ)).add
          ((nons_hasFDerivAt_rel c' s x).const_mul (β : ℝ)))
  · rw [ContinuousLinearMap.zero_comp]; exact Submodule.zero_mem _
  · intro f g _ _ hf hg
    rw [ContinuousLinearMap.add_comp]; exact Submodule.add_mem _ hf hg
  · intro a f _ hf
    rw [ContinuousLinearMap.smul_comp]; exact Submodule.smul_mem _ a hf

/-- The equation of a tangential contact. -/
theorem nons_tangent_mem {x : M.LState} {c : M.Contact} (h : nonsPhi c x.1 x.2.1 = 0) :
    ∃ ψ ∈ nonsStateSpan M x, ∀ ξ : M.LState, ψ ξ = nonsPhi c x.1 ξ.2.1 +
      ∑ s, nonsRho c s x.2.1 * nonsRho c s ξ.1 := by
  have h1 := HasFDerivAt.fun_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin ν))) =>
    (nons_hasFDerivAt_rel c s x).mul (nons_hasFDerivAt_vel c s x)
  refine ⟨_, nons_mem_stateSpan (.inr (.inr (.inl c))) ?_ h1, fun ξ => ?_⟩
  · change ∑ s, c.rel x.1 s * nonsRho c s x.2.1 = 0
    rw [← h, nonsPhi_apply]
    rfl
  · simp only [nonsPhi, sum_apply, smul_apply, smul_eq_mul, add_apply, Finset.sum_add_distrib]
    rfl

/-- The equation of the energy. -/
theorem nons_energy_mem {x : M.LState} (h : M.kinetic x.2.1 = 1 / 2) :
    ∃ ψ ∈ nonsStateSpan M x, ∀ ξ : M.LState, ψ ξ = M.massInner x.2.1 ξ.2.1 := by
  have h1 := (HasFDerivAt.fun_sum fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
    HasFDerivAt.fun_sum fun s (_ : s ∈ (Finset.univ : Finset (Fin ν))) =>
      ((nons_hasFDerivAt_coord i s x).pow 2).const_mul (M.mass i / 2)).sub_const (1 / 2 : ℝ)
  refine ⟨_, nons_mem_stateSpan (.inr (.inr (.inr ()))) ?_ h1, fun ξ => ?_⟩
  · change ∑ i, ∑ s, M.mass i / 2 * (x.2.1 i s) ^ 2 - 1 / 2 = 0
    rw [← h, kinetic, massInner, Finset.mul_sum, sub_eq_zero]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [real_inner_self_eq_norm_sq, EuclideanSpace.real_norm_sq_eq, ← mul_assoc, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => by ring
  · simp only [sum_apply, smul_apply, smul_eq_mul]
    rw [massInner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [PiLp.inner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    have h2 : ((nonsCoord i s).comp (nonsSnd M)) ξ = ξ.2.1 i s := rfl
    rw [h2]
    simp only [RCLike.inner_apply, conj_trivial]
    norm_num
    ring

/-- At an incoming singular state that is not simple there are four independent equations. -/
theorem nons_rank_four (hν : 2 ≤ ν) (hM : M.Nondegenerate) {x : M.LState}
    (hz : (x.1, x.2.1) ∈ M.incomingSingular) (hz' : (x.1, x.2.1) ∉ M.incomingSection) :
    ∃ φ : Fin 4 → (M.LState →L[ℝ] ℝ), (∀ a, φ a ∈ nonsStateSpan M x) ∧ LinearIndependent ℝ φ := by
  have hE : M.kinetic x.2.1 = 1 / 2 := hz.2.1
  have hE' : M.massInner x.2.1 x.2.1 = 1 := by rw [kinetic] at hE; linarith
  obtain ⟨κ, hκ, hκ'⟩ := nons_energy_mem hE
  rcases nons_singular_cases hν hM hz hz' with ⟨f₁, h₁, f₂, h₂, f₃, h₃, h⟩ |
    ⟨c, c', hc, hc', htan, hind⟩
  · refine ⟨![f₁.comp (nonsFst M), f₂.comp (nonsFst M), f₃.comp (nonsFst M), κ], fun a => ?_,
      nons_independent_four fun a b d e hs => ?_⟩
    · fin_cases a
      exacts [nons_span_le h₁, nons_span_le h₂, nons_span_le h₃, hκ]
    · obtain ⟨ha, hb, hd⟩ := h a b d fun ξ => by
        have h4 := hs (ξ, 0)
        rw [hκ' (ξ, 0)] at h4
        have h5 : M.massInner x.2.1 ((ξ, 0) : M.LState).2.1 = 0 := mInner_zero_right _
        rw [h5, mul_zero, add_zero] at h4
        exact h4
      refine ⟨ha, hb, hd, ?_⟩
      have h4 := hs (0, x.2)
      rw [ha, hb, hd, hκ' (0, x.2)] at h4
      change 0 * _ + 0 * _ + 0 * _ + e * M.massInner x.2.1 x.2.1 = 0 at h4
      rw [hE'] at h4
      linarith
  · obtain ⟨ψ, hψ, hψ'⟩ := nons_tangent_mem (x := x) htan
    refine ⟨![(nonsPhi c x.1).comp (nonsFst M), (nonsPhi c' x.1).comp (nonsFst M), ψ, κ],
      fun a => ?_, nons_independent_four fun a b d e hs => ?_⟩
    · fin_cases a
      exacts [nons_span_le (nonsPhi_mem hc), nons_span_le (nonsPhi_mem hc'), hψ, hκ]
    · have hvel : ∀ w : M.velSpace, d * nonsPhi c x.1 w.1 + e * M.massInner x.2.1 w.1 = 0 := by
        intro w
        have h4 := hs (0, w)
        rw [hκ' (0, w), hψ' (0, w)] at h4
        have h5 : ((nonsPhi c x.1).comp (nonsFst M)) (0, w) = 0 := map_zero (nonsPhi c x.1)
        have h6 : ((nonsPhi c' x.1).comp (nonsFst M)) (0, w) = 0 := map_zero (nonsPhi c' x.1)
        have h7 : ∑ s, nonsRho c s x.2.1 * nonsRho c s ((0, w) : M.LState).1 = 0 :=
          Finset.sum_eq_zero fun s _ => by
            change _ * nonsRho c s 0 = 0
            rw [map_zero, mul_zero]
        rw [h5, h6, h7] at h4
        change a * 0 + b * 0 + d * (nonsPhi c x.1 w.1 + 0) + e * M.massInner x.2.1 w.1 = 0 at h4
        linarith
      have he : e = 0 := by
        have h4 := hvel x.2
        rw [show nonsPhi c x.1 x.2.1 = 0 from htan, hE'] at h4
        linarith
      have hd : d = 0 := by
        have h4 := hvel ⟨c.e.lift (c.rel x.1), normalSpace_le c.e (lift_mem c.e _)⟩
        have h5 : nonsPhi c x.1 (c.e.lift (c.rel x.1)) = (2 * M.radius) ^ 2 := by
          rw [nonsPhi_eq_inner, relVel_lift', real_inner_self_eq_norm_sq]
          rw [show ‖c.rel x.1‖ = 2 * M.radius from hc]
        rw [he, zero_mul, add_zero, h5] at h4
        have := M.radius_pos
        exact (mul_eq_zero.1 h4).resolve_right (by positivity)
      subst he hd
      obtain ⟨ha, hb⟩ := hind a b fun ξ => by
        have h4 := hs (ξ, 0)
        rw [zero_mul, zero_mul, add_zero, add_zero] at h4
        exact h4
      exact ⟨ha, hb, rfl, rfl⟩

/-- The incoming singular states that are not simple form a null set of the singular section. -/
theorem nonsimple_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate) :
    M.SectionNull (M.incomingSingular \ M.incomingSection) := by
  have := nons_countable_contact M
  set A : Set M.LState := {x | (x.1, x.2.1) ∈ M.incomingSingular \ M.incomingSection} with hA
  set d : ℝ := (Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3 with hd
  have hdim : Module.finrank ℝ M.LState =
      Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace := Module.finrank_prod
  have hd0 : 0 ≤ d := by
    have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
      rw [Module.finrank_pi_fintype]; simp
    have h2 : 4 ≤ Module.finrank ℝ (Conf ι ν) := by rw [h1]; nlinarith
    have h3 : (4 : ℝ) ≤ Module.finrank ℝ (Conf ι ν) := by exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ Module.finrank ℝ M.velSpace := Nat.cast_nonneg _
    rw [hd]; linarith
  have h0 : μH[d] A = 0 :=
    nons_null_of_rank (g := nonsFun M) nons_contDiff (n := 4) (A := A)
      (fun x hx => nons_rank_four hν hM hx.1 hx.2) (by rw [hdim, hd]; push_cast; linarith) hd0
  have hlip : LipschitzWith 1 fun x : M.LState => ((x.1, x.2.1) : Conf ι ν × Conf ι ν) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      rw [NNReal.coe_one, one_mul, Prod.dist_eq, Prod.dist_eq]; exact le_rfl
  have himg : M.incomingSingular \ M.incomingSection ⊆
      (fun x : M.LState => ((x.1, x.2.1) : Conf ι ν × Conf ι ν)) '' A := by
    rintro ⟨q, V⟩ hz
    exact ⟨(q, ⟨V, hz.1.1⟩), hz, rfl⟩
  refine measure_mono_null himg (nonpos_iff_eq_zero.1 ?_)
  refine (hlip.hausdorffMeasure_image_le hd0 A).trans ?_
  rw [h0, mul_zero]

end Nons

alias nonsimple_null := Nons.nonsimple_null

end Model

end HardBallsBox
