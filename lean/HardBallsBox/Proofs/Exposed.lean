-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Words
public import HardBallsBox.Proofs.Connected
import HardBallsBox.Proofs.FlowDerivative
import all HardBallsBox.Proofs.Connected

/-!
# Exposed cylinders

Every collision symbol has a contact that is the only one, off all folds, and its unit normals
range over a nonempty open part of the sphere.

Start with a strictly admissible configuration in the box and a ball `i`. Among all lifted centres
of the other balls choose the one nearest to the centre of `i`; after a permutation of the labels it
belongs to the ball `j`. Move `i` straight towards this centre up to the distance `2 r`. A point of
this segment is strictly closer to the chosen centre than to every other one, so exactly one sphere
is touched, and no genericity is needed. Strictly between the folds every reflected or shifted
alternative of a box coordinate has a strictly larger distance, so the contact is also the only one
in the unfolded torus. Changing the signs of the box coordinates of `i` gives every parity. The
configurations that avoid all other contacts form an open set, which gives the open set of normals.
-/

public section

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

/-- Strictly between the folds, a reflected or shifted alternative is strictly farther. -/
theorem abs_sub_lt_reflected {a x y : ℝ} (hx : 0 < x ∧ x < a) (hy : 0 < y ∧ y < a) (η : ℤˣ)
    (n : ℤ) (h : ¬ (η = 1 ∧ n = 0)) :
    |x - y| < |x - ((η : ℤ) : ℝ) * y - n * (2 * a)| := by
  obtain ⟨hx0, hxa⟩ := hx
  obtain ⟨hy0, hya⟩ := hy
  have ha : 0 < a := hx0.trans hxa
  rcases Int.units_eq_one_or η with rfl | rfl
  · have hn : n ≠ 0 := fun h0 => h ⟨rfl, h0⟩
    have h1 : |x - y| < a := abs_lt.2 ⟨by linarith, by linarith⟩
    simp only [Units.val_one, Int.cast_one, one_mul]
    rcases lt_or_gt_of_ne hn with hn | hn
    · have h2 : (n : ℝ) ≤ -1 := by exact_mod_cast (by omega : n ≤ -1)
      refine h1.trans (lt_abs.2 (Or.inl ?_))
      nlinarith
    · have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      refine h1.trans (lt_abs.2 (Or.inr ?_))
      nlinarith
  · simp only [Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul, one_mul,
      sub_neg_eq_add]
    rcases le_or_gt n 0 with hn | hn
    · have h2 : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      have h3 : |x - y| < x + y := abs_lt.2 ⟨by linarith, by linarith⟩
      refine h3.trans_le (le_abs.2 (Or.inl ?_))
      nlinarith
    · have h2 : (1 : ℝ) ≤ n := by exact_mod_cast hn
      have h3 : |x - y| < 2 * a - x - y := abs_lt.2 ⟨by linarith, by linarith⟩
      refine h3.trans_le (le_abs.2 (Or.inr ?_))
      nlinarith

/-- Moving from the nearest of several points towards it: the other points stay strictly farther. -/
theorem norm_lt_norm_sub_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y₀ y : E} {t : ℝ} (h0 : 0 < t) (h1 : t < 1) (hle : ‖y₀‖ ≤ ‖y‖) (hne : y ≠ y₀) :
    t * ‖y₀‖ < ‖y - (1 - t) • y₀‖ := by
  have h2 : 0 < ‖y - y₀‖ ^ 2 := by
    have := norm_pos_iff.2 (sub_ne_zero.2 hne)
    positivity
  have h3 : ‖y - (1 - t) • y₀‖ ^ 2 =
      t * ‖y‖ ^ 2 + (1 - t) * ‖y - y₀‖ ^ 2 - t * (1 - t) * ‖y₀‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow,
      Real.norm_eq_abs, sq_abs]
    ring
  have h4 : ‖y₀‖ ^ 2 ≤ ‖y‖ ^ 2 := by gcongr
  refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
  rw [h3]
  nlinarith [mul_pos (sub_pos.2 h1) h2, mul_le_mul_of_nonneg_left h4 h0.le]

namespace Model

variable {ι : Type*} {ν : ℕ} {M : Model ι ν}

theorem width_pos_of_mem {s : Fin ν} (hs : s ∈ M.box) : 0 < M.width s := by
  have := M.box_len s hs
  unfold width; linarith

/-- Among the lifted centres of the other balls there is a nearest one. -/
theorem exists_nearest [Finite ι] (q : Conf ι ν) {i j : ι} (hij : i ≠ j) :
    ∃ k n, i ≠ k ∧ M.IsShift n ∧
      ∀ k' n', i ≠ k' → M.IsShift n' → ‖M.rel q i k n‖ ≤ ‖M.rel q i k' n'‖ := by
  have := Fintype.ofFinite ι
  set B : ℝ := ‖M.rel q i j 0‖ with hB
  set T : Set (ι × (Fin ν → ℤ)) :=
    {p | i ≠ p.1 ∧ M.IsShift p.2 ∧ ‖M.rel q i p.1 p.2‖ ≤ B} with hT
  have h0 : ((j, 0) : ι × (Fin ν → ℤ)) ∈ T := ⟨hij, fun s _ => rfl, le_rfl⟩
  have hfin : T.Finite := by
    set D : ℝ := B + 2 * ‖q‖ with hD
    refine ((Set.finite_univ (α := ι)).prod (Set.Finite.pi fun s : Fin ν =>
      Set.finite_Icc (-⌈D / M.len s⌉) ⌈D / M.len s⌉)).subset ?_
    rintro ⟨k, n⟩ ⟨-, -, h⟩
    refine ⟨trivial, fun s _ => ?_⟩
    have h1 := (M.abs_rel_le q i k n s).trans h
    have h2 : ∀ a, |q a s| ≤ ‖q‖ := fun a =>
      (PiLp.norm_apply_le (q a) s).trans (norm_le_pi_norm q a)
    have h3 : |(n s : ℝ)| * M.len s ≤ D := by
      have h4 : (n s : ℝ) * M.len s = -(q i s - q k s - n s * M.len s) + q i s + -q k s := by ring
      have h5 : |(n s : ℝ) * M.len s| ≤ B + ‖q‖ + ‖q‖ := by
        rw [h4]
        refine (abs_add_three _ _ _).trans ?_
        rw [abs_neg, abs_neg]
        exact add_le_add (add_le_add h1 (h2 i)) (h2 k)
      rw [abs_mul, abs_of_pos (M.len_pos s)] at h5
      linarith
    have h4 := abs_le.1 (((le_div_iff₀ (M.len_pos s)).2 h3).trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
  obtain ⟨⟨k, n⟩, ⟨h1, h2, h3⟩, h4⟩ :=
    Set.exists_min_image T (fun p => ‖M.rel q i p.1 p.2‖) hfin ⟨_, h0⟩
  refine ⟨k, n, h1, h2, fun k' n' hk' hn' => ?_⟩
  by_cases h5 : ‖M.rel q i k' n'‖ ≤ B
  · exact h4 (k', n') ⟨hk', hn', h5⟩
  · exact h3.trans (not_le.1 h5).le

/-- Hypothesis (H) for the full family gives a strictly admissible configuration. -/
theorem HypothesisH.exists_strict [Fintype ι] [LinearOrder ι] (hH : M.HypothesisH)
    (hN : 2 ≤ Fintype.card ι) : ∃ q : Conf ι ν, M.Strict q := by
  obtain ⟨-, hconn⟩ := hH Finset.univ ∅ (Finset.empty_subset _) (by simpa using hN)
  obtain ⟨x, hx⟩ := hconn.nonempty
  rw [interior_confSpace] at hx
  obtain ⟨q, hq, -⟩ := hx
  have hlen : ∀ s, (M.sub Finset.univ ∅ (Finset.empty_subset _)).len s = M.len s := by
    intro s; simp [sub]
  have hbox : (M.sub Finset.univ ∅ (Finset.empty_subset _)).box = M.box := by simp [sub]
  refine ⟨fun i => q ⟨i, Finset.mem_univ i⟩, fun i s hs => ?_, fun i j hij n hn => ?_⟩
  · have h1 := hq.1 ⟨i, Finset.mem_univ i⟩ s (by rw [hbox]; exact hs)
    unfold width at h1 ⊢
    rw [hlen] at h1
    exact h1
  · have h1 := hq.2 ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩ (by simpa using hij) n
      (fun s hs => hn s (hbox ▸ hs))
    have h2 : (M.sub Finset.univ ∅ (Finset.empty_subset _)).rel q
        ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩ n =
        M.rel (fun i => q ⟨i, Finset.mem_univ i⟩) i j n := by
      ext s; simp [rel_apply, hlen]
    rw [h2] at h1
    exact h1

/-- A configuration strictly between the walls in which exactly one pair touches, with exactly one
lattice shift, for a prescribed pair. -/
theorem exists_physical [Finite ι] [LinearOrder ι] {q₀ : Conf ι ν} (hq₀ : M.Strict q₀) {i j : ι}
    (hij : i < j) :
    ∃ (q : Conf ι ν) (n : Fin ν → ℤ), M.IsShift n ∧
      (∀ a, ∀ s ∈ M.box, 0 < q a s ∧ q a s < M.width s) ∧ ‖M.rel q i j n‖ = 2 * M.radius ∧
      ∀ a b m, a < b → M.IsShift m → ¬ (a = i ∧ b = j ∧ m = n) →
        2 * M.radius < ‖M.rel q a b m‖ := by
  classical
  have hr := M.radius_pos
  -- the nearest centre belongs to `j` after a permutation
  obtain ⟨q, n, hq, hn, hmin⟩ : ∃ (q : Conf ι ν) (n : Fin ν → ℤ), M.Strict q ∧ M.IsShift n ∧
      ∀ k' n', i ≠ k' → M.IsShift n' → ‖M.rel q i j n‖ ≤ ‖M.rel q i k' n'‖ := by
    obtain ⟨k, n, hk, hn, hmin⟩ := M.exists_nearest q₀ hij.ne
    set σ : Equiv.Perm ι := Equiv.swap j k with hσ
    have hσi : σ i = i := Equiv.swap_apply_of_ne_of_ne hij.ne hk
    have hσj : σ j = k := Equiv.swap_apply_left _ _
    refine ⟨fun a => q₀ (σ a), n, ⟨fun a s hs => hq₀.1 _ s hs, fun a b hab m hm =>
      hq₀.2 (σ a) (σ b) (fun h => hab (σ.injective h)) m hm⟩, hn, fun k' n' hk' hn' => ?_⟩
    have h1 : ∀ b m, M.rel (fun a => q₀ (σ a)) i b m = M.rel q₀ i (σ b) m := by
      intro b m; ext s; simp [rel_apply, hσi]
    rw [h1, h1, hσj]
    refine hmin _ _ (fun h => hk' (σ.injective ?_)) hn'
    rw [hσi, ← h]
  set y₀ := M.rel q i j n with hy₀
  have hy : 2 * M.radius < ‖y₀‖ := hq.2 i j hij.ne n hn
  have hy0 : 0 < ‖y₀‖ := by linarith
  set t : ℝ := 2 * M.radius / ‖y₀‖ with ht
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := (div_lt_one hy0).2 hy
  have hty : t * ‖y₀‖ = 2 * M.radius := by rw [ht]; field_simp
  set p : Conf ι ν := q + Pi.single i (-((1 - t) • y₀)) with hp
  have hpi : p i = q i - (1 - t) • y₀ := by simp [hp, sub_eq_add_neg]
  have hpne : ∀ a, a ≠ i → p a = q a := fun a ha => by simp [hp, Pi.single_eq_of_ne ha]
  have hrel : ∀ b m, b ≠ i → M.rel p i b m = M.rel q i b m - (1 - t) • y₀ := by
    intro b m hb
    ext s
    simp only [rel_apply, hpi, hpne b hb, PiLp.sub_apply]
    ring
  -- the other centres stay strictly farther
  have key : ∀ b m, i ≠ b → M.IsShift m → ¬ (b = j ∧ m = n) → 2 * M.radius < ‖M.rel p i b m‖ := by
    intro b m hb hm hne
    rw [hrel b m hb.symm, ← hty]
    refine norm_lt_norm_sub_smul ht0 ht1 (hmin b m hb hm) fun h => ?_
    by_cases hbj : b = j
    · subst hbj
      refine hne ⟨rfl, funext fun s => ?_⟩
      have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin ν) => z s) h
      simp only [hy₀, rel_apply] at h1
      have h2 : (m s : ℝ) * M.len s = n s * M.len s := by linarith
      exact_mod_cast mul_right_cancel₀ (M.len_pos s).ne' h2
    · have h1 := hq.2 b j hbj (n - m) fun s hs => by simp [hn s hs, hm s hs]
      have h2 : M.rel q b j (n - m) = 0 := by
        ext s
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin ν) => z s) h
        simp only [hy₀, rel_apply] at h1
        simp only [rel_apply, Pi.sub_apply, PiLp.zero_apply]
        push_cast
        linarith
      rw [h2, norm_zero] at h1
      linarith
  refine ⟨p, n, hn, fun a s hs => ?_, ?_, fun a b m hab hm hne => ?_⟩
  · by_cases ha : a = i
    · subst ha
      have h1 : p a s = (1 - (1 - t)) * q a s + (1 - t) * q j s := by
        rw [hpi]
        simp only [PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hy₀, rel_apply, hn s hs]
        push_cast
        ring
      rw [h1]
      exact between_of_segment (hq.1 a s hs) (hq.1 j s hs) (by linarith) (by linarith)
    · rw [hpne a ha]; exact hq.1 a s hs
  · rw [hrel j n hij.ne', ← hy₀]
    have : y₀ - (1 - t) • y₀ = t • y₀ := by module
    rw [this, norm_smul, Real.norm_of_nonneg ht0.le, hty]
  · by_cases ha : a = i
    · subst ha
      exact key b m hab.ne hm fun h => hne ⟨rfl, h.1, h.2⟩
    by_cases hb : b = i
    · subst hb
      have h1 : M.rel p a b m = -M.rel p b a (-m) := by
        ext s
        simp only [rel_apply, PiLp.neg_apply, Pi.neg_apply]
        push_cast
        ring
      rw [h1, norm_neg]
      exact key a (-m) hab.ne' (fun s hs => by simp [hm s hs]) fun h => (hab.trans hij).ne h.1
    · have h1 : M.rel p a b m = M.rel q a b m := by
        ext s; simp only [rel_apply, hpne a ha, hpne b hb]
      rw [h1]
      exact hq.2 a b hab.ne m hm

variable [Fintype ι] [LinearOrder ι]

omit [Fintype ι] in
theorem Contact.rel_apply (c : M.Contact) (q : Conf ι ν) (s : Fin ν) :
    c.rel q s = q c.e.i s - ((c.e.ε s : ℤ) : ℝ) * q c.e.j s - c.n s * M.period s := rfl

/-- Off all folds. -/
@[expose] def OffFolds (M : Model ι ν) (q : Conf ι ν) : Prop :=
  ∀ i, ∀ s ∈ M.box, ∀ k : ℤ, q i s ≠ k * M.width s

/-- Every symbol has a contact that is the only one, off all folds. -/
theorem exists_only {q₀ : Conf ι ν} (hq₀ : M.Strict q₀) (e : M.Symbol) (he : e.i < e.j) :
    ∃ (q : Conf ι ν) (n : Fin ν → ℤ), (⟨e, n, he⟩ : M.Contact).Only q ∧ M.OffFolds q := by
  classical
  obtain ⟨p, n, hn, hbox, htouch, hfar⟩ := exists_physical hq₀ he
  -- signs of the coordinates
  set τ : ι → Fin ν → ℤˣ := fun a => if a = e.i then e.ε else 1 with hτ
  have hτi : τ e.i = e.ε := ite_eq_left rfl
  have hτj : τ e.j = 1 := ite_eq_right he.ne'
  have hτs : ∀ a, ∀ s ∉ M.box, τ a s = 1 := by
    intro a s hs
    simp only [hτ]
    split_ifs
    · exact e.parity s hs
    · rfl
  have hsq : ∀ a s, ((τ a s : ℤ) : ℝ) * ((τ a s : ℤ) : ℝ) = 1 := by
    intro a s
    rcases Int.units_eq_one_or (τ a s) with h | h <;> simp [h]
  have habs : ∀ a s, |((τ a s : ℤ) : ℝ)| = 1 := by
    intro a s
    rcases Int.units_eq_one_or (τ a s) with h | h <;> simp [h]
  set q : Conf ι ν := fun a => WithLp.toLp 2 fun s => ((τ a s : ℤ) : ℝ) * p a s with hq
  have hqs : ∀ a s, q a s = ((τ a s : ℤ) : ℝ) * p a s := fun a s => rfl
  -- comparison with the distances in the box
  have hcoord : ∀ (c : M.Contact) s, |c.rel q s| =
      |p c.e.i s - (((τ c.e.i s * c.e.ε s * τ c.e.j s : ℤˣ) : ℤ) : ℝ) * p c.e.j s -
        ((((τ c.e.i s : ℤˣ) : ℤ) * c.n s : ℤ) : ℝ) * M.period s| := by
    intro c s
    rw [← one_mul |c.rel q s|, ← habs c.e.i s, ← abs_mul, Contact.rel_apply, hqs, hqs]
    congr 1
    push_cast
    linear_combination (p c.e.i s) * hsq c.e.i s
  have hle : ∀ (c : M.Contact) s,
      |M.rel p c.e.i c.e.j (fun s => if s ∈ M.box then 0 else c.n s) s| ≤ |c.rel q s| ∧
      (s ∈ M.box → ¬ (τ c.e.i s * c.e.ε s * τ c.e.j s = 1 ∧ c.n s = 0) →
        |M.rel p c.e.i c.e.j (fun s => if s ∈ M.box then 0 else c.n s) s| < |c.rel q s|) := by
    intro c s
    rw [hcoord, Model.rel_apply]
    by_cases hs : s ∈ M.box
    · have hP : M.period s = 2 * M.width s := ite_eq_left hs
      have h1 : ¬ (τ c.e.i s * c.e.ε s * τ c.e.j s = 1 ∧ c.n s = 0) →
          |p c.e.i s - p c.e.j s - ((if s ∈ M.box then 0 else c.n s : ℤ) : ℝ) * M.len s| <
          |p c.e.i s - (((τ c.e.i s * c.e.ε s * τ c.e.j s : ℤˣ) : ℤ) : ℝ) * p c.e.j s -
            ((((τ c.e.i s : ℤˣ) : ℤ) * c.n s : ℤ) : ℝ) * M.period s| := by
        intro h
        rw [ite_eq_left hs, hP, Int.cast_zero, zero_mul, sub_zero]
        refine abs_sub_lt_reflected (hbox _ s hs) (hbox _ s hs) _ _ fun h2 => h ⟨h2.1, ?_⟩
        exact (mul_eq_zero.1 h2.2).resolve_left (τ c.e.i s).ne_zero
      refine ⟨?_, fun _ => h1⟩
      by_cases h : τ c.e.i s * c.e.ε s * τ c.e.j s = 1 ∧ c.n s = 0
      · rw [h.1, h.2, ite_eq_left hs]
        simp
      · exact (h1 h).le
    · have hP : M.period s = M.len s := ite_eq_right hs
      refine ⟨le_of_eq ?_, fun h => (hs h).elim⟩
      rw [ite_eq_right hs, hP, hτs _ s hs, hτs _ s hs, c.e.parity s hs]
      simp
  refine ⟨q, n, ⟨?_, fun c hc => ?_⟩, ?_⟩
  · -- the prescribed contact
    rw [← htouch, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hcoord, Model.rel_apply]
    simp only [hτi, hτj]
    by_cases hs : s ∈ M.box
    · rw [hn s hs]
      rcases Int.units_eq_one_or (e.ε s) with h | h <;> simp [h]
    · have hP : M.period s = M.len s := ite_eq_right hs
      rw [hP, e.parity s hs]
      simp
  · -- every other contact is strictly farther
    set m : Fin ν → ℤ := fun s => if s ∈ M.box then 0 else c.n s with hm
    have hmS : M.IsShift m := fun s hs => ite_eq_left hs
    have hnorm : ‖M.rel p c.e.i c.e.j m‖ ≤ ‖c.rel q‖ := by
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun s _ => ?_)
      have := (hle c s).1
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
    by_cases h : c.e.i = e.i ∧ c.e.j = e.j ∧ m = n
    swap
    · exact (hfar _ _ m c.lt hmS h).trans_le hnorm
    obtain ⟨h1, h2, h3⟩ := h
    have hbad : ∃ s ∈ M.box, ¬ (τ c.e.i s * c.e.ε s * τ c.e.j s = 1 ∧ c.n s = 0) := by
      by_contra hcon
      push Not at hcon
      refine hc (Contact.ext' ?_ (funext fun s => ?_))
      · have h4 : c.e.ε = e.ε := by
          funext s
          by_cases hs : s ∈ M.box
          · have h5 := (hcon s hs).1
            rw [h1, h2, hτi, hτj, Pi.one_apply, mul_one] at h5
            have h6 : e.ε s * e.ε s = 1 := Int.units_mul_self _
            exact mul_left_cancel (h5.trans h6.symm)
          · rw [c.e.parity s hs, e.parity s hs]
        obtain ⟨⟨i, j, ε, _, _⟩, _, _⟩ := c
        obtain ⟨i', j', ε', _, _⟩ := e
        simp only at h1 h2 h4
        subst h1 h2 h4
        rfl
      · by_cases hs : s ∈ M.box
        · exact ((hcon s hs).2).trans (hn s hs).symm
        · have h4 := congrFun h3 s
          simpa only [hm, ite_eq_right hs] using h4
    obtain ⟨s₀, hs₀, hs₁⟩ := hbad
    rw [← htouch, ← h3, ← h1, ← h2, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_lt_sqrt (Finset.sum_nonneg fun s _ => by positivity)
      (Finset.sum_lt_sum (fun s _ => ?_) ⟨s₀, Finset.mem_univ _, ?_⟩)
    · have := (hle c s).1
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
    · have := (hle c s₀).2 hs₀ hs₁
      rw [Real.norm_eq_abs, Real.norm_eq_abs]
      gcongr
  · -- off the folds
    intro a s hs k hk
    obtain ⟨h1, h2⟩ := hbox a s hs
    have hw := width_pos_of_mem hs
    rw [hqs] at hk
    have key : ∀ l : ℤ, p a s ≠ l * M.width s := by
      intro l hl
      rw [hl] at h1 h2
      have h3 : (0 : ℝ) < l := by
        by_contra h; push Not at h; nlinarith
      have h4 : (l : ℝ) < 1 := by
        by_contra h; push Not at h; nlinarith
      have h5 : 0 < l := by exact_mod_cast h3
      have h6 : l < 1 := by exact_mod_cast h4
      omega
    rcases Int.units_eq_one_or (τ a s) with h | h
    · exact key k (by simpa [h] using hk)
    · refine key (-k) ?_
      simp only [h, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_mul,
        one_mul] at hk ⊢
      linarith

omit [LinearOrder ι] in
theorem isOpen_offFolds : IsOpen {q : Conf ι ν | M.OffFolds q} := by
  have h : {q : Conf ι ν | M.OffFolds q} =
      ⋂ i, ⋂ s, {q : Conf ι ν | s ∈ M.box → ∀ k : ℤ, q i s ≠ k * M.width s} := by
    ext q; simp only [OffFolds, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [h]
  refine isOpen_iInter_of_finite fun i => isOpen_iInter_of_finite fun s => ?_
  by_cases hs : s ∈ M.box
  · have hcl : IsClosed (Set.range fun k : ℤ => (k : ℝ) * M.width s) :=
      ((Homeomorph.mulRight₀ _ (width_pos_of_mem hs).ne').isClosedEmbedding.comp
        Int.isClosedEmbedding_coe_real).isClosed_range
    have hc : Continuous fun q : Conf ι ν => q i s := by fun_prop
    convert hcl.isOpen_compl.preimage hc using 1
    ext q
    simp only [hs, true_imp_iff, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_range, not_exists]
    exact forall_congr' fun k => ne_comm
  · convert isOpen_univ using 1
    ext q
    simp [hs]

/-- Moving the first ball of a contact, with the other balls fixed. -/
theorem Contact.exists_open_normals (c : M.Contact) {q : Conf ι ν} (hq : c.Only q)
    (hf : M.OffFolds q) :
    ∃ O : Set (EuclideanSpace ℝ (Fin ν)), IsOpen O ∧ (O ∩ Metric.sphere 0 1).Nonempty ∧
      ∀ ω ∈ O ∩ Metric.sphere 0 1, ∃ q' : Conf ι ν, c.Only q' ∧
        c.rel q' = (2 * M.radius) • ω ∧ M.OffFolds q' := by
  classical
  have hr := M.radius_pos
  set F : EuclideanSpace ℝ (Fin ν) → Conf ι ν := fun ω =>
    q + Pi.single c.e.i ((2 * M.radius) • ω - c.rel q) with hF
  have hFc : Continuous F := by
    have h1 : Continuous fun ω : EuclideanSpace ℝ (Fin ν) => (2 * M.radius) • ω - c.rel q := by
      fun_prop
    exact continuous_const.add ((continuous_single c.e.i).comp h1)
  have hrel : ∀ ω, c.rel (F ω) = (2 * M.radius) • ω := by
    intro ω
    ext s
    simp only [Contact.rel_apply, hF, Pi.add_apply, PiLp.add_apply, Pi.single_eq_same,
      Pi.single_eq_of_ne c.e.ne.symm, PiLp.sub_apply, PiLp.zero_apply]
    ring
  refine ⟨F ⁻¹' ({q | ∀ c' : M.Contact, c' ∉ ({c} : Set M.Contact) → 2 * M.radius < ‖c'.rel q‖} ∩
    {q | M.OffFolds q}), ((isOpen_avoid _).inter isOpen_offFolds).preimage hFc,
    ⟨(2 * M.radius)⁻¹ • c.rel q, ?_, ?_⟩, ?_⟩
  · have h1 : F ((2 * M.radius)⁻¹ • c.rel q) = q := by
      simp only [hF]
      rw [smul_inv_smul₀ (by positivity), sub_self, Pi.single_zero, add_zero]
    rw [Set.mem_preimage, h1]
    exact ⟨fun c' hc' => hq.2 c' hc', hf⟩
  · rw [mem_sphere_zero_iff_norm, norm_smul, hq.1, Real.norm_of_nonneg (by positivity)]
    field_simp
  · rintro ω ⟨⟨h1, h2⟩, h3⟩
    refine ⟨F ω, ⟨?_, fun c' hc' => h1 c' hc'⟩, hrel ω, h2⟩
    rw [hrel, norm_smul, mem_sphere_zero_iff_norm.1 h3, mul_one, Real.norm_of_nonneg (by positivity)]

variable (M)

/-- Lemma 2.5 (exposed cylinders): under Hypothesis (H) every collision symbol has a contact that is
the only one, off all folds, and its unit normals range over a nonempty open part of the
sphere. -/
theorem exists_exposed (hν : 2 ≤ ν) (hH : M.HypothesisH) (hN : 2 ≤ Fintype.card ι)
    (e : M.Symbol) (he : e.i < e.j) :
    ∃ O : Set (EuclideanSpace ℝ (Fin ν)), IsOpen O ∧ (O ∩ Metric.sphere 0 1).Nonempty ∧
      ∀ ω ∈ O ∩ Metric.sphere 0 1, ∃ (q : Conf ι ν) (n : Fin ν → ℤ),
        (⟨e, n, he⟩ : M.Contact).Only q ∧
        (⟨e, n, he⟩ : M.Contact).rel q = (2 * M.radius) • ω ∧
        ∀ i, ∀ s ∈ M.box, ∀ k : ℤ, q i s ≠ k * M.width s := by
  obtain ⟨q₀, hq₀⟩ := hH.exists_strict hN
  obtain ⟨q, n, hq, hf⟩ := exists_only hq₀ e he
  obtain ⟨O, h1, h2, h3⟩ := Contact.exists_open_normals _ hq hf
  refine ⟨O, h1, h2, fun ω hω => ?_⟩
  obtain ⟨q', h4, h5, h6⟩ := h3 ω hω
  exact ⟨q', n, h4, h5, h6⟩

end Model

end HardBallsBox
