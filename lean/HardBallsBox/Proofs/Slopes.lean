-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.Proofs.Conormal
public import HardBallsBox.Proofs.Trajectory

/-!
# Neutral spaces as kernels and terminal slopes

The pairing of position and velocity variations never decreases along a segment. Hence a position
variation that leaves the final velocity unchanged is never kicked, which means that it is neutral
for the word of the segment. The same monotonicity gives the slope of the flat terminal graph, its
bound by the reciprocal of the first flight time, and its monotonicity in the horizon.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open Set
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The recursion of the tangent map -/

theorem freeMap_apply (s : ℝ) (p w : Conf ι ν) : freeMap ι ν s (p, w) = (p + s • w, w) := rfl

theorem tangentMap_nil (q V : Conf ι ν) (s : ℝ) (ξ : Conf ι ν × Conf ι ν) :
    tangentMap q V s ([] : List (M.Contact × ℝ)) ξ = freeMap ι ν s ξ := rfl

theorem tangentMap_cons (q V : Conf ι ν) (s : ℝ) (a : M.Contact × ℝ) (l : List (M.Contact × ℝ))
    (p w : Conf ι ν) :
    tangentMap q V s (a :: l) (p, w) =
      tangentMap (q + s • V) (a.1.out (q + s • V) V) a.2 l
        (a.1.out (q + s • V) (p + s • w),
          a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w)) := rfl

theorem tangentMap_cons_zero (q V : Conf ι ν) (s : ℝ) (a : M.Contact × ℝ)
    (l : List (M.Contact × ℝ)) (p : Conf ι ν) :
    tangentMap q V s (a :: l) (p, 0) =
      tangentMap (q + s • V) (a.1.out (q + s • V) V) a.2 l
        (a.1.out (q + s • V) p, a.1.kick (q + s • V) V p) := by
  have h : a.1.out (q + s • V) (0 : Conf ι ν) = 0 := map_zero (a.1.e.refl _)
  rw [tangentMap_cons, smul_zero, add_zero, h, zero_add]

/-- The tangent map is a sum of the images of the position and of the velocity variation. -/
theorem tangentMap_split (q V : Conf ι ν) (s : ℝ) (l : List (M.Contact × ℝ)) (p u : Conf ι ν) :
    tangentMap q V s l (p, u) = tangentMap q V s l (p, 0) + tangentMap q V s l (0, u) := by
  rw [← map_add]; simp

/-! ### Neutral vectors are never kicked -/

/-- The variation of the relative position at the contact vanishes exactly when the relative
projection is a multiple of the relative velocity. -/
theorem contactVar_eq_zero_iff (c : M.Contact) (q V p : Conf ι ν)
    (h : inner ℝ (c.rel q) (c.e.relVel V) ≠ 0) :
    c.contactVar q V p = 0 ↔ c.e.relVel p ∈ Submodule.span ℝ {c.e.relVel V} := by
  rw [Submodule.mem_span_singleton, Contact.contactVar_apply]
  constructor
  · intro h1
    exact ⟨-c.hitVar q V p, by rw [neg_smul]; exact (eq_neg_of_add_eq_zero_left h1).symm⟩
  · rintro ⟨x, hx⟩
    have h1 : c.hitVar q V p = -x := by
      rw [Contact.hitVar_apply, ← hx, real_inner_smul_right]; field_simp
    rw [h1, ← hx]; module

theorem kick_eq_zero (c : M.Contact) (q V p : Conf ι ν) (h : c.contactVar q V p = 0) :
    c.kick q V p = 0 := by
  rw [Contact.kick_apply, h]; simp

/-- A kick without a gain of the pairing comes from a vanishing variation at the contact. -/
theorem contactVar_eq_zero_of_kick (c : M.Contact) (q V p : Conf ι ν)
    (h : ‖c.rel q‖ = 2 * M.radius) (h' : inner ℝ (c.rel q) (c.e.relVel V) < 0)
    (h0 : M.massInner (c.out q p) (c.kick q V p) ≤ 0) : c.contactVar q V p = 0 := by
  rw [mInner_out_kick c q V p p h h'.ne] at h0
  have h1 := redMass_pos c.e
  have hr := M.radius_pos
  have h2 : 0 < 2 * c.e.redMass / (2 * M.radius) ^ 2 := by positivity
  have h3 : 0 < -(2 * c.e.redMass / (2 * M.radius) ^ 2 * inner ℝ (c.rel q) (c.e.relVel V)) :=
    neg_pos.2 (mul_neg_of_pos_of_neg h2 h')
  by_contra hne
  have h4 := mul_pos h3 (real_inner_self_pos.2 hne)
  linarith

/-- A neutral position variation is transported by the reflections alone. -/
theorem tangentMap_neutral (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ p ∈ Word.neutral (wordOf q V s l) V,
    tangentMap q V s l (p, 0) = (Word.map (wordOf q V s l) p, 0) := by
  induction l with
  | nil =>
    intro q V s _ p _
    rw [tangentMap_nil, freeMap_apply, smul_zero, add_zero]
    rfl
  | cons a l ih =>
    intro q V s hF p hp
    obtain ⟨_, _, h3, h4, h5⟩ := hF
    obtain ⟨⟨_, hp2⟩, hp3⟩ := hp
    have h6 := (contactVar_eq_zero_iff a.1 _ V p h4.ne).2 hp2
    rw [tangentMap_cons_zero, kick_eq_zero _ _ _ _ h6]
    exact ih _ _ _ h5 _ hp3

/-- A position variation in `𝒵` that leaves the final velocity unchanged is neutral. -/
theorem neutral_of_tangentMap (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ p ∈ M.velSpace, (tangentMap q V s l (p, 0)).2 = 0 →
    p ∈ Word.neutral (wordOf q V s l) V := by
  induction l with
  | nil => intro q V s _ p hp _; exact hp
  | cons a l ih =>
    intro q V s hF p hp h0
    obtain ⟨_, _, h3, h4, h5⟩ := hF
    rw [tangentMap_cons_zero] at h0
    have h6 := tangentMap_monotone l _ _ _ h5
      (a.1.out (q + s • V) p, a.1.kick (q + s • V) V p)
    rw [h0, mInner_zero_right] at h6
    have h7 := mul_nonneg h5.pos.le (mInner_self_nonneg (M := M) (a.1.kick (q + s • V) V p))
    have h8 := contactVar_eq_zero_of_kick a.1 _ V p h3.1 h4 (by simp only at h6; linarith)
    rw [kick_eq_zero _ _ _ _ h8] at h0
    exact ⟨⟨hp, (contactVar_eq_zero_iff a.1 _ V p h4.ne).1 h8⟩,
      ih _ _ _ h5 _ (out_mem a.1 _ hp) h0⟩

/-- In Lemma 6.5: a position variation leaves the final velocity unchanged exactly when it is
neutral for the word. -/
theorem velocity_kernel {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    (hV : V ∈ M.velSpace) (p : Conf ι ν) (hp : p ∈ M.velSpace) :
    (tangentMap q V s l (p, 0)).2 = 0 ↔ p ∈ Word.neutral (wordOf q V s l) V :=
  ⟨neutral_of_tangentMap l q V s hF p hp, fun h => by rw [tangentMap_neutral l q V s hF p h]⟩

/-! ### The range of the final velocity variations -/

theorem tangentMap_injective {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) : Function.Injective (tangentMap q V s l) := by
  rw [injective_iff_map_eq_zero]
  intro ξ hξ
  have h1 : ∀ η : Conf ι ν × Conf ι ν, M.massInner ξ.1 η.2 - M.massInner ξ.2 η.1 = 0 := by
    intro η
    rw [← tangentMap_symplectic l q V s hF ξ η, hξ]; simp
  have h2 := h1 (0, ξ.1)
  have h3 := h1 (ξ.2, 0)
  simp only [mInner_zero_right, sub_zero, zero_sub, neg_eq_zero] at h2 h3
  exact Prod.ext (mInner_self_eq_zero.1 h2) (mInner_self_eq_zero.1 h3)

/-- The tangent map of a segment is onto `𝒵 × 𝒵`. -/
theorem exists_tangentMap_eq {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) (x : Conf ι ν × Conf ι ν) (hx1 : x.1 ∈ M.velSpace)
    (hx2 : x.2 ∈ M.velSpace) :
    ∃ ξ : Conf ι ν × Conf ι ν, ξ.1 ∈ M.velSpace ∧ ξ.2 ∈ M.velSpace ∧ tangentMap q V s l ξ = x := by
  have hmaps : ∀ ξ ∈ M.velSpace.prod M.velSpace, tangentMap q V s l ξ ∈
      M.velSpace.prod M.velSpace := fun ξ hξ => tangentMap_mem l q V s ξ hξ.1 hξ.2
  have hsurj := LinearMap.surjective_of_injective (f := (tangentMap q V s l).restrict hmaps)
    (fun a b hab => Subtype.ext (tangentMap_injective hF (congrArg Subtype.val hab)))
  obtain ⟨ξ, hξ⟩ := hsurj ⟨x, hx1, hx2⟩
  exact ⟨ξ, ξ.2.1, ξ.2.2, congrArg Subtype.val hξ⟩

/-- In Lemma 6.5: the final velocity variations produced by position variations are the orthogonal
complement of the transported neutral space. -/
theorem velocity_range {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    (hV : V ∈ M.velSpace) :
    {u | ∃ p ∈ M.velSpace, (tangentMap q V s l (p, 0)).2 = u} =
      M.massOrtho ((Word.neutral (wordOf q V s l) V).map (Word.map (wordOf q V s l))) := by
  set D : Conf ι ν →ₗ[ℝ] Conf ι ν :=
    (LinearMap.snd ℝ _ _).comp ((tangentMap q V s l).comp (LinearMap.inl ℝ _ _)) with hD
  have hDa : ∀ p, D p = (tangentMap q V s l (p, 0)).2 := fun _ => rfl
  have hDm : M.velSpace.map D ≤ M.velSpace := by
    rintro _ ⟨p, hp, rfl⟩
    exact (tangentMap_mem l q V s (p, 0) hp M.velSpace.zero_mem).2
  apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩
    refine ⟨(tangentMap_mem l q V s (p, 0) hp M.velSpace.zero_mem).2, ?_⟩
    rintro _ ⟨n, hn, rfl⟩
    have h1 := tangentMap_symplectic l q V s hF (p, 0) (n, 0)
    rw [tangentMap_neutral l q V s hF n hn] at h1
    simpa using h1
  · intro u hu
    have h1 : M.massOrtho (M.velSpace.map D) ≤
        (Word.neutral (wordOf q V s l) V).map (Word.map (wordOf q V s l)) := by
      rintro x ⟨hx, hx'⟩
      obtain ⟨⟨a, b⟩, ha, hb, hab⟩ := exists_tangentMap_eq hF (x, 0) hx M.velSpace.zero_mem
      have h2 : M.massInner b b = 0 := by
        have h3 := tangentMap_symplectic l q V s hF (a, b) (b, 0)
        have h4 := hx' (D b) ⟨b, hb, rfl⟩
        rw [hab] at h3
        rw [hDa] at h4
        simp only [mInner_zero_left, mInner_zero_right, h4] at h3
        linarith
      obtain rfl := mInner_self_eq_zero.1 h2
      have h3 := neutral_of_tangentMap l q V s hF a ha (by rw [hab])
      rw [tangentMap_neutral l q V s hF a h3] at hab
      exact ⟨a, h3, congrArg Prod.fst hab⟩
    have h2 : u ∈ M.massOrtho (M.massOrtho (M.velSpace.map D)) :=
      ⟨hu.1, fun b hb => hu.2 b (h1 hb)⟩
    rw [massOrtho_massOrtho hDm] at h2
    obtain ⟨p, hp, h3⟩ := h2
    exact ⟨p, hp, h3⟩

/-! ### The slope of the flat terminal graph -/

/-- A velocity variation in `𝒵` without a position variation changes the final velocity. -/
theorem eq_zero_of_flat {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    {u : Conf ι ν} (h : (tangentMap q V s l (0, u)).2 = 0) : u = 0 := by
  have h1 := tangentMap_monotone l q V s hF (0, u)
  rw [h] at h1
  simp only [mInner_zero_left, mInner_zero_right, zero_add] at h1
  have h2 := mInner_self_nonneg (M := M) u
  have h3 : M.massInner u u ≤ 0 := by
    by_contra h4
    have := mul_pos hF.pos (not_le.1 h4)
    linarith
  exact mInner_self_eq_zero.1 (le_antisymm h3 h2)

/-- The slope of the flat terminal graph, pulled back to the start of a segment: it exists, is
unique, symmetric and nonnegative, and is bounded by the reciprocal of the first flight time. -/
theorem exists_flatSlope {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) :
    ∃ B : Conf ι ν →ₗ[ℝ] Conf ι ν,
      (∀ p ∈ M.velSpace, B p ∈ M.velSpace ∧ (tangentMap q V s l (p, -B p)).2 = 0) ∧
      (∀ p ∈ M.velSpace, ∀ u ∈ M.velSpace, (tangentMap q V s l (p, u)).2 = 0 → u = -B p) ∧
      (∀ p ∈ M.velSpace, ∀ u ∈ M.velSpace, M.massInner (B p) u = M.massInner p (B u)) ∧
      ∀ p ∈ M.velSpace, s * M.massInner (B p) (B p) ≤ M.massInner p (B p) := by
  -- the final velocity as a function of the position and of the velocity variation
  set D : Conf ι ν →ₗ[ℝ] Conf ι ν :=
    (LinearMap.snd ℝ _ _).comp ((tangentMap q V s l).comp (LinearMap.inl ℝ _ _)) with hD
  set E : Conf ι ν →ₗ[ℝ] Conf ι ν :=
    (LinearMap.snd ℝ _ _).comp ((tangentMap q V s l).comp (LinearMap.inr ℝ _ _)) with hE
  have hsum : ∀ p u, (tangentMap q V s l (p, u)).2 = D p + E u := fun p u => by
    rw [tangentMap_split]; rfl
  have hDm : ∀ p ∈ M.velSpace, D p ∈ M.velSpace := fun p hp =>
    (tangentMap_mem l q V s (p, 0) hp M.velSpace.zero_mem).2
  have hEm : ∀ u ∈ M.velSpace, E u ∈ M.velSpace := fun u hu =>
    (tangentMap_mem l q V s (0, u) M.velSpace.zero_mem hu).2
  have hinj : Function.Injective (E.restrict hEm) := by
    rw [injective_iff_map_eq_zero]
    intro u hu
    exact Subtype.ext (eq_zero_of_flat hF (congrArg Subtype.val hu))
  set e := LinearEquiv.ofInjectiveEndo (E.restrict hEm) hinj with he
  obtain ⟨B, hB⟩ := LinearMap.exists_extend
    (M.velSpace.subtype.comp (e.symm.toLinearMap.comp (D.restrict hDm)))
  have hBa : ∀ (p : Conf ι ν) (hp : p ∈ M.velSpace), B p = (e.symm ⟨D p, hDm p hp⟩ : Conf ι ν) :=
    fun p hp => LinearMap.congr_fun hB ⟨p, hp⟩
  have hBm : ∀ p ∈ M.velSpace, B p ∈ M.velSpace := fun p hp => by
    rw [hBa p hp]; exact Subtype.property _
  have hEB : ∀ p ∈ M.velSpace, E (B p) = D p := fun p hp => by
    have h1 : e (e.symm ⟨D p, hDm p hp⟩) = ⟨D p, hDm p hp⟩ := e.apply_symm_apply _
    rw [hBa p hp]
    exact congrArg Subtype.val h1
  have hflat : ∀ p ∈ M.velSpace, (tangentMap q V s l (p, -B p)).2 = 0 := fun p hp => by
    rw [hsum, map_neg, hEB p hp, add_neg_cancel]
  have hneg : ∀ x y : Conf ι ν, M.massInner x (-y) = -M.massInner x y := fun x y => by
    rw [← neg_one_smul ℝ y, mInner_smul_right]; ring
  have hneg' : ∀ x y : Conf ι ν, M.massInner (-x) y = -M.massInner x y := fun x y => by
    rw [← neg_one_smul ℝ x, mInner_smul_left]; ring
  refine ⟨B, fun p hp => ⟨hBm p hp, hflat p hp⟩, fun p hp u hu h => ?_, fun p hp u hu => ?_,
    fun p hp => ?_⟩
  · rw [hsum] at h
    have h1 : (tangentMap q V s l (0, u + B p)).2 = 0 := by
      rw [hsum, map_zero, zero_add, map_add, hEB p hp, add_comm]; exact h
    exact eq_neg_of_add_eq_zero_left (eq_zero_of_flat hF h1)
  · have h1 := tangentMap_symplectic l q V s hF (p, -B p) (u, -B u)
    rw [hflat p hp, hflat u hu] at h1
    simp only [mInner_zero_left, mInner_zero_right, hneg, hneg'] at h1
    linarith
  · have h1 := tangentMap_monotone l q V s hF (p, -B p)
    rw [hflat p hp] at h1
    simp only [mInner_zero_right, hneg, hneg', neg_neg] at h1
    linarith

/-! ### Two horizons -/

/-- Two words that are followed by the same state agree up to the shorter time. Hence the tangent
map over the longer time is the composition of the tangent map over the shorter time and that of
the rest of the longer word. -/
theorem exists_rest (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s s' : ℝ)
    (l' : List (M.Contact × ℝ)), Follows q V s l → Follows q V s' l' →
    totalTime s l < totalTime s' l' →
    ∃ (r : ℝ) (k : List (M.Contact × ℝ)),
      Follows (endState q V s l).1 (endState q V s l).2 r k ∧
      ∀ ξ, tangentMap q V s' l' ξ =
        tangentMap (endState q V s l).1 (endState q V s l).2 r k (tangentMap q V s l ξ) := by
  have hfree : ∀ (s s' : ℝ) (ξ : Conf ι ν × Conf ι ν),
      freeMap ι ν s' ξ = freeMap ι ν (s' - s) (freeMap ι ν s ξ) := by
    rintro s s' ⟨p, w⟩
    rw [freeMap_apply, freeMap_apply, freeMap_apply]
    exact Prod.ext (by module) rfl
  have hno : ∀ {c : M.Contact} {x : Conf ι ν}, c.Only x → ¬ M.UStrict x := fun h h' =>
    (h' _).ne' h.1
  induction l with
  | nil =>
    intro q V s s' l' hF hF' hlt
    obtain ⟨hs, h1⟩ := hF
    simp only [endState]
    cases l' with
    | nil =>
      obtain ⟨hs', h1'⟩ := hF'
      have hss : s < s' := by simpa [totalTime] using hlt
      refine ⟨s' - s, [], ⟨sub_pos.2 hss, fun u hu => ?_⟩, fun ξ => hfree s s' ξ⟩
      have h2 := h1' (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [show q + (s + u) • V = q + s • V + u • V by module] at h2
    | cons b l' =>
      obtain ⟨hs', h1', h2, h3, h4⟩ := hF'
      have hss : s < s' := by
        by_contra h
        exact hno h2 (h1 s' ⟨hs', not_lt.1 h⟩)
      have key : q + s • V + (s' - s) • V = q + s' • V := by module
      refine ⟨s' - s, b :: l', ⟨sub_pos.2 hss, fun u hu => ?_, ?_, ?_, ?_⟩, fun ξ => ?_⟩
      · have h2 := h1' (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rwa [show q + (s + u) • V = q + s • V + u • V by module] at h2
      · rwa [key]
      · rwa [key]
      · rwa [key]
      · simp only [tangentMap, LinearMap.comp_apply, key]
        rw [hfree s s' ξ]
  | cons a l ih =>
    intro q V s s' l' hF hF' hlt
    obtain ⟨hs, h1, h2, h3, h4⟩ := hF
    cases l' with
    | nil =>
      exfalso
      obtain ⟨hs', h1'⟩ := hF'
      have h5 := h4.totalTime_pos
      rw [totalTime_cons] at hlt
      have h6 : s + totalTime a.2 l < s' := by simpa [totalTime] using hlt
      exact hno h2 (h1' s ⟨hs, by linarith⟩)
    | cons b l' =>
      obtain ⟨hs', h1', h2', h3', h4'⟩ := hF'
      have hss : s = s' := by
        rcases lt_trichotomy s s' with h | h | h
        · exact absurd (h1' s ⟨hs, h⟩) (hno h2)
        · exact h
        · exact absurd (h1 s' ⟨hs', h⟩) (hno h2')
      subst hss
      obtain ⟨c, x⟩ := a
      obtain ⟨c', x'⟩ := b
      have hcc : c = c' := by
        by_contra h
        exact (h2'.2 c h).ne' h2.1
      subst hcc
      rw [totalTime_cons, totalTime_cons] at hlt
      obtain ⟨r, k, h5, h6⟩ := ih _ _ _ _ _ h4 h4' (by simpa using hlt)
      exact ⟨r, k, h5, fun ξ => h6 _⟩

/-- When the pairing at the end is not positive, the spatial part is not longer than at the
start. -/
theorem norm_fst_le (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ p w : Conf ι ν,
    M.massInner (tangentMap q V s l (p, w)).1 (tangentMap q V s l (p, w)).2 ≤ 0 →
    M.massInner (tangentMap q V s l (p, w)).1 (tangentMap q V s l (p, w)).1 ≤ M.massInner p p := by
  have hfree : ∀ (s : ℝ) (p w : Conf ι ν), 0 < s → M.massInner (p + s • w) w ≤ 0 →
      M.massInner (p + s • w) (p + s • w) ≤ M.massInner p p := by
    intro s p w hs h
    have h1 := mul_nonneg (sq_nonneg s) (mInner_self_nonneg (M := M) w)
    have h2 : s * M.massInner (p + s • w) w ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hs.le h
    rw [mInner_add_left, mInner_smul_left] at h2
    simp only [mInner_add_left, mInner_add_right, mInner_smul_left, mInner_smul_right]
    rw [mInner_comm w p]
    nlinarith
  induction l with
  | nil => intro q V s hF p w h; exact hfree s p w hF.1 h
  | cons a l ih =>
    intro q V s hF p w h
    obtain ⟨hs, _, h3, h4, h5⟩ := hF
    rw [tangentMap_cons] at h ⊢
    have h6 := tangentMap_monotone l _ _ _ h5 (a.1.out (q + s • V) (p + s • w),
          a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w))
    have h7 := mul_nonneg h5.pos.le (mInner_self_nonneg (M := M)
      (a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w)))
    have h8 := kick_nonneg a.1 (q + s • V) V (p + s • w) h3.1 h4
    simp only at h6
    rw [mInner_add_right (a.1.out (q + s • V) (p + s • w)), mInner_out _ _ _ _ h3.1] at h6
    refine (ih _ _ _ h5 _ _ h).trans ?_
    rw [mInner_out _ _ _ _ h3.1]
    exact hfree s p w hs (by linarith)

/-- The derivative along a longer regular trajectory is the composition of the derivatives, the
terminal slopes increase with the horizon, and the vectors of the graph of the longer horizon
have at the shorter time a spatial part that is not longer than at the start. -/
theorem flatSlope_mono {q v : ℝ → Conf ι ν} {t t' : ℝ} (ht : 0 < t) (htt : t < t')
    (hreg : M.IsURegularTrajectoryOn (Icc 0 t') q v) (h0 : ∀ e n, ¬ M.UActive (q 0) e n)
    (h1 : ∀ e n, ¬ M.UActive (q t) e n) (h2 : ∀ e n, ¬ M.UActive (q t') e n)
    {s s' : ℝ} {l l' : List (M.Contact × ℝ)} (hF : Follows (q 0) (v 0) s l)
    (hT : totalTime s l = t) (hF' : Follows (q 0) (v 0) s' l') (hT' : totalTime s' l' = t')
    (p u u' : Conf ι ν) (hp : p ∈ M.velSpace) (hu : u ∈ M.velSpace) (hu' : u' ∈ M.velSpace)
    (hflat : (tangentMap (q 0) (v 0) s l (p, u)).2 = 0)
    (hflat' : (tangentMap (q 0) (v 0) s' l' (p, u')).2 = 0) :
    M.massInner p u' ≤ M.massInner p u ∧
      M.massInner (tangentMap (q 0) (v 0) s l (p, u')).1 (tangentMap (q 0) (v 0) s l (p, u')).1 ≤
        M.massInner p p := by
  obtain ⟨r, k, hk, hcomp⟩ := exists_rest l _ _ _ _ _ hF hF' (by rw [hT, hT']; exact htt)
  rw [hcomp] at hflat'
  -- the pairing at the shorter time is not positive on the graph of the longer horizon
  have h3 := tangentMap_monotone k _ _ _ hk (tangentMap (q 0) (v 0) s l (p, u'))
  rw [hflat', mInner_zero_right] at h3
  have h4 := mul_nonneg hk.pos.le
    (mInner_self_nonneg (M := M) (tangentMap (q 0) (v 0) s l (p, u')).2)
  have h5 : M.massInner (tangentMap (q 0) (v 0) s l (p, u')).1
      (tangentMap (q 0) (v 0) s l (p, u')).2 ≤ 0 := by linarith
  refine ⟨?_, norm_fst_le l _ _ _ hF p u' h5⟩
  -- the pairing of the difference is not negative
  have h6 := tangentMap_monotone l _ _ _ hF ((p, u') - (p, u))
  rw [map_sub] at h6
  simp only [Prod.fst_sub, Prod.snd_sub, sub_self, mInner_zero_left, zero_add, hflat, sub_zero]
    at h6
  have h7 := mul_nonneg hF.pos.le (mInner_self_nonneg (M := M) (u' - u))
  rw [mInner_sub_left (tangentMap (q 0) (v 0) s l (p, u')).1] at h6
  -- the symplectic form is constant
  have h8 := tangentMap_symplectic l _ _ _ hF (p, u) (p, u')
  rw [hflat, mInner_zero_left, sub_zero, mInner_comm u p] at h8
  simp only at h8
  linarith

end Model

end HardBallsBox
