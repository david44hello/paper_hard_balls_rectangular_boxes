-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Components
public import HardBallsBox.Proofs.BaireWall
public import HardBallsBox.Proofs.WallTransport
public import HardBallsBox.Proofs.PhysicalChart

/-!
# The conormals of a wall

An open part of a wall that still meets the hypersurface is a wall, and the conormal depends
continuously on the point. Hence a wall with a conormal of negative `Q` contains a wall on which `Q`
is uniformly negative; positive `Q` is reduced to this case by time reversal. So `Q` vanishes on
every wall when uniformly negative walls are excluded.

If `Q` vanishes at both ends of a regular segment, then the conormal is `(0, w)` with a velocity
variation `w` that is neutral for the word of the segment. The change of the velocity in a neutral
direction moves all relative motions along their own lines, hence it keeps the collision normals and
the neutral space of the word. A wall that is the locus of a large neutral space would therefore
contain the direction `(0, w)`, although `(0, w)` is its conormal.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Model

namespace Quad

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Open parts of a wall -/

theorem oneComponent_mono {T : ℝ → M.UPhase → M.UPhase} {O O' : Set M.LState}
    (h : OneComponent T O) (hs : O' ⊆ O) : OneComponent T O' := by
  intro E hE
  rcases h E hE with h1 | h1
  · exact Or.inl (measure_mono_null (inter_subset_inter_left _ hs) h1)
  · exact Or.inr (measure_mono_null (sdiff_subset_sdiff_left hs) h1)

/-- An open part of a wall that meets the hypersurface is a wall. -/
theorem isWall_restrict {T : ℝ → M.UPhase → M.UPhase} {W W₁ : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) (ho : IsOpen W₁) (hs : W₁ ⊆ W)
    (hne : ∃ x ∈ W₁, φ x = 0) : IsWall T W₁ φ n where
  isOpen := ho
  subset := hs.trans hw.subset
  smooth := hw.smooth.mono hs
  nonempty := hne
  conormal x hx := hw.conormal x (hs hx)
  flow_invariant x hx := hw.flow_invariant x (hs hx)
  separates := by
    obtain ⟨E, hE, h1, h2⟩ := hw.separates
    exact ⟨E, hE, measure_mono_null (sdiff_subset_sdiff_left (inter_subset_inter_left _ hs)) h1,
      measure_mono_null (inter_subset_inter_left _ (inter_subset_inter_left _ hs)) h2⟩
  positive_side := oneComponent_mono hw.positive_side (inter_subset_inter_left _ hs)
  negative_side := oneComponent_mono hw.negative_side (inter_subset_inter_left _ hs)

/-! ### The conormal as a continuous function of the point -/

variable (M) in
/-- The linear form of a conormal. -/
noncomputable def conormalForm : (M.velSpace × M.velSpace) →ₗ[ℝ] (M.LState →L[ℝ] ℝ) where
  toFun n := LinearMap.toContinuousLinearMap
    ((M.massForm n.1.1).comp (LinearMap.fst ℝ (Conf ι ν) M.velSpace) +
      (M.massForm n.2.1).comp (M.velSpace.subtype.comp (LinearMap.snd ℝ (Conf ι ν) M.velSpace)))
  map_add' a b := by
    ext ξ <;> simp
  map_smul' c a := by
    ext ξ <;> simp

theorem conormalForm_apply (n : M.velSpace × M.velSpace) (ξ : M.LState) :
    conormalForm M n ξ = M.massInner n.1.1 ξ.1 + M.massInner n.2.1 ξ.2.1 := by
  simp [conormalForm, massForm_apply]

theorem conormalForm_ker : LinearMap.ker (conormalForm M) = ⊥ := by
  rw [LinearMap.ker_eq_bot']
  intro n hn
  have h1 := conormalForm_apply n (n.1.1, 0)
  have h2 := conormalForm_apply n (0, n.2)
  rw [hn] at h1 h2
  change (0 : ℝ) = _ at h1
  change (0 : ℝ) = _ at h2
  simp only [ZeroMemClass.coe_zero, mInner_zero_right, add_zero,
    zero_add] at h1 h2
  exact Prod.ext (Subtype.ext (mInner_self_eq_zero.1 h1.symm))
    (Subtype.ext (mInner_self_eq_zero.1 h2.symm))

theorem continuousOn_massInner {W : Set M.LState} {f g : M.LState → Conf ι ν}
    (hf : ContinuousOn f W) (hg : ContinuousOn g W) :
    ContinuousOn (fun y => M.massInner (f y) (g y)) W := by
  unfold massInner
  refine continuousOn_finsetSum _ fun i _ => continuousOn_const.mul ?_
  exact ((continuous_apply i).comp_continuousOn hf).inner
    ((continuous_apply i).comp_continuousOn hg)

/-- On the hypersurface of a wall the conormal agrees with a function that is continuous on the whole
open set. -/
theorem exists_continuous_conormal {T : ℝ → M.UPhase → M.UPhase} {W : Set M.LState}
    {φ : M.LState → ℝ} {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) :
    ∃ g : M.LState → Conf ι ν × Conf ι ν, ContinuousOn g W ∧ ∀ y ∈ W, φ y = 0 → g y = n y := by
  have hex : ∃ Ψ : (M.LState →L[ℝ] ℝ) →ₗ[ℝ] (M.velSpace × M.velSpace),
      Ψ.comp (conormalForm M) = LinearMap.id :=
    LinearMap.exists_leftInverse_of_injective (K := ℝ) (V := M.velSpace × M.velSpace)
      (V' := M.LState →L[ℝ] ℝ) (conormalForm M) conormalForm_ker
  obtain ⟨Ψ, hΨ⟩ := hex
  have hΨc : Continuous Ψ := LinearMap.continuous_of_finiteDimensional (𝕜 := ℝ)
    (E := M.LState →L[ℝ] ℝ) (F' := M.velSpace × M.velSpace) Ψ
  have hc : ContinuousOn (fun y => Ψ (fderiv ℝ φ y)) W :=
    hΨc.comp_continuousOn
      (hw.smooth.continuousOn_fderiv_of_isOpen hw.isOpen (by exact_mod_cast le_top))
  refine ⟨fun y => ((Ψ (fderiv ℝ φ y)).1.1, (Ψ (fderiv ℝ φ y)).2.1), ?_, fun y hy h0 => ?_⟩
  · exact (continuous_subtypeVal.comp_continuousOn (continuous_fst.comp_continuousOn hc)).prodMk
      (continuous_subtypeVal.comp_continuousOn (continuous_snd.comp_continuousOn hc))
  · obtain ⟨-, h1, h2, -, -, h3⟩ := hw.conormal y hy h0
    have h4 : fderiv ℝ φ y = conormalForm M (⟨(n y).1, h1⟩, ⟨(n y).2, h2⟩) :=
      ContinuousLinearMap.ext fun ξ => by rw [h3, conormalForm_apply]
    have h5 := LinearMap.congr_fun hΨ (⟨(n y).1, h1⟩, ⟨(n y).2, h2⟩)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at h5
    simp only [h4, h5]

/-! ### The quadratic form vanishes -/

theorem not_quadQ_neg {T : ℝ → M.UPhase → M.UPhase} (hex : WallExclusion T) {W : Set M.LState}
    {φ : M.LState → ℝ} {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {x : M.LState}
    (hx : x ∈ W) (h0 : φ x = 0) : ¬ M.massInner (n x).1 (n x).2 < 0 := by
  intro hneg
  obtain ⟨g, hg, hgn⟩ := exists_continuous_conormal hw
  have hg1 : ContinuousOn (fun y => (g y).1) W := continuous_fst.comp_continuousOn hg
  have hg2 : ContinuousOn (fun y => (g y).2) W := continuous_snd.comp_continuousOn hg
  set N : M.LState → ℝ := fun y => M.massInner (g y).1 (g y).1 + M.massInner (g y).2 (g y).2
    with hN
  have hNc : ContinuousOn N W :=
    (continuousOn_massInner hg1 hg1).add (continuousOn_massInner hg2 hg2)
  have hNx : 0 < N x := by
    have h1 := mInner_self_nonneg (M := M) (g x).1
    have h2 := mInner_self_nonneg (M := M) (g x).2
    refine lt_of_le_of_ne (add_nonneg h1 h2) fun h => ?_
    have h3 : M.massInner (g x).1 (g x).1 + M.massInner (g x).2 (g x).2 = 0 := h.symm
    apply (hw.conormal x hx h0).1
    rw [← hgn x hx h0]
    exact Prod.ext (mInner_self_eq_zero.1 (by linarith)) (mInner_self_eq_zero.1 (by linarith))
  set c : ℝ := -M.massInner (n x).1 (n x).2 / (2 * N x) with hc
  have hc0 : 0 < c := div_pos (neg_pos.2 hneg) (by positivity)
  set f : M.LState → ℝ := fun y => M.massInner (g y).1 (g y).2 + c * N y with hf
  have hfc : ContinuousOn f W :=
    (continuousOn_massInner hg1 hg2).add (continuousOn_const.mul hNc)
  have hfx : f x < 0 := by
    have h1 : c * N x = -M.massInner (n x).1 (n x).2 / 2 := by
      rw [hc]; field_simp
    simp only [hf]
    rw [h1, hgn x hx h0]
    linarith
  refine hex ⟨W ∩ f ⁻¹' Iio 0, φ, n, isWall_restrict hw
    (hfc.isOpen_inter_preimage hw.isOpen isOpen_Iio) inter_subset_left ⟨x, ⟨hx, hfx⟩, h0⟩, c, hc0,
    fun y hy hy0 => ?_⟩
  have h1 : M.massInner (g y).1 (g y).2 +
      c * (M.massInner (g y).1 (g y).1 + M.massInner (g y).2 (g y).2) < 0 := hy.2
  rw [hgn y hy.1 hy0] at h1
  linarith

/-- When walls with strictly negative `Q` are excluded, the quadratic form vanishes on the conormals of
every wall. -/
theorem wall_quadQ_eq_zero {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) (hex : WallExclusion T) {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {x : M.LState} (hx : x ∈ W)
    (h0 : φ x = 0) : M.massInner (n x).1 (n x).2 = 0 := by
  have hrev : ∀ y : M.LState, rev (rev y) = y := fun y => Prod.ext rfl (neg_neg y.2)
  have h1 := not_quadQ_neg hex hw hx h0
  have h2 := not_quadQ_neg hex (hw.reverse hT hν hN) (x := rev x)
    (by rw [mem_preimage, hrev]; exact hx) (by rw [hrev]; exact h0)
  simp only [hrev] at h2
  rw [← neg_one_smul ℝ (n x).2, mInner_smul_right] at h2
  linarith

/-! ### A conormal without a loss of `Q` is neutral -/

/-- A position variation in `𝒵` whose image has a nonpositive pairing is neutral. -/
theorem neutral_of_pairing_nonpos (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ p ∈ M.velSpace,
    M.massInner (tangentMap q V s l (p, 0)).1 (tangentMap q V s l (p, 0)).2 ≤ 0 →
    p ∈ Word.neutral (wordOf q V s l) V := by
  induction l with
  | nil => intro q V s _ p hp _; exact hp
  | cons a l ih =>
    intro q V s hF p hp h0
    obtain ⟨_, _, h3, h4, h5⟩ := hF
    rw [tangentMap_cons_zero] at h0
    have h6 := tangentMap_monotone l _ _ _ h5
      (a.1.out (q + s • V) p, a.1.kick (q + s • V) V p)
    have h7 := mul_nonneg h5.pos.le (mInner_self_nonneg (M := M) (a.1.kick (q + s • V) V p))
    have h8 := contactVar_eq_zero_of_kick a.1 _ V p h3.1 h4 (by simp only at h6; linarith)
    rw [kick_eq_zero _ _ _ _ h8] at h0
    exact ⟨⟨hp, (contactVar_eq_zero_iff a.1 _ V p h4.ne).1 h8⟩,
      ih _ _ _ h5 _ (out_mem a.1 _ hp) h0⟩

/-- When `Q` vanishes for a conormal and for its transport along a segment, the conormal is `(0, w)`
with a vector `w` that is neutral for the word of the segment. -/
theorem neutral_of_quadQ_eq_zero {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) {n n' : Conf ι ν × Conf ι ν}
    (hn : n.1 ∈ M.velSpace ∧ n.2 ∈ M.velSpace) (hn' : n'.1 ∈ M.velSpace ∧ n'.2 ∈ M.velSpace)
    (h : ∀ ξ : Conf ι ν × Conf ι ν, ξ.1 ∈ M.velSpace → ξ.2 ∈ M.velSpace →
      M.pair n' (tangentMap q V s l ξ) = M.pair n ξ)
    (h0 : M.quadQ n = 0) (h0' : M.quadQ n' = 0) :
    n.1 = 0 ∧ n.2 ∈ Word.neutral (wordOf q V s l) V := by
  have hz : n.1 = 0 := by
    have h1 := quadQ_antitone hF hn hn' h
    rw [h0, h0', zero_add] at h1
    refine mInner_self_eq_zero (M := M).1 (le_antisymm ?_ (mInner_self_nonneg _))
    by_contra h2
    exact absurd h1 (not_le.2 (mul_pos hF.pos (not_le.1 h2)))
  refine ⟨hz, neutral_of_pairing_nonpos l q V s hF _ hn.2 (le_of_eq ?_)⟩
  set η := tangentMap q V s l (n.2, 0) with hη
  have hηm := tangentMap_mem l q V s (n.2, 0) hn.2 M.velSpace.zero_mem
  -- the transported conormal is the rotated image of the rotated conormal
  have hpair : ∀ x : Conf ι ν × Conf ι ν, x.1 ∈ M.velSpace → x.2 ∈ M.velSpace →
      M.massInner n'.1 x.1 + M.massInner n'.2 x.2 =
        M.massInner η.1 x.2 - M.massInner η.2 x.1 := by
    intro x hx1 hx2
    obtain ⟨ξ, h1, h2, rfl⟩ := exists_tangentMap_eq hF x hx1 hx2
    have h3 := h ξ h1 h2
    have h4 := tangentMap_symplectic l q V s hF (n.2, 0) ξ
    simp only [pair, hz, mInner_zero_left, zero_add, sub_zero] at h3 h4
    rw [h3, hη, h4]
  have h1 := hpair (0, η.2) M.velSpace.zero_mem hηm.2
  have h2 := hpair (n'.2, 0) hn'.2 M.velSpace.zero_mem
  have h3 : M.massInner n'.1 n'.2 = 0 := h0'
  simp only [mInner_zero_right, zero_add, add_zero, sub_zero, zero_sub] at h1 h2
  rw [← h1, mInner_comm]
  linarith

/-! ### The velocity shift in a neutral direction -/

/-- One hit after a shift: the shifted relative motion runs along the same line, so that the relative
position at the hit is the same, and the position after the hit is shifted by a combination of the
velocity and of the transported vector. -/
theorem hit_shift (c : M.Contact) {q V w : Conf ι ν} {s κ ε a b s' : ℝ}
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0)
    (hκ : c.e.relVel w = κ • c.e.relVel V) (hε : 0 < 1 + ε * κ)
    (g : ‖c.rel (q + a • V + b • w + s' • (V + ε • w))‖ = 2 * M.radius)
    (g' : inner ℝ (c.rel (q + a • V + b • w + s' • (V + ε • w))) (c.e.relVel (V + ε • w)) < 0) :
    c.rel (q + a • V + b • w + s' • (V + ε • w)) = c.rel (q + s • V) ∧
    c.out (q + a • V + b • w + s' • (V + ε • w)) (V + ε • w) =
      c.out (q + s • V) V + ε • c.out (q + s • V) w ∧
    q + a • V + b • w + s' • (V + ε • w) = q + s • V + (a + s' - s) • c.out (q + s • V) V +
      (b + s' * ε) • c.out (q + s • V) w := by
  have hU : c.e.relVel (V + ε • w) = (1 + ε * κ) • c.e.relVel V := by
    rw [map_add, map_smul, hκ]; module
  have hrel : ∀ u : ℝ, c.rel (q + a • V + b • w + u • (V + ε • w)) =
      c.rel (q + s • V) + (a + κ * b + u * (1 + ε * κ) - s) • c.e.relVel V := by
    intro u
    rw [c.rel_add_smul, c.rel_add_smul, c.rel_add_smul, c.rel_add_smul, hU, hκ]
    module
  set u : ℝ := (s - a - κ * b) / (1 + ε * κ) with hu
  have hu' : u * (1 + ε * κ) = s - a - κ * b := div_mul_cancel₀ _ hε.ne'
  have hru : c.rel (q + a • V + b • w + u • (V + ε • w)) = c.rel (q + s • V) := by
    rw [hrel, hu', show a + κ * b + (s - a - κ * b) - s = 0 by ring, zero_smul, add_zero]
  have hsu : s' = u := by
    rw [← c.hitTime_eq g g']
    refine c.hitTime_eq (by rw [hru, h]) ?_
    rw [hru, hU, real_inner_smul_right]
    exact mul_neg_of_pos_of_neg hε h'
  rw [← hsu] at hru hu'
  refine ⟨hru, ?_, ?_⟩
  · rw [c.out_eq, c.out_eq, c.out_eq, hru, map_add, map_smul, inner_add_right,
      real_inner_smul_right]
    module
  · have h1 : a + s' - s + κ * (b + s' * ε) = 0 := by linear_combination hu'
    rw [c.out_eq, c.out_eq, hκ, real_inner_smul_right]
    have h3 : a + s' - s = -(κ * (b + s' * ε)) := by linarith
    have h4 : a = s - s' - κ * (b + s' * ε) := by linarith
    generalize hx : 2 / (2 * M.radius) ^ 2 = x
    generalize inner ℝ (c.rel (q + s • V)) (c.e.relVel V) = y
    generalize c.e.lift (c.rel (q + s • V)) = L
    rw [h3]
    generalize hB : b + s' * ε = B at *
    obtain rfl : b = B - s' * ε := by linarith
    rw [h4]
    module

/-- A small change of the velocity in a neutral direction keeps the neutral space of the word, as long
as the same contacts are followed. -/
theorem neutral_velocity_shift (l : List (M.Contact × ℝ)) : ∀ (q V w : Conf ι ν) (s : ℝ),
    Follows q V s l → w ∈ Word.neutral (wordOf q V s l) V →
    ∀ᶠ ε in 𝓝 (0 : ℝ), ∀ (a b s' : ℝ) (l' : List (M.Contact × ℝ)),
      Follows (q + a • V + b • w) (V + ε • w) s' l' → l'.map Prod.fst = l.map Prod.fst →
      Word.neutral (wordOf (q + a • V + b • w) (V + ε • w) s' l') (V + ε • w) =
        Word.neutral (wordOf q V s l) V := by
  induction l with
  | nil =>
    intro q V w s _ _
    refine Eventually.of_forall fun ε a b s' l' _ hl => ?_
    obtain rfl : l' = [] := by simpa using hl
    rfl
  | cons d l ih =>
    intro q V w s hF hw
    obtain ⟨c, t⟩ := d
    obtain ⟨_, _, h3, h4, h5⟩ := hF
    obtain ⟨⟨_, hw2⟩, hw3⟩ := hw
    obtain ⟨κ, hκ⟩ := Submodule.mem_span_singleton.1 hw2
    have hpos : ∀ᶠ ε in 𝓝 (0 : ℝ), 0 < 1 + ε * κ := by
      have hc : Continuous fun ε : ℝ => 1 + ε * κ := by fun_prop
      exact hc.continuousAt.eventually (lt_mem_nhds (by simp))
    filter_upwards [hpos, ih _ _ (c.out (q + s • V) w) _ h5 hw3] with ε hε hih
    intro a b s' l' hF' hl
    cases l' with
    | nil => simp at hl
    | cons d' l' =>
      obtain ⟨c', t'⟩ := d'
      simp only [List.map_cons, List.cons.injEq] at hl
      obtain ⟨rfl, hl⟩ := hl
      obtain ⟨_, _, g3, g4, g5⟩ := hF'
      obtain ⟨k1, k2, k3⟩ := hit_shift c' h3.1 h4 hκ.symm hε g3.1 g4
      simp only at g5
      have k4 := hih (a + s' - s) (b + s' * ε) t' l' (by rw [← k3, ← k2]; exact g5) hl
      rw [← k3, ← k2] at k4
      have hU : c'.e.relVel (V + ε • w) = (1 + ε * κ) • c'.e.relVel V := by
        rw [map_add, map_smul, ← hκ]; module
      have hspan : Submodule.span ℝ {c'.e.relVel (V + ε • w)} =
          Submodule.span ℝ {c'.e.relVel V} := by
        rw [hU]; exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hε.ne') _
      change M.velSpace ⊓ (Submodule.span ℝ {c'.e.relVel (V + ε • w)}).comap c'.e.relVel ⊓
          (Word.neutral (wordOf (q + a • V + b • w + s' • (V + ε • w))
            (c'.out (q + a • V + b • w + s' • (V + ε • w)) (V + ε • w)) t' l')
            (c'.out (q + a • V + b • w + s' • (V + ε • w)) (V + ε • w))).comap
              (c'.e.refl ((2 * M.radius)⁻¹ • c'.rel (q + a • V + b • w + s' • (V + ε • w)))) =
        M.velSpace ⊓ (Submodule.span ℝ {c'.e.relVel V}).comap c'.e.relVel ⊓
          (Word.neutral (wordOf (q + s • V) (c'.out (q + s • V) V) t l)
            (c'.out (q + s • V) V)).comap (c'.e.refl ((2 * M.radius)⁻¹ • c'.rel (q + s • V)))
      rw [k4, hspan, k1]

/-- The neutral dimension of a word does not change when the velocity is changed a little in a neutral
direction, as long as the word is followed. -/
theorem neutralDim_velocity_shift {m : ℕ} (cs : Fin m → M.Contact) {q V w : Conf ι ν} {s : ℝ}
    {l : List (M.Contact × ℝ)} (h : FollowsWord cs (q, V)) (hF : Follows q V s l)
    (hl : l.map Prod.fst = List.ofFn cs) (hw : w ∈ Word.neutral (wordOf q V s l) V) :
    ∀ᶠ ε in 𝓝 (0 : ℝ), FollowsWord cs (q, V + ε • w) →
      neutralDim cs (q, V + ε • w) = neutralDim cs (q, V) := by
  filter_upwards [neutral_velocity_shift l q V w s hF hw] with ε hε hf
  obtain ⟨_, s', l', hF', hl'⟩ := id hf
  have h1 := hε 0 0 s' l' (by simpa using hF') (hl'.trans hl.symm)
  simp only [zero_smul, add_zero] at h1
  have h2 := Phys.vneutral_pmap cs hf hF' hl'
  have h3 := Phys.vneutral_pmap cs h hF hl
  simp only at h2 h3
  unfold neutralDim
  rw [h2, h3, h1]

/-! ### Rank loci -/

/-- A wall cannot be the set of states whose neutral space for a fixed word is larger than the line of
the velocity: its conormal would be a neutral velocity variation, and changing the velocity in this
direction keeps the neutral dimension. -/
theorem rank_locus_not_wall {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hν : 1 ≤ ν)
    (hN : 2 ≤ Fintype.card ι) (hex : WallExclusion T) {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {m : ℕ} (cs : Fin m → M.Contact)
    (hcs : ∀ x ∈ W, FollowsWord cs (x.1, x.2.1))
    (hφ : ∀ x ∈ W, φ x = 0 ↔ 1 < neutralDim cs (x.1, x.2.1)) : False := by
  obtain ⟨x₀, hx, h0⟩ := hw.nonempty
  obtain ⟨_, s, l, hF, hl⟩ := id (hcs x₀ hx)
  obtain ⟨hn0, hz, hv, -, -, hd⟩ := hw.conormal x₀ hx h0
  obtain ⟨W', φ', n', hw', x', hx', h0', -, hpair⟩ := hw.transport hT hν hN hx h0 hF
  obtain ⟨-, hz', hv', -⟩ := hw'.conormal x' hx' h0'
  obtain ⟨h1, h2⟩ := neutral_of_quadQ_eq_zero hF ⟨hz, hv⟩ ⟨hz', hv'⟩ hpair
    (wall_quadQ_eq_zero hT hν hN hex hw hx h0) (wall_quadQ_eq_zero hT hν hN hex hw' hx' h0')
  -- the line of states with the velocity changed in the direction of the conormal
  set ξ : M.LState := (0, ⟨(n x₀).2, hv⟩) with hξ
  have hγ : HasDerivAt (fun ε : ℝ => x₀ + ε • ξ) ξ 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x₀
  have hγ0 : x₀ + (0 : ℝ) • ξ = x₀ := by simp
  have hW : ∀ᶠ ε in 𝓝 (0 : ℝ), x₀ + ε • ξ ∈ W :=
    hγ.continuousAt.eventually (hw.isOpen.mem_nhds (by simpa using hx))
  have hzero : (fun ε : ℝ => φ (x₀ + ε • ξ)) =ᶠ[𝓝 0] fun _ => 0 := by
    filter_upwards [hW, neutralDim_velocity_shift cs (hcs x₀ hx) hF hl h2] with ε hε hdim
    have e1 : (x₀ + ε • ξ).1 = x₀.1 := by simp [hξ]
    have e2 : (x₀ + ε • ξ).2.1 = x₀.2.1 + ε • (n x₀).2 := by simp [hξ]
    have h3 := hcs _ hε
    rw [hφ _ hε]
    rw [e1, e2] at h3 ⊢
    rw [hdim h3]
    exact (hφ x₀ hx).1 h0
  have hdiff : HasFDerivAt φ (fderiv ℝ φ x₀) (x₀ + (0 : ℝ) • ξ) := by
    rw [hγ0]
    exact ((hw.smooth.differentiableOn (by simp)).differentiableAt
      (hw.isOpen.mem_nhds hx)).hasFDerivAt
  have h3 := (hdiff.comp_hasDerivAt (0 : ℝ) hγ).unique
    ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hzero)
  rw [hd] at h3
  simp only [hξ, mInner_zero_right, zero_add] at h3
  exact hn0 (Prod.ext h1 (mInner_self_eq_zero.1 h3))

end Quad

alias wall_quadQ_eq_zero := Quad.wall_quadQ_eq_zero
alias rank_locus_not_wall := Quad.rank_locus_not_wall

end Model

end HardBallsBox
