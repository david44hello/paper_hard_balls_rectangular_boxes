-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.AvoidingLocal
public import HardBallsBox.Proofs.WallReturn
public import HardBallsBox.Proofs.TwoPoint
public import HardBallsBox.Proofs.AvoidingVolume
public import HardBallsBox.Proofs.WallTransport
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Orbits from a hypersurface visit an open set

A state of the hypersurface is moved along its orbit to a time at which it has a sufficient window,
and its speed is normalized. This map is a local diffeomorphism that carries the hypersurface to a
hypersurface whose conormals again have a negative quadratic form, so the local statement applies.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] [Nonempty ι] {ν : ℕ} {M : Model ι ν}

namespace Avog

open Rate

/-! ### Changes of the speed -/

theorem neutral_smul (w : M.Word) : ∀ (V : Conf ι ν) {k : ℝ}, k ≠ 0 →
    Word.neutral w (k • V) = Word.neutral w V := by
  induction w with
  | nil => intro V k _; rfl
  | cons a w ih =>
    intro V k hk
    rw [Word.neutral, Word.neutral, map_smul, map_smul, ih _ hk,
      Submodule.span_singleton_smul_eq (IsUnit.mk0 k hk)]

/-- A state with a larger speed follows the same contacts in shorter times. -/
theorem follows_speed (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    ∀ {k : ℝ}, 0 < k → ∃ l' : List (M.Contact × ℝ), Follows q (k • V) (k⁻¹ * s) l' ∧
      wordOf q (k • V) (k⁻¹ * s) l' = wordOf q V s l := by
  induction l with
  | nil =>
    intro q V s hF k hk
    refine ⟨[], ⟨mul_pos (inv_pos.2 hk) hF.1, fun u hu => ?_⟩, rfl⟩
    rw [smul_smul]
    refine hF.2 _ ⟨mul_pos hu.1 hk, ?_⟩
    have h1 := mul_le_mul_of_nonneg_right hu.2 hk.le
    rwa [mul_assoc, mul_comm s k, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul] at h1
  | cons a l ih =>
    intro q V s hF k hk
    obtain ⟨h1, h2, h3, h4, h5⟩ := hF
    have hq : q + (k⁻¹ * s) • k • V = q + s • V := by
      rw [smul_smul, mul_comm k⁻¹ s, mul_assoc, inv_mul_cancel₀ hk.ne', mul_one]
    obtain ⟨l', h6, h7⟩ := ih _ _ _ h5 hk
    refine ⟨(a.1, k⁻¹ * a.2) :: l', ⟨mul_pos (inv_pos.2 hk) h1, fun u hu => ?_, ?_, ?_, ?_⟩, ?_⟩
    · rw [smul_smul]
      refine h2 _ ⟨mul_pos hu.1 hk, ?_⟩
      have h8 := mul_lt_mul_of_pos_right hu.2 hk
      rwa [mul_assoc, mul_comm s k, ← mul_assoc, inv_mul_cancel₀ hk.ne', one_mul] at h8
    · rw [hq]; exact h3
    · rw [hq, map_smul, inner_smul_right]
      exact mul_neg_of_pos_of_neg hk h4
    · rw [hq, Tran.out_smul]; exact h6
    · rw [wordOf, wordOf, hq, Tran.out_smul, h7]

theorem internalFun_smul (k : ℝ) (V : Conf ι ν) : M.internalFun (k • V) = k • M.internalFun V :=
  congrArg (fun y : M.LState => (y.2 : Conf ι ν)) ((Avoi.restLin M).map_smul k ((0 : Conf ι ν), V))

theorem hasWindow_speed {q V : Conf ι ν} (h : M.HasWindow (q, V)) {k : ℝ} (hk : 0 < k) :
    M.HasWindow (q, k • V) := by
  obtain ⟨s, l, hF, hn⟩ := h
  obtain ⟨l', h1, h2⟩ := follows_speed l _ _ _ hF hk
  refine ⟨k⁻¹ * s, l', h1, ?_⟩
  simp only at hn ⊢
  rw [h2, neutral_smul _ _ hk.ne', hn, internalFun_smul,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 k hk.ne')]

/-- A state with a sufficient window moves relative to the common drift. -/
theorem speed_pos_of_window (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {x : Conf ι ν × Conf ι ν}
    (h : M.HasWindow x) : 0 < M.speed x := by
  by_contra hcon
  have h0 : M.internalFun x.2 = 0 := by
    by_contra hne
    exact hcon (Tran.massNorm_pos hne)
  have hrel : ∀ e : M.Symbol, e.relVel x.2 = 0 := by
    intro e
    obtain ⟨m, hm⟩ := Avoi.internal_add_common (M := M) x.2
    have h1 : (M.internal x.2).1 = 0 := h0
    rw [h1, zero_add] at hm
    rw [hm, Avoi.relVel_common]
  obtain ⟨s, l, hF, hn⟩ := h
  cases l with
  | nil =>
    rw [h0, Submodule.span_zero_singleton] at hn
    obtain ⟨w, hw⟩ := Avoi.exists_velocity (M := M) hν hN
    have h1 : (w : Conf ι ν) ∈ Word.neutral (wordOf x.1 x.2 s ([] : List (M.Contact × ℝ))) x.2 := w.2
    rw [hn] at h1
    exact hw (Subtype.ext ((Submodule.mem_bot ℝ).1 h1))
  | cons a l =>
    have h1 := hF.2.2.2.1
    rw [hrel, inner_zero_right] at h1
    exact lt_irrefl _ h1

/-! ### Transport of conormals -/

theorem conormal_transport (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ z w : Conf ι ν, ∃ z' w' : Conf ι ν,
      (∀ ξ, M.massInner z' (tangentMap q V s l ξ).1 + M.massInner w' (tangentMap q V s l ξ).2 =
        M.massInner z ξ.1 + M.massInner w ξ.2) ∧ M.massInner z' w' ≤ M.massInner z w := by
  induction l with
  | nil =>
    intro q V s hF z w
    obtain ⟨h1, h2⟩ := conormal_free (M := M) s z w
    refine ⟨z, w - s • z, fun ξ => h1 ξ, ?_⟩
    have h3 : M.massInner z (w - s • z) = M.massInner z w - s * M.massInner z z := h2
    rw [h3]
    have := mul_nonneg hF.1.le (mInner_self_nonneg (M := M) z)
    linarith
  | cons a l ih =>
    intro q V s hF z w
    obtain ⟨hs, -, h1, h2, h3⟩ := hF
    obtain ⟨h4, h5⟩ := conormal_free (M := M) s z w
    obtain ⟨h6, h7, -, h8⟩ := conormal_collision a.1 (q + s • V) V z (w - s • z) h1.1 h2
    obtain ⟨z', w', h9, h10⟩ := ih _ _ _ h3
      (a.1.out (q + s • V) z - a.1.theta (q + s • V) V (a.1.out (q + s • V) (w - s • z)))
      (a.1.out (q + s • V) (w - s • z))
    refine ⟨z', w', fun ξ => ?_, h10.trans ?_⟩
    · have h11 := h9 (a.1.tangent (q + s • V) V (freeMap ι ν s ξ))
      exact h11.trans ((h6 _).trans (h4 ξ))
    · have h11 := h8 (a.1.out (q + s • V) (w - s • z))
      have h12 := mul_nonneg hs.le (mInner_self_nonneg (M := M) z)
      have h13 : M.massInner (a.1.out (q + s • V) z -
          a.1.theta (q + s • V) V (a.1.out (q + s • V) (w - s • z)))
          (a.1.out (q + s • V) (w - s • z)) = M.massInner z (w - s • z) -
            M.massInner (a.1.theta (q + s • V) V (a.1.out (q + s • V) (w - s • z)))
              (a.1.out (q + s • V) (w - s • z)) := h7
      have h14 : M.massInner z (w - s • z) = M.massInner z w - s * M.massInner z z := h5
      linarith

/-! ### The state at a fixed time -/

/-- Near a state with a regular segment the states follow the same contacts, and the state at the end
is given by the smooth function, whose derivative is the tangent map. -/
theorem eventually_endFun {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) :
    ∀ᶠ y in 𝓝 x, M.UStrict y.1 ∧ ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' ∧
      totalTime s' l' = totalTime s l ∧
      endState y.1 y.2 s' l' = Twop.endFun (l.map Prod.fst) (y, totalTime s l) ∧
      HasFDerivAt (fun y => Twop.endFun (l.map Prod.fst) (y, totalTime s l))
        (LinearMap.toContinuousLinearMap (tangentMap y.1 y.2 s' l')) y := by
  obtain ⟨F, -, -, hev⟩ := follows_persist_strict hF hx
  filter_upwards [hev] with y ⟨hy, s', l', hl, hF', hT, _⟩
  refine ⟨hy, s', l', hF', hT, ?_, ?_⟩
  · rw [← Twop.endFun_eq l' _ _ _ hF', hl, hT]
  · obtain ⟨F', hd', -, hev'⟩ := follows_persist_strict hF' hy
    refine hd'.congr_of_eventuallyEq ?_
    filter_upwards [hev'] with y' ⟨_, s'', l'', hl', hF'', hT', hE'⟩
    rw [← hE', ← Twop.endFun_eq l'' _ _ _ hF'', hl', hT', hl, hT]

set_option maxHeartbeats 1000000 in
theorem avoiding_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate)
    (hin : SemialgebraicGraphs) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hmix : MixingFlow M.uliouville T)
    {W : Set (Conf ι ν × Conf ι ν)} (hW : IsOpen W) (hWi : ∀ x ∈ W, M.UStrict x.1)
    {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : ContDiffOn ℝ 1 φ W)
    (hd : ∀ x ∈ W, φ x = 0 → ∃ z w : Conf ι ν, M.massInner z w < 0 ∧
      ∀ ξ, fderiv ℝ φ x ξ = M.massInner z ξ.1 + M.massInner w ξ.2)
    {O : Set (Conf ι ν)} (hO : IsOpen O) (hinv : M.LatticeInvariant O)
    (hne : ∃ q ∈ O, M.UStrict q) {Θ : Set ℝ} (hΘ : ∀ a, ∃ u ∈ Θ, a < u) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x ∈ W | φ x = 0 ∧ ∃ q v, M.OrbitOf (Ici 0) q v x ∧
        (∃ b > (0 : ℝ), M.IsFree q b ∧ M.HasWindow (q b, v b)) ∧
        ∃ a : ℝ, ∀ u ∈ Θ, a < u → q u ∉ O} = 0 := by
  have hν1 : 1 ≤ ν := by omega
  set Bad : Set (Conf ι ν × Conf ι ν) := {x ∈ W | φ x = 0 ∧ ∃ q v, M.OrbitOf (Ici 0) q v x ∧
    (∃ b > (0 : ℝ), M.IsFree q b ∧ M.HasWindow (q b, v b)) ∧
      ∃ a : ℝ, ∀ u ∈ Θ, a < u → q u ∉ O} with hBad
  refine measure_null_of_locally_null _ fun x₁ hx₁ => ?_
  obtain ⟨hx₁W, hx₁0, q₁, v₁, ⟨hreg₁, hq₁⟩, ⟨b, hb, hfree, hwin⟩, -⟩ := hx₁
  have hx₁s := hWi x₁ hx₁W
  have hq₁s : M.UStrict (q₁ 0) := by rw [← hq₁] at hx₁s; exact hx₁s
  obtain ⟨s, l, -, hF, hsT, hend, -⟩ := exists_follows_of_regular hb
    (fun τ hτ => hreg₁ τ hτ.1 : M.IsURegularTrajectoryOn (Icc 0 b) q₁ v₁)
    ((ustrict_iff _).1 hq₁s).2 hfree
  have hF₁ : Follows x₁.1 x₁.2 s l := by rw [← hq₁]; exact hF
  have hend₁ : endState x₁.1 x₁.2 s l = (q₁ b, v₁ b) := by rw [← hq₁]; exact hend
  -- the normalization of the speed
  set c : ℝ := M.speed (q₁ b, v₁ b) with hc
  have hc0 : 0 < c := speed_pos_of_window hν1 hN hwin
  have hci : 0 < c⁻¹ := inv_pos.2 hc0
  let Sc : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) :=
    (ContinuousLinearMap.fst ℝ _ _).prod (c⁻¹ • ContinuousLinearMap.snd ℝ _ _)
  have hSc : ∀ y, Sc y = (y.1, c⁻¹ • y.2) := fun y => rfl
  have hScinj : Function.Injective Sc := by
    intro y y' h
    rw [hSc, hSc, Prod.mk.injEq] at h
    exact Prod.ext h.1 (smul_right_injective _ hci.ne' h.2)
  set E : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν :=
    fun y => Twop.endFun (l.map Prod.fst) (y, totalTime s l) with hEdef
  set G : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν := fun y => Sc (E y) with hG
  have hEs : ContDiffAt ℝ 2 E x₁ :=
    ContDiffAt.comp x₁ (g := Twop.endFun (l.map Prod.fst))
      (f := fun y : Conf ι ν × Conf ι ν => (y, totalTime s l))
      (Twop.contDiffAt_endFun l _ _ _ hF₁ _) (contDiffAt_id.prodMk contDiffAt_const)
  have hGs : ContDiffAt ℝ 2 G x₁ := Sc.contDiff.contDiffAt.comp x₁ hEs
  have hev := eventually_endFun hx₁s hF₁
  -- the derivative is invertible
  obtain ⟨-, s₁, l₁, hF₁', hT₁, hE₁, hD₁⟩ := hev.self_of_nhds
  obtain ⟨rfl, rfl⟩ := hF₁'.stab_unique _ _ _ _ _ _ hF₁ hT₁
  have hinj : Function.Injective
      ((Sc.comp (LinearMap.toContinuousLinearMap (tangentMap x₁.1 x₁.2 s₁ l₁)) :
        (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) :
          (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)) :=
    hScinj.comp (tangentMap_injective hF₁)
  let e' : (Conf ι ν × Conf ι ν) ≃L[ℝ] (Conf ι ν × Conf ι ν) :=
    (LinearEquiv.ofInjectiveEndo _ hinj).toContinuousLinearEquiv
  have he' : (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) =
      Sc.comp (LinearMap.toContinuousLinearMap (tangentMap x₁.1 x₁.2 s₁ l₁)) := by
    refine ContinuousLinearMap.ext fun y => ?_
    rfl
  have hGd : HasFDerivAt G (e' : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)) x₁ := by
    rw [he']
    exact Sc.hasFDerivAt.comp x₁ hD₁
  let e := hGs.toOpenPartialHomeomorph G hGd two_ne_zero
  have heG : ∀ y, e y = G y := fun y => rfl
  have hx₁e : x₁ ∈ e.source := hGs.mem_toOpenPartialHomeomorph_source hGd two_ne_zero
  have hsymm : ContDiffAt ℝ 2 e.symm (G x₁) := hGs.to_localInverse hGd two_ne_zero
  set x₀ := G x₁ with hx₀
  have hx₀eq : x₀ = (q₁ b, c⁻¹ • v₁ b) := by
    have h1 : E x₁ = (q₁ b, v₁ b) := hE₁.symm.trans hend₁
    rw [hx₀, hG]
    simp only
    rw [h1, hSc]
  have hex₀ : e.symm x₀ = x₁ := e.left_inv hx₁e
  -- a neighbourhood of the new state
  set Good : Set (Conf ι ν × Conf ι ν) := {y | M.UStrict y.1 ∧ ∃ (s' : ℝ)
    (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' ∧ totalTime s' l' = totalTime s₁ l₁ ∧
      endState y.1 y.2 s' l' = E y ∧
      HasFDerivAt E (LinearMap.toContinuousLinearMap (tangentMap y.1 y.2 s' l')) y} with hGood
  have hGoodn : Good ∈ 𝓝 x₁ := hev
  have hxt : x₀ ∈ e.target := e.map_source hx₁e
  have hnear : ∀ᶠ y in 𝓝 x₀, y ∈ e.target ∧ e.symm y ∈ W ∧ e.symm y ∈ Good ∧
      ContDiffAt ℝ 2 e.symm y := by
    have h1 : Tendsto e.symm (𝓝 x₀) (𝓝 x₁) := by
      have := hsymm.continuousAt.tendsto
      rwa [hex₀] at this
    exact (show ∀ᶠ y in 𝓝 x₀, y ∈ e.target from e.open_target.mem_nhds hxt).and
      ((show ∀ᶠ y in 𝓝 x₀, e.symm y ∈ W from h1.eventually (hW.mem_nhds hx₁W)).and
        ((show ∀ᶠ y in 𝓝 x₀, e.symm y ∈ Good from h1.eventually hGoodn).and
          (hsymm.eventually (by decide))))
  obtain ⟨W', hW'sub, hW', hx₀W'⟩ := mem_nhds_iff.1 hnear
  have hφ' : ContDiffOn ℝ 1 (fun y => φ (e.symm y)) W' := fun y hy =>
    (ContDiffAt.comp y (hφ.contDiffAt (hW.mem_nhds (hW'sub hy).2.1))
      ((hW'sub hy).2.2.2.of_le one_le_two)).contDiffWithinAt
  have hd' : ∀ y ∈ W', φ (e.symm y) = 0 → ∃ z w : Conf ι ν, M.massInner z w < 0 ∧
      ∀ ξ, fderiv ℝ (fun y => φ (e.symm y)) y ξ = M.massInner z ξ.1 + M.massInner w ξ.2 := by
    intro y hy hy0
    obtain ⟨hyt, hyW, ⟨-, s', l', hF', hT', -, hD'⟩, hys⟩ := hW'sub hy
    obtain ⟨z, w, hzw, hzd⟩ := hd _ hyW hy0
    obtain ⟨z', w', h1, h2⟩ := conormal_transport l' _ _ _ hF' z w
    refine ⟨z', c • w', ?_, fun ξ => ?_⟩
    · rw [mInner_smul_right]
      exact mul_neg_of_pos_of_neg hc0 (h2.trans_lt hzw)
    · have hsd := (hys.differentiableAt two_ne_zero).hasFDerivAt
      have h3 : HasFDerivAt (fun y => φ (e.symm y)) _ y :=
        ((hφ.contDiffAt (hW.mem_nhds hyW)).differentiableAt one_ne_zero).hasFDerivAt.comp y hsd
      rw [h3.fderiv]
      set η := fderiv ℝ e.symm y ξ with hη
      change fderiv ℝ φ (e.symm y) η = _
      rw [hzd]
      -- the inverse of the derivative
      have h4 : HasFDerivAt (fun y => G (e.symm y)) _ y := (Sc.hasFDerivAt.comp _ hD').comp y hsd
      have h5 : (fun y => G (e.symm y)) =ᶠ[𝓝 y] id := by
        filter_upwards [e.open_target.mem_nhds hyt] with y' hy'
        exact e.right_inv hy'
      have h6 := h4.unique ((hasFDerivAt_id y).congr_of_eventuallyEq h5)
      have h7 : Sc (tangentMap (e.symm y).1 (e.symm y).2 s' l' η) = ξ :=
        congrArg (fun L : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) => L ξ) h6
      rw [← h1 η, ← h7, hSc]
      simp only
      rw [mInner_smul_left, mInner_smul_right, ← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul]
  -- the local statement at the new state
  have hx₀s : M.UStrict x₀.1 := by
    rw [hx₀eq]
    have := hF₁.stab_strict_end
    rwa [hend₁] at this
  have hx₀E : M.speed x₀ = 1 := by
    rw [hx₀eq]
    unfold speed
    simp only
    rw [internalFun_smul, Tran.massNorm_smul hci]
    exact inv_mul_cancel₀ hc0.ne'
  have hx₀w : M.HasWindow x₀ := by
    rw [hx₀eq]
    exact hasWindow_speed hwin hci
  have hΘ' : ∀ a, ∃ u ∈ {t : ℝ | ∃ u ∈ Θ, t = c * (u - b)}, a < u := by
    intro a
    obtain ⟨u, hu, hau⟩ := hΘ (c⁻¹ * a + b)
    refine ⟨c * (u - b), ⟨u, hu, rfl⟩, ?_⟩
    have h1 : c⁻¹ * a < u - b := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 hc0
    rwa [← mul_assoc, mul_inv_cancel₀ hc0.ne', one_mul] at h2
  obtain ⟨ρ, hρ, hnull⟩ := avoiding_null_local hν hN hM hin hε₀ hcoll hT hmix hx₀s hx₀E hx₀w hW'
    hx₀W' hφ' (by rw [hex₀]; exact hx₁0) hd' hO hinv hne hΘ'
  obtain ⟨K, t, ht, hlip⟩ := (hsymm.of_le one_le_two).exists_lipschitzOnWith
  -- the bad states near `x₁` are images of the bad states near `x₀`
  have hGc : ContinuousAt G x₁ := hGs.continuousAt
  have hU : ∀ᶠ x in 𝓝 x₁, x ∈ Good ∧ x ∈ e.source ∧ G x ∈ t ∧ G x ∈ Metric.ball x₀ ρ :=
    (show ∀ᶠ x in 𝓝 x₁, x ∈ Good from hGoodn).and
      ((show ∀ᶠ x in 𝓝 x₁, x ∈ e.source from e.open_source.mem_nhds hx₁e).and
        ((hGc.eventually ht).and (hGc.eventually (Metric.ball_mem_nhds _ hρ))))
  refine ⟨Bad ∩ {x | x ∈ Good ∧ x ∈ e.source ∧ G x ∈ t ∧ G x ∈ Metric.ball x₀ ρ},
    inter_mem_nhdsWithin Bad hU, ?_⟩
  set Bad' : Set (Conf ι ν × Conf ι ν) := {x ∈ Metric.ball x₀ ρ | φ (e.symm x) = 0 ∧ ∃ q v,
    M.OrbitOf (Ici 0) q v x ∧ ∃ a : ℝ, ∀ u ∈ {t : ℝ | ∃ u ∈ Θ, t = c * (u - b)}, a < u → q u ∉ O}
    with hBad'
  have hsub : Bad ∩ {x | x ∈ Good ∧ x ∈ e.source ∧ G x ∈ t ∧ G x ∈ Metric.ball x₀ ρ} ⊆
      e.symm '' (Bad' ∩ t) := by
    rintro x ⟨⟨hxW, hx0, q, v, ⟨hreg, hq⟩, -, a, ha⟩, ⟨hxs, s', l', hF', hT', hE', -⟩, hxe, hxt', hxρ⟩
    have hinv' : e.symm (G x) = x := e.left_inv hxe
    refine ⟨G x, ⟨⟨hxρ, by rw [hinv']; exact hx0, fun u => q (c⁻¹ * u + b),
      fun u => c⁻¹ • v (c⁻¹ * u + b), ⟨?_, ?_⟩, c * (a - b), ?_⟩, hxt'⟩, hinv'⟩
    · rw [regularOn_iff]
      intro u hu
      refine Tran.regularAt_affine hci ((regularOn_iff _ _ _).1 hreg _ ?_)
      have h1 : 0 ≤ c⁻¹ * u := mul_nonneg hci.le hu
      exact (by linarith : (0 : ℝ) ≤ c⁻¹ * u + b)
    · -- the state at the time `b`
      have hTb : totalTime s' l' = b := hT'.trans hsT
      have h1 : endState x.1 x.2 s' l' = (q b, v b) := by
        have h2 : Follows (q 0) (v 0) s' l' := by rw [← hq] at hF'; exact hF'
        have h3 := h2.stab_endState_eq (fun τ hτ => hreg τ hτ.1) (by rw [← hq] at hxs; exact hxs)
        rw [hTb] at h3
        rw [← hq]
        exact h3
      simp only [mul_zero, zero_add]
      rw [hG]
      simp only
      rw [← hE', h1, hSc]
    · rintro _ ⟨u, hu, rfl⟩ hau
      have h1 : a < u := by
        have := lt_of_mul_lt_mul_left hau hc0.le
        linarith
      have h2 : c⁻¹ * (c * (u - b)) + b = u := by
        rw [← mul_assoc, inv_mul_cancel₀ hc0.ne', one_mul, sub_add_cancel]
      simp only
      rw [h2]
      exact ha u hu h1
  refine measure_mono_null hsub ?_
  have hdim : (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
    have h1 : 0 < Module.finrank ℝ (Conf ι ν × Conf ι ν) := by
      have : Nontrivial (Conf ι ν × Conf ι ν) := by
        obtain ⟨w, hw⟩ := Avoi.exists_velocity (M := M) hν1 hN
        exact ⟨(0, w.1), 0, fun h => hw (Subtype.ext (congrArg Prod.snd h))⟩
      exact Module.finrank_pos
    have h2 : (1 : ℝ) ≤ Module.finrank ℝ (Conf ι ν × Conf ι ν) := by exact_mod_cast h1
    linarith
  have h1 := (hlip.mono (inter_subset_right (s := Bad'))).hausdorffMeasure_image_le hdim
  rw [measure_mono_null inter_subset_left hnull, mul_zero] at h1
  exact nonpos_iff_eq_zero.1 h1

end Avog

alias avoiding_null := Avog.avoiding_null

end Model

end HardBallsBox
