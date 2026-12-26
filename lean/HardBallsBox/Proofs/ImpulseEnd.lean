-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.VirtualSpace
public import HardBallsBox.Proofs.VirtualKernel
public import HardBallsBox.Proofs.PhysicalChart
public import HardBallsBox.Proofs.SingularChart
public import HardBallsBox.Proofs.EndpointLift
public import HardBallsBox.Proofs.ConstantRank
public import HardBallsBox.Proofs.Impulses
public import HardBallsBox.Proofs.Mass
public import HardBallsBox.Proofs.Neutral
public import HardBallsBox.Proofs.Conormal

/-!
# The end of the proof of the non-coincidence proposition

A retained prefix that decides the test on the singular hypersurface leads to a contradiction. The
differential of the test, expressed at the endpoint pair of the prefix, gives by dual substitution
the adjoint impulses. Translations along neutral vectors keep the test, hence the impulses are
constant, and the variation with these impulses is tangent to a fibre of the pair of the last
velocity and the last neutral space. The test is constant on this fibre, but the positivity of the
impulses gives a nonzero derivative.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology Module
open scoped BigOperators

namespace Model

namespace Impend

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {n : ℕ}

/-! ### Linear algebra in the mass metric -/

/-- Backward substitution has a solution. -/
theorem impend_exists_back {V : Type*} [AddCommGroup V] [Module ℝ V] {h : ℕ}
    (Θ : Fin h → V →ₗ[ℝ] V) (b : V) (T : Fin h → ℝ) :
    ∃ j : Fin h → V, ∀ i, j i = Θ i (b + ∑ r ∈ Finset.Ioi i, (T r - T i) • j r) := by
  classical
  have key : ∀ k : ℕ, ∃ j : Fin h → V, ∀ i : Fin h, h ≤ (i : ℕ) + k →
      j i = Θ i (b + ∑ r ∈ Finset.Ioi i, (T r - T i) • j r) := by
    intro k
    induction k with
    | zero => exact ⟨0, fun i hi => absurd i.2 (by omega)⟩
    | succ k ih =>
      obtain ⟨j, hj⟩ := ih
      refine ⟨fun i => if h ≤ (i : ℕ) + k then j i else
        Θ i (b + ∑ r ∈ Finset.Ioi i, (T r - T i) • j r), fun i hi => ?_⟩
      have h1 : ∑ r ∈ Finset.Ioi i, (T r - T i) • (if h ≤ (r : ℕ) + k then j r else
          Θ r (b + ∑ r' ∈ Finset.Ioi r, (T r' - T r) • j r')) =
          ∑ r ∈ Finset.Ioi i, (T r - T i) • j r := by
        refine Finset.sum_congr rfl fun r hr => ?_
        have h2 : (i : ℕ) < r := Fin.lt_def.1 (Finset.mem_Ioi.1 hr)
        rw [ite_eq_left (by omega)]
      beta_reduce
      rw [h1]
      split_ifs with h3
      · exact hj i h3
      · rfl
  obtain ⟨j, hj⟩ := key h
  exact ⟨j, fun i => hj i (by omega)⟩

/-- Dual substitution: the impulses `η_i` of a variation pair with `b` as the variation pairs with
the adjoint impulses. -/
theorem impend_dual {h : ℕ} {Θ : Fin h → Conf ι ν →ₗ[ℝ] Conf ι ν}
    (hsymm : ∀ i p u, M.massInner (Θ i p) u = M.massInner p (Θ i u)) {b p v : Conf ι ν}
    {T : Fin h → ℝ} {η j : Fin h → Conf ι ν}
    (hη : ∀ i, η i = Θ i (p + T i • v + ∑ r ∈ Finset.Iio i, (T i - T r) • η r))
    (hj : ∀ i, j i = Θ i (b + ∑ r ∈ Finset.Ioi i, (T r - T i) • j r)) :
    M.massInner b (∑ i, η i) =
      M.massInner (∑ i, j i) p + M.massInner (∑ i, T i • j i) v := by
  set B := M.massForm with hB
  have h1 : ∀ i, B (j i) p + T i * B (j i) v + ∑ r ∈ Finset.Iio i, (T i - T r) * B (j i) (η r) =
      B b (η i) + ∑ r ∈ Finset.Ioi i, (T r - T i) * B (j r) (η i) := by
    intro i
    have h2 : B (j i) (p + T i • v + ∑ r ∈ Finset.Iio i, (T i - T r) • η r) =
        B (b + ∑ r ∈ Finset.Ioi i, (T r - T i) • j r) (η i) := by
      conv_lhs => rw [hj i]
      conv_rhs => rw [hη i]
      simp only [hB, massForm_apply]
      exact hsymm i _ _
    simpa only [map_add, map_smul, map_sum, LinearMap.add_apply, LinearMap.smul_apply,
      LinearMap.sum_apply, smul_eq_mul] using h2
  have h3 : ∑ i, ∑ r ∈ Finset.Iio i, (T i - T r) * B (j i) (η r) =
      ∑ i, ∑ r ∈ Finset.Ioi i, (T r - T i) * B (j r) (η i) := by
    refine Finset.sum_comm' fun x y => ?_
    simp
  have h4 := Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => h1 i
  simp only [Finset.sum_add_distrib, h3] at h4
  have h5 := add_right_cancel h4
  simp only [← massForm_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  exact h5.symm

theorem impend_massIso_inner (u w : Conf ι ν) :
    inner ℝ (M.massIso u) (M.massIso w) = M.massInner u w := by
  rw [PiLp.inner_apply, massInner]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h1 : ∀ x : Conf ι ν, M.massIso x i = √(M.mass i) • x i := fun x => rfl
  rw [h1, h1, real_inner_smul_left, real_inner_smul_right, ← mul_assoc,
    Real.mul_self_sqrt (M.mass_pos i).le]

theorem impend_massProj_inj {B B' : Submodule ℝ (Conf ι ν)} (h : M.massProj B = M.massProj B') :
    B = B' := by
  have h1 : (B.map M.massIso.toLinearEquiv.toLinearMap).starProjection =
      (B'.map M.massIso.toLinearEquiv.toLinearMap).starProjection := by
    ext1 x
    have h2 := congrArg (fun P : Conf ι ν →L[ℝ] Conf ι ν => M.massIso (P (M.massIso.symm x))) h
    simpa [massProj] using h2
  exact Submodule.map_injective_of_injective M.massIso.toLinearEquiv.injective
    (Submodule.starProjection_inj.1 h1)

/-- Every linear functional is the mass inner product with a vector. -/
theorem impend_exists_riesz (M : Model ι ν) (L : Conf ι ν →ₗ[ℝ] ℝ) :
    ∃ a, ∀ u, L u = M.massInner a u := by
  have hinj : Function.Injective M.massForm := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro m hm
    refine mInner_self_eq_zero (M := M).1 ?_
    rw [← massForm_apply, hm]; rfl
  have hsurj : Function.Surjective M.massForm :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq (K := ℝ) (V := Conf ι ν)).symm).1 hinj
  obtain ⟨a, ha⟩ := hsurj L
  exact ⟨a, fun u => by rw [← ha, massForm_apply]⟩

/-- The constancy of the impulses, in the mass metric. -/
theorem impend_constant {G : Type*} [NormedAddCommGroup G] [InnerProductSpace ℝ G] {h : ℕ}
    (Θ : Fin h → Conf ι ν →ₗ[ℝ] Conf ι ν)
    (hsymm : ∀ i p u, M.massInner (Θ i p) u = M.massInner p (Θ i u))
    (hpos : ∀ i p, 0 ≤ M.massInner (Θ i p) p) {a b : Conf ι ν} {t c : Fin h → ℝ}
    (ht : StrictMono t) {j : ℝ → Fin h → Conf ι ν} {τ : ℝ → ℝ}
    (hj : ∀ᶠ s in 𝓝 (0 : ℝ), ∀ i, j s i = Θ i (b + ∑ r ∈ Finset.Ioi i,
      ((t r - s * c r) - (t i - s * c i)) • j s r))
    (hne : ∀ᶠ s in 𝓝 (0 : ℝ), ∑ i, j s i ≠ 0)
    (hD : ∀ᶠ s in 𝓝 (0 : ℝ), a + b + ∑ i, (t i - s * c i) • j s i = τ s • ∑ i, j s i)
    (hτ : ∀ i, τ 0 < t i) {y₀ y₁ u : G} (hu : u ≠ 0) {ρ : ℝ}
    (hq : ∀ᶠ s in 𝓝 (0 : ℝ), ‖y₀ + s • y₁ + τ s • u‖ ^ 2 = ρ) (i : Fin h) :
    Θ i (∑ r ∈ Finset.Ioi i, (c r - c i) • j 0 r) = 0 := by
  set U := M.massIso with hU
  have h1 := (impulses_constant (H := PiLp 2 (fun _ : ι => EuclideanSpace ℝ (Fin ν)))
    (fun i => U.toLinearEquiv.toLinearMap ∘ₗ Θ i ∘ₗ U.symm.toLinearEquiv.toLinearMap)
    (fun i x y => ?_) (fun i x => ?_) (a := U a) (b := U b) ht (c := c)
    (j := fun s i => U (j s i)) (τ := τ) ?_ ?_ ?_ hτ hu hq).2 i
  · have h2 : U (Θ i (∑ r ∈ Finset.Ioi i, (c r - c i) • j 0 r)) = 0 := by
      rw [← h1]
      change _ = U (Θ i (U.symm _))
      congr 2
      rw [ContinuousLinearEquiv.eq_symm_apply]
      simp only [map_sum, map_smul]
    exact (map_eq_zero_iff U U.injective).1 h2
  · obtain ⟨x, rfl⟩ := U.surjective x
    obtain ⟨y, rfl⟩ := U.surjective y
    simpa [hU, impend_massIso_inner] using hsymm i x y
  · obtain ⟨x, rfl⟩ := U.surjective x
    simpa [hU, impend_massIso_inner] using hpos i x
  · filter_upwards [hj] with s hs i
    change U (j s i) = U (Θ i (U.symm _))
    rw [hs i]
    congr 2
    rw [ContinuousLinearEquiv.eq_symm_apply]
    simp only [map_sum, map_smul, map_add]
  · filter_upwards [hne] with s hs h0
    rw [← map_sum] at h0
    exact hs ((map_eq_zero_iff U U.injective).1 h0)
  · filter_upwards [hD] with s hs
    have := congrArg U hs
    simpa [map_add, map_sum, map_smul] using this

/-- The positivity of the impulses, in the mass metric. -/
theorem impend_positive {h : ℕ} (Θ : Fin h → Conf ι ν →ₗ[ℝ] Conf ι ν)
    (hpos : ∀ i p, 0 ≤ M.massInner (Θ i p) p) {a b : Conf ι ν} {t : Fin h → ℝ}
    (ht : StrictMono t) {j : Fin h → Conf ι ν} {τ : ℝ}
    (hj : ∀ i, j i = Θ i (b + ∑ r ∈ Finset.Ioi i, (t r - t i) • j r))
    (hne : ∑ i, j i ≠ 0) (hD : a + b + ∑ i, t i • j i = τ • ∑ i, j i) (hτ : ∀ i, τ < t i) :
    M.massInner a (∑ i, j i) < 0 := by
  set U := M.massIso with hU
  have h1 := impulses_positive (H := PiLp 2 (fun _ : ι => EuclideanSpace ℝ (Fin ν)))
    (fun i => U.toLinearEquiv.toLinearMap ∘ₗ Θ i ∘ₗ U.symm.toLinearEquiv.toLinearMap)
    (fun i x => ?_) (a := U a) (b := U b) ht (j := fun i => U (j i)) (τ := τ) (fun i => ?_)
    (fun h0 => ?_) ?_ hτ
  · rwa [← map_sum, hU, impend_massIso_inner] at h1
  · obtain ⟨x, rfl⟩ := U.surjective x
    simpa [hU, impend_massIso_inner] using hpos i x
  · change U (j i) = U (Θ i (U.symm _))
    conv_lhs => rw [hj i]
    congr 2
    rw [ContinuousLinearEquiv.eq_symm_apply]
    simp only [map_sum, map_smul, map_add]
  · rw [← map_sum] at h0
    exact hne ((map_eq_zero_iff U U.injective).1 h0)
  · have := congrArg U hD
    simpa [map_add, map_sum, map_smul] using this

/-! ### Sums over the first hits -/

theorem impend_sum_lt {V : Type*} [AddCommMonoid V] {h : ℕ} (hn : h ≤ n) (f : Fin n → V) :
    ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < h), f r =
      ∑ r : Fin h, f (Fin.castLE hn r) := by
  symm
  refine Finset.sum_bij (fun r _ => Fin.castLE hn r) (fun r _ => by simp)
    (fun r _ r' _ h => Fin.castLE_injective hn h) (fun r hr => ?_) fun _ _ => rfl
  exact ⟨⟨r, (Finset.mem_filter.1 hr).2⟩, Finset.mem_univ _, rfl⟩

theorem impend_sum_Iio {V : Type*} [AddCommMonoid V] {h : ℕ} (hn : h ≤ n) (f : Fin n → V)
    (i : Fin h) :
    ∑ r ∈ Finset.Iio (Fin.castLE hn i), f r = ∑ r ∈ Finset.Iio i, f (Fin.castLE hn r) := by
  symm
  refine Finset.sum_bij (fun r _ => Fin.castLE hn r) (fun r hr => ?_)
    (fun r _ r' _ h => Fin.castLE_injective hn h) (fun r hr => ?_) fun _ _ => rfl
  · exact Finset.mem_Iio.2 (show (r : ℕ) < i from Fin.lt_def.1 (Finset.mem_Iio.1 hr))
  · have h1 : (r : ℕ) < i := Fin.lt_def.1 (Finset.mem_Iio.1 hr)
    exact ⟨⟨r, by omega⟩, Finset.mem_Iio.2 (show (r : ℕ) < i from h1), rfl⟩

theorem impend_sum_Ioi {V : Type*} [AddCommMonoid V] {h : ℕ} (hn : h ≤ n) (f : Fin n → V)
    (i : Fin h) :
    ∑ r with Fin.castLE hn i < r ∧ (r : ℕ) < h, f r =
      ∑ r ∈ Finset.Ioi i, f (Fin.castLE hn r) := by
  symm
  refine Finset.sum_bij (fun r _ => Fin.castLE hn r) (fun r hr => ?_)
    (fun r _ r' _ h => Fin.castLE_injective hn h) (fun r hr => ?_) fun _ _ => rfl
  · have h1 : (i : ℕ) < r := Fin.lt_def.1 (Finset.mem_Ioi.1 hr)
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, (show (i : ℕ) < r from h1), r.2⟩
  · obtain ⟨-, h1, h2⟩ := Finset.mem_filter.1 hr
    have h3 : (i : ℕ) < r := h1
    exact ⟨⟨r, h2⟩, Finset.mem_Ioi.2 (show (i : ℕ) < r from h3), rfl⟩

/-! ### Dependence on the first directions -/

section Virtual

variable (es : Fin n → M.Symbol)

theorem impend_vframe_congr {ω ω' : Fin n → EuclideanSpace ℝ (Fin ν)} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → ω i = ω' i) : vframe es ω k = vframe es ω' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := ih fun i hi => h i (by omega)
    simp only [vframe, h1]
    split_ifs with hk
    · rw [h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · rfl

theorem impend_vframeInv_congr {ω ω' : Fin n → EuclideanSpace ℝ (Fin ν)} {k : ℕ}
    (h : ∀ i : Fin n, (i : ℕ) < k → ω i = ω' i) : vframeInv es ω k = vframeInv es ω' k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h1 := ih fun i hi => h i (by omega)
    simp only [vframeInv, h1]
    split_ifs with hk
    · rw [h ⟨k, hk⟩ (Nat.lt_succ_self k)]
    · rfl

theorem impend_vtheta_congr {z z' : VPoint ι ν n} (h0 : z.1 = z'.1) {i : Fin n}
    (h : ∀ r : Fin n, r ≤ i → z.2 r = z'.2 r) : vtheta es z i = vtheta es z' i := by
  have h1 : vframe es z.2 i = vframe es z'.2 i :=
    impend_vframe_congr es fun r hr => h r (Fin.le_def.2 hr.le)
  have h2 : vframeInv es z.2 (i + 1) = vframeInv es z'.2 (i + 1) :=
    impend_vframeInv_congr es fun r hr => h r (Fin.le_def.2 (Nat.lt_succ_iff.1 hr))
  simp only [vtheta, vvel, h0, h1, h2, h i le_rfl]

theorem impend_vframe_injective (ω : Fin n → EuclideanSpace ℝ (Fin ν)) (k : ℕ) :
    Function.Injective (vframe es ω k) := by
  induction k with
  | zero => exact fun _ _ h => h
  | succ k ih =>
    simp only [vframe]
    split_ifs with hk
    · refine Function.Injective.comp (g := (es ⟨k, hk⟩).refl _) ?_ ih
      by_cases h0 : ω ⟨k, hk⟩ = 0
      · intro u w h
        simpa [h0, refl_apply] using h
      · have h1 : ‖‖ω ⟨k, hk⟩‖⁻¹ • ω ⟨k, hk⟩‖ = 1 := by
          rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 h0)]
        exact Function.LeftInverse.injective (refl_refl (es ⟨k, hk⟩) h1)
    · exact ih

/-- The test with frozen later directions depends only on the pair `(V_h, N_h)`. -/
theorem impend_test_congr {h : ℕ} (ω₀ : Fin n → EuclideanSpace ℝ (Fin ν)) {z z' : VPoint ι ν n}
    (hv : vvel es z h = vvel es z' h) (hN : vneutralEnd es z h = vneutralEnd es z' h) {m : ℕ}
    (hm : h ≤ m) :
    finrank ℝ (vneutral es (vsplice h ω₀ z) m) = finrank ℝ (vneutral es (vsplice h ω₀ z') m) := by
  have hdir : ∀ (z : VPoint ι ν n) (i : Fin n), (i : ℕ) < h → (vsplice h ω₀ z).2 i = z.2 i :=
    fun z i hi => ite_eq_left hi
  have h1 : ∀ z : VPoint ι ν n, vframe es (vsplice h ω₀ z).2 h = vframe es z.2 h := fun z =>
    impend_vframe_congr es (hdir z)
  have h2 : ∀ z : VPoint ι ν n, vvel es (vsplice h ω₀ z) h = vvel es z h := fun z => by
    simp only [vvel, h1]; rfl
  have h3 : ∀ z : VPoint ι ν n, vneutralEnd es (vsplice h ω₀ z) h = vneutralEnd es z h :=
    fun z => by
      simp only [vneutralEnd, h1]
      rw [(vneutral_congr es (z := vsplice h ω₀ z) (z' := z) (k := h) rfl
        fun i hi => hdir z i (by omega)).1]
  have h4 := (suffix_congr es (z := vsplice h ω₀ z) (z' := vsplice h ω₀ z') (k := h)
    (by rw [h2, h2, hv]) (by rw [h3, h3, hN]) (fun i hi => by
      change (if (i : ℕ) < h then _ else _) = (if (i : ℕ) < h then _ else _)
      rw [ite_eq_right (not_lt.2 hi), ite_eq_right (not_lt.2 hi)]) m hm).2
  have h5 : ∀ z : VPoint ι ν n, finrank ℝ (vneutralEnd es z m) = finrank ℝ (vneutral es z m) :=
    fun z => (Submodule.equivMapOfInjective _ (impend_vframe_injective es z.2 m) _).finrank_eq.symm
  rw [← h5, ← h5, h4]

end Virtual

/-! ### The physical chart -/

section Physical

variable (cs : Fin n → M.Contact)

theorem impend_contDiffAt_vend {N : WithTop ℕ∞} (es : Fin n → M.Symbol) {z : VPoint ι ν n} {k : ℕ}
    (h : VGood es z k) : ContDiffAt ℝ N (fun z : VPoint ι ν n => vend es z k) z :=
  contDiffAt_fst.prodMk (contDiffAt_vvel es fun i hi => (h i hi).1)

theorem impend_good {x : Conf ι ν × Conf ι ν} (h : FollowsWord cs x) (k : ℕ) :
    VGood (fun i => (cs i).e) (pmap cs x) k := fun i _ => (pmap_props cs h).2.1 i i.2

/-- The physical endpoint map has constant rank where the neutral dimension is constant. -/
theorem impend_rank {x₂ : Conf ι ν × Conf ι ν} (hx₂ : FollowsWord cs x₂) {h : ℕ} (hh : h ≤ n)
    (hd : ∀ᶠ x in 𝓝 x₂, finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) h) =
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₂) h)) :
    ∀ᶠ x in 𝓝 x₂,
      finrank ℝ (LinearMap.range (fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x).toLinearMap) =
      finrank ℝ (LinearMap.range (fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x₂).toLinearMap) := by
  filter_upwards [hd, (isOpen_followsWord cs).mem_nhds hx₂] with x h1 h2
  rw [range_vend_pmap cs h2 hh, range_vend_pmap cs hx₂ hh]
  have h3 := finrank_range_vend (fun i => (cs i).e) (impend_good cs h2 h)
  have h4 := finrank_range_vend (fun i => (cs i).e) (impend_good cs hx₂ h)
  omega

/-- The test as a smooth function `f` of the endpoint pair. On the virtual space its zero set is the
exceptional set, and on the physical chart its derivative is a nonzero multiple of the derivative
of `φ` at all nearby zeros. -/
theorem impend_local {x₂ : Conf ι ν × Conf ι ν} (hx₂ : FollowsWord cs x₂) {h m : ℕ}
    (hhm : h ≤ m) (hm : m < n) {φ : Conf ι ν × Conf ι ν → ℝ}
    (hφ : AnalyticAt ℝ φ x₂) (h0 : φ x₂ = 0)
    (hdφ : ∀ᶠ x in 𝓝 x₂, φ x = 0 → fderiv ℝ φ x ≠ 0)
    (hd : ∀ᶠ x in 𝓝 x₂, ∀ k ≤ m, finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) k) =
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₂) k))
    {d : ℕ} {ω₀ : Fin n → EuclideanSpace ℝ (Fin ν)} (htest : ∀ᶠ x in 𝓝 x₂, (φ x = 0 ↔
      d < finrank ℝ (vneutral (fun i => (cs i).e) (vsplice h ω₀ (pmap cs x)) (m + 1)))) :
    ∃ f : Conf ι ν × Conf ι ν → ℝ, ContDiffAt ℝ 2 f (vend (fun i => (cs i).e) (pmap cs x₂) h) ∧
      (∀ᶠ z in 𝓝 (pmap cs x₂), (f (vend (fun i => (cs i).e) z h) = 0 ↔
        d < finrank ℝ (vneutral (fun i => (cs i).e) (vsplice h ω₀ z) (m + 1)))) ∧
      (∀ᶠ x in 𝓝 x₂, (φ x = 0 ↔ f (vend (fun i => (cs i).e) (pmap cs x) h) = 0)) ∧
      ∀ᶠ x in 𝓝 x₂, φ x = 0 → ∃ l : ℝ, l ≠ 0 ∧
        fderiv ℝ (fun x => f (vend (fun i => (cs i).e) (pmap cs x) h)) x = l • fderiv ℝ φ x := by
  obtain ⟨-, σ, hσ, hσ0, hlift⟩ := exists_endpoint_lift cs hx₂ hm.le hd h hhm
  have hP : ContDiffAt ℝ 2 (pmap cs) x₂ := (pmap_props cs hx₂).1.contDiffAt
  have hE : ContDiffAt ℝ 2 (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z h) (pmap cs x₂) :=
    impend_contDiffAt_vend (fun i => (cs i).e) (impend_good cs hx₂ h)
  have hEP : ContDiffAt ℝ 2 (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x₂ := hE.comp x₂ hP
  have hφ2 : ContDiffAt ℝ 2 φ (σ (vend (fun i => (cs i).e) (pmap cs x₂) h)) := by rw [hσ0]; exact hφ.contDiffAt
  have hf : ContDiffAt ℝ 2 (fun e => φ (σ e)) (vend (fun i => (cs i).e) (pmap cs x₂) h) := hφ2.comp _ hσ
  have hF : ContDiffAt ℝ 2 (fun x => φ (σ (vend (fun i => (cs i).e) (pmap cs x) h))) x₂ :=
    ContDiffAt.comp (g := fun e => φ (σ e)) x₂ hf hEP
  have hκ : ContDiffAt ℝ 2 (fun x => σ (vend (fun i => (cs i).e) (pmap cs x) h)) x₂ :=
    ContDiffAt.comp (g := σ) x₂ hσ hEP
  have ht : Tendsto (fun z : VPoint ι ν n => σ (vend (fun i => (cs i).e) z h)) (𝓝 (pmap cs x₂)) (𝓝 x₂) := by
    have h1 := (hσ.comp (pmap cs x₂) hE).continuousAt.tendsto
    simpa only [Function.comp_def, hσ0] using h1
  have hFz : ∀ᶠ z in 𝓝 (pmap cs x₂), (φ (σ (vend (fun i => (cs i).e) z h)) = 0 ↔
      d < finrank ℝ (vneutral (fun i => (cs i).e) (vsplice h ω₀ z) (m + 1))) := by
    filter_upwards [ht.eventually htest, hlift] with z h1 h2
    rw [h1, impend_test_congr (fun i => (cs i).e) ω₀ (congrArg Prod.snd h2.1) h2.2 (hhm.trans (Nat.le_succ m))]
  have hFx : ∀ᶠ x in 𝓝 x₂, (φ x = 0 ↔ φ (σ (vend (fun i => (cs i).e) (pmap cs x) h)) = 0) := by
    filter_upwards [htest, hP.continuousAt.eventually hFz] with x h1 h2
    rw [h1, h2]
  refine ⟨fun e => φ (σ e), hf, hFz, hFx, ?_⟩
  -- the two derivatives agree at the reference point
  have hD : fderiv ℝ (fun x => φ (σ (vend (fun i => (cs i).e) (pmap cs x) h))) x₂ = fderiv ℝ φ x₂ := by
    have hκ' := (hκ.differentiableAt (by simp)).hasFDerivAt
    have hEP' := (hEP.differentiableAt (by simp)).hasFDerivAt
    have hφ' : HasFDerivAt φ (fderiv ℝ φ x₂) x₂ := hφ.differentiableAt.hasFDerivAt
    set K := fderiv ℝ (fun x => σ (vend (fun i => (cs i).e) (pmap cs x) h)) x₂ with hK
    have h1 : HasFDerivAt (fun x => φ (σ (vend (fun i => (cs i).e) (pmap cs x) h))) (fderiv ℝ φ x₂ ∘L K) x₂ :=
      HasFDerivAt.comp (g := φ) x₂ (by rw [hσ0]; exact hφ') hκ'
    have h2 : HasFDerivAt (fun x => vend (fun i => (cs i).e) (pmap cs (σ (vend (fun i => (cs i).e) (pmap cs x) h))) h)
        (fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x₂ ∘L K) x₂ :=
      HasFDerivAt.comp (g := fun x => vend (fun i => (cs i).e) (pmap cs x) h) x₂ (by rw [hσ0]; exact hEP') hκ'
    have h3 : fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x₂ ∘L K =
        fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x₂ := by
      refine h2.unique (hEP'.congr_of_eventuallyEq ?_)
      filter_upwards [hP.continuousAt.eventually hlift] with x hx using hx.1
    rw [h1.fderiv]
    refine ContinuousLinearMap.ext fun ξ => ?_
    have h4 : fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x₂ (K ξ - ξ) = 0 := by
      rw [map_sub, sub_eq_zero]
      exact DFunLike.congr_fun h3 ξ
    obtain ⟨γ, hγ0, hγ, hγc⟩ := exists_curve_in_fibre two_ne_zero hEP
      (impend_rank cs hx₂ (hhm.trans hm.le) (hd.mono fun x hx => hx h hhm)) h4
    have hγt : Tendsto γ (𝓝 0) (𝓝 x₂) := by
      have := hγ.continuousAt.tendsto
      rwa [hγ0] at this
    have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), φ (γ s) = 0 := by
      filter_upwards [hγt.eventually hFx, hγc] with s hs1 hs2
      rw [hs1, hs2, hσ0, h0]
    have h6 : HasDerivAt (fun s => φ (γ s)) (fderiv ℝ φ x₂ (K ξ - ξ)) 0 :=
      HasFDerivAt.comp_hasDerivAt (l := φ) (0 : ℝ) (by rw [hγ0]; exact hφ') hγ
    have h7 := h6.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h5)
    rw [map_sub, sub_eq_zero] at h7
    exact h7
  have hne : ∀ᶠ x in 𝓝 x₂, fderiv ℝ (fun x => φ (σ (vend (fun i => (cs i).e) (pmap cs x) h))) x ≠ 0 := by
    have h1 : ContinuousAt (fderiv ℝ (fun x => φ (σ (vend (fun i => (cs i).e) (pmap cs x) h)))) x₂ :=
      (hF.fderiv_right (m := 1) (by norm_num)).continuousAt
    exact h1.eventually_ne (by rw [hD]; exact hdφ.self_of_nhds h0)
  filter_upwards [hFx.eventually_nhds, hφ.eventually_analyticAt, hF.eventually (by simp), hne,
    hdφ] with x h1 h2 h3 h4 h5 h6
  obtain ⟨l, hl⟩ := fderiv_proportional (h2.contDiffAt) h6 (h5 h6) (h3.of_le (by norm_num))
    (h1.mono fun y hy => hy.1)
  refine ⟨l, fun hl0 => h4 ?_, hl⟩
  rw [hl, hl0, zero_smul]

theorem impend_vend_eq {x₂ x : Conf ι ν × Conf ι ν} {h : ℕ} (h1 : x.2 = x₂.2)
    (h2 : ∀ i : Fin n, (i : ℕ) < h → nrel cs x i = nrel cs x₂ i) :
    vend (fun i => (cs i).e) (pmap cs x) h = vend (fun i => (cs i).e) (pmap cs x₂) h := by
  refine Prod.ext h1 ?_
  change vframe (fun i => (cs i).e) (nrel cs x) h x.2 = vframe (fun i => (cs i).e) (nrel cs x₂) h x₂.2
  rw [impend_vframe_congr (fun i => (cs i).e) h2, h1]

/-- The derivative of the test at a state with the endpoint pair and the first directions of the
reference state, by dual substitution. -/
theorem impend_adjoint {x₂ x : Conf ι ν × Conf ι ν} (hx : FollowsWord cs x) {h : ℕ} (hh : h ≤ n)
    {f : Conf ι ν × Conf ι ν → ℝ} (hf : DifferentiableAt ℝ f (vend (fun i => (cs i).e) (pmap cs x₂) h))
    (hsymm : ∀ (i : Fin h) p u,
      M.massInner (vtheta (fun i => (cs i).e) (pmap cs x₂) (Fin.castLE hh i) p) u =
        M.massInner p (vtheta (fun i => (cs i).e) (pmap cs x₂) (Fin.castLE hh i) u))
    (h1 : x.2 = x₂.2) (h2 : ∀ i : Fin n, (i : ℕ) < h → nrel cs x i = nrel cs x₂ i)
    {a b : Conf ι ν} (hab : ∀ u w, fderiv ℝ f (vend (fun i => (cs i).e) (pmap cs x₂) h)
      (u, vframe (fun i => (cs i).e) (nrel cs x₂) h w) = M.massInner a u + M.massInner b w)
    {T : Fin h → ℝ} (hT : ∀ i, ntime cs x (Fin.castLE hh i) = T i) {j : Fin h → Conf ι ν}
    (hj : ∀ i, j i = vtheta (fun i => (cs i).e) (pmap cs x₂) (Fin.castLE hh i)
      (b + ∑ r ∈ Finset.Ioi i, (T r - T i) • j r)) (ξ : Conf ι ν × Conf ι ν) :
    fderiv ℝ (fun x => f (vend (fun i => (cs i).e) (pmap cs x) h)) x ξ =
      M.massInner (∑ i, j i) ξ.1 + M.massInner (a + b + ∑ i, T i • j i) ξ.2 := by
  have hE := impend_vend_eq cs h1 h2
  obtain ⟨η, hη1, hη2⟩ := variational cs hx ξ
  have h3 : HasFDerivAt (fun x => vend (fun i => (cs i).e) (pmap cs x) h)
      (fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x) x :=
    (((impend_contDiffAt_vend (N := 1) (fun i => (cs i).e) (impend_good cs hx h)).comp x
      (pmap_props cs hx).1.contDiffAt).differentiableAt (by simp)).hasFDerivAt
  have h4 : fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x ξ =
      (ξ.2, vframe (fun i => (cs i).e) (nrel cs x₂) h (ξ.2 + ∑ i : Fin h, η (Fin.castLE hh i))) := by
    refine Prod.ext ?_ ?_
    · have h5 := h3.fst.unique (hasFDerivAt_snd (𝕜 := ℝ) (p := x))
      exact DFunLike.congr_fun h5 ξ
    · have h5 := h3.snd.fderiv
      have h6 := hη2 h hh
      rw [impend_vframe_congr (fun i => (cs i).e) h2, impend_sum_lt hh] at h6
      rw [← h6]
      exact (DFunLike.congr_fun h5 ξ).symm
  have h5 : HasFDerivAt (fun x => f (vend (fun i => (cs i).e) (pmap cs x) h))
      (fderiv ℝ f (vend (fun i => (cs i).e) (pmap cs x₂) h) ∘L fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x) x :=
    HasFDerivAt.comp (g := f) x (by rw [hE]; exact hf.hasFDerivAt) h3
  have h6 := impend_dual hsymm (b := b) (p := ξ.1) (v := ξ.2) (T := T)
    (η := fun i => η (Fin.castLE hh i)) (j := j) (fun i => ?_) hj
  · rw [h5.fderiv, ContinuousLinearMap.comp_apply, h4, hab, mInner_add_right, h6]
    simp only [mInner_add_left]
    ring
  · rw [hη1, impend_sum_Iio hh]
    rw [impend_vtheta_congr (fun i => (cs i).e) (z := pmap cs x) (z' := pmap cs x₂) h1 fun r hr => h2 r
      (lt_of_le_of_lt (Fin.le_def.1 hr) i.2)]
    simp only [hT]

/-- The two entries of a conormal. -/
theorem impend_entries {S D Z : Conf ι ν} {σ : ℝ} (h : ∀ ξ : Conf ι ν × Conf ι ν,
    M.massInner S ξ.1 + M.massInner D ξ.2 = M.massInner Z (ξ.1 - σ • ξ.2)) :
    S = Z ∧ D = (-σ) • Z := by
  constructor
  · rw [← sub_eq_zero, ← mInner_self_eq_zero (M := M), mInner_sub_left, sub_eq_zero]
    simpa using h (S - Z, 0)
  · rw [← sub_eq_zero, ← mInner_self_eq_zero (M := M), mInner_sub_left, sub_eq_zero]
    have h1 := h (0, D - (-σ) • Z)
    rw [zero_sub, ← neg_smul, mInner_smul_right, mInner_zero_right, zero_add] at h1
    rw [h1, mInner_smul_left]

/-- The balance of the impulses at a zero with the endpoint pair and the first directions of the
reference state: their sum does not vanish, and the conormal vanishes at the singular time. -/
theorem impend_balance {x₂ x : Conf ι ν × Conf ι ν} (hx : FollowsWord cs x) {h : ℕ} (hh : h ≤ n)
    {f : Conf ι ν × Conf ι ν → ℝ}
    (hf : DifferentiableAt ℝ f (vend (fun i => (cs i).e) (pmap cs x₂) h))
    (hsymm : ∀ (i : Fin h) p u,
      M.massInner (vtheta (fun i => (cs i).e) (pmap cs x₂) (Fin.castLE hh i) p) u =
        M.massInner p (vtheta (fun i => (cs i).e) (pmap cs x₂) (Fin.castLE hh i) u))
    (h0 : f (vend (fun i => (cs i).e) (pmap cs x₂) h) = 0) {c : M.Contact}
    (hx' : f (vend (fun i => (cs i).e) (pmap cs x) h) = 0 → ∃ σ : ℝ, 0 < σ ∧ ∃ Z : Conf ι ν, Z ≠ 0 ∧
      (∀ ξ, fderiv ℝ (fun x => f (vend (fun i => (cs i).e) (pmap cs x) h)) x ξ =
        M.massInner Z (ξ.1 - σ • ξ.2)) ∧
      c.e.relVel x.2 ≠ 0 ∧ ‖c.rel (x.1 - σ • x.2)‖ = 2 * M.radius)
    (h1 : x.2 = x₂.2) (h2 : ∀ i : Fin n, (i : ℕ) < h → nrel cs x i = nrel cs x₂ i)
    {a b : Conf ι ν} (hab : ∀ u w, fderiv ℝ f (vend (fun i => (cs i).e) (pmap cs x₂) h)
      (u, vframe (fun i => (cs i).e) (nrel cs x₂) h w) = M.massInner a u + M.massInner b w)
    {T : Fin h → ℝ} (hT : ∀ i, ntime cs x (Fin.castLE hh i) = T i) {j : Fin h → Conf ι ν}
    (hj : ∀ i, j i = vtheta (fun i => (cs i).e) (pmap cs x₂) (Fin.castLE hh i)
      (b + ∑ r ∈ Finset.Ioi i, (T r - T i) • j r)) :
    ∃ σ : ℝ, 0 < σ ∧ ∑ i, j i ≠ 0 ∧ a + b + ∑ i, T i • j i = (-σ) • ∑ i, j i ∧
      c.e.relVel x₂.2 ≠ 0 ∧ ‖c.rel (x.1 - σ • x₂.2)‖ = 2 * M.radius := by
  obtain ⟨σ, hσ, Z, hZ, h3, h4, h5⟩ := hx' (by rw [impend_vend_eq cs h1 h2]; exact h0)
  obtain ⟨h6, h7⟩ := impend_entries fun ξ =>
    (impend_adjoint cs hx hh hf hsymm h1 h2 hab hT hj ξ).symm.trans (h3 ξ)
  rw [h1] at h4 h5
  exact ⟨σ, hσ, by rwa [h6], by rw [h6]; exact h7, h4, h5⟩

/-- Translations along neutral vectors keep the impulses, hence the differences of the coefficients
give combinations of the impulses that the curvature operators annihilate. -/
theorem impend_translate {x₂ : Conf ι ν × Conf ι ν} (hx₂ : FollowsWord cs x₂) {h : ℕ}
    (hh : h ≤ n) {f : Conf ι ν × Conf ι ν → ℝ}
    (hf : DifferentiableAt ℝ f (vend (fun i => (cs i).e) (pmap cs x₂) h))
    (h0 : f (vend (fun i => (cs i).e) (pmap cs x₂) h) = 0) {c : M.Contact}
    (hx' : ∀ᶠ x in 𝓝 x₂, f (vend (fun i => (cs i).e) (pmap cs x) h) = 0 →
      ∃ σ : ℝ, 0 < σ ∧ ∃ Z : Conf ι ν, Z ≠ 0 ∧
      (∀ ξ, fderiv ℝ (fun x => f (vend (fun i => (cs i).e) (pmap cs x) h)) x ξ =
        M.massInner Z (ξ.1 - σ • ξ.2)) ∧
      c.e.relVel x.2 ≠ 0 ∧ ‖c.rel (x.1 - σ • x.2)‖ = 2 * M.radius)
    {a b : Conf ι ν} (hab : ∀ u w, fderiv ℝ f (vend (fun i => (cs i).e) (pmap cs x₂) h)
      (u, vframe (fun i => (cs i).e) (nrel cs x₂) h w) = M.massInner a u + M.massInner b w)
    {j : Fin h → Conf ι ν}
    (hj : ∀ i, j i = vtheta (fun i => (cs i).e) (pmap cs x₂) (Fin.castLE hh i)
      (b + ∑ r ∈ Finset.Ioi i,
        (ntime cs x₂ (Fin.castLE hh r) - ntime cs x₂ (Fin.castLE hh i)) • j r))
    {y : Conf ι ν} (hy : y ∈ vneutral (fun i => (cs i).e) (pmap cs x₂) h) :
    ∃ k : Fin n → ℝ, (∀ i : Fin n, (i : ℕ) < h →
        (cs i).e.relVel (vframe (fun i => (cs i).e) (nrel cs x₂) i y) =
          k i • (cs i).e.relVel (vvel (fun i => (cs i).e) (pmap cs x₂) i)) ∧
      ∀ i : Fin h, vtheta (fun i => (cs i).e) (pmap cs x₂) (Fin.castLE hh i)
        (∑ r ∈ Finset.Ioi i, (k (Fin.castLE hh r) - k (Fin.castLE hh i)) • j r) = 0 := by
  obtain ⟨k, hk1, hk2⟩ := neutral_shift cs hx₂ hh hy
  refine ⟨k, hk1, ?_⟩
  set Θ : Fin h → Conf ι ν →ₗ[ℝ] Conf ι ν := fun i =>
    vtheta (fun i => (cs i).e) (pmap cs x₂) (Fin.castLE hh i) with hΘ
  obtain ⟨-, hgood, hinc, hpos, hmono, -⟩ := pmap_props cs hx₂
  have hsymm : ∀ i p u, M.massInner (Θ i p) u = M.massInner p (Θ i u) := fun i =>
    (vtheta_props (fun i => (cs i).e) hgood (Fin.castLE hh i) (Fin.castLE hh i).2).1
  have hnn : ∀ i p, 0 ≤ M.massInner (Θ i p) p := fun i =>
    (vtheta_props (fun i => (cs i).e) hgood (Fin.castLE hh i) (Fin.castLE hh i).2).2.1
      (hinc _).2
  set t : Fin h → ℝ := fun i => ntime cs x₂ (Fin.castLE hh i) with ht
  have htm : StrictMono t := fun i r hir => hmono (Fin.lt_def.2 (Fin.lt_def.1 hir))
  -- the impulses along the translation, with the given ones at the reference state
  choose J₀ hJ₀ using fun T => impend_exists_back Θ b T
  set J : ℝ → Fin h → Conf ι ν := fun s => if s = 0 then j else
    J₀ fun i => t i - s * k (Fin.castLE hh i) with hJdef
  have hJ0 : J 0 = j := ite_eq_left rfl
  have hJ : ∀ s i, J s i = Θ i (b + ∑ r ∈ Finset.Ioi i,
      ((t r - s * k (Fin.castLE hh r)) - (t i - s * k (Fin.castLE hh i))) • J s r) := by
    intro s i
    by_cases hs : s = 0
    · subst hs
      simp only [hJ0, zero_mul, sub_zero]
      exact hj i
    · have h1 : J s = J₀ fun i => t i - s * k (Fin.castLE hh i) := ite_eq_right hs
      rw [h1]
      exact hJ₀ _ i
  have htend : Tendsto (fun s : ℝ => (x₂.1 + s • y, x₂.2)) (𝓝 0) (𝓝 x₂) := by
    have h1 : Continuous fun s : ℝ => (x₂.1 + s • y, x₂.2) := by fun_prop
    simpa using h1.tendsto 0
  have key : ∀ᶠ s in 𝓝 (0 : ℝ), ∃ σ : ℝ, 0 < σ ∧ ∑ i, J s i ≠ 0 ∧
      a + b + ∑ i, (t i - s * k (Fin.castLE hh i)) • J s i = (-σ) • ∑ i, J s i ∧
      c.e.relVel x₂.2 ≠ 0 ∧ ‖c.rel (x₂.1 + s • y - σ • x₂.2)‖ = 2 * M.radius := by
    filter_upwards [hk2, htend.eventually hx',
      htend.eventually ((isOpen_followsWord cs).mem_nhds hx₂)] with s h1 h2 h3
    obtain ⟨σ, hσ, h4⟩ := impend_balance cs h3 hh hf hsymm h0 h2 rfl (fun i hi => (h1 i hi).1) hab
      (fun i => (h1 (Fin.castLE hh i) i.2).2) (hJ s)
    exact ⟨σ, hσ, h4⟩
  obtain ⟨τ, hτ⟩ := key.choice
  have h1 := impend_constant Θ hsymm hnn (a := a) (b := b) (c := fun i => k (Fin.castLE hh i)) htm
    (j := J) (τ := fun s => -τ s) (Eventually.of_forall hJ) (hτ.mono fun s hs => hs.2.1)
    (hτ.mono fun s hs => hs.2.2.1)
    (fun i => (neg_neg_of_pos hτ.self_of_nhds.1).trans (hpos _)) (y₀ := c.rel x₂.1)
    (y₁ := c.e.relVel y) hτ.self_of_nhds.2.2.2.1 (ρ := (2 * M.radius) ^ 2)
    (hτ.mono fun s hs => by
      rw [← hs.2.2.2.2, sub_eq_add_neg, ← neg_smul, c.rel_add_smul, c.rel_add_smul])
  rw [hJ0] at h1
  exact h1

/-- The variation with the adjoint impulses keeps the last velocity and the last neutral space to
first order. -/
theorem impend_tangent {x₂ : Conf ι ν × Conf ι ν} (hx₂ : FollowsWord cs x₂) {h : ℕ}
    (hh : h ≤ n) (hdv : ∀ᶠ z in 𝓝 (pmap cs x₂), finrank ℝ (vneutral (fun i => (cs i).e) z h) =
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₂) h)) {b : Conf ι ν}
    {j : Fin h → Conf ι ν}
    (hj : ∀ i, j i = vtheta (fun i => (cs i).e) (pmap cs x₂) (Fin.castLE hh i)
      (b + ∑ r ∈ Finset.Ioi i,
        (ntime cs x₂ (Fin.castLE hh r) - ntime cs x₂ (Fin.castLE hh i)) • j r))
    (hc : ∀ y ∈ vneutral (fun i => (cs i).e) (pmap cs x₂) h,
      ∃ k : Fin n → ℝ, (∀ i : Fin n, (i : ℕ) < h →
        (cs i).e.relVel (vframe (fun i => (cs i).e) (nrel cs x₂) i y) =
          k i • (cs i).e.relVel (vvel (fun i => (cs i).e) (pmap cs x₂) i)) ∧
      ∀ i : Fin h, vtheta (fun i => (cs i).e) (pmap cs x₂) (Fin.castLE hh i)
        (∑ r ∈ Finset.Ioi i, (k (Fin.castLE hh r) - k (Fin.castLE hh i)) • j r) = 0) :
    ∃ ζ : VPoint ι ν n,
      fderiv ℝ (fun z => vend (fun i => (cs i).e) z h) (pmap cs x₂) ζ = (-∑ i, j i, 0) ∧
      fderiv ℝ (fun z => vpair (fun i => (cs i).e) z h) (pmap cs x₂) ζ = 0 := by
  obtain ⟨hana, hgood, -⟩ := pmap_props cs hx₂
  have hP := hana.differentiableAt.hasFDerivAt
  set t : Fin h → ℝ := fun i => ntime cs x₂ (Fin.castLE hh i) with ht
  set ξ : Conf ι ν × Conf ι ν := (b + ∑ i, t i • j i, -∑ i, j i) with hξ
  obtain ⟨η, hη1, hη2⟩ := variational cs hx₂ ξ
  -- the impulses of this variation are the adjoint impulses
  have hηj : ∀ i : Fin h, η (Fin.castLE hh i) = j i := by
    intro i
    induction i using (wellFounded_lt (α := Fin h)).induction with
    | _ i ih =>
      rw [hη1, impend_sum_Iio hh, hj i]
      congr 1
      have h1 : ∑ r ∈ Finset.Iio i, (ntime cs x₂ (Fin.castLE hh i) - ntime cs x₂ (Fin.castLE hh r)) •
          η (Fin.castLE hh r) = ∑ r ∈ Finset.Iio i, (t i - t r) • j r :=
        Finset.sum_congr rfl fun r hr => by rw [ih r (Finset.mem_Iio.1 hr)]
      have h2 : ∑ r, (t r - t i) • j r = ∑ r ∈ Finset.Ioi i, (t r - t i) • j r -
          ∑ r ∈ Finset.Iio i, (t i - t r) • j r := by
        have h3 : Finset.Ioi i = Finset.univ.filter (fun r => i < r) := by ext r; simp
        have h4 : Finset.Iio i = Finset.univ.filter (fun r => r < i) := by ext r; simp
        rw [h3, h4, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun r _ => ?_
        rcases lt_trichotomy i r with h5 | h5 | h5
        · simp [h5, not_lt.2 h5.le]
        · simp [h5]
        · simp only [h5, not_lt.2 h5.le, ite_true, ite_false]
          module
      have h6 : ∑ r, (t r - t i) • j r = ∑ r, t r • j r - t i • ∑ r, j r := by
        rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun r _ => sub_smul _ _ _
      rw [h1]
      change b + ∑ i, t i • j i + t i • (-∑ i, j i) + _ = b + ∑ r ∈ Finset.Ioi i, (t r - t i) • j r
      rw [eq_add_of_sub_eq h2.symm, h6, smul_neg]
      abel
  have hsum : ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < h), η r = ∑ i, j i := by
    rw [impend_sum_lt hh]
    exact Finset.sum_congr rfl fun i _ => hηj i
  refine ⟨fderiv ℝ (pmap cs) x₂ ξ, ?_⟩
  set ζ := fderiv ℝ (pmap cs) x₂ ξ with hζ
  have hζ1 : ζ.1 = -∑ i, j i :=
    DFunLike.congr_fun (hP.fst.unique (hasFDerivAt_snd (𝕜 := ℝ) (p := x₂))) ξ
  have hvv : ∀ k ≤ n, HasFDerivAt (fun z : VPoint ι ν n => vvel (fun i => (cs i).e) z k)
      (fderiv ℝ (fun z : VPoint ι ν n => vvel (fun i => (cs i).e) z k) (pmap cs x₂))
        (pmap cs x₂) := fun k _ =>
    ((contDiffAt_vvel (N := 1) (fun i => (cs i).e) fun i _ =>
      (hgood i i.2).1).differentiableAt (by simp)).hasFDerivAt
  have hvζ : ∀ k ≤ n, fderiv ℝ (fun z : VPoint ι ν n => vvel (fun i => (cs i).e) z k)
      (pmap cs x₂) ζ = vframe (fun i => (cs i).e) (nrel cs x₂) k
        (ζ.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < k), η r) := by
    intro k hk
    rw [hζ1, ← hη2 k hk]
    have h1 : HasFDerivAt (fun x => vvel (fun i => (cs i).e) (pmap cs x) k) _ x₂ :=
      (hvv k hk).comp x₂ hP
    rw [h1.fderiv]
    rfl
  have hzero : ζ.1 + ∑ r ∈ Finset.univ.filter (fun r : Fin n => (r : ℕ) < h), η r = 0 := by
    rw [hsum, hζ1, neg_add_cancel]
  constructor
  · have h1 : HasFDerivAt (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z h) _ (pmap cs x₂) :=
      (hasFDerivAt_fst (𝕜 := ℝ)).prodMk (hvv h hh)
    rw [h1.fderiv]
    refine Prod.ext hζ1 ?_
    change fderiv ℝ (fun z : VPoint ι ν n => vvel (fun i => (cs i).e) z h) (pmap cs x₂) ζ = 0
    rw [hvζ h hh, hzero, map_zero]
  · refine (fderiv_vpair_eq_zero_iff (fun i => (cs i).e) (impend_good cs hx₂ h) hdv ζ η
      fun i hi => ?_).2 ⟨hzero, fun y hy k hk i hi w hw => ?_⟩
    · have h1 : Finset.Iic i = Finset.univ.filter (fun r : Fin n => (r : ℕ) < (i : ℕ) + 1) := by
        ext r
        rw [Finset.mem_Iic, Finset.mem_filter, Fin.le_def, Nat.lt_succ_iff]
        simp
      rw [h1]
      exact hvζ (i + 1) i.2
    · obtain ⟨k', hk1, hk2⟩ := hc y hy
      have h1 : ∀ r : Fin n, (r : ℕ) < h → k r = k' r := by
        intro r hr
        have h2 : (cs r).e.relVel (vvel (fun i => (cs i).e) (pmap cs x₂) r) ≠ 0 := by
          intro h3
          exact (hgood r r.2).2 (by rw [h3, inner_zero_right])
        exact smul_left_injective ℝ h2 ((hk r hr).symm.trans (hk1 r hr))
      have h2 := hk2 ⟨i, hi⟩
      have h3 : ∑ r with i < r ∧ (r : ℕ) < h, (k r - k i) • η r =
          ∑ r ∈ Finset.Ioi (⟨i, hi⟩ : Fin h),
            (k' (Fin.castLE hh r) - k' (Fin.castLE hh ⟨i, hi⟩)) • j r := by
        refine (impend_sum_Ioi hh (fun r => (k r - k i) • η r) ⟨i, hi⟩).trans ?_
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [hηj, h1 _ r.2, h1 i hi]
        rfl
      rw [h3]
      exact ((vtheta_props (fun i => (cs i).e) hgood i i.2).2.2.2 _).1 h2 w hw

/-- The end of the proof of Proposition 6.10: the retained prefix leads to a contradiction, by the
translations along neutral vectors and the positivity of the impulses. -/
theorem retained_prefix_false {x₂ : Conf ι ν × Conf ι ν} (hx₂ : FollowsWord cs x₂) {h m : ℕ}
    (hh : 1 ≤ h) (hhm : h ≤ m) (hm : m < n) {φ : Conf ι ν × Conf ι ν → ℝ}
    (hφ : AnalyticAt ℝ φ x₂) (h0 : φ x₂ = 0) (c : M.Contact)
    (hconormal : ∀ᶠ x in 𝓝 x₂, φ x = 0 → ∃ σ > (0 : ℝ), ∃ α ∈ M.velSpace, α ≠ 0 ∧
      (∀ ξ, fderiv ℝ φ x ξ = M.massInner α (ξ.1 - σ • ξ.2)) ∧
      c.e.relVel x.2 ≠ 0 ∧ ‖c.rel (x.1 - σ • x.2)‖ = 2 * M.radius)
    (hd : ∀ᶠ x in 𝓝 x₂, ∀ k ≤ m, finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) k) =
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₂) k))
    {d : ℕ} {ω₀ : Fin n → EuclideanSpace ℝ (Fin ν)} (htest : ∀ᶠ x in 𝓝 x₂, (φ x = 0 ↔
      d < finrank ℝ (vneutral (fun i => (cs i).e) (vsplice h ω₀ (pmap cs x)) (m + 1))))
    (hrank : ∀ᶠ z in 𝓝 (pmap cs x₂),
      finrank ℝ (LinearMap.range (fderiv ℝ
        (fun z : VPoint ι ν n => vpair (fun i => (cs i).e) z h) z).toLinearMap) =
      finrank ℝ (LinearMap.range (fderiv ℝ
        (fun z : VPoint ι ν n => vpair (fun i => (cs i).e) z h) (pmap cs x₂)).toLinearMap)) :
    False := by
  have _ := hh
  have hn : h ≤ n := hhm.trans hm.le
  have hdφ : ∀ᶠ x in 𝓝 x₂, φ x = 0 → fderiv ℝ φ x ≠ 0 := by
    filter_upwards [hconormal] with x h1 h2 h3
    obtain ⟨σ, -, α, -, hα, h4, -⟩ := h1 h2
    have h5 := h4 (α, 0)
    rw [h3, smul_zero, sub_zero] at h5
    exact (mInner_self_pos (M := M) hα).ne h5
  obtain ⟨f, hf2, hFz, hFx, hprop⟩ := impend_local cs hx₂ hhm hm hφ h0 hdφ hd htest
  have hf := hf2.differentiableAt (by simp)
  have hf0 : f (vend (fun i => (cs i).e) (pmap cs x₂) h) = 0 := hFx.self_of_nhds.1 h0
  have hx' : ∀ᶠ x in 𝓝 x₂, f (vend (fun i => (cs i).e) (pmap cs x) h) = 0 →
      ∃ σ : ℝ, 0 < σ ∧ ∃ Z : Conf ι ν, Z ≠ 0 ∧
      (∀ ξ, fderiv ℝ (fun x => f (vend (fun i => (cs i).e) (pmap cs x) h)) x ξ =
        M.massInner Z (ξ.1 - σ • ξ.2)) ∧
      c.e.relVel x.2 ≠ 0 ∧ ‖c.rel (x.1 - σ • x.2)‖ = 2 * M.radius := by
    filter_upwards [hFx, hprop, hconormal] with x h1 h2 h3 h4
    obtain ⟨l, hl, h5⟩ := h2 (h1.2 h4)
    obtain ⟨σ, hσ, α, -, hα, h6, h7⟩ := h3 (h1.2 h4)
    refine ⟨σ, hσ, l • α, smul_ne_zero hl hα, fun ξ => ?_, h7⟩
    rw [h5, mInner_smul_left, ← h6]
    rfl
  -- the two entries of the derivative of the test at the endpoint pair
  obtain ⟨a, ha⟩ := impend_exists_riesz M ((fderiv ℝ f
    (vend (fun i => (cs i).e) (pmap cs x₂) h)).toLinearMap ∘ₗ LinearMap.inl ℝ _ _)
  obtain ⟨b, hb⟩ := impend_exists_riesz M ((fderiv ℝ f
    (vend (fun i => (cs i).e) (pmap cs x₂) h)).toLinearMap ∘ₗ LinearMap.inr ℝ _ _ ∘ₗ
      vframe (fun i => (cs i).e) (nrel cs x₂) h)
  have hab : ∀ u w, fderiv ℝ f (vend (fun i => (cs i).e) (pmap cs x₂) h)
      (u, vframe (fun i => (cs i).e) (nrel cs x₂) h w) = M.massInner a u + M.massInner b w := by
    intro u w
    rw [← ha, ← hb]
    simp only [LinearMap.comp_apply, LinearMap.inl_apply, LinearMap.inr_apply]
    change _ = fderiv ℝ f _ (u, 0) + fderiv ℝ f _ (0, _)
    rw [← map_add, Prod.mk_add_mk, add_zero, zero_add]
  set Θ : Fin h → Conf ι ν →ₗ[ℝ] Conf ι ν := fun i =>
    vtheta (fun i => (cs i).e) (pmap cs x₂) (Fin.castLE hn i) with hΘ
  obtain ⟨-, hgood, hinc, hpos, hmono, -⟩ := pmap_props cs hx₂
  have hsymm : ∀ i p u, M.massInner (Θ i p) u = M.massInner p (Θ i u) := fun i =>
    (vtheta_props (fun i => (cs i).e) hgood (Fin.castLE hn i) (Fin.castLE hn i).2).1
  have hnn : ∀ i p, 0 ≤ M.massInner (Θ i p) p := fun i =>
    (vtheta_props (fun i => (cs i).e) hgood (Fin.castLE hn i) (Fin.castLE hn i).2).2.1
      (hinc _).2
  set t : Fin h → ℝ := fun i => ntime cs x₂ (Fin.castLE hn i) with ht
  have htm : StrictMono t := fun i r hir => hmono (Fin.lt_def.2 (Fin.lt_def.1 hir))
  obtain ⟨j, hj⟩ := impend_exists_back Θ b t
  obtain ⟨σ, hσ, hne, hD, -⟩ := impend_balance cs hx₂ hn hf hsymm hf0 hx'.self_of_nhds rfl
    (fun _ _ => rfl) hab (T := t) (fun _ => rfl) hj
  have hneg := impend_positive Θ hnn htm hj hne hD fun i =>
    (neg_neg_of_pos hσ).trans (hpos _)
  have hdv := (exists_endpoint_lift cs hx₂ hm.le hd h hhm).1
  obtain ⟨ζ, hζ1, hζ2⟩ := impend_tangent cs hx₂ hn hdv hj fun y hy =>
    impend_translate cs hx₂ hn hf hf0 hx' hab hj hy
  -- the test is constant along a virtual curve in the direction `ζ`
  obtain ⟨γ, hγ0, hγ, hγc⟩ := exists_curve_in_fibre (n := 1) one_ne_zero
    (contDiffAt_vpair (fun i => (cs i).e) (impend_good cs hx₂ h) hdv) hrank hζ2
  have hγt : Tendsto γ (𝓝 0) (𝓝 (pmap cs x₂)) := by
    have := hγ.continuousAt.tendsto
    rwa [hγ0] at this
  have h5 : ∀ᶠ s in 𝓝 (0 : ℝ), f (vend (fun i => (cs i).e) (γ s) h) = 0 := by
    filter_upwards [hγt.eventually hFz, hγc] with s hs1 hs2
    rw [hs1, impend_test_congr (fun i => (cs i).e) ω₀ (congrArg Prod.fst hs2)
      (impend_massProj_inj (congrArg Prod.snd hs2)) (hhm.trans (Nat.le_succ m))]
    exact hFz.self_of_nhds.1 hf0
  have hE := ((impend_contDiffAt_vend (N := 1) (fun i => (cs i).e)
    (impend_good cs hx₂ h)).differentiableAt (by simp)).hasFDerivAt
  have h6 : HasFDerivAt (fun z => f (vend (fun i => (cs i).e) z h)) _ (pmap cs x₂) :=
    HasFDerivAt.comp (g := f) (pmap cs x₂) hf.hasFDerivAt hE
  have h7 : HasDerivAt (fun s => f (vend (fun i => (cs i).e) (γ s) h)) _ 0 :=
    HasFDerivAt.comp_hasDerivAt (l := fun z => f (vend (fun i => (cs i).e) z h)) (0 : ℝ)
      (by rw [hγ0]; exact h6) hγ
  have h8 := h7.unique ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq h5)
  rw [ContinuousLinearMap.comp_apply, hζ1] at h8
  have h9 := hab (-∑ i, j i) 0
  rw [map_zero, h8, mInner_zero_right, add_zero, ← neg_one_smul ℝ, mInner_smul_right] at h9
  linarith

end Physical

end Impend

alias retained_prefix_false := Impend.retained_prefix_false

end Model

end HardBallsBox
