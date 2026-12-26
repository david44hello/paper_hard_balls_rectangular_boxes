-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.Stable

/-!
# The duality formula for the stable contraction across a hypersurface

For a conormal `n_t = (z_t, w_t)` transported along a regular orbit put `h_t = z_t - B_t w_t`, where
`B_t` is the curvature operator of the stable graph at time `t`. If `Ψ_t` is the position component
of the derivative of the flow on the stable graph, then `Ψ_t* h_t = h_0`. Hence the pairing of the
conormal with a stable vector is at most `‖h_t‖` times the length of the transported position
component, with equality for a suitable vector, `‖h_t‖` does not decrease, and it tends to infinity
exactly when a contracted stable vector is transverse to the hypersurface.
-/

public section

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

/-! ### Decreasing sequences of quadratic forms -/

/-- A linear functional that vanishes on all vectors along which a decreasing sequence of
nonnegative quadratic forms tends to zero is bounded by all the forms with one constant. -/
theorem dual_form_bound {V : Type*} [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
    (G : ℕ → LinearMap.BilinForm ℝ V) (hsymm : ∀ n x y, G n x y = G n y x)
    (hpos : ∀ n x, 0 ≤ G n x x) (hanti : ∀ x, Antitone fun n => G n x x) (f : V →ₗ[ℝ] ℝ)
    (hf : ∀ x, Tendsto (fun n => G n x x) atTop (𝓝 0) → f x = 0) :
    ∃ C, 0 ≤ C ∧ ∀ n x, f x ^ 2 ≤ C * G n x x := by
  have hlim : ∀ x, ∃ a, Tendsto (fun n => G n x x) atTop (𝓝 a) := fun x =>
    ⟨_, tendsto_atTop_ciInf (hanti x) ⟨0, by rintro _ ⟨n, rfl⟩; exact hpos n x⟩⟩
  -- the limit of the bilinear forms exists by polarization
  have hlim2 : ∀ x y, ∃ a, Tendsto (fun n => G n x y) atTop (𝓝 a) := by
    intro x y
    obtain ⟨a, ha⟩ := hlim (x + y)
    obtain ⟨b, hb⟩ := hlim x
    obtain ⟨c, hc⟩ := hlim y
    refine ⟨(a - b - c) / 2, (((ha.sub hb).sub hc).div_const 2).congr fun n => ?_⟩
    simp only [map_add, LinearMap.add_apply]
    rw [hsymm n y x]; ring
  choose g hg using hlim2
  let Ginf : LinearMap.BilinForm ℝ V := LinearMap.mk₂ ℝ g
    (fun x x' y => tendsto_nhds_unique (hg (x + x') y)
      (((hg x y).add (hg x' y)).congr fun n => by simp))
    (fun c x y => tendsto_nhds_unique (hg (c • x) y)
      (((hg x y).const_mul c).congr fun n => by simp))
    (fun x y y' => tendsto_nhds_unique (hg x (y + y'))
      (((hg x y).add (hg x y')).congr fun n => by simp))
    (fun c x y => tendsto_nhds_unique (hg x (c • y))
      (((hg x y).const_mul c).congr fun n => by simp))
  have hGi : ∀ x y, Ginf x y = g x y := fun _ _ => rfl
  have hle : ∀ n x, Ginf x x ≤ G n x x := fun n x =>
    le_of_tendsto (hg x x) ((eventually_ge_atTop n).mono fun m hm => hanti x hm)
  have hnn : ∀ x, 0 ≤ Ginf x x := fun x => ge_of_tendsto' (hg x x) fun n => hpos n x
  have hsy : ∀ x y, Ginf x y = Ginf y x := fun x y =>
    tendsto_nhds_unique (hg x y) ((hg y x).congr fun n => hsymm n y x)
  -- the functional is represented by the limit form
  have hmem : f ∈ LinearMap.range Ginf := by
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := LinearMap.range Ginf),
      Submodule.mem_dualAnnihilator]
    intro x hx
    rw [Submodule.mem_dualCoannihilator] at hx
    have h1 : Ginf x x = 0 := hx _ ⟨x, rfl⟩
    refine hf x ?_
    have h2 := hg x x
    rwa [← hGi, h1] at h2
  obtain ⟨y, hy⟩ := hmem
  refine ⟨Ginf y y, hnn y, fun n x => ?_⟩
  have h1 := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le Ginf hnn y x
  rw [hsy x y] at h1
  have h2 : f x = Ginf y x := by rw [hy]
  rw [h2, pow_two]
  exact h1.trans (mul_le_mul_of_nonneg_left (hle n x) (hnn y))

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ}

section Definitions

variable {M : Model ι ν}

/-- The conormal `n` at time `0` is transported to `n'` at time `t`: the pairing with tangent
vectors is preserved. -/
@[expose] def IsConormalAt (q v : ℝ → Conf ι ν) (t : ℝ) (n n' : Conf ι ν × Conf ι ν) : Prop :=
  n'.1 ∈ M.velSpace ∧ n'.2 ∈ M.velSpace ∧ ∀ A, M.IsTangent q v t A →
    ∀ ξ : Conf ι ν × Conf ι ν, ξ.1 ∈ M.velSpace → ξ.2 ∈ M.velSpace →
      M.massInner n'.1 (A ξ).1 + M.massInner n'.2 (A ξ).2 =
        M.massInner n.1 ξ.1 + M.massInner n.2 ξ.2

end Definitions

variable {M : Model ι ν}

/-! ### The mass norm -/

omit [LinearOrder ι] in
theorem dual_norm_nonneg (x : Conf ι ν) : 0 ≤ M.massNorm x := Real.sqrt_nonneg _

theorem dual_norm_sq (x : Conf ι ν) : M.massNorm x ^ 2 = M.massInner x x :=
  Real.sq_sqrt (mInner_self_nonneg x)

theorem dual_norm_pos {x : Conf ι ν} (hx : x ≠ 0) : 0 < M.massNorm x :=
  Real.sqrt_pos.2 (mInner_self_pos hx)

omit [LinearOrder ι] in
theorem dual_norm_le {x y : Conf ι ν} (h : M.massInner x x ≤ M.massInner y y) :
    M.massNorm x ≤ M.massNorm y := Real.sqrt_le_sqrt h

/-- The Cauchy-Schwarz inequality of the mass metric. -/
theorem dual_cauchy_schwarz (x y : Conf ι ν) :
    |M.massInner x y| ≤ M.massNorm x * M.massNorm y := by
  have h := LinearMap.BilinForm.apply_mul_apply_le_of_forall_zero_le M.massForm
    (fun x => by rw [massForm_apply]; exact mInner_self_nonneg x) x y
  simp only [massForm_apply] at h
  rw [mInner_comm y x] at h
  refine abs_le_of_sq_le_sq ?_ (mul_nonneg (dual_norm_nonneg x) (dual_norm_nonneg y))
  rw [mul_pow, dual_norm_sq, dual_norm_sq, pow_two]
  exact h

/-! ### Curvature operators along the orbit -/

/-- The final velocity of a word stays in `𝒵`. -/
theorem dual_endState_mem (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    V ∈ M.velSpace → (endState q V s l).2 ∈ M.velSpace := by
  induction l with
  | nil => intro q V s hV; exact hV
  | cons a l ih => intro q V s hV; exact ih _ _ _ (out_mem _ _ hV)

/-- The velocity of a regular orbit stays in `𝒵`. -/
theorem dual_velocity_mem {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) (hZ : v 0 ∈ M.velSpace) {t : ℝ} (ht : 0 ≤ t) (h : M.IsFree q t) :
    v t ∈ M.velSpace := by
  rcases ht.eq_or_lt with rfl | ht
  · exact hZ
  obtain ⟨A, s, l, h1, rfl, -⟩ := IsTangent.stab_exists hreg h0 ht h
  have h2 := h1.stab_endState_eq (fun τ hτ => hreg τ hτ.1) (h0.stab_strict hreg le_rfl)
  have h3 := dual_endState_mem l (q 0) (v 0) s hZ
  rwa [h2] at h3

/-- Every curvature operator of the stable graph describes all stable vectors, and it is symmetric
and nonnegative on `𝒵`. -/
theorem IsStableSlope.dual_props {q v : ℝ → Conf ι ν}
    (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (h0 : M.IsFree q 0) (hZ : v 0 ∈ M.velSpace)
    {B : Conf ι ν →ₗ[ℝ] Conf ι ν} (hB : M.IsStableSlope q v B) :
    (∀ p u, M.StableVec q v p u → u = -B p) ∧
    (∀ p ∈ M.velSpace, ∀ u ∈ M.velSpace, M.massInner (B p) u = M.massInner p (B u)) ∧
    ∀ p ∈ M.velSpace, 0 ≤ M.massInner p (B p) := by
  obtain ⟨B', -, h1, h2, h3, -⟩ := exists_stableSlope hreg h0 hZ
  have h4 : ∀ p ∈ M.velSpace, B p = B' p := fun p hp => neg_injective (h1 p _ (hB p hp).2)
  refine ⟨fun p u h => by rw [h4 p h.1]; exact h1 p u h, fun p hp u hu => ?_, fun p hp => ?_⟩
  · rw [h4 p hp, h4 u hu]; exact h2 p hp u hu
  · rw [h4 p hp]; exact h3 p hp

omit [Fintype ι] [LinearOrder ι] in
theorem dual_shift_zero (q : ℝ → Conf ι ν) : shift q 0 = q := by
  funext u; unfold shift; rw [zero_add]

/-- Along a stable vector the length of the position component does not increase. -/
theorem StableVec.dual_norm_anti {q v : ℝ → Conf ι ν}
    (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (h0 : M.IsFree q 0) {p u : Conf ι ν}
    (h : M.StableVec q v p u) {t : ℝ}
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v t A) :
    M.massNorm (A (p, u)).1 ≤ M.massNorm p := by
  obtain ⟨-, h1, -, h2⟩ := h.transport hreg h0 hA
  have h3 := mul_nonpos_of_nonneg_of_nonpos hA.stab_pos.le h1
  exact dual_norm_le (by linarith)

/-- The length of the position component of a stable vector decreases between any two free
times. -/
theorem StableVec.dual_norm_anti' {q v : ℝ → Conf ι ν}
    (hreg : M.IsURegularTrajectoryOn (Ici 0) q v) (h0 : M.IsFree q 0) {p u : Conf ι ν}
    (h : M.StableVec q v p u) {t t' : ℝ} (htt : t ≤ t')
    {A A' : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v t A)
    (hA' : M.IsTangent q v t' A') :
    M.massNorm (A' (p, u)).1 ≤ M.massNorm (A (p, u)).1 := by
  rcases htt.eq_or_lt with rfl | htt
  · rw [hA.stab_unique hA']
  have hreg' := hreg.stab_shift hA.stab_pos.le
  have h0' := (hA.stab_free hreg h0).stab_shift
  have hf : M.IsFree (shift q t) (t' - t) := by
    unfold IsFree shift; rw [add_sub_cancel]; exact hA'.stab_free hreg h0
  obtain ⟨A₂, hA₂⟩ := IsTangent.stab_exists hreg' h0' (sub_pos.2 htt) hf
  have h1 := hA.stab_comp hreg h0 hA₂
  rw [add_sub_cancel] at h1
  rw [hA'.stab_unique h1]
  exact (h.transport hreg h0 hA).1.dual_norm_anti hreg' h0' hA₂

/-- Every vector of `𝒵` is the position component of a transported stable vector. -/
theorem dual_exists_preimage {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) (hZ : v 0 ∈ M.velSpace) {t : ℝ}
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v t A)
    {y : Conf ι ν} (hy : y ∈ M.velSpace) : ∃ p u, M.StableVec q v p u ∧ (A (p, u)).1 = y := by
  obtain ⟨B, hB, -⟩ := exists_stableSlope hreg h0 hZ
  have hreg' := hreg.stab_shift hA.stab_pos.le
  have hfree := hA.stab_free hreg h0
  have hZ' : shift v t 0 ∈ M.velSpace := by
    rw [stab_shift_zero]; exact dual_velocity_mem hreg h0 hZ hA.stab_pos.le hfree
  obtain ⟨B', -, hB', -⟩ := exists_stableSlope hreg' hfree.stab_shift hZ'
  let L : Conf ι ν →ₗ[ℝ] Conf ι ν :=
    (LinearMap.fst ℝ _ _).comp (A.comp (LinearMap.id.prod (-B)))
  have hL : ∀ p, L p = (A (p, -B p)).1 := fun _ => rfl
  have hmaps : ∀ p ∈ M.velSpace, L p ∈ M.velSpace := fun p hp =>
    (hA.stab_mem hp (M.velSpace.neg_mem (hB p hp).1)).1
  have hinj : Function.Injective (L.restrict hmaps) := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨p, hp⟩ h
    have h1 : (A (p, -B p)).1 = 0 := congrArg Subtype.val h
    have h2 := hB' _ _ ((hB p hp).2.transport hreg h0 hA).1
    rw [h1, map_zero, neg_zero] at h2
    obtain ⟨s, l, h3, -, rfl⟩ := hA
    have h4 : ((p, -B p) : Conf ι ν × Conf ι ν) = 0 :=
      (injective_iff_map_eq_zero _).1 (tangentMap_injective h3) _ (Prod.ext h1 h2)
    exact Subtype.ext (congrArg Prod.fst h4)
  obtain ⟨⟨p, hp⟩, h⟩ := LinearMap.surjective_of_injective hinj ⟨y, hy⟩
  exact ⟨p, -B p, (hB p hp).2, congrArg Subtype.val h⟩

/-! ### The duality -/

/-- The relation `Ψ_t* h_t = h_0`: the pairing of the conormal with a stable vector is the pairing of
`h_t` with the transported position component. -/
theorem dual_pairing {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) (hZ : v 0 ∈ M.velSpace) {n n' : Conf ι ν × Conf ι ν} {t : ℝ}
    (hn : IsConormalAt (M := M) q v t n n') {B : Conf ι ν →ₗ[ℝ] Conf ι ν}
    (hB : M.IsStableSlope (shift q t) (shift v t) B)
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v t A)
    {p u : Conf ι ν} (h : M.StableVec q v p u) :
    M.massInner n.1 p + M.massInner n.2 u = M.massInner (n'.1 - B n'.2) (A (p, u)).1 := by
  have hreg' := hreg.stab_shift hA.stab_pos.le
  have hfree := hA.stab_free hreg h0
  have hZ' : shift v t 0 ∈ M.velSpace := by
    rw [stab_shift_zero]; exact dual_velocity_mem hreg h0 hZ hA.stab_pos.le hfree
  obtain ⟨h1, h2, -⟩ := hB.dual_props hreg' hfree.stab_shift hZ'
  have h3 := (h.transport hreg h0 hA).1
  rw [← hn.2.2 A hA (p, u) h.1 h.2.1, h1 _ _ h3, stab_neg_right, mInner_sub_left,
    h2 _ hn.2.1 _ h3.1]
  ring

/-- The pairing at time `0`. -/
theorem dual_pairing_zero {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) (hZ : v 0 ∈ M.velSpace) {n : Conf ι ν × Conf ι ν}
    (hn : n.2 ∈ M.velSpace) {B : Conf ι ν →ₗ[ℝ] Conf ι ν} (hB : M.IsStableSlope q v B)
    {p u : Conf ι ν} (h : M.StableVec q v p u) :
    M.massInner n.1 p + M.massInner n.2 u = M.massInner (n.1 - B n.2) p := by
  obtain ⟨h1, h2, -⟩ := hB.dual_props hreg h0 hZ
  rw [h1 _ _ h, stab_neg_right, mInner_sub_left, h2 _ hn _ h.1]
  ring

/-- If no contracted stable vector is transverse to the hypersurface, the pairing with the conormal
is bounded by the position components at arbitrarily late times with one constant. -/
theorem dual_uniform_bound {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) (hZ : v 0 ∈ M.velSpace) (n : Conf ι ν × Conf ι ν)
    (hcon : ∀ p u, M.StableVec q v p u →
      (∀ ε > 0, ∃ T, ∀ t A, T ≤ t → M.IsTangent q v t A → M.massNorm (A (p, u)).1 < ε) →
      M.massInner n.1 p + M.massInner n.2 u = 0) :
    ∃ C, 0 ≤ C ∧ ∀ T : ℝ, ∃ t ≥ T, ∃ A, M.IsTangent q v t A ∧ ∀ p u, M.StableVec q v p u →
      (M.massInner n.1 p + M.massInner n.2 u) ^ 2 ≤
        C * M.massInner (A (p, u)).1 (A (p, u)).1 := by
  obtain ⟨B, hB, hBu, -⟩ := exists_stableSlope hreg h0 hZ
  -- free times in the intervals `(k, k + 1)`
  have hex : ∀ k : ℕ, ∃ t ∈ Ioo (k : ℝ) (k + 1), ∃ A, M.IsTangent q v t A := fun k => by
    obtain ⟨t, ht, hf⟩ := stab_exists_free_between hreg (Nat.cast_nonneg k) (lt_add_one (k : ℝ))
    exact ⟨t, ht, IsTangent.stab_exists hreg h0 ((Nat.cast_nonneg k).trans_lt ht.1) hf⟩
  choose τ hτ A hA using hex
  have hmono : Monotone τ := monotone_nat_of_le_succ fun k => by
    have h1 := (hτ k).2
    have h2 := (hτ (k + 1)).1
    push_cast at h2
    linarith
  -- the quadratic forms on `𝒵`
  let L : ℕ → M.velSpace →ₗ[ℝ] Conf ι ν := fun k =>
    (LinearMap.fst ℝ _ _).comp ((A k).comp ((LinearMap.id.prod (-B)).comp M.velSpace.subtype))
  have hL : ∀ k p, L k p = (A k (p.1, -B p.1)).1 := fun _ _ => rfl
  let G : ℕ → LinearMap.BilinForm ℝ M.velSpace := fun k => M.massForm.compl₁₂ (L k) (L k)
  have hG : ∀ k x y, G k x y = M.massInner (A k (x.1, -B x.1)).1 (A k (y.1, -B y.1)).1 := by
    intro k x y
    rw [← hL, ← hL, ← massForm_apply]
    rfl
  let f : M.velSpace →ₗ[ℝ] ℝ := (M.massForm n.1 - (M.massForm n.2).comp B).comp M.velSpace.subtype
  have hfa : ∀ x : M.velSpace, f x = M.massInner n.1 x.1 + M.massInner n.2 (-B x.1) := by
    intro x
    rw [stab_neg_right, ← sub_eq_add_neg, ← massForm_apply, ← massForm_apply]
    rfl
  have hanti : ∀ x, Antitone fun k => G k x x := by
    intro x k m hkm
    have h1 := (hB x.1 x.2).2.dual_norm_anti' hreg h0 (hmono hkm) (hA k) (hA m)
    have h2 := pow_le_pow_left₀ (dual_norm_nonneg _) h1 2
    rw [dual_norm_sq, dual_norm_sq] at h2
    simpa only [hG] using h2
  obtain ⟨C, hC, hbound⟩ := dual_form_bound G
    (fun k x y => by rw [hG, hG, mInner_comm])
    (fun k x => by rw [hG]; exact mInner_self_nonneg _) hanti f fun x hx => by
      rw [hfa]
      refine hcon _ _ (hB x.1 x.2).2 fun ε hε => ?_
      obtain ⟨k, hk⟩ := (hx.eventually (gt_mem_nhds (pow_pos hε 2))).exists
      rw [hG, ← stab_massNorm_lt hε] at hk
      exact ⟨τ k, fun t A' ht hA' =>
        ((hB x.1 x.2).2.dual_norm_anti' hreg h0 ht (hA k) hA').trans_lt hk⟩
  refine ⟨C, hC, fun T => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_ge T
  refine ⟨τ k, hk.trans (hτ k).1.le, A k, hA k, fun p u h => ?_⟩
  have h1 := hbound k ⟨p, h.1⟩
  rw [hfa, hG] at h1
  rwa [hBu p u h]

/-- Lemma 7.1 at the free times: `h_t = z_t - B_t w_t` for a conormal `n_t = (z_t, w_t)` with
`Q(n_0) ≤ -c₁` and `‖w_0‖ ≤ 1`. (1) `‖h_t‖` does not decrease and `‖h_0‖ ≥ c₁`. (2) For all stable
vectors `ξ` one has `|⟨n_0, ξ⟩| ≤ ‖h_t‖ ‖D S^t ξ‖_q`, with equality for a nonzero one, which is
the formula for the infimum. (3) `‖h_t‖ → ∞` exactly when some stable vector whose spatial part
is contracted to zero is transverse to the hypersurface. -/
theorem stable_duality {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) (hZ : v 0 ∈ M.velSpace) {n : ℝ → Conf ι ν × Conf ι ν}
    (hn0 : (n 0).1 ∈ M.velSpace ∧ (n 0).2 ∈ M.velSpace)
    (hn : ∀ t > 0, M.IsFree q t → IsConormalAt (M := M) q v t (n 0) (n t))
    {B : ℝ → Conf ι ν →ₗ[ℝ] Conf ι ν}
    (hB : ∀ t ≥ 0, M.IsFree q t → M.IsStableSlope (shift q t) (shift v t) (B t))
    {c₁ : ℝ} (hc : 0 < c₁) (hQ : M.massInner (n 0).1 (n 0).2 ≤ -c₁)
    (hw : M.massNorm (n 0).2 ≤ 1) :
    let hh : ℝ → Conf ι ν := fun t => (n t).1 - B t (n t).2
    (c₁ ≤ M.massNorm (hh 0) ∧
      ∀ t t', 0 ≤ t → t ≤ t' → M.IsFree q t → M.IsFree q t' →
        M.massNorm (hh t) ≤ M.massNorm (hh t')) ∧
    (∀ t A, M.IsTangent q v t A →
      (∀ p u, M.StableVec q v p u → |M.massInner (n 0).1 p + M.massInner (n 0).2 u| ≤
        M.massNorm (hh t) * M.massNorm (A (p, u)).1) ∧
      ∃ p u, M.StableVec q v p u ∧ M.massInner (n 0).1 p + M.massInner (n 0).2 u ≠ 0 ∧
        |M.massInner (n 0).1 p + M.massInner (n 0).2 u| =
          M.massNorm (hh t) * M.massNorm (A (p, u)).1) ∧
    ((∀ C : ℝ, ∃ T, ∀ t ≥ T, M.IsFree q t → C ≤ M.massNorm (hh t)) ↔
      ∃ p u, M.StableVec q v p u ∧ M.massInner (n 0).1 p + M.massInner (n 0).2 u ≠ 0 ∧
        ∀ ε > 0, ∃ T, ∀ t A, T ≤ t → M.IsTangent q v t A → M.massNorm (A (p, u)).1 < ε) := by
  intro hh
  have hB0 : M.IsStableSlope q v (B 0) := by
    have h := hB 0 le_rfl h0
    rwa [dual_shift_zero, dual_shift_zero] at h
  obtain ⟨hB0u, hB0s, hB0n⟩ := hB0.dual_props hreg h0 hZ
  have hh0m : hh 0 ∈ M.velSpace := M.velSpace.sub_mem hn0.1 (hB0 _ hn0.2).1
  have hpair0 : ∀ p u, M.StableVec q v p u →
      M.massInner (n 0).1 p + M.massInner (n 0).2 u = M.massInner (hh 0) p := fun p u h =>
    dual_pairing_zero hreg h0 hZ hn0.2 hB0 h
  have hpair : ∀ t A, M.IsTangent q v t A → ∀ p u, M.StableVec q v p u →
      M.massInner (n 0).1 p + M.massInner (n 0).2 u = M.massInner (hh t) (A (p, u)).1 :=
    fun t A hA p u h => dual_pairing hreg h0 hZ (hn t hA.stab_pos (hA.stab_free hreg h0))
      (hB t hA.stab_pos.le (hA.stab_free hreg h0)) hA h
  -- the lower bound at time zero
  have hlow : c₁ ≤ M.massNorm (hh 0) := by
    have h1 : c₁ ≤ -M.massInner (hh 0) (n 0).2 := by
      have h2 := hB0n _ hn0.2
      rw [← hB0s _ hn0.2 _ hn0.2] at h2
      change c₁ ≤ -M.massInner ((n 0).1 - B 0 (n 0).2) (n 0).2
      rw [mInner_sub_left]
      linarith
    calc c₁ ≤ |M.massInner (hh 0) (n 0).2| := h1.trans (neg_le_abs _)
      _ ≤ M.massNorm (hh 0) * M.massNorm (n 0).2 := dual_cauchy_schwarz _ _
      _ ≤ M.massNorm (hh 0) := mul_le_of_le_one_right (dual_norm_nonneg _) hw
  have hh0ne : hh 0 ≠ 0 := by
    intro h
    rw [h] at hlow
    unfold massNorm at hlow
    rw [mInner_zero_left, Real.sqrt_zero] at hlow
    linarith
  -- the inequality and the case of equality
  have hineq : ∀ t A, M.IsTangent q v t A → ∀ p u, M.StableVec q v p u →
      |M.massInner (n 0).1 p + M.massInner (n 0).2 u| ≤
        M.massNorm (hh t) * M.massNorm (A (p, u)).1 := fun t A hA p u h => by
    rw [hpair t A hA p u h]; exact dual_cauchy_schwarz _ _
  have heq : ∀ t A, M.IsTangent q v t A →
      ∃ p u, M.StableVec q v p u ∧ M.massInner (n 0).1 p + M.massInner (n 0).2 u ≠ 0 ∧
        |M.massInner (n 0).1 p + M.massInner (n 0).2 u| =
          M.massNorm (hh t) * M.massNorm (A (p, u)).1 := by
    intro t A hA
    have hfree := hA.stab_free hreg h0
    have hnt := hn t hA.stab_pos hfree
    have hhtm : hh t ∈ M.velSpace :=
      M.velSpace.sub_mem hnt.1 (hB t hA.stab_pos.le hfree _ hnt.2.1).1
    have hhtne : hh t ≠ 0 := by
      intro h
      have h1 := hpair t A hA _ _ (hB0 _ hh0m).2
      rw [hpair0 _ _ (hB0 _ hh0m).2, h, mInner_zero_left] at h1
      exact hh0ne (mInner_self_eq_zero.1 h1)
    obtain ⟨p, u, h1, h2⟩ := dual_exists_preimage hreg h0 hZ hA hhtm
    refine ⟨p, u, h1, ?_, ?_⟩
    · rw [hpair t A hA p u h1, h2]; exact (mInner_self_pos hhtne).ne'
    · rw [hpair t A hA p u h1, h2, abs_of_nonneg (mInner_self_nonneg _), ← dual_norm_sq, pow_two]
  refine ⟨⟨hlow, fun t t' ht htt hf hf' => ?_⟩, fun t A hA => ⟨hineq t A hA, heq t A hA⟩, ?_, ?_⟩
  · -- monotonicity
    rcases htt.eq_or_lt with rfl | htt
    · exact le_rfl
    obtain ⟨A', hA'⟩ := IsTangent.stab_exists hreg h0 (ht.trans_lt htt) hf'
    rcases ht.eq_or_lt with rfl | ht
    · have h1 := hineq t' A' hA' _ _ (hB0 _ hh0m).2
      rw [hpair0 _ _ (hB0 _ hh0m).2, abs_of_nonneg (mInner_self_nonneg _), ← dual_norm_sq,
        pow_two] at h1
      have h2 := (hB0 _ hh0m).2.dual_norm_anti hreg h0 hA'
      exact le_of_mul_le_mul_right
        (h1.trans (mul_le_mul_of_nonneg_left h2 (dual_norm_nonneg _))) (dual_norm_pos hh0ne)
    · obtain ⟨A, hA⟩ := IsTangent.stab_exists hreg h0 ht hf
      obtain ⟨p, u, h1, h2, h3⟩ := heq t A hA
      have h4 := hineq t' A' hA' p u h1
      have h5 := h1.dual_norm_anti' hreg h0 htt.le hA hA'
      have h6 : 0 < M.massNorm (A (p, u)).1 := by
        refine lt_of_le_of_ne (dual_norm_nonneg _) fun h => h2 ?_
        rw [← h, mul_zero] at h3
        exact abs_eq_zero.1 h3
      rw [h3] at h4
      exact le_of_mul_le_mul_right
        (h4.trans (mul_le_mul_of_nonneg_left h5 (dual_norm_nonneg _))) h6
  · -- divergence gives a transverse contracted vector
    intro hdiv
    by_contra hcon
    push Not at hcon
    obtain ⟨C, hC, hbd⟩ := dual_uniform_bound hreg h0 hZ (n 0) fun p u h hctr => by
      by_contra hne
      obtain ⟨ε, hε, h1⟩ := hcon p u h hne
      obtain ⟨T, hT⟩ := hctr ε hε
      obtain ⟨t, A, h2, h3, h4⟩ := h1 T
      exact absurd (hT t A h2 h3) (not_lt.2 h4)
    obtain ⟨T, hT⟩ := hdiv (C + 1)
    obtain ⟨t, ht, A, hA, h1⟩ := hbd T
    obtain ⟨p, u, h2, h3, h4⟩ := heq t A hA
    have h5 := h1 p u h2
    have h6 := hT t ht (hA.stab_free hreg h0)
    rw [← sq_abs, h4, mul_pow, dual_norm_sq (A (p, u)).1] at h5
    have h7 : 0 < M.massInner (A (p, u)).1 (A (p, u)).1 := by
      refine lt_of_le_of_ne (mInner_self_nonneg _) fun h => h3 ?_
      rw [← dual_norm_sq] at h
      rw [pow_eq_zero_iff two_ne_zero |>.1 h.symm, mul_zero] at h4
      exact abs_eq_zero.1 h4
    have h8 := le_of_mul_le_mul_right h5 h7
    nlinarith
  · -- a transverse contracted vector gives divergence
    rintro ⟨p, u, h1, h2, h3⟩ C
    have h4 : 0 < |M.massInner (n 0).1 p + M.massInner (n 0).2 u| := abs_pos.2 h2
    have hC : 0 < |C| + 1 := by positivity
    obtain ⟨T, hT⟩ := h3 _ (div_pos h4 hC)
    refine ⟨max T 1, fun t ht hf => ?_⟩
    obtain ⟨A, hA⟩ := IsTangent.stab_exists hreg h0
      (zero_lt_one.trans_le ((le_max_right _ _).trans ht)) hf
    have h5 := hT t A ((le_max_left _ _).trans ht) hA
    have h6 := hineq t A hA p u h1
    rw [lt_div_iff₀ hC] at h5
    by_contra hlt
    rw [not_le] at hlt
    have h7 : M.massNorm (hh t) ≤ |C| + 1 := by linarith [le_abs_self C]
    have h8 := mul_le_mul_of_nonneg_right h7 (dual_norm_nonneg (M := M) (A (p, u)).1)
    linarith

end Model

end HardBallsBox
