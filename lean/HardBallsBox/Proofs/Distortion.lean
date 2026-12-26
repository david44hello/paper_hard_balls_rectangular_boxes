-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.TwoPoint
public import HardBallsBox.Proofs.FluxLemma
public import HardBallsBox.Proofs.FreeInterval
public import HardBallsBox.Proofs.CollisionBound
public import Mathlib.Analysis.InnerProductSpace.Trace

/-!
# The distortion along a regular orbit

The Jacobian of the final position as a function of the initial velocity is differentiated along
tangent vectors that fix the final position.

The tangent map of a word is an operator-valued function of the state. Its derivative obeys a
recursion along the word: with a fixed clock every hit contributes one term, which is the trace of
an operator that depends only on the data of this hit. The trace is bounded by a quadratic form on
the unit vectors of a positive definite form, the sum of the slope of the point source before the
hit, the kick, and the slope of the focusing vectors after the hit. The directions of the velocity
and of the common drift do not contribute. In the other directions the terms with the change of
the reflection, of the hit time and of the kick are bounded by the power `-3/2` of the smallest
normal speed near the hit, because the slopes are bounded by the reciprocal of this speed, up to a
scalar from the free propagation to the final time.

In the flow direction the family of the tangent maps is explicit, by the invariance under the flow
and under a change of the speed.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Dist

/-! ### A bound for a trace -/

section Trace

/-- The trace is bounded by the quadratic form on the unit vectors of two orthogonal subspaces that
span the space. -/
theorem trace_le_of_orthogonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (U₁ U₂ : Submodule ℝ E) (hsup : U₁ ⊔ U₂ = ⊤)
    (horth : ∀ x ∈ U₁, ∀ y ∈ U₂, inner ℝ x y = 0) (T : E →ₗ[ℝ] E) {K : ℝ}
    (h₁ : ∀ x ∈ U₁, inner ℝ x x = (1 : ℝ) → |inner ℝ x (T x)| ≤ K)
    (h₂ : ∀ x ∈ U₂, inner ℝ x x = (1 : ℝ) → |inner ℝ x (T x)| ≤ K) :
    |LinearMap.trace ℝ E T| ≤ Module.finrank ℝ E * K := by
  classical
  let b₁ := stdOrthonormalBasis ℝ U₁
  let b₂ := stdOrthonormalBasis ℝ U₂
  let f : Fin (Module.finrank ℝ U₁) ⊕ Fin (Module.finrank ℝ U₂) → E :=
    Sum.elim (fun i => (b₁ i : E)) (fun i => (b₂ i : E))
  have hf : Orthonormal ℝ f := by
    rw [orthonormal_iff_ite]
    rintro (i | i) (j | j)
    · have := orthonormal_iff_ite.1 b₁.orthonormal i j
      simpa [f] using this
    · simpa [f] using horth _ (b₁ i).2 _ (b₂ j).2
    · simpa [f, real_inner_comm] using horth _ (b₁ j).2 _ (b₂ i).2
    · have := orthonormal_iff_ite.1 b₂.orthonormal i j
      simpa [f] using this
  have hspan : ⊤ ≤ Submodule.span ℝ (range f) := by
    have e₁ : U₁ ≤ Submodule.span ℝ (range f) := by
      intro x hx
      have h := b₁.sum_repr ⟨x, hx⟩
      have h' : x = ∑ i, b₁.repr ⟨x, hx⟩ i • (b₁ i : E) := by
        have := congrArg Subtype.val h
        simpa using this.symm
      rw [h']
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inl i, rfl⟩)
    have e₂ : U₂ ≤ Submodule.span ℝ (range f) := by
      intro x hx
      have h := b₂.sum_repr ⟨x, hx⟩
      have h' : x = ∑ i, b₂.repr ⟨x, hx⟩ i • (b₂ i : E) := by
        have := congrArg Subtype.val h
        simpa using this.symm
      rw [h']
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _
        (Submodule.subset_span ⟨Sum.inr i, rfl⟩)
    rw [← hsup]
    exact sup_le e₁ e₂
  let b := OrthonormalBasis.mk hf hspan
  have hb : ∀ i, |inner ℝ (b i) (T (b i))| ≤ K := by
    intro i
    have h1 : inner ℝ (b i) (b i) = (1 : ℝ) := by
      rw [real_inner_self_eq_norm_sq, b.orthonormal.1 i]; norm_num
    have h2 : b i = f i := by simp [b]
    rw [h2] at h1 ⊢
    rcases i with i | i
    · exact h₁ _ (b₁ i).2 h1
    · exact h₂ _ (b₂ i).2 h1
  rw [LinearMap.trace_eq_sum_inner T b]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun i _ => hb i).trans ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Module.finrank_eq_card_basis b.toBasis]

/-- The same with a positive definite bilinear form in place of the inner product. -/
theorem trace_le_of_form {E : Type*} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (h : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hsymm : ∀ x y, h x y = h y x) (hpos : ∀ x, x ≠ 0 → 0 < h x x)
    (U₁ U₂ : Submodule ℝ E) (hsup : U₁ ⊔ U₂ = ⊤) (horth : ∀ x ∈ U₁, ∀ y ∈ U₂, h x y = 0)
    (T : E →ₗ[ℝ] E) {K : ℝ} (h₁ : ∀ x ∈ U₁, h x x = 1 → |h x (T x)| ≤ K)
    (h₂ : ∀ x ∈ U₂, h x x = 1 → |h x (T x)| ≤ K) :
    |LinearMap.trace ℝ E T| ≤ Module.finrank ℝ E * K := by
  let c : InnerProductSpace.Core ℝ E :=
    { inner := fun x y => h x y
      conj_inner_symm := fun x y => hsymm y x
      re_inner_nonneg := fun x => by
        rcases eq_or_ne x 0 with rfl | hx
        · simp
        · exact (hpos x hx).le
      add_left := fun x y z => by simp
      smul_left := fun x y r => by simp
      definite := fun x hx => by
        by_contra hne
        exact (hpos x hne).ne' hx }
  exact @trace_le_of_orthogonal E c.toNormedAddCommGroup (InnerProductSpace.ofCore c.toCore) _
    U₁ U₂ hsup horth T K h₁ h₂

end Trace

/-! ### The derivative of the determinant -/

section Det

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The derivative of the logarithm of the determinant along a differentiable family of linear maps
is the trace of the derivative with the inverse. -/
theorem hasFDerivAt_log_det {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f : X → E →L[ℝ] E}
    {x : X} (hf : DifferentiableAt ℝ f x) (hdet : (f x).det ≠ 0) :
    DifferentiableAt ℝ (fun y => Real.log |(f y).det|) x ∧
      ∀ G : E →ₗ[ℝ] E, G ∘ₗ (f x).toLinearMap = LinearMap.id → ∀ ξ,
        fderiv ℝ (fun y => Real.log |(f y).det|) x ξ =
          LinearMap.trace ℝ E (G ∘ₗ (fderiv ℝ f x ξ).toLinearMap) := by
  have hd : ∀ A : E →L[ℝ] E, DifferentiableAt ℝ (fun A : E →L[ℝ] E => A.det) A := fun A =>
    (Flux.contDiff_det.differentiable one_ne_zero) A
  have h1 : HasFDerivAt (fun y => (f y).det)
      ((fderiv ℝ (fun A : E →L[ℝ] E => A.det) (f x)).comp (fderiv ℝ f x)) x :=
    (hd (f x)).hasFDerivAt.comp x hf.hasFDerivAt
  have h2 := h1.log hdet
  simp only [Real.log_abs]
  refine ⟨h2.differentiableAt, fun G hG ξ => ?_⟩
  rw [h2.fderiv]
  change ((f x).det)⁻¹ * fderiv ℝ (fun A : E →L[ℝ] E => A.det) (f x) (fderiv ℝ f x ξ) = _
  set S := fderiv ℝ f x ξ with hS
  -- the derivative of the determinant along a line
  have h3 : HasDerivAt (fun r : ℝ => f x + r • S) S 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const S).const_add (f x)
  have h4 : HasDerivAt (fun r : ℝ => (f x + r • S).det)
      (fderiv ℝ (fun A : E →L[ℝ] E => A.det) (f x) S) 0 := by
    have h5 : HasFDerivAt (fun A : E →L[ℝ] E => A.det)
        (fderiv ℝ (fun A : E →L[ℝ] E => A.det) (f x)) (f x + (0 : ℝ) • S) := by
      simpa using (hd (f x)).hasFDerivAt
    exact h5.comp_hasDerivAt (0 : ℝ) h3
  have hG' : (f x).toLinearMap ∘ₗ G = LinearMap.id := (LinearMap.comp_eq_id_comm ℝ E).1 hG
  classical
  let b := Module.finBasis ℝ E
  set m := LinearMap.toMatrix b b (G ∘ₗ S.toLinearMap) with hm
  have h6 : ∀ r : ℝ, (f x + r • S).det = (f x).det * (1 + r • m).det := by
    intro r
    have e1 : (f x + r • S).toLinearMap =
        (f x).toLinearMap ∘ₗ (LinearMap.id + r • (G ∘ₗ S.toLinearMap)) := by
      refine LinearMap.ext fun v => ?_
      have : f x (G (S v)) = S v := LinearMap.congr_fun hG' (S v)
      change f x v + r • S v = f x (v + r • G (S v))
      rw [map_add, map_smul, this]
    rw [ContinuousLinearMap.det, e1, LinearMap.det_comp, ContinuousLinearMap.det]
    congr 1
    rw [← LinearMap.det_toMatrix b, map_add, map_smul, LinearMap.toMatrix_id]
  obtain h7 := fun r : ℝ => Matrix.det_one_add_smul r m
  have h8 : HasDerivAt (fun r : ℝ => (f x + r • S).det) ((f x).det * m.trace) 0 := by
    simp_rw [h6, h7]
    have e2 : HasDerivAt (fun r : ℝ => 1 + m.trace * r +
        Polynomial.eval r (Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
          m.map Polynomial.C)).divX.divX * r ^ 2) (m.trace) 0 := by
      have a1 : HasDerivAt (fun r : ℝ => 1 + m.trace * r) m.trace 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul m.trace).const_add 1
      have a2 := ((Matrix.det (1 + (Polynomial.X : Polynomial ℝ) •
          m.map Polynomial.C)).divX.divX.hasDerivAt (0 : ℝ)).mul (hasDerivAt_pow 2 (0 : ℝ))
      refine (a1.add a2).congr_deriv ?_
      simp
    exact e2.const_mul _
  rw [h4.unique h8, LinearMap.trace_eq_matrix_trace ℝ b, ← hm, inv_mul_cancel_left₀ hdet]

end Det

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

open Rate Phys Comi Coll

/-! ### The tangent map as a function of the state -/

/-- The tangent map from a state up to the state just after the first hit, of the contact `c`. -/
@[expose] noncomputable def hitMap (c : M.Contact) (z : Conf ι ν × Conf ι ν) :
    (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) :=
  LinearMap.toContinuousLinearMap
    ((c.tangent (z.1 + c.hitTime z • z.2) z.2).comp (freeMap ι ν (c.hitTime z)))

/-- The tangent map over a given time after the hits of the contacts of a list. -/
@[expose] noncomputable def tanFun : List M.Contact → (Conf ι ν × Conf ι ν) × ℝ →
    (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)
  | [], y => LinearMap.toContinuousLinearMap (freeMap ι ν y.2)
  | c :: cs, y => (tanFun cs (c.hitState y.1, y.2 - c.hitTime y.1)).comp (hitMap c y.1)

theorem hitMap_apply (c : M.Contact) (z ξ : Conf ι ν × Conf ι ν) :
    hitMap c z ξ = (c.out (z.1 + c.hitTime z • z.2) (ξ.1 + c.hitTime z • ξ.2),
      c.out (z.1 + c.hitTime z • z.2) ξ.2 +
        c.kick (z.1 + c.hitTime z • z.2) z.2 (ξ.1 + c.hitTime z • ξ.2)) := rfl

theorem tanFun_nil (y : (Conf ι ν × Conf ι ν) × ℝ) (ξ : Conf ι ν × Conf ι ν) :
    tanFun ([] : List M.Contact) y ξ = (ξ.1 + y.2 • ξ.2, ξ.2) := rfl

theorem tanFun_cons (c : M.Contact) (cs : List M.Contact) (y : (Conf ι ν × Conf ι ν) × ℝ) :
    tanFun (c :: cs) y = (tanFun cs (c.hitState y.1, y.2 - c.hitTime y.1)).comp (hitMap c y.1) := rfl

theorem tanFun_eq (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    (tanFun (l.map Prod.fst) ((q, V), totalTime s l)).toLinearMap = tangentMap q V s l := by
  induction l with
  | nil =>
    intro q V s _
    rw [stab_totalTime_nil]
    rfl
  | cons a l ih =>
    intro q V s hF
    obtain ⟨-, -, h1, h2, h3⟩ := hF
    have h4 := ih _ _ _ h3
    refine LinearMap.ext fun ξ => ?_
    change tanFun (a.1 :: l.map Prod.fst) _ ξ = _
    rw [tanFun_cons, totalTime_cons]
    simp only
    rw [hitState_eq h1.1 h2, a.1.hitTime_eq h1.1 h2, add_sub_cancel_left,
      ContinuousLinearMap.comp_apply, hitMap_apply, a.1.hitTime_eq h1.1 h2]
    exact LinearMap.congr_fun h4 _

/-- The kick depends smoothly on the state. -/
theorem contDiffAt_kick (c : M.Contact) {x : Conf ι ν × Conf ι ν}
    {f g h : Conf ι ν × Conf ι ν → Conf ι ν} (hf : ContDiffAt ℝ ω f x) (hg : ContDiffAt ℝ ω g x)
    (hh : ContDiffAt ℝ ω h x) (hne : inner ℝ (c.rel (f x)) (c.e.relVel (g x)) ≠ 0) :
    ContDiffAt ℝ ω (fun y => c.kick (f y) (g y) (h y)) x := by
  have h1 := contDiffAt_rel c hf
  have h2 := contDiffAt_relVel c hg
  have h3 := contDiffAt_relVel c hh
  have h4 := h1.inner ℝ h2
  have h5 : ContDiffAt ℝ ω (fun y => c.contactVar (f y) (g y) (h y)) x := by
    have h6 := h3.add (((h4.inv hne).neg.mul (h1.inner ℝ h3)).smul h2)
    exact h6
  have hl : ∀ {k : Conf ι ν × Conf ι ν → EuclideanSpace ℝ (Fin ν)}, ContDiffAt ℝ ω k x →
      ContDiffAt ℝ ω (fun y => c.e.lift (k y)) x := fun hk =>
    (liftL c.e).contDiff.contDiffAt.comp x hk
  have h7 := (contDiffAt_const (c := -(2 / (2 * M.radius) ^ 2))).smul
    (((h2.inner ℝ h5).smul (hl h1)).add (h4.smul (hl h5)))
  exact h7

theorem contDiffAt_hitMap (c : M.Contact) {z : Conf ι ν × Conf ι ν}
    (h : ‖c.rel (z.1 + c.hitTime z • z.2)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (z.1 + c.hitTime z • z.2)) (c.e.relVel z.2) < 0)
    (ξ : Conf ι ν × Conf ι ν) : ContDiffAt ℝ ω (fun y => hitMap c y ξ) z := by
  have h1 := contDiffAt_hitTime c h h'
  have h2 := (contDiffAt_fst (𝕜 := ℝ) (n := ω) (p := z)).add (h1.smul contDiffAt_snd)
  have h3 : ContDiffAt ℝ ω (fun y => ξ.1 + c.hitTime y • ξ.2) z :=
    contDiffAt_const.add (h1.smul contDiffAt_const)
  exact (contDiffAt_out c h2 h3).prodMk ((contDiffAt_out c h2 contDiffAt_const).add
    (contDiffAt_kick c h2 contDiffAt_snd h3 h'.ne))

theorem differentiableAt_clm {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : X → (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)} {x : X}
    (h : ∀ ξ, ContDiffAt ℝ 1 (fun y => f y ξ) x) : DifferentiableAt ℝ f x := by
  have h1 : ContDiffWithinAt ℝ 1 f univ x :=
    contDiffWithinAt_clm_apply.2 fun ξ => (h ξ).contDiffWithinAt
  exact (contDiffWithinAt_univ.1 h1).differentiableAt one_ne_zero

theorem differentiableAt_hitMap (c : M.Contact) {z : Conf ι ν × Conf ι ν}
    (h : ‖c.rel (z.1 + c.hitTime z • z.2)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (z.1 + c.hitTime z • z.2)) (c.e.relVel z.2) < 0) :
    DifferentiableAt ℝ (hitMap c) z :=
  differentiableAt_clm fun ξ => (contDiffAt_hitMap c h h' ξ).of_le le_top

/-- The tangent map is differentiable along the word of a state. -/
theorem differentiableAt_tanFun (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ T : ℝ, DifferentiableAt ℝ (tanFun (l.map Prod.fst)) ((q, V), T) := by
  induction l with
  | nil =>
    intro q V s _ T
    refine differentiableAt_clm fun ξ => ?_
    have : ContDiff ℝ 1 fun y : (Conf ι ν × Conf ι ν) × ℝ => (ξ.1 + y.2 • ξ.2, ξ.2) := by
      fun_prop
    exact this.contDiffAt
  | cons a l ih =>
    intro q V s hF T
    obtain ⟨-, -, h1, h2, h3⟩ := hF
    have ht := a.1.hitTime_eq h1.1 h2
    have h1' : ‖a.1.rel ((q, V).1 + a.1.hitTime (q, V) • (q, V).2)‖ = 2 * M.radius := by
      rw [ht]; exact h1.1
    have h2' : inner ℝ (a.1.rel ((q, V).1 + a.1.hitTime (q, V) • (q, V).2))
        (a.1.e.relVel (q, V).2) < 0 := by
      rw [ht]; exact h2
    have h4 : DifferentiableAt ℝ a.1.hitState (q, V) :=
      (contDiffAt_hitState a.1 h1' h2').differentiableAt (by simp)
    have h5 : DifferentiableAt ℝ a.1.hitTime (q, V) :=
      (contDiffAt_hitTime a.1 h1' h2').differentiableAt (by simp)
    have h6 : DifferentiableAt ℝ (fun y : (Conf ι ν × Conf ι ν) × ℝ =>
        (a.1.hitState y.1, y.2 - a.1.hitTime y.1)) ((q, V), T) :=
      (DifferentiableAt.comp ((q, V), T) (g := a.1.hitState) h4 differentiableAt_fst).prodMk
        (differentiableAt_snd.sub (DifferentiableAt.comp ((q, V), T) (g := a.1.hitTime) h5
          differentiableAt_fst))
    have h7 := ih _ _ _ h3 (T - s)
    have h8 : (fun y : (Conf ι ν × Conf ι ν) × ℝ => (a.1.hitState y.1, y.2 - a.1.hitTime y.1))
        ((q, V), T) = ((q + s • V, a.1.out (q + s • V) V), T - s) := by
      simp only
      rw [hitState_eq h1.1 h2, ht]
    rw [← h8] at h7
    have h9 := DifferentiableAt.comp ((q, V), T) h7 h6
    have h10 : DifferentiableAt ℝ (fun y : (Conf ι ν × Conf ι ν) × ℝ => hitMap a.1 y.1)
        ((q, V), T) := DifferentiableAt.comp ((q, V), T) (g := hitMap a.1)
          (differentiableAt_hitMap a.1 h1' h2') differentiableAt_fst
    exact h9.clm_comp h10

/-! ### Invariance along the flow and under a change of the speed -/

/-- The velocity part of a tangent vector as a variation of the position. -/
@[expose] noncomputable def shiftL (ι : Type*) [Fintype ι] (ν : ℕ) :
    (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν) :=
  (ContinuousLinearMap.snd ℝ _ _).prod 0

theorem shiftL_apply (ξ : Conf ι ν × Conf ι ν) : shiftL ι ν ξ = (ξ.2, 0) := rfl

theorem hitTime_flow (c : M.Contact) {q V : Conf ι ν} (hU : c.e.relVel V ≠ 0) (u : ℝ) :
    c.hitTime (q + u • V, V) = c.hitTime (q, V) - u := by
  have hU' : ‖c.e.relVel V‖ ^ 2 ≠ 0 := by positivity
  rw [Contact.hitTime_def, Contact.hitTime_def]
  simp only
  rw [c.rel_add_smul, div_eq_iff hU', sub_mul, div_mul_cancel₀ _ hU', inner_add_left,
    real_inner_smul_left, real_inner_self_eq_norm_sq, norm_add_smul_sq]
  have : (inner ℝ (c.rel q) (c.e.relVel V) + u * ‖c.e.relVel V‖ ^ 2) ^ 2 -
      ‖c.e.relVel V‖ ^ 2 * (‖c.rel q‖ ^ 2 + 2 * u * inner ℝ (c.rel q) (c.e.relVel V) +
        u ^ 2 * ‖c.e.relVel V‖ ^ 2 - (2 * M.radius) ^ 2) =
      inner ℝ (c.rel q) (c.e.relVel V) ^ 2 -
        ‖c.e.relVel V‖ ^ 2 * (‖c.rel q‖ ^ 2 - (2 * M.radius) ^ 2) := by ring
  rw [this]
  ring

/-- The tangent map along the flow. -/
theorem tanFun_flow (l : List (M.Contact × ℝ)) {q V : Conf ι ν} {s : ℝ} (hF : Follows q V s l)
    (T u : ℝ) (ξ : Conf ι ν × Conf ι ν) :
    tanFun (l.map Prod.fst) ((q + u • V, V), T - u) (ξ.1 + u • ξ.2, ξ.2) =
      tanFun (l.map Prod.fst) ((q, V), T) ξ := by
  cases l with
  | nil =>
    rw [List.map_nil, tanFun_nil, tanFun_nil]
    exact Prod.ext (by simp only; module) rfl
  | cons a l =>
    have hU : a.1.e.relVel V ≠ 0 := by
      intro h0
      have := hF.2.2.2.1
      rw [h0, inner_zero_right] at this
      exact lt_irrefl _ this
    have h1 := hitTime_flow a.1 (q := q) hU u
    have h2 : ∀ (x y : Conf ι ν) (r : ℝ), x + u • y + (r - u) • y = x + r • y := fun x y r => by
      module
    rw [List.map_cons, tanFun_cons, tanFun_cons]
    simp only [ContinuousLinearMap.comp_apply, hitMap_apply, Contact.hitState, h1, h2,
      sub_sub_sub_cancel_right]

/-- The derivative of the tangent map along the flow. -/
theorem fderiv_tanFun_flow (l : List (M.Contact × ℝ)) {q V : Conf ι ν} {s : ℝ}
    (hF : Follows q V s l) (T : ℝ) :
    fderiv ℝ (tanFun (l.map Prod.fst)) ((q, V), T) ((V, 0), -1) =
      -(tanFun (l.map Prod.fst) ((q, V), T)).comp (shiftL ι ν) := by
  refine ContinuousLinearMap.ext fun ξ => ?_
  set f := tanFun (l.map Prod.fst) with hf
  have hd := differentiableAt_tanFun l q V s hF T
  have h1 : HasDerivAt (fun u : ℝ => (((q + u • V, V), T - u) : (Conf ι ν × Conf ι ν) × ℝ))
      ((V, 0), -1) 0 := by
    have a1 : HasDerivAt (fun u : ℝ => q + u • V) V 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const V).const_add q
    have a2 : HasDerivAt (fun u : ℝ => T - u) (-1) 0 := by
      simpa using (hasDerivAt_id (0 : ℝ)).const_sub T
    exact (a1.prodMk (hasDerivAt_const _ _)).prodMk a2
  have h2 : HasDerivAt (fun u : ℝ => f ((q + u • V, V), T - u))
      (fderiv ℝ f ((q, V), T) ((V, 0), -1)) 0 := by
    have a1 : HasFDerivAt f (fderiv ℝ f ((q, V), T)) ((q + (0 : ℝ) • V, V), T - 0) := by
      simpa using hd.hasFDerivAt
    exact a1.comp_hasDerivAt (0 : ℝ) h1
  have h3 : HasDerivAt (fun u : ℝ => ((ξ.1 + u • ξ.2, ξ.2) : Conf ι ν × Conf ι ν)) (ξ.2, 0) 0 := by
    have a1 : HasDerivAt (fun u : ℝ => ξ.1 + u • ξ.2) ξ.2 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ.2).const_add ξ.1
    exact a1.prodMk (hasDerivAt_const _ _)
  have h4 := h2.clm_apply h3
  have h5 : HasDerivAt (fun u : ℝ => f ((q + u • V, V), T - u) (ξ.1 + u • ξ.2, ξ.2)) 0 0 := by
    have : (fun u : ℝ => f ((q + u • V, V), T - u) (ξ.1 + u • ξ.2, ξ.2)) =
        fun _ => f ((q, V), T) ξ := funext fun u => tanFun_flow l hF T u ξ
    rw [this]
    exact hasDerivAt_const _ _
  have h6 := h4.unique h5
  simp only [zero_smul, add_zero, sub_zero] at h6
  change _ = -(f ((q, V), T) (shiftL ι ν ξ))
  rw [shiftL_apply]
  exact eq_neg_of_add_eq_zero_left h6

/-- The recursion for the derivative of the tangent map, with the clock kept fixed. -/
theorem fderiv_tanFun_cons {a : M.Contact × ℝ} {l : List (M.Contact × ℝ)} {q V : Conf ι ν} {s : ℝ}
    (hF : Follows q V s (a :: l)) (T : ℝ) (ζ : Conf ι ν × Conf ι ν) :
    fderiv ℝ (tanFun ((a :: l).map Prod.fst)) ((q, V), T) (ζ, 0) =
      (fderiv ℝ (tanFun (l.map Prod.fst)) ((q + s • V, a.1.out (q + s • V) V), T - s)
        (hitMap a.1 (q, V) ζ, 0)).comp (hitMap a.1 (q, V)) +
      (tanFun (l.map Prod.fst) ((q + s • V, a.1.out (q + s • V) V), T - s)).comp
        (fderiv ℝ (hitMap a.1) (q, V) ζ -
          a.1.hitVar (q + s • V) V (ζ.1 + s • ζ.2) • (shiftL ι ν).comp (hitMap a.1 (q, V))) := by
  obtain ⟨-, -, h1, h2, h3⟩ := hF
  have ht := a.1.hitTime_eq h1.1 h2
  have h1' : ‖a.1.rel ((q, V).1 + a.1.hitTime (q, V) • (q, V).2)‖ = 2 * M.radius := by
    rw [ht]; exact h1.1
  have h2' : inner ℝ (a.1.rel ((q, V).1 + a.1.hitTime (q, V) • (q, V).2))
      (a.1.e.relVel (q, V).2) < 0 := by
    rw [ht]; exact h2
  obtain ⟨Lσ, LH, hσ, hH, hLH⟩ := a.1.hasFDerivAt_hitState h1.1 h2
  have hσ' : Lσ ζ = a.1.hitVar (q + s • V) V (ζ.1 + s • ζ.2) := by
    obtain ⟨L', hL', hL''⟩ := a.1.hasFDerivAt_hitTime h1.1 h2
    rw [hσ.unique hL', ← hL'']
  set f := tanFun (l.map Prod.fst) with hf
  set y₁ : (Conf ι ν × Conf ι ν) × ℝ := ((q + s • V, a.1.out (q + s • V) V), T - s) with hy₁
  have hd : DifferentiableAt ℝ f y₁ := differentiableAt_tanFun l _ _ _ h3 _
  have e1 : HasFDerivAt (fun y : (Conf ι ν × Conf ι ν) × ℝ => (a.1.hitState y.1, y.2 - a.1.hitTime y.1))
      ((LH.comp (ContinuousLinearMap.fst ℝ _ _)).prod (ContinuousLinearMap.snd ℝ _ _ -
        Lσ.comp (ContinuousLinearMap.fst ℝ _ _))) ((q, V), T) :=
    (HasFDerivAt.comp ((q, V), T) (g := a.1.hitState)
      (show HasFDerivAt a.1.hitState LH (q, V) from hH) hasFDerivAt_fst).prodMk
      (hasFDerivAt_snd.sub (HasFDerivAt.comp ((q, V), T) (g := a.1.hitTime) hσ hasFDerivAt_fst))
  have e2 : (a.1.hitState (q, V), T - a.1.hitTime (q, V)) = y₁ := by
    rw [hitState_eq h1.1 h2, ht]
  have e3 : HasFDerivAt (fun y : (Conf ι ν × Conf ι ν) × ℝ =>
      f (a.1.hitState y.1, y.2 - a.1.hitTime y.1))
      ((fderiv ℝ f y₁).comp ((LH.comp (ContinuousLinearMap.fst ℝ _ _)).prod
        (ContinuousLinearMap.snd ℝ _ _ - Lσ.comp (ContinuousLinearMap.fst ℝ _ _)))) ((q, V), T) := by
    refine HasFDerivAt.comp ((q, V), T) (g := f) (g' := fderiv ℝ f y₁) ?_ e1
    simp only
    rw [e2]
    exact hd.hasFDerivAt
  have e4 : HasFDerivAt (fun y : (Conf ι ν × Conf ι ν) × ℝ => hitMap a.1 y.1)
      ((fderiv ℝ (hitMap a.1) (q, V)).comp (ContinuousLinearMap.fst ℝ _ _)) ((q, V), T) :=
    HasFDerivAt.comp ((q, V), T) (g := hitMap a.1)
      (differentiableAt_hitMap a.1 h1' h2').hasFDerivAt hasFDerivAt_fst
  have e5 := e3.clm_comp e4
  have e6 : tanFun ((a :: l).map Prod.fst) = fun y : (Conf ι ν × Conf ι ν) × ℝ =>
      (f (a.1.hitState y.1, y.2 - a.1.hitTime y.1)).comp (hitMap a.1 y.1) := rfl
  rw [e6, e5.fderiv]
  simp only
  rw [e2]
  refine ContinuousLinearMap.ext fun x => ?_
  have e7 : fderiv ℝ f y₁ (LH ζ, -Lσ ζ) = fderiv ℝ f y₁ (hitMap a.1 (q, V) ζ, 0) -
      Lσ ζ • (f y₁).comp (shiftL ι ν) := by
    have g1 : ((LH ζ, -Lσ ζ) : (Conf ι ν × Conf ι ν) × ℝ) = (hitMap a.1 (q, V) ζ, 0) +
        Lσ ζ • ((a.1.out (q + s • V) V, 0), -1) := by
      rw [hLH ζ]
      refine Prod.ext ?_ (by simp)
      rw [hitMap_apply, ht]
      rfl
    rw [g1, map_add, map_smul, fderiv_tanFun_flow l h3 (T - s), smul_neg, ← sub_eq_add_neg]
  have e8 : (0 : ℝ) - Lσ ζ = -Lσ ζ := zero_sub _
  change f y₁ (fderiv ℝ (hitMap a.1) (q, V) ζ x) +
    fderiv ℝ f y₁ (LH ζ, 0 - Lσ ζ) (hitMap a.1 (q, V) x) =
    fderiv ℝ f y₁ (hitMap a.1 (q, V) ζ, 0) (hitMap a.1 (q, V) x) +
      f y₁ (fderiv ℝ (hitMap a.1) (q, V) ζ x -
        a.1.hitVar (q + s • V) V (ζ.1 + s • ζ.2) • shiftL ι ν (hitMap a.1 (q, V) x))
  rw [e8, e7, ← hσ', map_sub, map_smul]
  change f y₁ (fderiv ℝ (hitMap a.1) (q, V) ζ x) +
    (fderiv ℝ f y₁ (hitMap a.1 (q, V) ζ, 0) (hitMap a.1 (q, V) x) -
      Lσ ζ • f y₁ (shiftL ι ν (hitMap a.1 (q, V) x))) = _
  rw [add_sub, add_sub, add_comm]

/-! ### Norms at a contact -/

theorem abs_mInner_le (x y : Conf ι ν) : |M.massInner x y| ≤ M.massNorm x * M.massNorm y := by
  rw [rate_mInner_eq, rate_massNorm_eq, rate_massNorm_eq]
  exact abs_real_inner_le_norm _ _

variable (M) in
/-- A constant that compares the masses and the diameter with `1`. -/
@[expose] def Comparable (K : ℝ) : Prop :=
  1 ≤ K ∧ 2 * M.radius ≤ K ∧ 1 ≤ K * (2 * M.radius) ∧
    ∀ e : M.Symbol, e.redMass ≤ K ∧ 1 ≤ K * e.redMass

variable (M) in
theorem exists_comparable : ∃ K, Comparable M K := by
  have hfin : ∃ K : ℝ, ∀ x : ι × ι, M.mass x.1 * M.mass x.2 / (M.mass x.1 + M.mass x.2) ≤ K ∧
      (M.mass x.1 * M.mass x.2 / (M.mass x.1 + M.mass x.2))⁻¹ ≤ K := by
    obtain ⟨K₁, h₁⟩ := (Set.finite_range fun x : ι × ι =>
      M.mass x.1 * M.mass x.2 / (M.mass x.1 + M.mass x.2)).bddAbove
    obtain ⟨K₂, h₂⟩ := (Set.finite_range fun x : ι × ι =>
      (M.mass x.1 * M.mass x.2 / (M.mass x.1 + M.mass x.2))⁻¹).bddAbove
    exact ⟨max K₁ K₂, fun x => ⟨(h₁ ⟨x, rfl⟩).trans (le_max_left _ _),
      (h₂ ⟨x, rfl⟩).trans (le_max_right _ _)⟩⟩
  obtain ⟨K₀, hK₀⟩ := hfin
  have hr := M.radius_pos
  set K := max (max 1 (2 * M.radius)) (max (2 * M.radius)⁻¹ K₀) with hK
  have k1 : 1 ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have k2 : 2 * M.radius ≤ K := (le_max_right _ _).trans (le_max_left _ _)
  have k3 : (2 * M.radius)⁻¹ ≤ K := (le_max_left _ _).trans (le_max_right _ _)
  have k4 : K₀ ≤ K := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨K, k1, k2, ?_, fun e => ⟨((hK₀ (e.i, e.j)).1).trans k4, ?_⟩⟩
  · calc (1 : ℝ) = (2 * M.radius)⁻¹ * (2 * M.radius) := by field_simp
      _ ≤ K * (2 * M.radius) := by gcongr
  · have h1 := redMass_pos e
    calc (1 : ℝ) = e.redMass⁻¹ * e.redMass := by field_simp
      _ ≤ K * e.redMass := by
        gcongr
        exact ((hK₀ (e.i, e.j)).2).trans k4

theorem norm_relVel_le {K : ℝ} (hK : Comparable M K) (e : M.Symbol) (w : Conf ι ν) :
    ‖e.relVel w‖ ≤ K * M.massNorm w := by
  obtain ⟨k1, -, -, k4⟩ := hK
  obtain ⟨m1, m2⟩ := k4 e
  have hμ := redMass_pos e
  have h1 : e.redMass * ‖e.relVel w‖ ^ 2 ≤ M.massInner w w := by
    have h2 := mInner_self_nonneg (M := M) (w - e.lift (e.relVel w))
    rw [mInner_sub_left, mInner_sub_right, mInner_sub_right, mInner_comm (e.lift _) w, mInner_lift,
      mInner_lift, relVel_lift, real_inner_self_eq_norm_sq] at h2
    linarith
  rw [← rate_massNorm_sq] at h1
  have hn := rate_massNorm_nonneg (M := M) w
  refine le_of_sq_le_sq ?_ (by positivity)
  calc ‖e.relVel w‖ ^ 2 ≤ K * e.redMass * ‖e.relVel w‖ ^ 2 := by
        nlinarith [sq_nonneg ‖e.relVel w‖]
    _ = K * (e.redMass * ‖e.relVel w‖ ^ 2) := by ring
    _ ≤ K * M.massNorm w ^ 2 := by gcongr
    _ ≤ K * (K * M.massNorm w ^ 2) := by
        have : 0 ≤ K * M.massNorm w ^ 2 := by positivity
        nlinarith
    _ = (K * M.massNorm w) ^ 2 := by ring

theorem massNorm_lift_le {K : ℝ} (hK : Comparable M K) (e : M.Symbol)
    (u : EuclideanSpace ℝ (Fin ν)) : M.massNorm (e.lift u) ≤ K * ‖u‖ := by
  obtain ⟨k1, -, -, k4⟩ := hK
  obtain ⟨m1, m2⟩ := k4 e
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [rate_massNorm_sq, mInner_lift, relVel_lift, real_inner_self_eq_norm_sq, mul_pow]
  gcongr
  nlinarith

/-- The variation at the contact, compared with the relative position variation. -/
theorem norm_contactVar_le (c : M.Contact) (q V x : Conf ι ν) (h : ‖c.rel q‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel q) (c.e.relVel V) < 0) :
    |c.hitVar q V x| * -inner ℝ (c.rel q) (c.e.relVel V) ≤ 2 * M.radius * ‖c.e.relVel x‖ ∧
    -inner ℝ (c.rel q) (c.e.relVel V) * ‖c.contactVar q V x‖ ≤
      2 * (2 * M.radius) * ‖c.e.relVel V‖ * ‖c.e.relVel x‖ ∧
    |c.hitVar q V x| * ‖c.e.relVel V‖ ≤ ‖c.contactVar q V x‖ + ‖c.e.relVel x‖ := by
  have hr := M.radius_pos
  have hσ : 0 < -inner ℝ (c.rel q) (c.e.relVel V) := by linarith
  have h1 : -inner ℝ (c.rel q) (c.e.relVel V) ≤ 2 * M.radius * ‖c.e.relVel V‖ := by
    rw [← h]
    exact (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
  have h2 : |c.hitVar q V x| * -inner ℝ (c.rel q) (c.e.relVel V) ≤
      2 * M.radius * ‖c.e.relVel x‖ := by
    have h3 : c.hitVar q V x * -inner ℝ (c.rel q) (c.e.relVel V) =
        inner ℝ (c.rel q) (c.e.relVel x) := by
      rw [Contact.hitVar_apply]
      have := h'.ne
      field_simp
    calc |c.hitVar q V x| * -inner ℝ (c.rel q) (c.e.relVel V)
        = |inner ℝ (c.rel q) (c.e.relVel x)| := by rw [← h3, abs_mul, abs_of_pos hσ]
      _ ≤ _ := by rw [← h]; exact abs_real_inner_le_norm _ _
  refine ⟨h2, ?_, ?_⟩
  · rw [Contact.contactVar_apply]
    have h4 : ‖c.e.relVel x + c.hitVar q V x • c.e.relVel V‖ ≤
        ‖c.e.relVel x‖ + |c.hitVar q V x| * ‖c.e.relVel V‖ := by
      refine (norm_add_le _ _).trans ?_
      rw [norm_smul, Real.norm_eq_abs]
    calc -inner ℝ (c.rel q) (c.e.relVel V) * ‖c.e.relVel x + c.hitVar q V x • c.e.relVel V‖
        ≤ -inner ℝ (c.rel q) (c.e.relVel V) *
            (‖c.e.relVel x‖ + |c.hitVar q V x| * ‖c.e.relVel V‖) := by gcongr
      _ = -inner ℝ (c.rel q) (c.e.relVel V) * ‖c.e.relVel x‖ +
            |c.hitVar q V x| * -inner ℝ (c.rel q) (c.e.relVel V) * ‖c.e.relVel V‖ := by ring
      _ ≤ 2 * M.radius * ‖c.e.relVel V‖ * ‖c.e.relVel x‖ +
            2 * M.radius * ‖c.e.relVel x‖ * ‖c.e.relVel V‖ := by gcongr
      _ = _ := by ring
  · have h4 : c.hitVar q V x • c.e.relVel V = c.contactVar q V x - c.e.relVel x := by
      rw [Contact.contactVar_apply]; abel
    calc |c.hitVar q V x| * ‖c.e.relVel V‖ = ‖c.contactVar q V x - c.e.relVel x‖ := by
          rw [← h4, norm_smul, Real.norm_eq_abs]
      _ ≤ _ := norm_sub_le _ _

theorem massNorm_kick_le {K : ℝ} (hK : Comparable M K) (c : M.Contact) (q V x : Conf ι ν)
    (h : ‖c.rel q‖ = 2 * M.radius) (hV : ‖c.e.relVel V‖ ≤ K) :
    M.massNorm (c.kick q V x) ≤ 4 * K ^ 3 * ‖c.contactVar q V x‖ := by
  have hr := M.radius_pos
  have hK' := hK
  obtain ⟨k1, k2, k3, -⟩ := hK
  have h1 : |inner ℝ (c.e.relVel V) (c.contactVar q V x)| ≤ K * ‖c.contactVar q V x‖ :=
    (abs_real_inner_le_norm _ _).trans (by gcongr)
  have h2 : |inner ℝ (c.rel q) (c.e.relVel V)| ≤ 2 * M.radius * K := by
    refine (abs_real_inner_le_norm _ _).trans ?_
    rw [h]; gcongr
  have h3 := massNorm_lift_le hK' c.e (c.rel q)
  have h4 := massNorm_lift_le hK' c.e (c.contactVar q V x)
  rw [h] at h3
  have hinv : 2 / (2 * M.radius) ^ 2 * (2 * M.radius) ≤ 2 * K := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    nlinarith
  rw [Contact.kick_apply, rate_massNorm_smul, abs_neg, abs_of_nonneg (by positivity)]
  have hn := norm_nonneg (c.contactVar q V x)
  have hl1 := rate_massNorm_nonneg (M := M) (c.e.lift (c.rel q))
  have hl2 := rate_massNorm_nonneg (M := M) (c.e.lift (c.contactVar q V x))
  calc 2 / (2 * M.radius) ^ 2 * M.massNorm (inner ℝ (c.e.relVel V) (c.contactVar q V x) •
        c.e.lift (c.rel q) + inner ℝ (c.rel q) (c.e.relVel V) • c.e.lift (c.contactVar q V x))
      ≤ 2 / (2 * M.radius) ^ 2 * (K * ‖c.contactVar q V x‖ * (K * (2 * M.radius)) +
          2 * M.radius * K * (K * ‖c.contactVar q V x‖)) := by
        refine mul_le_mul_of_nonneg_left ((rate_massNorm_add_le _ _).trans ?_) (by positivity)
        rw [rate_massNorm_smul, rate_massNorm_smul]
        gcongr
    _ = 2 / (2 * M.radius) ^ 2 * (2 * M.radius) * (2 * K ^ 2 * ‖c.contactVar q V x‖) := by ring
    _ ≤ 2 * K * (2 * K ^ 2 * ‖c.contactVar q V x‖) := by gcongr
    _ = _ := by ring

variable (M) in
/-- The coefficient of the quadratic form of the kick. -/
@[expose] noncomputable def kc (c : M.Contact) : ℝ := 2 * c.e.redMass / (2 * M.radius) ^ 2

theorem kc_bounds {K : ℝ} (hK : Comparable M K) (c : M.Contact) :
    0 < kc M c ∧ kc M c ≤ 2 * K ^ 3 ∧ 1 ≤ K ^ 3 * kc M c := by
  have hr := M.radius_pos
  obtain ⟨k1, k2, k3, k4⟩ := hK
  obtain ⟨m1, m2⟩ := k4 c.e
  have hμ := redMass_pos c.e
  unfold kc
  refine ⟨by positivity, ?_, ?_⟩
  · rw [div_le_iff₀ (by positivity)]
    have h1 : 1 ≤ (K * (2 * M.radius)) ^ 2 := one_le_pow₀ k3
    calc 2 * c.e.redMass ≤ 2 * K * 1 := by linarith
      _ ≤ 2 * K * (K * (2 * M.radius)) ^ 2 := by gcongr
      _ = _ := by ring
  · rw [← mul_div_assoc, le_div_iff₀ (by positivity), one_mul]
    calc (2 * M.radius) ^ 2 ≤ K ^ 2 := by gcongr
      _ = K ^ 2 * 1 := by ring
      _ ≤ K ^ 2 * (2 * (K * c.e.redMass)) := by gcongr; linarith
      _ = _ := by ring

/-- The quadratic form of the kick. -/
theorem mInner_out_kick' (c : M.Contact) (q V w p : Conf ι ν) (h : ‖c.rel q‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel q) (c.e.relVel V) < 0) :
    M.massInner (c.out q w) (c.kick q V p) =
      kc M c * -inner ℝ (c.rel q) (c.e.relVel V) *
        inner ℝ (c.contactVar q V w) (c.contactVar q V p) := by
  rw [mInner_out_kick c q V w p h h'.ne, kc]
  ring

/-- The kick in terms of its quadratic form. -/
theorem kick_sq_le {K : ℝ} (hK : Comparable M K) (c : M.Contact) (q V x : Conf ι ν)
    (h : ‖c.rel q‖ = 2 * M.radius) (hV : ‖c.e.relVel V‖ ≤ K) {g : ℝ} (hg : 0 < g)
    (h' : g ≤ -inner ℝ (c.rel q) (c.e.relVel V)) :
    M.massInner (c.kick q V x) (c.kick q V x) ≤
      16 * K ^ 9 / g * M.massInner (c.out q x) (c.kick q V x) := by
  obtain ⟨a1, a2, a3⟩ := kc_bounds hK c
  have k1 := hK.1
  rw [mInner_out_kick' c q V x x h (by linarith), ← rate_massNorm_sq, real_inner_self_eq_norm_sq]
  have h1 := massNorm_kick_le hK c q V x h hV
  have h2 := rate_massNorm_nonneg (M := M) (c.kick q V x)
  have hn := norm_nonneg (c.contactVar q V x)
  calc M.massNorm (c.kick q V x) ^ 2 ≤ (4 * K ^ 3 * ‖c.contactVar q V x‖) ^ 2 := by gcongr
    _ = 16 * K ^ 6 * ‖c.contactVar q V x‖ ^ 2 * 1 * 1 := by ring
    _ ≤ 16 * K ^ 6 * ‖c.contactVar q V x‖ ^ 2 * (K ^ 3 * kc M c) *
        (-inner ℝ (c.rel q) (c.e.relVel V) / g) := by
        gcongr
        rwa [one_le_div hg]
    _ = _ := by ring

/-- Near a state with a transverse hit all states have a transverse hit of the same contact. -/
theorem eventually_hit (c : M.Contact) {z : Conf ι ν × Conf ι ν}
    (h : ‖c.rel (z.1 + c.hitTime z • z.2)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (z.1 + c.hitTime z • z.2)) (c.e.relVel z.2) < 0) :
    ∀ᶠ y in 𝓝 z, ‖c.rel (y.1 + c.hitTime y • y.2)‖ = 2 * M.radius ∧
      inner ℝ (c.rel (y.1 + c.hitTime y • y.2)) (c.e.relVel y.2) < 0 := by
  have hU : c.e.relVel z.2 ≠ 0 := by
    intro h0; rw [h0, inner_zero_right] at h'; exact lt_irrefl _ h'
  have hd : 0 < inner ℝ (c.rel z.1) (c.e.relVel z.2) ^ 2 -
      ‖c.e.relVel z.2‖ ^ 2 * (‖c.rel z.1‖ ^ 2 - (2 * M.radius) ^ 2) := by
    rw [c.disc_eq h]; have := h'.ne; positivity
  have hc1 : Continuous fun y : Conf ι ν × Conf ι ν => c.e.relVel y.2 :=
    (relL c.e).continuous.comp continuous_snd
  have hc2 : Continuous fun y : Conf ι ν × Conf ι ν => c.rel y.1 :=
    c.continuous_rel.comp continuous_fst
  have e1 : ∀ᶠ y : Conf ι ν × Conf ι ν in 𝓝 z, c.e.relVel y.2 ≠ 0 :=
    hc1.continuousAt.eventually_ne hU
  have hc3 : Continuous fun y : Conf ι ν × Conf ι ν => inner ℝ (c.rel y.1) (c.e.relVel y.2) ^ 2 -
      ‖c.e.relVel y.2‖ ^ 2 * (‖c.rel y.1‖ ^ 2 - (2 * M.radius) ^ 2) := by
    fun_prop
  have e2 := hc3.continuousAt.eventually (lt_mem_nhds hd)
  filter_upwards [e1, e2] with y h1 h2
  exact c.hitTime_spec (q := y.1) (V := y.2) h1 h2

/-- The variation of the reflection, for the variation `η` of the relative position. -/
@[expose] noncomputable def reflVar (c : M.Contact) (q : Conf ι ν) (η : EuclideanSpace ℝ (Fin ν))
    (x : Conf ι ν) : Conf ι ν :=
  -((2 / (2 * M.radius) ^ 2) • (inner ℝ η (c.e.relVel x) • c.e.lift (c.rel q) +
    inner ℝ (c.rel q) (c.e.relVel x) • c.e.lift η))

theorem mInner_out_reflVar (c : M.Contact) (q x : Conf ι ν) (η : EuclideanSpace ℝ (Fin ν))
    (h : ‖c.rel q‖ = 2 * M.radius) (hη : inner ℝ (c.rel q) η = 0) :
    M.massInner (c.out q x) (reflVar c q η x) = 0 := by
  have h1 : inner ℝ (c.e.relVel (c.out q x)) (c.rel q) = -inner ℝ (c.rel q) (c.e.relVel x) := by
    rw [real_inner_comm, c.inner_rel_out q x h]
  have h2 : inner ℝ (c.e.relVel (c.out q x)) η = inner ℝ η (c.e.relVel x) := by
    rw [relVel_out, inner_sub_left, real_inner_smul_left, hη, real_inner_comm]; ring
  rw [reflVar, ← neg_one_smul ℝ, mInner_smul_right, mInner_smul_right, mInner_add_right,
    mInner_smul_right, mInner_smul_right, mInner_lift, mInner_lift, h1, h2]
  ring

/-- A line of states and the hit time along it. -/
theorem line_hasDerivAt (z ζ : Conf ι ν × Conf ι ν) :
    HasDerivAt (fun r : ℝ => z + r • ζ) ζ 0 := by
  simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ζ).const_add z

theorem comp_line {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : Conf ι ν × Conf ι ν → F}
    {z : Conf ι ν × Conf ι ν} {f' : (Conf ι ν × Conf ι ν) →L[ℝ] F} (hf : HasFDerivAt f f' z)
    (ζ : Conf ι ν × Conf ι ν) : HasDerivAt (fun r : ℝ => f (z + r • ζ)) (f' ζ) 0 := by
  have h1 : HasFDerivAt f f' (z + (0 : ℝ) • ζ) := by rw [zero_smul, add_zero]; exact hf
  exact h1.comp_hasDerivAt (0 : ℝ) (line_hasDerivAt z ζ)

theorem hitTime_line (c : M.Contact) {q V : Conf ι ν} {s : ℝ}
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) (ζ : Conf ι ν × Conf ι ν) :
    HasDerivAt (fun r : ℝ => c.hitTime ((q, V) + r • ζ))
      (c.hitVar (q + s • V) V (ζ.1 + s • ζ.2)) 0 := by
  obtain ⟨L', hL', hL''⟩ := c.hasFDerivAt_hitTime h h'
  exact (comp_line hL' ζ).congr_deriv (hL'' ζ.1 ζ.2)

theorem fst_hasDerivAt {f : ℝ → Conf ι ν × Conf ι ν} {f' : Conf ι ν × Conf ι ν}
    (hf : HasDerivAt f f' 0) : HasDerivAt (fun r => (f r).1) f'.1 0 :=
  (ContinuousLinearMap.fst ℝ (Conf ι ν) (Conf ι ν)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf

theorem snd_hasDerivAt {f : ℝ → Conf ι ν × Conf ι ν} {f' : Conf ι ν × Conf ι ν}
    (hf : HasDerivAt f f' 0) : HasDerivAt (fun r => (f r).2) f'.2 0 :=
  (ContinuousLinearMap.snd ℝ (Conf ι ν) (Conf ι ν)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf

theorem relVel_hasDerivAt (e : M.Symbol) {f : ℝ → Conf ι ν} {f' : Conf ι ν}
    (hf : HasDerivAt f f' 0) : HasDerivAt (fun r => e.relVel (f r)) (e.relVel f') 0 :=
  (relL e).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf

theorem lift_hasDerivAt (e : M.Symbol) {f : ℝ → EuclideanSpace ℝ (Fin ν)}
    {f' : EuclideanSpace ℝ (Fin ν)} (hf : HasDerivAt f f' 0) :
    HasDerivAt (fun r => e.lift (f r)) (e.lift f') 0 :=
  (liftL e).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hf

/-- The relative position at the hit along a line of states. -/
theorem rel_line (c : M.Contact) {q V : Conf ι ν} {s : ℝ}
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) (ζ : Conf ι ν × Conf ι ν) :
    HasDerivAt (fun r : ℝ => c.rel (((q, V) + r • ζ).1 + c.hitTime ((q, V) + r • ζ) •
      ((q, V) + r • ζ).2)) (c.contactVar (q + s • V) V (ζ.1 + s • ζ.2)) 0 := by
  have ht : c.hitTime (q, V) = s := c.hitTime_eq h h'
  have h1 := fst_hasDerivAt (line_hasDerivAt ((q, V) : Conf ι ν × Conf ι ν) ζ)
  have h2 := snd_hasDerivAt (line_hasDerivAt ((q, V) : Conf ι ν × Conf ι ν) ζ)
  have h0 : ((q, V) : Conf ι ν × Conf ι ν) + (0 : ℝ) • ζ = (q, V) := by
    rw [zero_smul, add_zero]
  have h20 := (hitTime_line c h h' ζ).fun_smul h2
  rw [h0, ht] at h20
  have h3 := h1.fun_add h20
  have h4 := (relVel_hasDerivAt c.e h3).sub_const (M.shiftVec c.n)
  have h5 : c.e.relVel (ζ.1 + (s • ζ.2 + c.hitVar (q + s • V) V (ζ.1 + s • ζ.2) • V)) =
      c.contactVar (q + s • V) V (ζ.1 + s • ζ.2) := by
    rw [Contact.contactVar_apply]
    simp only [map_add, map_smul]
    abel
  rw [h5] at h4
  exact h4

/-- The derivative of the pairing in the mass metric. -/
theorem mInner_hasDerivAt {f g : ℝ → Conf ι ν} {f' g' : Conf ι ν} (hf : HasDerivAt f f' 0)
    (hg : HasDerivAt g g' 0) : HasDerivAt (fun r => M.massInner (f r) (g r))
      (M.massInner (f 0) g' + M.massInner f' (g 0)) 0 := by
  have h1 := HasDerivAt.fun_sum (u := Finset.univ) fun (i : ι) _ =>
    ((hasDerivAt_pi.1 hf i).inner ℝ (hasDerivAt_pi.1 hg i)).const_mul (M.mass i)
  refine h1.congr_deriv ?_
  unfold massInner
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The spatial part of the variation of the tangent map of one hit. -/
theorem hit_variation_fst (c : M.Contact) {q V : Conf ι ν} {s : ℝ}
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) (ζ ξ : Conf ι ν × Conf ι ν)
    {D : Conf ι ν × Conf ι ν} (hφ : HasDerivAt (fun r : ℝ => hitMap c ((q, V) + r • ζ) ξ) D 0) :
    D.1 = c.hitVar (q + s • V) V (ζ.1 + s • ζ.2) • c.out (q + s • V) ξ.2 +
      reflVar c (q + s • V) (c.contactVar (q + s • V) V (ζ.1 + s • ζ.2)) (ξ.1 + s • ξ.2) := by
  have ht : c.hitTime (q, V) = s := c.hitTime_eq h h'
  have hline0 : ((q, V) : Conf ι ν × Conf ι ν) + (0 : ℝ) • ζ = (q, V) := by simp
  have hYY := rel_line c h h' ζ
  have hZZ : HasDerivAt (fun r : ℝ => ξ.1 + c.hitTime ((q, V) + r • ζ) • ξ.2)
      (c.hitVar (q + s • V) V (ζ.1 + s • ζ.2) • ξ.2) 0 :=
    ((hitTime_line c h h' ζ).smul_const ξ.2).const_add ξ.1
  have a1 := fst_hasDerivAt hφ
  have a2 := hZZ.sub (((hYY.inner ℝ (relVel_hasDerivAt c.e hZZ)).const_mul
    (2 / (2 * M.radius) ^ 2)).smul (lift_hasDerivAt c.e hYY))
  have a3 := a2.congr_of_eventuallyEq (f₁ := fun r : ℝ => (hitMap c ((q, V) + r • ζ) ξ).1)
    (Eventually.of_forall fun r => by
      simp only [hitMap_apply]
      rw [c.out_eq]
      rfl)
  rw [a1.unique a3]
  simp only [hline0, ht]
  rw [c.out_eq, reflVar]
  simp only [map_smul, real_inner_smul_right]
  module

/-- **The contribution of one hit.** The variation of the tangent map up to the state after the hit,
with a fixed clock, along the tangent vector `ζ` with the spatial part `p` and the velocity part
`w` at the hit, paired with the spatial part of the image and with an arbitrary vector `b`. -/
theorem hit_variation (c : M.Contact) {q V : Conf ι ν} {s : ℝ}
    (h : ‖c.rel (q + s • V)‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0) (ζ ξ : Conf ι ν × Conf ι ν)
    (b : Conf ι ν) :
    let Q := q + s • V
    let p := ζ.1 + s • ζ.2
    let z := ξ.1 + s • ξ.2
    let η := c.contactVar Q V p
    let τ := c.hitVar Q V p
    let Y := c.contactVar Q V z
    let α := c.hitVar Q V z
    let L := (fderiv ℝ (hitMap c) (q, V) ζ - τ • (shiftL ι ν).comp (hitMap c (q, V))) ξ
    M.massInner (c.out Q z) L.2 + M.massInner b L.1 =
      -kc M c * ((inner ℝ η (c.e.relVel V) + inner ℝ (c.rel Q) (c.e.relVel ζ.2)) * inner ℝ Y Y -
        2 * (inner ℝ η Y + α * inner ℝ (c.rel Q) (c.e.relVel ζ.2)) * inner ℝ Y (c.e.relVel V) +
        2 * inner ℝ (c.rel Q) (c.e.relVel V) * α * inner ℝ Y (c.e.relVel ζ.2)) +
      τ * M.massInner (c.out Q ξ.2) (c.kick Q V z) -
      M.massInner (reflVar c Q η z) (c.out Q ξ.2 + c.kick Q V z) +
      M.massInner b (reflVar c Q η z) - τ * M.massInner b (c.kick Q V z) := by
  intro Q p z η τ Y α L
  have ht : c.hitTime (q, V) = s := c.hitTime_eq h h'
  have h1' : ‖c.rel ((q, V).1 + c.hitTime (q, V) • (q, V).2)‖ = 2 * M.radius := by
    rw [ht]; exact h
  have h2' : inner ℝ (c.rel ((q, V).1 + c.hitTime (q, V) • (q, V).2)) (c.e.relVel (q, V).2) < 0 := by
    rw [ht]; exact h'
  set y := c.rel Q with hy
  set U := c.e.relVel V with hU
  set A := inner ℝ y U with hA
  have hA0 : A < 0 := h'
  set D := fderiv ℝ (hitMap c) (q, V) ζ ξ with hD
  -- the line of states
  have hline0 : ((q, V) : Conf ι ν × Conf ι ν) + (0 : ℝ) • ζ = (q, V) := by simp
  have hφ : HasDerivAt (fun r : ℝ => hitMap c ((q, V) + r • ζ) ξ) D 0 := by
    have a2 := (comp_line (differentiableAt_hitMap c h1' h2').hasFDerivAt ζ).clm_apply
      (hasDerivAt_const (0 : ℝ) ξ)
    simpa using a2
  have hD1 : D.1 = τ • c.out Q ξ.2 + reflVar c Q η z := hit_variation_fst c h h' ζ ξ hφ
  have hτ : HasDerivAt (fun r : ℝ => c.hitTime ((q, V) + r • ζ)) τ 0 := hitTime_line c h h' ζ
  set yy : ℝ → EuclideanSpace ℝ (Fin ν) := fun r =>
    c.rel (((q, V) + r • ζ).1 + c.hitTime ((q, V) + r • ζ) • ((q, V) + r • ζ).2) with hyy
  have hyy0 : yy 0 = y := by simp only [hyy, hline0, ht]; rfl
  have hYY : HasDerivAt yy η 0 := rel_line c h h' ζ
  set uu : ℝ → EuclideanSpace ℝ (Fin ν) := fun r => c.e.relVel ((q, V) + r • ζ).2 with huu
  have huu0 : uu 0 = U := by simp only [huu, hline0]; rfl
  have hUU : HasDerivAt uu (c.e.relVel ζ.2) 0 :=
    relVel_hasDerivAt c.e (snd_hasDerivAt (line_hasDerivAt ((q, V) : Conf ι ν × Conf ι ν) ζ))
  set zz : ℝ → Conf ι ν := fun r => ξ.1 + c.hitTime ((q, V) + r • ζ) • ξ.2 with hzz
  have hzz0 : zz 0 = z := by simp only [hzz, hline0, ht]; rfl
  have hZZ : HasDerivAt zz (τ • ξ.2) 0 := (hτ.smul_const ξ.2).const_add ξ.1
  have hRZ := relVel_hasDerivAt c.e hZZ
  -- the pairing of the two parts
  have hpair : HasDerivAt (fun r : ℝ => M.massInner (hitMap c ((q, V) + r • ζ) ξ).1
      (hitMap c ((q, V) + r • ζ) ξ).2)
      (M.massInner D.1 (c.out Q ξ.2 + c.kick Q V z) + M.massInner (c.out Q z) D.2) 0 := by
    refine (mInner_hasDerivAt (M := M) (fst_hasDerivAt hφ) (snd_hasDerivAt hφ)).congr_deriv ?_
    simp only [hline0]
    rw [hitMap_apply, ht, add_comm]
  -- the pairing as an explicit function
  set aa : ℝ → ℝ := fun r => inner ℝ (yy r) (uu r) with haa
  have haa0 : aa 0 = A := by simp only [haa, hyy0, huu0]; rfl
  have hAA : HasDerivAt aa (inner ℝ y (c.e.relVel ζ.2) + inner ℝ η U) 0 := by
    have := hYY.inner ℝ hUU
    rwa [hyy0, huu0] at this
  set bb : ℝ → ℝ := fun r => inner ℝ (yy r) (c.e.relVel (zz r)) with hbb
  have hbb0 : bb 0 = inner ℝ y (c.e.relVel z) := by simp only [hbb, hyy0, hzz0]
  have hBB : HasDerivAt bb (inner ℝ y (c.e.relVel (τ • ξ.2)) + inner ℝ η (c.e.relVel z)) 0 := by
    have := hYY.inner ℝ hRZ
    rwa [hyy0, hzz0] at this
  set A' := inner ℝ y (c.e.relVel ζ.2) + inner ℝ η U with hA'
  set B' := inner ℝ y (c.e.relVel (τ • ξ.2)) + inner ℝ η (c.e.relVel z) with hB'
  have hα : α = -A⁻¹ * inner ℝ y (c.e.relVel z) := rfl
  set β' := A' / A ^ 2 * inner ℝ y (c.e.relVel z) + -A⁻¹ * B' with hβ'
  have hββ : HasDerivAt (fun r => -(aa r)⁻¹ * bb r) β' 0 := by
    have a1 : aa 0 ≠ 0 := by rw [haa0]; exact hA0.ne
    refine ((hAA.inv a1).neg.mul hBB).congr_deriv ?_
    simp only [Pi.neg_apply, Pi.inv_apply, haa0, hbb0, hβ']
    ring
  have hcv : HasDerivAt (fun r => c.e.relVel (zz r) + (-(aa r)⁻¹ * bb r) • uu r)
      (c.e.relVel (τ • ξ.2) + (α • c.e.relVel ζ.2 + β' • U)) 0 := by
    refine (hRZ.add (hββ.smul hUU)).congr_deriv ?_
    rw [haa0, hbb0, huu0, ← hα]
  have hcv0 : c.e.relVel (zz 0) + (-(aa 0)⁻¹ * bb 0) • uu 0 = Y := by
    rw [haa0, hbb0, huu0, hzz0]; rfl
  have hfun : (fun r : ℝ => M.massInner (hitMap c ((q, V) + r • ζ) ξ).1
      (hitMap c ((q, V) + r • ζ) ξ).2) =ᶠ[𝓝 0] fun r => M.massInner (zz r) ξ.2 +
        -kc M c * (aa r * inner ℝ (c.e.relVel (zz r) + (-(aa r)⁻¹ * bb r) • uu r)
          (c.e.relVel (zz r) + (-(aa r)⁻¹ * bb r) • uu r)) := by
    have a0 : ∀ᶠ y in 𝓝 (((q, V) : Conf ι ν × Conf ι ν) + (0 : ℝ) • ζ),
        ‖c.rel (y.1 + c.hitTime y • y.2)‖ = 2 * M.radius ∧
          inner ℝ (c.rel (y.1 + c.hitTime y • y.2)) (c.e.relVel y.2) < 0 := by
      rw [hline0]; exact eventually_hit c h1' h2'
    have a1 := (line_hasDerivAt ((q, V) : Conf ι ν × Conf ι ν) ζ).continuousAt.eventually a0
    filter_upwards [a1] with r hr
    rw [hitMap_apply]
    simp only
    rw [mInner_add_right, mInner_out c _ _ _ hr.1, mInner_out_kick' c _ _ _ _ hr.1 hr.2]
    change _ + kc M c * -aa r * inner ℝ (c.e.relVel (zz r) + (-(aa r)⁻¹ * bb r) • uu r)
          (c.e.relVel (zz r) + (-(aa r)⁻¹ * bb r) • uu r) = _
    ring
  have hzw : HasDerivAt (fun r => M.massInner (zz r) ξ.2) (τ * M.massInner ξ.2 ξ.2) 0 := by
    have a1 : (fun r => M.massInner (zz r) ξ.2) = fun r =>
        M.massInner ξ.1 ξ.2 + c.hitTime ((q, V) + r • ζ) * M.massInner ξ.2 ξ.2 := by
      funext r; simp only [hzz]; rw [mInner_add_left, mInner_smul_left]
    rw [a1]
    exact (hτ.mul_const _).const_add _
  have hright := hzw.add ((hAA.mul (hcv.inner ℝ hcv)).const_mul (-kc M c))
  have heq := (hpair.congr_of_eventuallyEq hfun.symm).unique hright
  rw [hcv0, haa0] at heq
  -- comparison
  have hη0 : inner ℝ y η = 0 := inner_rel_contactVar c Q V p h'.ne
  have hYx : c.contactVar Q V ξ.2 = c.e.relVel ξ.2 + (-A⁻¹ * inner ℝ y (c.e.relVel ξ.2)) • U := rfl
  have hYz : c.e.relVel z = Y - α • U := by
    simp only [Y]; rw [Contact.contactVar_apply]; abel
  have hβ'2 : β' = τ * (-A⁻¹ * inner ℝ y (c.e.relVel ξ.2)) -
      (inner ℝ η Y + α * inner ℝ y (c.e.relVel ζ.2)) / A := by
    have a1 : inner ℝ y (c.e.relVel z) = -α * A := by
      rw [hα]; have := hA0.ne; field_simp
    have a2 : inner ℝ η (c.e.relVel z) = inner ℝ η Y - α * inner ℝ η U := by
      rw [hYz, inner_sub_right, real_inner_smul_right]
    rw [hβ', hB', hA', a1, a2, map_smul, real_inner_smul_right]
    have := hA0.ne
    field_simp
    ring
  have hout : M.massInner (c.out Q ξ.2) (c.kick Q V z) =
      kc M c * -A * inner ℝ (c.contactVar Q V ξ.2) Y := mInner_out_kick' c Q V ξ.2 z h h'
  have hL1 : L.1 = D.1 - τ • (c.out Q ξ.2 + c.kick Q V z) := by
    change D.1 - τ • (shiftL ι ν (hitMap c (q, V) ξ)).1 = _
    rw [hitMap_apply, ht]; rfl
  have hL2 : L.2 = D.2 := by
    change D.2 - τ • (0 : Conf ι ν) = _
    rw [smul_zero, sub_zero]
  have hdd : M.massInner D.1 (c.out Q ξ.2 + c.kick Q V z) = τ * M.massInner ξ.2 ξ.2 +
      τ * M.massInner (c.out Q ξ.2) (c.kick Q V z) +
        M.massInner (reflVar c Q η z) (c.out Q ξ.2 + c.kick Q V z) := by
    rw [hD1, mInner_add_left, mInner_smul_left, mInner_add_right, mInner_out c _ _ _ h]
    ring
  have hbD : M.massInner b L.1 = M.massInner b (reflVar c Q η z) -
      τ * M.massInner b (c.kick Q V z) := by
    rw [hL1, hD1, mInner_sub_right, mInner_add_right, mInner_smul_right, mInner_smul_right,
      mInner_add_right]
    ring
  rw [hbD, hL2]
  have hfin : M.massInner (c.out Q z) D.2 = τ * M.massInner ξ.2 ξ.2 +
      -kc M c * (A * (inner ℝ Y (c.e.relVel (τ • ξ.2) + (α • c.e.relVel ζ.2 + β' • U)) +
        inner ℝ (c.e.relVel (τ • ξ.2) + (α • c.e.relVel ζ.2 + β' • U)) Y) + A' * inner ℝ Y Y) -
      M.massInner D.1 (c.out Q ξ.2 + c.kick Q V z) := by
    linarith
  rw [hfin, hdd, hout, hYx, hβ'2, hA']
  rw [real_inner_comm Y (c.e.relVel (τ • ξ.2) + _)]
  simp only [inner_add_right, inner_add_left, real_inner_smul_right, real_inner_smul_left, map_smul]
  rw [real_inner_comm Y U, real_inner_comm Y (c.e.relVel ξ.2)]
  have := hA0.ne
  field_simp
  ring

theorem Comparable.mono {K K' : ℝ} (h : Comparable M K) (hK : K ≤ K') : Comparable M K' := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  have hr := M.radius_pos
  refine ⟨h1.trans hK, h2.trans hK, h3.trans (by gcongr), fun e => ⟨(h4 e).1.trans hK, ?_⟩⟩
  have := redMass_pos e
  exact (h4 e).2.trans (by gcongr)

/-- The numbers in the estimate of the variation of the kick. -/
theorem kick_numbers {K G P e lam U0 Y0 η0 z0 w0 α0 σ ρ k : ℝ} (hK : 1 ≤ K) (hG : 1 ≤ G) (hP : 0 ≤ P)
    (he : 0 ≤ e) (hl : 0 < lam) (hKl : 1 ≤ K * lam) (hU0 : 0 ≤ U0) (hY0 : 0 ≤ Y0) (hη0 : 0 ≤ η0)
    (hz0 : 0 ≤ z0) (hw0 : 0 ≤ w0) (hα0 : 0 ≤ α0) (hσ0 : 0 ≤ σ) (hρ0 : 0 ≤ ρ) (hk0 : 0 ≤ k)
    (hρ : ρ ≤ K) (hk : k ≤ 2 * K ^ 3) (hU : U0 ≤ K) (hY : Y0 ≤ K ^ 2 * G)
    (hη : lam * η0 ≤ K ^ 2 * G * P) (hz : z0 ≤ K ^ 2 * lam) (hw : lam * w0 ≤ K ^ 2 * P * (G + e))
    (heY : e * Y0 ≤ 2 * K ^ 3 * G ^ 2) (hα : α0 * U0 ≤ Y0 + z0) (hασ : α0 * σ ≤ ρ * z0) :
    k * ((η0 * U0 + ρ * w0) * Y0 ^ 2 + 2 * (η0 * Y0 + α0 * (ρ * w0)) * (Y0 * U0) +
      2 * (α0 * σ) * (Y0 * w0)) ≤ 48 * K ^ 12 * G ^ 3 * P := by
  have hK0 : 0 ≤ K := by linarith
  have hG0 : 0 ≤ G := by linarith
  have pw : ∀ {a b : ℕ}, a ≤ b → K ^ a ≤ K ^ b := fun h => pow_le_pow_right₀ hK h
  have pg : G ^ 2 ≤ G ^ 3 := pow_le_pow_right₀ hG (by norm_num)
  have η1 : η0 ≤ K ^ 3 * G * P := by
    calc η0 = 1 * η0 := by ring
      _ ≤ K * lam * η0 := by gcongr
      _ = K * (lam * η0) := by ring
      _ ≤ K * (K ^ 2 * G * P) := by gcongr
      _ = _ := by ring
  have w1 : w0 ≤ K ^ 3 * P * (G + e) := by
    calc w0 = 1 * w0 := by ring
      _ ≤ K * lam * w0 := by gcongr
      _ = K * (lam * w0) := by ring
      _ ≤ K * (K ^ 2 * P * (G + e)) := by gcongr
      _ = _ := by ring
  have wY : w0 * Y0 ^ 2 ≤ 3 * K ^ 8 * G ^ 3 * P := by
    calc w0 * Y0 ^ 2 ≤ K ^ 3 * P * (G + e) * Y0 ^ 2 := by gcongr
      _ = K ^ 3 * P * (G * Y0 ^ 2 + e * Y0 * Y0) := by ring
      _ ≤ K ^ 3 * P * (G * (K ^ 2 * G) ^ 2 + 2 * K ^ 3 * G ^ 2 * (K ^ 2 * G)) := by gcongr
      _ = K ^ 7 * G ^ 3 * P + 2 * K ^ 8 * G ^ 3 * P := by ring
      _ ≤ K ^ 8 * G ^ 3 * P + 2 * K ^ 8 * G ^ 3 * P := by
          gcongr ?_ * G ^ 3 * P + _
          exact pw (by norm_num)
      _ = _ := by ring
  have wzY : w0 * z0 * Y0 ≤ 3 * K ^ 8 * G ^ 3 * P := by
    calc w0 * z0 * Y0 ≤ w0 * (K ^ 2 * lam) * Y0 := by gcongr
      _ = K ^ 2 * (lam * w0) * Y0 := by ring
      _ ≤ K ^ 2 * (K ^ 2 * P * (G + e)) * Y0 := by gcongr
      _ = K ^ 4 * P * (G * Y0 + e * Y0) := by ring
      _ ≤ K ^ 4 * P * (G * (K ^ 2 * G) + 2 * K ^ 3 * G ^ 2) := by gcongr
      _ = (K ^ 6 + 2 * K ^ 7) * G ^ 2 * P := by ring
      _ ≤ (K ^ 8 + 2 * K ^ 8) * G ^ 3 * P := by
          have p6 : K ^ 6 ≤ K ^ 8 := pw (by norm_num)
          have p7 : K ^ 7 ≤ K ^ 8 := pw (by norm_num)
          exact mul_le_mul_of_nonneg_right (mul_le_mul (by linarith) pg (by positivity)
            (by positivity)) hP
      _ = _ := by ring
  have ηY : η0 * U0 * Y0 ^ 2 ≤ K ^ 9 * G ^ 3 * P := by
    calc η0 * U0 * Y0 ^ 2 ≤ K ^ 3 * G * P * K * (K ^ 2 * G) ^ 2 := by gcongr
      _ = K ^ 8 * G ^ 3 * P := by ring
      _ ≤ _ := by gcongr ?_ * G ^ 3 * P; exact pw (by norm_num)
  have t1 : ρ * (w0 * Y0 ^ 2) ≤ 3 * K ^ 9 * G ^ 3 * P := by
    calc ρ * (w0 * Y0 ^ 2) ≤ K * (3 * K ^ 8 * G ^ 3 * P) := by gcongr
      _ = _ := by ring
  have t2 : ρ * (w0 * z0 * Y0) ≤ 3 * K ^ 9 * G ^ 3 * P := by
    calc ρ * (w0 * z0 * Y0) ≤ K * (3 * K ^ 8 * G ^ 3 * P) := by gcongr
      _ = _ := by ring
  have t3 : α0 * U0 * (ρ * w0 * Y0) ≤ ρ * (w0 * Y0 ^ 2) + ρ * (w0 * z0 * Y0) := by
    calc α0 * U0 * (ρ * w0 * Y0) ≤ (Y0 + z0) * (ρ * w0 * Y0) := by gcongr
      _ = _ := by ring
  have t4 : α0 * σ * (Y0 * w0) ≤ ρ * (w0 * z0 * Y0) := by
    calc α0 * σ * (Y0 * w0) ≤ ρ * z0 * (Y0 * w0) := by gcongr
      _ = _ := by ring
  calc k * ((η0 * U0 + ρ * w0) * Y0 ^ 2 + 2 * (η0 * Y0 + α0 * (ρ * w0)) * (Y0 * U0) +
        2 * (α0 * σ) * (Y0 * w0))
      = k * (3 * (η0 * U0 * Y0 ^ 2) + ρ * (w0 * Y0 ^ 2) + 2 * (α0 * U0 * (ρ * w0 * Y0)) +
          2 * (α0 * σ * (Y0 * w0))) := by ring
    _ ≤ 2 * K ^ 3 * (24 * K ^ 9 * G ^ 3 * P) := by
        gcongr
        linarith
    _ = _ := by ring

set_option maxHeartbeats 1000000 in
/-- **The estimate at one hit.** -/
theorem hit_estimate {K : ℝ} (hK : Comparable M K) (c : M.Contact) {Q V : Conf ι ν}
    (h : ‖c.rel Q‖ = 2 * M.radius) {g : ℝ} (hg : 0 < g) (hg1 : g ≤ 1)
    (hσ : g ≤ -inner ℝ (c.rel Q) (c.e.relVel V)) (hV : M.massNorm V ≤ 1)
    {z x β p w : Conf ι ν} {d lam P E : ℝ} (hd : 0 ≤ d) (hl : 0 < lam) (hKl : 1 ≤ K * lam)
    (hP : 0 ≤ P) (z1 : M.massInner x x ≤ K / g * M.massInner z x)
    (z2 : M.massInner z z ≤ K * lam ^ 2 * M.massInner z x)
    (b1 : M.massInner β β ≤ K / g * M.massInner (c.out Q z) β)
    (hn : M.massInner z x + M.massInner (c.out Q z) (c.kick Q V z) + M.massInner (c.out Q z) β +
      d * M.massInner z z ≤ 1)
    (p1 : M.massNorm p ≤ P) (p2 : M.massInner (c.out Q p) (c.kick Q V p) ≤ E)
    (p3 : d * M.massInner p p ≤ E) (p4 : 2 * lam ^ 2 * E ≤ P ^ 2)
    (p5 : M.massInner (w + d • p) (w + d • p) ≤ K / g * E) :
    |-kc M c * ((inner ℝ (c.contactVar Q V p) (c.e.relVel V) + inner ℝ (c.rel Q) (c.e.relVel w)) *
          inner ℝ (c.contactVar Q V z) (c.contactVar Q V z) -
        2 * (inner ℝ (c.contactVar Q V p) (c.contactVar Q V z) +
          c.hitVar Q V z * inner ℝ (c.rel Q) (c.e.relVel w)) *
            inner ℝ (c.contactVar Q V z) (c.e.relVel V) +
        2 * inner ℝ (c.rel Q) (c.e.relVel V) * c.hitVar Q V z *
          inner ℝ (c.contactVar Q V z) (c.e.relVel w)) +
      c.hitVar Q V p * M.massInner (c.out Q x) (c.kick Q V z) -
      M.massInner (reflVar c Q (c.contactVar Q V p) z) (c.out Q x + c.kick Q V z) +
      M.massInner (d • c.out Q z + β) (reflVar c Q (c.contactVar Q V p) z) -
      c.hitVar Q V p * M.massInner (d • c.out Q z + β) (c.kick Q V z)| ≤
      200 * K ^ 12 * (√g)⁻¹ ^ 3 * P := by
  have h' : inner ℝ (c.rel Q) (c.e.relVel V) < 0 := by linarith
  have hr := M.radius_pos
  obtain ⟨a1, a2, a3⟩ := kc_bounds hK c
  have hK' := hK
  obtain ⟨k1, k2, k3, -⟩ := hK
  have hK0 : 0 < K := by linarith
  set G := (√g)⁻¹ with hG
  have hG2 : G ^ 2 = 1 / g := by rw [hG, inv_pow, Real.sq_sqrt hg.le, one_div]
  have hG0 : 0 < G := by positivity
  have hG1 : 1 ≤ G := by
    rw [hG, one_le_inv₀ (Real.sqrt_pos.2 hg)]
    exact Real.sqrt_le_one.2 hg1
  have hdg : ∀ t : ℝ, K / g * t = K * G ^ 2 * t := fun t => by rw [hG2]; ring
  rw [hdg] at z1 b1 p5
  set σ := -inner ℝ (c.rel Q) (c.e.relVel V) with hσd
  have hσ0 : 0 < σ := by linarith
  have hσG : 1 ≤ σ * G ^ 2 := by
    rw [hG2, mul_one_div, one_le_div hg]; exact hσ
  set ρ := 2 * M.radius with hρ
  have hρ0 : 0 < ρ := by positivity
  set k := kc M c with hk
  set U0 := ‖c.e.relVel V‖ with hU0
  have hU0' : 0 ≤ U0 := norm_nonneg _
  have hU : U0 ≤ K := (norm_relVel_le hK' c.e V).trans (mul_le_of_le_one_right hK0.le hV)
  have kick_eq : ∀ a b : Conf ι ν, M.massInner (c.out Q a) (c.kick Q V b) =
      k * σ * inner ℝ (c.contactVar Q V a) (c.contactVar Q V b) := fun a b =>
    mInner_out_kick' c Q V a b h h'
  -- the squares
  have q1 : 0 ≤ M.massInner (c.out Q z) (c.kick Q V z) := kick_nonneg c Q V z h h'
  have q2 : 0 ≤ M.massInner z x := by
    have := mInner_self_nonneg (M := M) x
    by_contra hcon
    have : K * G ^ 2 * M.massInner z x < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.1 hcon)
    linarith
  have q3 : 0 ≤ M.massInner (c.out Q z) β := by
    have := mInner_self_nonneg (M := M) β
    by_contra hcon
    have : K * G ^ 2 * M.massInner (c.out Q z) β < 0 :=
      mul_neg_of_pos_of_neg (by positivity) (not_le.1 hcon)
    linarith
  have q4 : 0 ≤ d * M.massInner z z := mul_nonneg hd (mInner_self_nonneg _)
  have hE : 0 ≤ E := (kick_nonneg c Q V p h h').trans p2
  have hKK : K ≤ K ^ 2 := le_self_pow₀ k1 two_ne_zero
  -- the variation at the contact of `z`
  set Y0 := ‖c.contactVar Q V z‖ with hY0
  have hY0' : 0 ≤ Y0 := norm_nonneg _
  have b2 : Y0 ≤ K ^ 2 * G := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e1 : k * σ * Y0 ^ 2 ≤ 1 := by
      have := kick_eq z z
      rw [real_inner_self_eq_norm_sq] at this
      rw [← this]; linarith
    calc Y0 ^ 2 = 1 * 1 * Y0 ^ 2 := by ring
      _ ≤ K ^ 3 * k * (σ * G ^ 2) * Y0 ^ 2 := by gcongr
      _ = K ^ 3 * G ^ 2 * (k * σ * Y0 ^ 2) := by ring
      _ ≤ K ^ 3 * G ^ 2 * 1 := by gcongr
      _ ≤ K ^ 4 * G ^ 2 * 1 := by gcongr <;> first | exact k1 | norm_num
      _ = _ := by ring
  set η0 := ‖c.contactVar Q V p‖ with hη0
  have hη0' : 0 ≤ η0 := norm_nonneg _
  have b3 : lam * η0 ≤ K ^ 2 * G * P := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have e1 : k * σ * η0 ^ 2 ≤ E := by
      have := kick_eq p p
      rw [real_inner_self_eq_norm_sq] at this
      rw [← this]; exact p2
    calc (lam * η0) ^ 2 = 1 * 1 * (lam ^ 2 * η0 ^ 2) := by ring
      _ ≤ K ^ 3 * k * (σ * G ^ 2) * (lam ^ 2 * η0 ^ 2) := by gcongr
      _ = K ^ 3 * G ^ 2 * (lam ^ 2 * (k * σ * η0 ^ 2)) := by ring
      _ ≤ K ^ 3 * G ^ 2 * (lam ^ 2 * E) := by gcongr
      _ ≤ K ^ 3 * G ^ 2 * P ^ 2 := by
          gcongr
          have : 0 ≤ lam ^ 2 * E := by positivity
          linarith
      _ ≤ K ^ 4 * G ^ 2 * P ^ 2 := by gcongr <;> first | exact k1 | norm_num
      _ = _ := by ring
  have hmz := rate_massNorm_nonneg (M := M) z
  have hmp := rate_massNorm_nonneg (M := M) p
  have b4 : M.massNorm z ≤ K * lam := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [rate_massNorm_sq]
    calc M.massInner z z ≤ K * lam ^ 2 * M.massInner z x := z2
      _ ≤ K * lam ^ 2 * 1 := by gcongr; linarith
      _ ≤ K ^ 2 * lam ^ 2 * 1 := by gcongr
      _ = _ := by ring
  set z0 := ‖c.e.relVel z‖ with hz0
  have hz0' : 0 ≤ z0 := norm_nonneg _
  have b4' : z0 ≤ K ^ 2 * lam := by
    calc z0 ≤ K * M.massNorm z := norm_relVel_le hK' c.e z
      _ ≤ K * (K * lam) := by gcongr
      _ = _ := by ring
  have b5 : M.massNorm x ≤ K * G := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [rate_massNorm_sq]
    calc M.massInner x x ≤ K * G ^ 2 * M.massInner z x := z1
      _ ≤ K * G ^ 2 * 1 := by gcongr; linarith
      _ ≤ K ^ 2 * G ^ 2 * 1 := by gcongr
      _ = _ := by ring
  have b6 : M.massNorm β ≤ K * G := by
    refine le_of_sq_le_sq ?_ (by positivity)
    rw [rate_massNorm_sq]
    calc M.massInner β β ≤ K * G ^ 2 * M.massInner (c.out Q z) β := b1
      _ ≤ K * G ^ 2 * 1 := by gcongr; linarith
      _ ≤ K ^ 2 * G ^ 2 * 1 := by gcongr
      _ = _ := by ring
  set e := √d with he
  have he0 : 0 ≤ e := Real.sqrt_nonneg _
  have he2 : e ^ 2 = d := Real.sq_sqrt hd
  have b7 : e * M.massNorm z ≤ 1 := by
    refine le_of_sq_le_sq ?_ zero_le_one
    rw [mul_pow, he2, rate_massNorm_sq, one_pow]
    linarith
  have b7' : e * z0 ≤ K := by
    calc e * z0 ≤ e * (K * M.massNorm z) := by gcongr; exact norm_relVel_le hK' c.e z
      _ = K * (e * M.massNorm z) := by ring
      _ ≤ K * 1 := by gcongr
      _ = K := mul_one K
  -- the velocity variation
  set w0 := ‖c.e.relVel w‖ with hw0
  have hw0' : 0 ≤ w0 := norm_nonneg _
  have b8 : lam * w0 ≤ K ^ 2 * P * (G + e) := by
    have e1 : lam * M.massNorm (w + d • p) ≤ K * G * P := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [mul_pow, rate_massNorm_sq]
      calc lam ^ 2 * M.massInner (w + d • p) (w + d • p) ≤ lam ^ 2 * (K * G ^ 2 * E) := by gcongr
        _ = K * G ^ 2 * (lam ^ 2 * E) := by ring
        _ ≤ K * G ^ 2 * P ^ 2 := by
            gcongr
            have : 0 ≤ lam ^ 2 * E := by positivity
            linarith
        _ ≤ K ^ 2 * G ^ 2 * P ^ 2 := by gcongr
        _ = _ := by ring
    have e2 : lam * (e * M.massNorm p) ≤ P := by
      refine le_of_sq_le_sq ?_ hP
      rw [mul_pow, mul_pow, he2, rate_massNorm_sq]
      have : lam ^ 2 * (d * M.massInner p p) ≤ lam ^ 2 * E := by gcongr
      have : 0 ≤ lam ^ 2 * E := by positivity
      linarith
    have e3 : M.massNorm w ≤ M.massNorm (w + d • p) + d * M.massNorm p := by
      have e4 : w = (w + d • p) + (-d) • p := by module
      calc M.massNorm w = M.massNorm ((w + d • p) + (-d) • p) := by rw [← e4]
        _ ≤ M.massNorm (w + d • p) + M.massNorm ((-d) • p) := rate_massNorm_add_le _ _
        _ = _ := by rw [rate_massNorm_smul, abs_neg, abs_of_nonneg hd]
    calc lam * w0 ≤ lam * (K * M.massNorm w) := by gcongr; exact norm_relVel_le hK' c.e w
      _ ≤ lam * (K * (M.massNorm (w + d • p) + d * M.massNorm p)) := by gcongr
      _ = K * (lam * M.massNorm (w + d • p) + e * (lam * (e * M.massNorm p))) := by
          rw [← he2]; ring
      _ ≤ K * (K * G * P + e * P) := by gcongr
      _ ≤ K * (K * G * P + K * (e * P)) :=
          mul_le_mul_of_nonneg_left (add_le_add le_rfl
            (le_mul_of_one_le_left (by positivity) k1)) hK0.le
      _ = _ := by ring
  -- the variation at the contact in terms of the relative velocity
  have b9 : ∀ a : Conf ι ν, σ * ‖c.contactVar Q V a‖ ≤ 2 * ρ * U0 * ‖c.e.relVel a‖ := fun a =>
    (norm_contactVar_le c Q V a h h').2.1
  have b10 : e * Y0 ≤ 2 * K ^ 3 * G ^ 2 := by
    calc e * Y0 = 1 * (e * Y0) := by ring
      _ ≤ σ * G ^ 2 * (e * Y0) := by gcongr
      _ = G ^ 2 * e * (σ * Y0) := by ring
      _ ≤ G ^ 2 * e * (2 * ρ * U0 * z0) := mul_le_mul_of_nonneg_left (b9 z) (by positivity)
      _ = 2 * ρ * U0 * G ^ 2 * (e * z0) := by ring
      _ ≤ 2 * K * K * G ^ 2 * K := by gcongr
      _ = _ := by ring
  have b11 : |c.hitVar Q V z| * U0 ≤ Y0 + z0 := (norm_contactVar_le c Q V z h h').2.2
  have b12 : |c.hitVar Q V z| * σ ≤ ρ * z0 := (norm_contactVar_le c Q V z h h').1
  set t0 := |c.hitVar Q V p| * U0 with ht0
  have ht0' : 0 ≤ t0 := by positivity
  have hη1 : η0 ≤ K ^ 3 * G * P := by
    calc η0 = 1 * η0 := by ring
      _ ≤ K * lam * η0 := by gcongr
      _ = K * (lam * η0) := by ring
      _ ≤ K * (K ^ 2 * G * P) := by gcongr
      _ = _ := by ring
  have b13 : t0 ≤ 2 * K ^ 3 * G * P := by
    have e1 : ‖c.e.relVel p‖ ≤ K ^ 3 * G * P := by
      calc ‖c.e.relVel p‖ ≤ K * M.massNorm p := norm_relVel_le hK' c.e p
        _ ≤ K * P := by gcongr
        _ = K ^ 1 * 1 * P := by ring
        _ ≤ K ^ 3 * G * P := by gcongr <;> first | exact k1 | norm_num
    calc t0 ≤ η0 + ‖c.e.relVel p‖ := (norm_contactVar_le c Q V p h h').2.2
      _ ≤ K ^ 3 * G * P + K ^ 3 * G * P := by gcongr
      _ = _ := by ring
  -- the time terms
  have time : ∀ a : Conf ι ν, ‖c.e.relVel a‖ ≤ K ^ 2 * G →
      |c.hitVar Q V p * M.massInner (c.out Q a) (c.kick Q V z)| ≤ 8 * K ^ 12 * G ^ 3 * P := by
    intro a ha
    rw [kick_eq, abs_mul, abs_mul, abs_of_pos (mul_pos a1 hσ0)]
    have e1 := abs_real_inner_le_norm (c.contactVar Q V a) (c.contactVar Q V z)
    calc |c.hitVar Q V p| * (k * σ * |inner ℝ (c.contactVar Q V a) (c.contactVar Q V z)|)
        ≤ |c.hitVar Q V p| * (k * σ * (‖c.contactVar Q V a‖ * Y0)) := by gcongr
      _ = |c.hitVar Q V p| * k * Y0 * (σ * ‖c.contactVar Q V a‖) := by ring
      _ ≤ |c.hitVar Q V p| * k * Y0 * (2 * ρ * U0 * ‖c.e.relVel a‖) :=
          mul_le_mul_of_nonneg_left (b9 a) (by positivity)
      _ = 2 * ρ * k * t0 * Y0 * ‖c.e.relVel a‖ := by rw [ht0]; ring
      _ ≤ 2 * K * (2 * K ^ 3) * (2 * K ^ 3 * G * P) * (K ^ 2 * G) * (K ^ 2 * G) := by gcongr
      _ = 8 * K ^ 11 * G ^ 3 * P := by ring
      _ ≤ _ := by gcongr <;> first | exact k1 | norm_num
  have T3 := time x ((norm_relVel_le hK' c.e x).trans (by
    calc K * M.massNorm x ≤ K * (K * G) := by gcongr
      _ = _ := by ring))
  have T4 := time (c.out Q β) ((norm_relVel_le hK' c.e _).trans (by
    rw [rate_massNorm_out c Q β h]
    calc K * M.massNorm β ≤ K * (K * G) := by gcongr
      _ = _ := by ring))
  rw [out_out c Q β h] at T4
  have T5 : |c.hitVar Q V p * (d * M.massInner (c.out Q z) (c.kick Q V z))| ≤
      16 * K ^ 12 * G ^ 3 * P := by
    rw [kick_eq, real_inner_self_eq_norm_sq, abs_mul]
    change |c.hitVar Q V p| * |d * (k * σ * Y0 ^ 2)| ≤ _
    rw [abs_of_nonneg (show 0 ≤ d * (k * σ * Y0 ^ 2) by positivity)]
    calc |c.hitVar Q V p| * (d * (k * σ * Y0 ^ 2)) =
          |c.hitVar Q V p| * k * d * Y0 * (σ * Y0) := by ring
      _ ≤ |c.hitVar Q V p| * k * d * Y0 * (2 * ρ * U0 * z0) :=
          mul_le_mul_of_nonneg_left (b9 z) (by positivity)
      _ = 2 * ρ * k * t0 * (e * z0) * (e * Y0) := by rw [ht0, ← he2]; ring
      _ ≤ 2 * K * (2 * K ^ 3) * (2 * K ^ 3 * G * P) * K * (2 * K ^ 3 * G ^ 2) := by gcongr
      _ = 16 * K ^ 11 * G ^ 3 * P := by ring
      _ ≤ _ := by gcongr <;> first | exact k1 | norm_num
  -- the rotation terms
  set R := reflVar c Q (c.contactVar Q V p) z with hR
  have hηy : inner ℝ (c.rel Q) (c.contactVar Q V p) = 0 := inner_rel_contactVar c Q V p h'.ne
  have hRz : M.massInner (c.out Q z) R = 0 := mInner_out_reflVar c Q z _ h hηy
  have c1 : M.massNorm R ≤ 4 * K ^ 6 * G * P := by
    have e1 := massNorm_lift_le hK' c.e (c.rel Q)
    have e2 := massNorm_lift_le hK' c.e (c.contactVar Q V p)
    rw [h] at e1
    have e3 : |inner ℝ (c.contactVar Q V p) (c.e.relVel z)| ≤ η0 * z0 := abs_real_inner_le_norm _ _
    have e4 : |inner ℝ (c.rel Q) (c.e.relVel z)| ≤ ρ * z0 := by
      rw [← h]; exact abs_real_inner_le_norm _ _
    have e5 : 2 / ρ ^ 2 * ρ ≤ 2 * K := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      calc 2 * ρ = 2 * ρ * 1 := by ring
        _ ≤ 2 * ρ * (K * ρ) := by gcongr
        _ = 2 * K * ρ ^ 2 := by ring
    have hl1 := rate_massNorm_nonneg (M := M) (c.e.lift (c.rel Q))
    have hl2 := rate_massNorm_nonneg (M := M) (c.e.lift (c.contactVar Q V p))
    rw [hR, reflVar, ← neg_one_smul ℝ, rate_massNorm_smul, rate_massNorm_smul, abs_neg, abs_one,
      one_mul, abs_of_nonneg (by positivity)]
    calc 2 / ρ ^ 2 * M.massNorm (inner ℝ (c.contactVar Q V p) (c.e.relVel z) • c.e.lift (c.rel Q) +
          inner ℝ (c.rel Q) (c.e.relVel z) • c.e.lift (c.contactVar Q V p))
        ≤ 2 / ρ ^ 2 * (η0 * z0 * (K * ρ) + ρ * z0 * (K * η0)) := by
          refine mul_le_mul_of_nonneg_left ((rate_massNorm_add_le _ _).trans ?_) (by positivity)
          rw [rate_massNorm_smul, rate_massNorm_smul]
          gcongr
      _ = 2 / ρ ^ 2 * ρ * (2 * K * (η0 * z0)) := by ring
      _ ≤ 2 * K * (2 * K * (η0 * (K ^ 2 * lam))) := by gcongr
      _ = 4 * K ^ 4 * (lam * η0) := by ring
      _ ≤ 4 * K ^ 4 * (K ^ 2 * G * P) := by gcongr
      _ = _ := by ring
  have hmR := rate_massNorm_nonneg (M := M) R
  have T1 : |M.massInner R (c.out Q x + c.kick Q V z)| ≤ 20 * K ^ 12 * G ^ 3 * P := by
    have e1 : M.massNorm (c.out Q x + c.kick Q V z) ≤ 5 * K ^ 5 * G := by
      refine (rate_massNorm_add_le _ _).trans ?_
      rw [rate_massNorm_out c Q x h]
      have e2 := massNorm_kick_le hK' c Q V z h hU
      calc M.massNorm x + M.massNorm (c.kick Q V z) ≤ K ^ 1 * G + 4 * K ^ 3 * (K ^ 2 * G) := by
            rw [pow_one]
            gcongr
            exact e2.trans (by gcongr)
        _ ≤ K ^ 5 * G + 4 * K ^ 3 * (K ^ 2 * G) := by gcongr <;> first | exact k1 | norm_num
        _ = _ := by ring
    calc |M.massInner R (c.out Q x + c.kick Q V z)| ≤
          M.massNorm R * M.massNorm (c.out Q x + c.kick Q V z) := abs_mInner_le _ _
      _ ≤ 4 * K ^ 6 * G * P * (5 * K ^ 5 * G) :=
          mul_le_mul c1 e1 (rate_massNorm_nonneg _) (by positivity)
      _ = 20 * K ^ 11 * G ^ 2 * P := by ring
      _ ≤ _ := by gcongr <;> first | exact k1 | exact hG1 | norm_num
  have T2 : |M.massInner β R| ≤ 4 * K ^ 12 * G ^ 3 * P := by
    calc |M.massInner β R| ≤ M.massNorm β * M.massNorm R := abs_mInner_le _ _
      _ ≤ K * G * (4 * K ^ 6 * G * P) := by gcongr
      _ = 4 * K ^ 7 * G ^ 2 * P := by ring
      _ ≤ _ := by gcongr <;> first | exact k1 | exact hG1 | norm_num
  -- the variation of the kick
  have T6 := kick_numbers (α0 := |c.hitVar Q V z|) (σ := σ) k1 hG1 hP he0 hl hKl hU0' hY0' hη0' hz0'
    hw0' (abs_nonneg _) hσ0.le hρ0.le a1.le k2 a2 hU b2 b3 b4' b8 b10 b11 b12
  have T7 : |-k * ((inner ℝ (c.contactVar Q V p) (c.e.relVel V) + inner ℝ (c.rel Q) (c.e.relVel w)) *
          inner ℝ (c.contactVar Q V z) (c.contactVar Q V z) -
        2 * (inner ℝ (c.contactVar Q V p) (c.contactVar Q V z) +
          c.hitVar Q V z * inner ℝ (c.rel Q) (c.e.relVel w)) *
            inner ℝ (c.contactVar Q V z) (c.e.relVel V) +
        2 * inner ℝ (c.rel Q) (c.e.relVel V) * c.hitVar Q V z *
          inner ℝ (c.contactVar Q V z) (c.e.relVel w))| ≤ 48 * K ^ 12 * G ^ 3 * P := by
    refine le_trans ?_ T6
    have e1 : |inner ℝ (c.contactVar Q V p) (c.e.relVel V)| ≤ η0 * U0 := abs_real_inner_le_norm _ _
    have e2 : |inner ℝ (c.rel Q) (c.e.relVel w)| ≤ ρ * w0 := by
      rw [← h]; exact abs_real_inner_le_norm _ _
    have e3 : |inner ℝ (c.contactVar Q V p) (c.contactVar Q V z)| ≤ η0 * Y0 :=
      abs_real_inner_le_norm _ _
    have e4 : |inner ℝ (c.contactVar Q V z) (c.e.relVel V)| ≤ Y0 * U0 := abs_real_inner_le_norm _ _
    have e5 : |inner ℝ (c.contactVar Q V z) (c.e.relVel w)| ≤ Y0 * w0 := abs_real_inner_le_norm _ _
    have e6 : |inner ℝ (c.rel Q) (c.e.relVel V)| = σ := abs_of_neg h'
    rw [abs_mul, abs_neg, abs_of_pos a1, real_inner_self_eq_norm_sq]
    refine mul_le_mul_of_nonneg_left ?_ a1.le
    refine (abs_add_le _ _).trans (add_le_add ((abs_sub _ _).trans (add_le_add ?_ ?_)) ?_)
    · rw [abs_mul, abs_sq]
      gcongr
      exact (abs_add_le _ _).trans (add_le_add e1 e2)
    · rw [abs_mul, abs_mul, abs_two]
      gcongr
      refine (abs_add_le _ _).trans (add_le_add e3 ?_)
      rw [abs_mul]
      gcongr
    · rw [abs_mul, abs_mul, abs_mul, abs_two, e6]
      have : 2 * σ * |c.hitVar Q V z| = 2 * (|c.hitVar Q V z| * σ) := by ring
      rw [this]
      gcongr
  have f1 : M.massInner (d • c.out Q z + β) R = M.massInner β R := by
    rw [mInner_add_left, mInner_smul_left, hRz]; ring
  have f2 : c.hitVar Q V p * M.massInner (d • c.out Q z + β) (c.kick Q V z) =
      c.hitVar Q V p * (d * M.massInner (c.out Q z) (c.kick Q V z)) +
        c.hitVar Q V p * M.massInner β (c.kick Q V z) := by
    rw [mInner_add_left, mInner_smul_left]; ring
  rw [f1, f2]
  have hfin : 0 ≤ K ^ 12 * G ^ 3 * P := by positivity
  obtain ⟨r1, r1'⟩ := abs_le.1 T1
  obtain ⟨r2, r2'⟩ := abs_le.1 T2
  obtain ⟨r3, r3'⟩ := abs_le.1 T3
  obtain ⟨r4, r4'⟩ := abs_le.1 T4
  obtain ⟨r5, r5'⟩ := abs_le.1 T5
  obtain ⟨r7, r7'⟩ := abs_le.1 T7
  exact abs_le.2 ⟨by linarith only [r1', r2, r3, r4', r5', r7, hfin],
    by linarith only [r1, r2', r3', r4, r5, r7', hfin]⟩

/-! ### Two inequalities for a sum of vectors -/

theorem mInner_add_self (x y : Conf ι ν) : M.massInner (x + y) (x + y) =
    M.massInner x x + 2 * M.massInner x y + M.massInner y y := by
  rw [mInner_add_left, mInner_add_right, mInner_add_right, mInner_comm y x]
  ring

theorem mInner_sq_nonneg (a b : ℝ) (x y : Conf ι ν) : 0 ≤ a ^ 2 * M.massInner x x -
    2 * (a * b) * M.massInner x y + b ^ 2 * M.massInner y y := by
  have h := mInner_self_nonneg (M := M) (a • x + (-b) • y)
  rw [mInner_add_self, mInner_smul_left, mInner_smul_right, mInner_smul_left, mInner_smul_right,
    mInner_smul_left, mInner_smul_right] at h
  linarith

theorem sum_le_of_le {x y : Conf ι ν} {l k a b : ℝ} (hl : 0 ≤ l) (hk : 0 < k)
    (hx : l * M.massInner x x ≤ a) (hy : M.massInner y y ≤ k * b) :
    l * M.massInner (x + y) (x + y) ≤ (1 + l * k) * (a + b) := by
  rw [mInner_add_self]
  have h1 := mInner_sq_nonneg (M := M) (k * l) 1 x y
  have h2 : k * (l * (M.massInner x x + 2 * M.massInner x y + M.massInner y y)) ≤
      k * ((1 + l * k) * (a + b)) := by
    have e1 : k * (1 + l * k) * (l * M.massInner x x) ≤ k * (1 + l * k) * a := by gcongr
    have e2 : (1 + l * k) * M.massInner y y ≤ (1 + l * k) * (k * b) := by gcongr
    nlinarith
  exact le_of_mul_le_mul_left h2 hk

theorem sum_le_of_le' {x y : Conf ι ν} {l k a b : ℝ} (hl : 0 ≤ l) (hk : 0 < k)
    (hx : M.massInner x x ≤ l * a) (hy : M.massInner y y ≤ k * b) (ha : 0 ≤ a) :
    M.massInner (x + y) (x + y) ≤ (l + k) * (a + b) := by
  rw [mInner_add_self]
  rcases hl.eq_or_lt with rfl | hl
  · have hx0 : x = 0 := mInner_self_eq_zero.1
      (le_antisymm (by linarith) (mInner_self_nonneg (M := M) x))
    subst hx0
    rw [mInner_zero_left, mInner_zero_left]
    nlinarith
  have h1 := mInner_sq_nonneg (M := M) k l x y
  have h2 : (l * k) * (M.massInner x x + 2 * M.massInner x y + M.massInner y y) ≤
      (l * k) * ((l + k) * (a + b)) := by
    have e1 : k * (l + k) * M.massInner x x ≤ k * (l + k) * (l * a) := by gcongr
    have e2 : l * (l + k) * M.massInner y y ≤ l * (l + k) * (k * b) := by gcongr
    nlinarith
  exact le_of_mul_le_mul_left h2 (by positivity)

/-- First flying and then kicking is the worst order. -/
theorem order_le {l k T W e : ℝ} (n : ℕ) (hl : 0 ≤ l) (hk : 0 < k) (hT : 0 < T) (hW : 0 ≤ W)
    (h : (l / (1 + l * k) + T) * W ≤ (1 + n * k * (l / (1 + l * k) + T)) * e) :
    0 ≤ e ∧ (l + T) * W ≤ (1 + ((n + 1 : ℕ) : ℝ) * k * (l + T)) * e := by
  set X := l / (1 + l * k) + T with hX
  have hX0 : 0 < X := by positivity
  have he : 0 ≤ e := by
    by_contra hcon
    have h1 : (1 + n * k * X) * e < 0 := mul_neg_of_pos_of_neg (by positivity) (not_le.1 hcon)
    have h2 : 0 ≤ X * W := by positivity
    linarith
  refine ⟨he, ?_⟩
  have h3 : l + T ≤ X * (1 + k * (l + T)) := by
    have h4 : l / (1 + l * k) * (1 + l * k) = l := by field_simp
    have h5 : X * (1 + k * (l + T)) = l / (1 + l * k) * (1 + l * k) +
        l / (1 + l * k) * (k * T) + T + T * (k * (l + T)) := by rw [hX]; ring
    rw [h5, h4]
    have h6 : 0 ≤ l / (1 + l * k) * (k * T) := by positivity
    have h7 : 0 ≤ T * (k * (l + T)) := by positivity
    linarith
  refine le_of_mul_le_mul_left ?_ hX0
  calc X * ((l + T) * W) = (l + T) * (X * W) := by ring
    _ ≤ (l + T) * ((1 + n * k * X) * e) := by gcongr
    _ = (l + T) * e + n * k * X * (l + T) * e := by ring
    _ ≤ X * (1 + k * (l + T)) * e + n * k * X * (l + T) * e := by gcongr
    _ = X * ((1 + ((n + 1 : ℕ) : ℝ) * k * (l + T)) * e) := by push_cast; ring

/-! ### Words with bounded kicks -/

/-- The kicks along a word are bounded in terms of their quadratic forms. -/
@[expose] def Kicks (k : ℝ) : Conf ι ν → Conf ι ν → ℝ → List (M.Contact × ℝ) → Prop
  | _, _, _, [] => True
  | q, V, s, a :: l => (∀ p, M.massInner (a.1.kick (q + s • V) V p) (a.1.kick (q + s • V) V p) ≤
      k * M.massInner (a.1.out (q + s • V) p) (a.1.kick (q + s • V) V p)) ∧
      Kicks k (q + s • V) (a.1.out (q + s • V) V) a.2 l

/-- The velocity part of a tangent vector with a nonnegative pairing. -/
theorem front_up {k : ℝ} (hk : 0 < k) (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → Kicks k q V s l → ∀ (p w : Conf ι ν) (r : ℝ), 0 ≤ r →
      r * M.massInner w w ≤ M.massInner p w →
      (r + totalTime s l) * M.massInner (tangentMap q V s l (p, w)).2 (tangentMap q V s l (p, w)).2 ≤
        (1 + l.length * k * (r + totalTime s l)) *
          M.massInner (tangentMap q V s l (p, w)).1 (tangentMap q V s l (p, w)).2 := by
  induction l with
  | nil =>
    intro q V s hF _ p w r hr h
    rw [tangentMap_nil, freeMap_apply, stab_totalTime_nil]
    simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero, one_mul]
    rw [mInner_add_left, mInner_smul_left]
    linarith
  | cons a l ih =>
    intro q V s hF hK p w r hr h
    obtain ⟨hs, -, h1, h2, h3⟩ := hF
    obtain ⟨hK1, hK2⟩ := hK
    rw [tangentMap_cons, totalTime_cons, List.length_cons]
    set Q := q + s • V with hQ
    set p₁ := p + s • w with hp₁
    have e1 : (r + s) * M.massInner w w ≤ M.massInner p₁ w := by
      rw [hp₁, mInner_add_left, mInner_smul_left]; linarith
    have hrs : 0 ≤ r + s := by linarith
    have e2 : (r + s) * M.massInner (a.1.out Q w) (a.1.out Q w) ≤ M.massInner p₁ w := by
      rw [mInner_out _ _ _ _ h1.1]; exact e1
    have e3 := sum_le_of_le hrs hk e2 (hK1 p₁)
    have e4 : (r + s) / (1 + (r + s) * k) * M.massInner (a.1.out Q w + a.1.kick Q V p₁)
        (a.1.out Q w + a.1.kick Q V p₁) ≤
        M.massInner (a.1.out Q p₁) (a.1.out Q w + a.1.kick Q V p₁) := by
      rw [mInner_add_right (a.1.out Q p₁), mInner_out _ _ _ _ h1.1, div_mul_eq_mul_div,
        div_le_iff₀ (by positivity)]
      linarith
    have e5 := ih _ _ _ h3 hK2 _ _ _ (by positivity) e4
    have e6 := (order_le l.length hrs hk h3.totalTime_pos (mInner_self_nonneg _) e5).2
    rw [← add_assoc]
    exact e6

/-- The velocity part of a tangent vector whose pairing is nonpositive at the end. -/
theorem focus_up {k : ℝ} (hk : 0 < k) (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → Kicks k q V s l → ∀ p w : Conf ι ν,
      M.massInner (tangentMap q V s l (p, w)).1 (tangentMap q V s l (p, w)).2 ≤ 0 →
      0 ≤ -M.massInner p w ∧ totalTime s l * M.massInner w w ≤
        (1 + l.length * k * totalTime s l) * -M.massInner p w := by
  induction l with
  | nil =>
    intro q V s hF _ p w h
    rw [tangentMap_nil, freeMap_apply, mInner_add_left, mInner_smul_left] at h
    rw [stab_totalTime_nil]
    simp only [List.length_nil, Nat.cast_zero, zero_mul, add_zero, one_mul]
    have := mul_nonneg hF.1.le (mInner_self_nonneg (M := M) w)
    constructor <;> linarith
  | cons a l ih =>
    intro q V s hF hK p w h
    obtain ⟨hs, -, h1, h2, h3⟩ := hF
    obtain ⟨hK1, hK2⟩ := hK
    rw [tangentMap_cons] at h
    rw [totalTime_cons, List.length_cons]
    set Q := q + s • V with hQ
    set p₁ := p + s • w with hp₁
    obtain ⟨e0, e1⟩ := ih _ _ _ h3 hK2 _ _ h
    set T := totalTime a.2 l with hT
    have hT0 : 0 < T := h3.totalTime_pos
    set w₂ := a.1.out Q w + a.1.kick Q V p₁ with hw₂
    have e2 : M.massInner (a.1.out Q p₁) w₂ =
        M.massInner p₁ w + M.massInner (a.1.out Q p₁) (a.1.kick Q V p₁) := by
      rw [hw₂, mInner_add_right, mInner_out _ _ _ _ h1.1]
    have hW := mInner_self_nonneg (M := M) w
    set n : ℝ := (l.length : ℝ) with hn
    have hn0 : 0 ≤ n := Nat.cast_nonneg _
    have e3 : T / (1 + n * k * T) * M.massInner w₂ w₂ ≤ -M.massInner (a.1.out Q p₁) w₂ := by
      rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      linarith
    have hneg : M.massInner ((-1 : ℝ) • a.1.kick Q V p₁) ((-1 : ℝ) • a.1.kick Q V p₁) ≤
        k * M.massInner (a.1.out Q p₁) (a.1.kick Q V p₁) := by
      rw [mInner_smul_left, mInner_smul_right]
      have := hK1 p₁
      linarith
    have e4 := sum_le_of_le (by positivity) hk e3 hneg
    have e5 : w₂ + (-1 : ℝ) • a.1.kick Q V p₁ = a.1.out Q w := by rw [hw₂]; module
    rw [e5, mInner_out _ _ _ _ h1.1, e2] at e4
    have e6 : -(M.massInner p₁ w + M.massInner (a.1.out Q p₁) (a.1.kick Q V p₁)) +
        M.massInner (a.1.out Q p₁) (a.1.kick Q V p₁) = -M.massInner p₁ w := by ring
    rw [e6] at e4
    have e7 : M.massInner p₁ w = M.massInner p w + s * M.massInner w w := by
      rw [hp₁, mInner_add_left, mInner_smul_left]
    have e8 : 0 ≤ -M.massInner p₁ w := by
      have := kick_nonneg a.1 Q V p₁ h1.1 h2
      linarith
    have hsW : 0 ≤ s * M.massInner w w := by positivity
    refine ⟨by linarith, ?_⟩
    -- the bound before the hit
    have e9 : T * M.massInner w w ≤ (1 + (n + 1) * k * T) * -M.massInner p₁ w := by
      have g1 : T / (1 + n * k * T) * M.massInner w w * (1 + n * k * T) =
          T * M.massInner w w := by field_simp
      have g2 : (1 + T / (1 + n * k * T) * k) * -M.massInner p₁ w * (1 + n * k * T) =
          (1 + (n + 1) * k * T) * -M.massInner p₁ w := by field_simp; ring
      have g3 := mul_le_mul_of_nonneg_right e4 (show 0 ≤ 1 + n * k * T by positivity)
      linarith
    have e10 : -M.massInner p w = -M.massInner p₁ w + s * M.massInner w w := by linarith
    rw [e10]
    push_cast
    rw [← hn]
    set m := (n + 1) * k with hm
    have hm0 : 0 ≤ m := by positivity
    calc (s + T) * M.massInner w w = T * M.massInner w w + s * M.massInner w w := by ring
      _ ≤ (1 + m * T) * -M.massInner p₁ w + s * M.massInner w w := by gcongr
      _ ≤ (1 + m * (s + T)) * -M.massInner p₁ w + (1 + m * (s + T)) * (s * M.massInner w w) := by
          have g1 : 0 ≤ m * s * -M.massInner p₁ w := by positivity
          have g2 : 0 ≤ m * (s + T) * (s * M.massInner w w) := by
            have : 0 ≤ s + T := by linarith
            positivity
          linarith
      _ = _ := by ring

/-- The velocity part of a tangent vector whose position part vanishes at the end, without the part
that comes from the free propagation. -/
theorem focus_end {k : ℝ} (hk : 0 < k) (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → Kicks k q V s l → ∀ p w : Conf ι ν, (tangentMap q V s l (p, w)).1 = 0 →
      0 ≤ -M.massInner p (w + (totalTime s l)⁻¹ • p) ∧
      M.massInner (w + (totalTime s l)⁻¹ • p) (w + (totalTime s l)⁻¹ • p) ≤
        l.length * k * -M.massInner p (w + (totalTime s l)⁻¹ • p) := by
  induction l with
  | nil =>
    intro q V s hF _ p w h
    replace h : p + s • w = 0 := h
    rw [stab_totalTime_nil]
    have h1 : w + s⁻¹ • p = 0 := by
      have h2 : s⁻¹ • (p + s • w) = 0 := by rw [h, smul_zero]
      rw [smul_add, smul_smul, inv_mul_cancel₀ hF.1.ne', one_smul] at h2
      rw [add_comm]; exact h2
    rw [h1, mInner_zero_right, mInner_zero_right]
    simp
  | cons a l ih =>
    intro q V s hF hK p w h
    obtain ⟨hs, -, h1, h2, h3⟩ := hF
    obtain ⟨hK1, hK2⟩ := hK
    rw [tangentMap_cons] at h
    rw [totalTime_cons, List.length_cons]
    set Q := q + s • V with hQ
    set p₁ := p + s • w with hp₁
    obtain ⟨e0, e1⟩ := ih _ _ _ h3 hK2 _ _ h
    set T := totalTime a.2 l with hT
    have hT0 : 0 < T := h3.totalTime_pos
    set u₁ := w + T⁻¹ • p₁ with hu₁
    set u₂ := a.1.out Q w + a.1.kick Q V p₁ + T⁻¹ • a.1.out Q p₁ with hu₂
    have hout : a.1.out Q u₁ = a.1.out Q w + T⁻¹ • a.1.out Q p₁ := by
      rw [hu₁]
      exact (map_add (a.1.e.refl _) _ _).trans (congrArg _ (map_smul (a.1.e.refl _) _ _))
    have e2 : u₂ + (-1 : ℝ) • a.1.kick Q V p₁ = a.1.out Q u₁ := by rw [hout, hu₂]; module
    have hneg : M.massInner ((-1 : ℝ) • a.1.kick Q V p₁) ((-1 : ℝ) • a.1.kick Q V p₁) ≤
        k * M.massInner (a.1.out Q p₁) (a.1.kick Q V p₁) := by
      rw [mInner_smul_left, mInner_smul_right]
      have := hK1 p₁
      linarith
    have e3 := sum_le_of_le' (by positivity) hk e1 hneg e0
    have e4 : -M.massInner (a.1.out Q p₁) u₂ + M.massInner (a.1.out Q p₁) (a.1.kick Q V p₁) =
        -M.massInner p₁ u₁ := by
      have : u₂ = a.1.out Q u₁ + a.1.kick Q V p₁ := by rw [hout, hu₂]; module
      rw [this, mInner_add_right, mInner_out _ _ _ _ h1.1]
      ring
    rw [e2, mInner_out _ _ _ _ h1.1, e4] at e3
    have e5 : 0 ≤ -M.massInner p₁ u₁ := by
      have := kick_nonneg a.1 Q V p₁ h1.1 h2
      linarith
    -- the flight before the hit
    set θ := T / (s + T) with hθ
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ ≤ 1 := by rw [hθ, div_le_one (by positivity)]; linarith
    have hsT : s + T ≠ 0 := by positivity
    have e6 : w + (s + T)⁻¹ • p = θ • u₁ := by
      have : p = p₁ - s • w := by rw [hp₁]; module
      rw [this, hu₁, hθ]
      have g1 : T / (s + T) * T⁻¹ = (s + T)⁻¹ := by field_simp
      have g2 : (1 : ℝ) - (s + T)⁻¹ * s = T / (s + T) := by field_simp; ring
      rw [smul_add, smul_smul, g1, ← g2]
      module
    have e7 : -M.massInner p (θ • u₁) = -M.massInner p₁ u₁ + θ * s * M.massInner u₁ u₁ := by
      have g1 : p = (1 + s * T⁻¹) • p₁ - s • u₁ := by
        rw [hu₁, hp₁]
        module
      have g2 : θ * (1 + s * T⁻¹) = 1 := by rw [hθ]; field_simp; ring
      rw [mInner_smul_right, g1, mInner_sub_left, mInner_smul_left, mInner_smul_left]
      linear_combination (-M.massInner p₁ u₁) * g2
    have hU := mInner_self_nonneg (M := M) u₁
    have hUU : 0 ≤ θ * s * M.massInner u₁ u₁ := by positivity
    rw [e6, e7]
    refine ⟨by linarith, ?_⟩
    rw [mInner_smul_left, mInner_smul_right]
    push_cast
    calc θ * (θ * M.massInner u₁ u₁) ≤ 1 * (1 * M.massInner u₁ u₁) := by gcongr
      _ = M.massInner u₁ u₁ := by ring
      _ ≤ (l.length * k + k) * -M.massInner p₁ u₁ := e3
      _ ≤ (l.length * k + k) * (-M.massInner p₁ u₁ + θ * s * M.massInner u₁ u₁) := by
          gcongr
          linarith
      _ = _ := by ring

/-- The spatial part of a tangent vector with a nonnegative pairing, during a flight. -/
theorem flight_low {p w : Conf ι ν} {m s : ℝ} (hm : 0 ≤ m) (hs : 0 < s)
    (h : M.massInner p p ≤ m * M.massInner p w) :
    M.massInner (p + s • w) (p + s • w) ≤ (m + s) * M.massInner (p + s • w) w := by
  rw [mInner_add_self, mInner_add_left, mInner_smul_left, mInner_smul_right, mInner_smul_left,
    mInner_smul_right]
  have hw := mInner_self_nonneg (M := M) w
  have key : M.massInner p w ≤ m * M.massInner w w := by
    rcases hm.eq_or_lt with rfl | hm
    · have hp : p = 0 := mInner_self_eq_zero.1
        (le_antisymm (by linarith) (mInner_self_nonneg (M := M) p))
      rw [hp, mInner_zero_left]; linarith
    · have g1 := mInner_sq_nonneg (M := M) 1 m p w
      refine le_of_mul_le_mul_left ?_ hm
      nlinarith
  have : s * M.massInner p w ≤ s * (m * M.massInner w w) := by gcongr
  nlinarith

/-- The spatial part of a tangent vector with a nonnegative pairing. -/
theorem front_low (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ (p w : Conf ι ν) (m : ℝ), 0 ≤ m → M.massInner p p ≤ m * M.massInner p w →
      0 ≤ M.massInner p w →
      M.massInner (tangentMap q V s l (p, w)).1 (tangentMap q V s l (p, w)).1 ≤
        (m + totalTime s l) *
          M.massInner (tangentMap q V s l (p, w)).1 (tangentMap q V s l (p, w)).2 := by
  induction l with
  | nil =>
    intro q V s hF p w m hm h h0
    rw [tangentMap_nil, freeMap_apply, stab_totalTime_nil]
    exact flight_low hm hF.1 h
  | cons a l ih =>
    intro q V s hF p w m hm h h0
    obtain ⟨hs, -, h1, h2, h3⟩ := hF
    rw [tangentMap_cons, totalTime_cons, ← add_assoc]
    have e1 := flight_low hm hs h
    have e2 := kick_nonneg a.1 (q + s • V) V (p + s • w) h1.1 h2
    have e3 : 0 ≤ M.massInner (p + s • w) w := by
      rw [mInner_add_left, mInner_smul_left]
      have := mul_nonneg hs.le (mInner_self_nonneg (M := M) w)
      linarith
    refine ih _ _ _ h3 _ _ (m + s) (by linarith) ?_ ?_
    · rw [mInner_add_right (a.1.out (q + s • V) (p + s • w)), mInner_out _ _ _ _ h1.1,
        mInner_out _ _ _ _ h1.1]
      have : 0 ≤ (m + s) * M.massInner (a.1.out (q + s • V) (p + s • w))
        (a.1.kick (q + s • V) V (p + s • w)) := mul_nonneg (by linarith) e2
      linarith
    · rw [mInner_add_right (a.1.out (q + s • V) (p + s • w)), mInner_out _ _ _ _ h1.1]
      linarith

/-- The loss of the spatial norm, in terms of the pairing at the end. -/
theorem norm_decay (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ p w : Conf ι ν,
      M.massInner (tangentMap q V s l (p, w)).1 (tangentMap q V s l (p, w)).1 ≤
        M.massInner p p + 2 * totalTime s l *
          M.massInner (tangentMap q V s l (p, w)).1 (tangentMap q V s l (p, w)).2 := by
  have hfree : ∀ (p w : Conf ι ν) (s : ℝ), M.massInner (p + s • w) (p + s • w) ≤
      M.massInner p p + 2 * s * M.massInner (p + s • w) w := by
    intro p w s
    rw [mInner_add_self, mInner_add_left, mInner_smul_left, mInner_smul_right, mInner_smul_left,
      mInner_smul_right]
    have hw := mul_nonneg (sq_nonneg s) (mInner_self_nonneg (M := M) w)
    nlinarith
  induction l with
  | nil =>
    intro q V s hF p w
    rw [tangentMap_nil, freeMap_apply, stab_totalTime_nil]
    exact hfree p w s
  | cons a l ih =>
    intro q V s hF p w
    obtain ⟨hs, -, h1, h2, h3⟩ := hF
    rw [tangentMap_cons, totalTime_cons]
    have e1 := hfree p w s
    have e2 := kick_nonneg a.1 (q + s • V) V (p + s • w) h1.1 h2
    have e3 := tangentMap_monotone l _ _ _ h3 (a.1.out (q + s • V) (p + s • w),
      a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w))
    have e4 := mul_nonneg h3.pos.le (mInner_self_nonneg (M := M)
      (a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w)))
    simp only at e3
    rw [mInner_add_right (a.1.out (q + s • V) (p + s • w)), mInner_out _ _ _ _ h1.1] at e3
    have e5 := ih _ _ _ h3 (a.1.out (q + s • V) (p + s • w))
      (a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w))
    rw [mInner_out _ _ _ _ h1.1] at e5
    have e6 : 2 * s * M.massInner (p + s • w) w ≤ 2 * s * M.massInner
        (tangentMap (q + s • V) (a.1.out (q + s • V) V) a.2 l (a.1.out (q + s • V) (p + s • w),
          a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w))).1
        (tangentMap (q + s • V) (a.1.out (q + s • V) V) a.2 l (a.1.out (q + s • V) (p + s • w),
          a.1.out (q + s • V) w + a.1.kick (q + s • V) V (p + s • w))).2 := by
      gcongr
      linarith
    linarith

/-! ### The directions of the velocity and of the common drift -/

theorem out_drift (c : M.Contact) (q : Conf ι ν) {n : Conf ι ν} (hn : ∀ e : M.Symbol, e.relVel n = 0) :
    c.out q n = n := by
  rw [c.out_eq, hn, inner_zero_right, mul_zero, zero_smul, sub_zero]

theorem contactVar_radial (c : M.Contact) (q V : Conf ι ν) (h : inner ℝ (c.rel q) (c.e.relVel V) ≠ 0)
    {n : Conf ι ν} (hn : ∀ e : M.Symbol, e.relVel n = 0) (x : ℝ) :
    c.contactVar q V (x • V + n) = 0 := by
  rw [map_add, map_smul, Contact.contactVar_apply, Contact.contactVar_apply, c.hitVar_self q V h,
    Contact.hitVar_apply, hn]
  simp

/-- Variations in the direction of the velocity and of the common drift move freely. -/
theorem tangentMap_radial (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    Follows q V s l → ∀ (n m : Conf ι ν), (∀ e : M.Symbol, e.relVel n = 0) →
      (∀ e : M.Symbol, e.relVel m = 0) → ∀ x y : ℝ,
      tangentMap q V s l (x • V + n, y • V + m) =
        ((x + totalTime s l * y) • (endState q V s l).2 + (n + totalTime s l • m),
          y • (endState q V s l).2 + m) := by
  induction l with
  | nil =>
    intro q V s hF n m hn hm x y
    rw [tangentMap_nil, freeMap_apply, stab_totalTime_nil]
    exact Prod.ext (by simp only [endState]; module) rfl
  | cons a l ih =>
    intro q V s hF n m hn hm x y
    obtain ⟨hs, -, h1, h2, h3⟩ := hF
    have hnm : ∀ e : M.Symbol, e.relVel (n + s • m) = 0 := fun e => by
      rw [map_add, map_smul, hn, hm, smul_zero, add_zero]
    have e1 : x • V + n + s • (y • V + m) = (x + s * y) • V + (n + s • m) := by module
    have hlin : ∀ (z : ℝ) (k : Conf ι ν), (∀ e : M.Symbol, e.relVel k = 0) →
        a.1.out (q + s • V) (z • V + k) = z • a.1.out (q + s • V) V + k := fun z k hk => by
      have : a.1.out (q + s • V) (z • V + k) =
          z • a.1.out (q + s • V) V + a.1.out (q + s • V) k :=
        (map_add (a.1.e.refl _) _ _).trans (congrArg (· + _) (map_smul (a.1.e.refl _) _ _))
      rw [this, out_drift _ _ hk]
    rw [tangentMap_cons, e1, kick_eq_zero _ _ _ _ (contactVar_radial a.1 _ V h2.ne hnm _), add_zero,
      hlin _ _ hnm, hlin _ _ hm, ih _ _ _ h3 _ _ hnm hm, totalTime_cons]
    exact Prod.ext (by simp only [endState]; module) rfl

/-- Variations orthogonal to the velocity stay orthogonal to the velocity. -/
theorem tangentMap_orthogonal {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) {p w : Conf ι ν} (hp : M.massInner p V = 0) (hw : M.massInner w V = 0) :
    M.massInner (tangentMap q V s l (p, w)).1 (endState q V s l).2 = 0 ∧
      M.massInner (tangentMap q V s l (p, w)).2 (endState q V s l).2 = 0 := by
  have h0 : ∀ e : M.Symbol, e.relVel (0 : Conf ι ν) = 0 := fun e => map_zero _
  have e1 := tangentMap_radial l q V s hF 0 0 h0 h0 1 0
  have e2 := tangentMap_radial l q V s hF 0 0 h0 h0 0 1
  simp only [one_smul, zero_smul, add_zero, smul_zero, mul_zero, zero_add, mul_one] at e1 e2
  have f1 := tangentMap_symplectic l q V s hF (p, w) (V, 0)
  have f2 := tangentMap_symplectic l q V s hF (p, w) (0, V)
  rw [e1] at f1
  rw [e2] at f2
  simp only [mInner_zero_right, mInner_smul_right, hp, hw] at f1 f2
  have g1 : M.massInner (tangentMap q V s l (p, w)).2 (endState q V s l).2 = 0 := by linarith
  rw [g1] at f2
  exact ⟨by linarith, g1⟩

/-! ### The slope of the focusing vectors -/

/-- The slope of the vectors whose position part vanishes at the end. -/
theorem exists_focusSlope {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) : ∃ B : Conf ι ν →ₗ[ℝ] Conf ι ν,
      (∀ p, (tangentMap q V s l (p, -B p)).1 = 0) ∧
      (∀ p w, (tangentMap q V s l (p, w)).1 = (tangentMap q V s l (0, w + B p)).1) ∧
      (∀ w, (tangentMap q V s l (0, w)).1 = 0 → w = 0) ∧
      (∀ p u, M.massInner (B p) u = M.massInner p (B u)) ∧
      ∀ p, s * M.massInner (B p) (B p) ≤ M.massInner p (B p) := by
  set X : Conf ι ν →ₗ[ℝ] Conf ι ν :=
    (LinearMap.fst ℝ _ _).comp ((tangentMap q V s l).comp (LinearMap.inl ℝ _ _)) with hX
  set Y : Conf ι ν →ₗ[ℝ] Conf ι ν :=
    (LinearMap.fst ℝ _ _).comp ((tangentMap q V s l).comp (LinearMap.inr ℝ _ _)) with hY
  have hsum : ∀ p u, (tangentMap q V s l (p, u)).1 = X p + Y u := fun p u => by
    rw [tangentMap_split]; rfl
  have hY0 : ∀ w, Y w = 0 → w = 0 := by
    intro w hw
    have h1 : (tangentMap q V s l (0, w)).1 = 0 := hw
    have h2 := tangentMap_monotone l q V s hF (0, w)
    simp only [h1, mInner_zero_left, zero_add] at h2
    by_contra hw0
    have h3 := mul_pos hF.pos (mInner_self_pos (M := M) hw0)
    linarith
  have hinj : Function.Injective Y := by
    rw [injective_iff_map_eq_zero]; exact hY0
  set e := LinearEquiv.ofInjectiveEndo Y hinj with he
  set B : Conf ι ν →ₗ[ℝ] Conf ι ν := e.symm.toLinearMap.comp X with hB
  have hYB : ∀ p, Y (B p) = X p := fun p => e.apply_symm_apply (X p)
  have hfoc : ∀ p, (tangentMap q V s l (p, -B p)).1 = 0 := fun p => by
    rw [hsum, map_neg, hYB, add_neg_cancel]
  refine ⟨B, hfoc, fun p w => ?_, fun w hw => hY0 w hw, fun p u => ?_, fun p => ?_⟩
  · rw [hsum, hsum, map_zero, zero_add, map_add, hYB, add_comm]
  · have h1 := tangentMap_symplectic l q V s hF (p, -B p) (u, -B u)
    rw [hfoc p, hfoc u] at h1
    simp only [mInner_zero_left, mInner_zero_right, stab_neg_right, stab_neg_left] at h1
    linarith
  · have h1 := tangentMap_monotone l q V s hF (p, -B p)
    rw [hfoc p] at h1
    simp only [mInner_zero_left, stab_neg_right, stab_neg_left, neg_neg] at h1
    linarith

/-! ### The hits of a word along a trajectory -/

theorem flight_strict {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l) :
    ∀ u ∈ Ioo 0 s, M.UStrict (q + u • V) := by
  cases l with
  | nil => exact fun u hu => hF.2 u ⟨hu.1, hu.2.le⟩
  | cons a l => exact hF.2.1

/-- During the first flight of a word there is no hit. -/
theorem no_hit_in_flight {q v : ℝ → Conf ι ν} {a s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows (q a) (v a) s l) (hreg : ∀ u ∈ Icc a (a + s), M.RegularAt q v u) :
    ∀ u ∈ Ioo a (a + s), ¬ M.IsHit q u := by
  intro h hh hH
  obtain ⟨ε, hε, h1, h2⟩ := comi_right_free (by linarith [hF.pos] : a < a + s)
    fun u hu => hreg u ⟨hu.1, hu.2.le⟩
  -- a time shortly after the start
  set m := min (a + ε / 2) ((a + h) / 2) with hm
  have ham : a < m := lt_min (by linarith) (by linarith [hh.1])
  have hmε : m < a + ε := (min_le_left _ _).trans_lt (by linarith)
  have hmh : m < h := (min_le_right _ _).trans_lt (by linarith [hh.1])
  obtain ⟨f1, f2⟩ := comi_flight (a := a) (d := a + ε)
    (fun u hu => hreg u ⟨hu.1, hu.2.le.trans h1⟩) h2 m ⟨ham.le, hmε⟩
  obtain ⟨b, hb1, hb2⟩ := exists_between hh.2
  refine comi_first_free (q := shift q m) (v := shift v m) (s := b - m) (d := b - m) le_rfl
    (fun u hu => comi_regularAt_shift (hreg _ ⟨by linarith [hu.1], by linarith [hu.2]⟩))
    (fun u hu => ?_) (h - m) ⟨by linarith, by linarith⟩ ?_
  · rw [stab_shift_zero, stab_shift_zero, f1, f2]
    have := flight_strict hF (m - a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    rwa [show q a + (m - a) • v a + u • v a = q a + (m - a + u) • v a by module]
  · unfold IsHit shift
    rw [add_sub_cancel]
    exact hH

theorem only_unique {c c' : M.Contact} {x : Conf ι ν} (h : c.Only x) (h' : c'.Only x) : c = c' := by
  by_contra hne
  exact (h'.2 c hne).ne' h.1

/-- The state after the first hit of a word. -/
theorem state_after_hit {q v : ℝ → Conf ι ν} {a s : ℝ} {b : M.Contact × ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows (q a) (v a) s (b :: l))
    (hreg : ∀ u ∈ Icc a (a + s), M.RegularAt q v u) :
    q (a + s) = q a + s • v a ∧ v (a + s) = b.1.out (q (a + s)) (v a) := by
  have hs := hF.pos
  obtain ⟨h1, h2⟩ := comi_flight_end (by linarith : a < a + s) hreg (no_hit_in_flight hF hreg)
  rw [add_sub_cancel_left] at h1
  refine ⟨h1, ?_⟩
  have h3 : b.1.Only (q (a + s)) := by rw [h1]; exact hF.2.2.1
  rcases h2 with ⟨-, h2⟩ | ⟨c, h2, -, h4⟩
  · exact absurd h2 (stab_not_strict h3)
  · rw [only_unique h3 h2]; exact h4

theorem isHit_of_only {c : M.Contact} {q : ℝ → Conf ι ν} {u : ℝ} (h : c.Only (q u)) :
    M.IsHit q u := ⟨c.e, c.n, (c.uactive_iff _).2 h.1⟩

/-- A word along a trajectory between a time and a later free time. -/
theorem word_between {q v : ℝ → Conf ι ν} {a b : ℝ} (hab : a < b)
    (hreg : ∀ u ∈ Icc a b, M.RegularAt q v u) (hs : M.UStrict (q b)) :
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows (q a) (v a) s l ∧ totalTime s l = b - a ∧
      endState (q a) (v a) s l = (q b, v b) := by
  have hreg' : ∀ τ ∈ Icc 0 (b - a), M.RegularAt (shift q a) (shift v a) τ := fun τ hτ =>
    comi_regularAt_shift (hreg _ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩)
  have hs' : M.UStrict (shift q a (b - a)) := by
    unfold shift; rwa [add_sub_cancel]
  obtain ⟨s, l, hF, hT, hE, -⟩ := hasWord_zero (sub_pos.2 hab) hreg' hs'
  rw [stab_shift_zero, stab_shift_zero] at hF hE
  rw [sub_zero] at hT
  refine ⟨s, l, hF, hT, hE.trans ?_⟩
  unfold shift
  rw [add_sub_cancel]

/-- The kicks of a word along a trajectory are bounded by the smallest hit speed. -/
theorem kicks_of_speed {K g : ℝ} (hK : Comparable M K) (hg : 0 < g) {q v : ℝ → Conf ι ν} {σ : ℝ → ℝ}
    (hσ : IsHitSpeed M q v σ) (l : List (M.Contact × ℝ)) : ∀ a s : ℝ, Follows (q a) (v a) s l →
      (∀ u ∈ Icc a (a + totalTime s l), M.RegularAt q v u) → M.massNorm (v a) ≤ 1 →
      (∀ u ∈ Ioo a (a + totalTime s l), M.IsHit q u → g ≤ σ u) →
      Kicks (16 * K ^ 9 / g) (q a) (v a) s l := by
  induction l with
  | nil => intro a s _ _ _ _; trivial
  | cons b l ih =>
    intro a s hF hreg hV hsp
    have hs := hF.pos
    have hT := hF.2.2.2.2.totalTime_pos
    rw [totalTime_cons] at hreg hsp
    obtain ⟨h1, h2⟩ := state_after_hit hF fun u hu => hreg u ⟨hu.1, by linarith [hu.2]⟩
    obtain ⟨-, -, h3, h4, h5⟩ := hF
    rw [← h1] at h3 h4 h5
    rw [← h2] at h5
    have h6 : σ (a + s) = -inner ℝ (b.1.rel (q (a + s))) (b.1.e.relVel (v a)) := by
      rw [hσ _ _ h3, h2, b.1.inner_rel_out _ _ h3.1]
    have h7 := hsp (a + s) ⟨by linarith, by linarith⟩ (isHit_of_only h3)
    have hU : ‖b.1.e.relVel (v a)‖ ≤ K :=
      (norm_relVel_le hK b.1.e _).trans (by nlinarith [hK.1])
    constructor
    · rw [← h1]
      exact fun p => kick_sq_le hK b.1 _ _ p h3.1 hU hg (by rwa [← h6])
    · rw [← h1, ← h2]
      refine ih (a + s) b.2 h5 (fun u hu => hreg u ⟨by linarith [hu.1], by linarith [hu.2]⟩) ?_
        fun u hu => hsp u ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rw [h2, rate_massNorm_out _ _ _ h3.1]
      exact hV

/-- A word along a trajectory is not longer than a set that contains all hits. -/
theorem length_le_card {q v : ℝ → Conf ι ν} (l : List (M.Contact × ℝ)) : ∀ a s : ℝ,
    Follows (q a) (v a) s l → (∀ u ∈ Icc a (a + totalTime s l), M.RegularAt q v u) →
      ∀ F : Finset ℝ, (∀ u, M.IsHit q u → a < u → u < a + totalTime s l → u ∈ F) →
        l.length ≤ F.card := by
  classical
  induction l with
  | nil => intro a s _ _ F _; exact Nat.zero_le _
  | cons b l ih =>
    intro a s hF hreg F hF'
    have hs := hF.pos
    have hT := hF.2.2.2.2.totalTime_pos
    rw [totalTime_cons] at hreg hF'
    obtain ⟨h1, h2⟩ := state_after_hit hF fun u hu => hreg u ⟨hu.1, by linarith [hu.2]⟩
    obtain ⟨-, -, h3, h4, h5⟩ := hF
    rw [← h1] at h3 h5
    rw [← h2] at h5
    have h6 : a + s ∈ F := hF' _ (isHit_of_only h3) (by linarith) (by linarith)
    have h7 := ih (a + s) b.2 h5 (fun u hu => hreg u ⟨by linarith [hu.1], by linarith [hu.2]⟩)
      (F.erase (a + s)) fun u hu hu1 hu2 => Finset.mem_erase.2
        ⟨hu1.ne', hF' u hu (by linarith) (by linarith)⟩
    rw [Finset.card_erase_of_mem h6] at h7
    have h8 : 0 < F.card := Finset.card_pos.2 ⟨_, h6⟩
    rw [List.length_cons]
    omega

/-- Free times near a given time, on its right. -/
theorem exists_free_right {q v : ℝ → Conf ι ν} {a b : ℝ} (hab : a < b)
    (hreg : ∀ u ∈ Icc a b, M.RegularAt q v u) : ∃ u ∈ Ioo a b, M.UStrict (q u) := by
  obtain ⟨ε, hε, h1, h2⟩ := comi_right_free hab fun u hu => hreg u ⟨hu.1, hu.2.le⟩
  exact ⟨a + ε / 2, ⟨by linarith, by linarith⟩, comi_strict_of_not_hit
    (hreg _ ⟨by linarith, by linarith⟩) (h2 _ ⟨by linarith, by linarith⟩)⟩

/-! ### Tangent maps up to a hit -/

variable (M) in
/-- `N` is the tangent map from the time `0` up to the state just after the time `τ`. -/
@[expose] def TanAt (q v : ℝ → Conf ι ν) (t τ : ℝ)
    (N : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)) : Prop :=
  ∀ b, τ < b → b ≤ t → (∀ u ∈ Ioc τ b, ¬ M.IsHit q u) →
    M.IsTangent q v b ((freeMap ι ν (b - τ)).comp N)

theorem follows_nil {q v : ℝ → Conf ι ν} {a b : ℝ} (hab : a < b)
    (hreg : ∀ u ∈ Icc a b, M.RegularAt q v u) (hfree : ∀ u ∈ Ioc a b, ¬ M.IsHit q u) :
    Follows (q a) (v a) (b - a) ([] : List (M.Contact × ℝ)) := by
  refine ⟨sub_pos.2 hab, fun u hu => ?_⟩
  have h1 : a < a + u := by linarith [hu.1]
  have h2 : a + u ≤ b := by linarith [hu.2]
  have h3 := (comi_flight_end h1 (fun w hw => hreg w ⟨hw.1, hw.2.trans h2⟩) fun w hw =>
    hfree w ⟨hw.1, hw.2.le.trans h2⟩).1
  rw [add_sub_cancel_left] at h3
  rw [← h3]
  exact comi_strict_of_not_hit (hreg _ ⟨h1.le, h2⟩) (hfree _ ⟨h1, h2⟩)

theorem tanAt_zero {q v : ℝ → Conf ι ν} {t : ℝ} (hreg : ∀ u ∈ Icc 0 t, M.RegularAt q v u) :
    TanAt M q v t 0 LinearMap.id := by
  intro b hb hbt hfree
  have h := follows_nil hb (fun u hu => hreg u ⟨hu.1, hu.2.trans hbt⟩) hfree
  exact ⟨b - 0, [], h, by rw [stab_totalTime_nil, sub_zero], rfl⟩

/-- A tangent map along a trajectory continued by a word. -/
theorem isTangent_append {q v : ℝ → Conf ι ν} {t : ℝ} (hreg : M.IsURegularTrajectoryOn (Icc 0 t) q v)
    (h0 : M.UStrict (q 0)) {b : ℝ} (hbt : b ≤ t)
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v b A) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows (q b) (v b) s l) :
    M.IsTangent q v (b + totalTime s l) ((tangentMap (q b) (v b) s l).comp A) := by
  obtain ⟨s₁, l₁, h1, rfl, rfl⟩ := hA
  have h2 := h1.stab_endState_eq (fun u hu => hreg u ⟨hu.1, hu.2.trans hbt⟩) h0
  have h3 : Follows (endState (q 0) (v 0) s₁ l₁).1 (endState (q 0) (v 0) s₁ l₁).2 s l := by
    rw [h2]; exact hF
  obtain ⟨r, k, h4, h5, h6⟩ := h1.stab_append _ _ _ _ _ _ h3
  refine ⟨r, k, h4, h5, ?_⟩
  rw [h6, h2]

theorem tanAt_hit {q v : ℝ → Conf ι ν} {t : ℝ} (hreg : M.IsURegularTrajectoryOn (Icc 0 t) q v)
    (h0 : M.UStrict (q 0)) {τ s : ℝ} (hτ : 0 ≤ τ) {c : M.Contact × ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows (q τ) (v τ) s (c :: l)) (hst : τ + s < t)
    {N : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hN : TanAt M q v t τ N) :
    TanAt M q v t (τ + s) ((hitMap c.1 (q τ, v τ)).toLinearMap.comp N) := by
  have hreg' := (regularOn_iff _ _ _).1 hreg
  have hs := hF.pos
  have hr1 : ∀ u ∈ Icc τ (τ + s), M.RegularAt q v u := fun u hu =>
    hreg' u ⟨hτ.trans hu.1, hu.2.trans hst.le⟩
  have hnh := no_hit_in_flight hF hr1
  obtain ⟨e1, e2⟩ := state_after_hit hF hr1
  obtain ⟨-, -, h3, h4, h5⟩ := hF
  intro b hb hbt hfree
  set a := τ + s with ha
  set m := τ + s / 2 with hm
  have hma : m < a := by linarith
  have hτm : τ < m := by linarith
  have h6 := hN m hτm (by linarith) fun u hu => hnh u ⟨hu.1, by linarith [hu.2]⟩
  obtain ⟨f1, f2⟩ := comi_flight (fun u (hu : u ∈ Ico τ a) => hr1 u ⟨hu.1, hu.2.le⟩) hnh m
    ⟨hτm.le, hma⟩
  have f3 : q m + (a - m) • v m = q a := by
    rw [f1, f2, e1, hm, ha]; module
  have hfn := follows_nil hb (fun u hu => hreg' u ⟨by linarith [hu.1], hu.2.trans hbt⟩) hfree
  have hF2 : Follows (q m) (v m) (a - m) [(c.1, b - a)] := by
    refine ⟨by linarith, fun u hu => ?_, ?_, ?_, ?_⟩
    · have : q m + u • v m = q (m + u) := by
        obtain ⟨g1, g2⟩ := comi_flight (fun u (hu : u ∈ Ico τ a) => hr1 u ⟨hu.1, hu.2.le⟩) hnh
          (m + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rw [g2, f2, f1]; module
      rw [this]
      exact comi_strict_of_not_hit (hr1 _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
        (hnh _ ⟨by linarith [hu.1], by linarith [hu.2]⟩)
    · rw [f3, e1]; exact h3
    · rw [f3, e1, f1]; exact h4
    · simp only
      rw [f3, f1, ← e2]
      exact hfn
  have h7 := isTangent_append hreg h0 (by linarith) h6 hF2
  have h8 : m + totalTime (a - m) [(c.1, b - a)] = b := by
    rw [totalTime_cons, stab_totalTime_nil]; ring
  rw [h8] at h7
  have ht : c.1.hitTime (q τ, v τ) = s := c.1.hitTime_eq h3.1 h4
  convert h7 using 1
  refine LinearMap.ext fun ξ => ?_
  change freeMap ι ν (b - a) (hitMap c.1 (q τ, v τ) (N ξ)) =
    tangentMap (q m) (v m) (a - m) [(c.1, b - a)] (freeMap ι ν (m - τ) (N ξ))
  rw [show ∀ η, tangentMap (q m) (v m) (a - m) [(c.1, b - a)] η =
    freeMap ι ν (b - a) (c.1.tangent (q m + (a - m) • v m) (v m) (freeMap ι ν (a - m) η)) from
      fun η => rfl, ← stab_freeMap_add, f3, f1, e1]
  have h9 : m - τ + (a - m) = s := by rw [ha]; ring
  rw [h9]
  change _ = freeMap ι ν (b - a) (c.1.tangent (q τ + s • v τ) (v τ) (freeMap ι ν s (N ξ)))
  rw [← ht]
  rfl

/-- The tangent map up to a hit, seen from an earlier free time. -/
theorem before_hit {q v : ℝ → Conf ι ν} {t : ℝ} (hreg : M.IsURegularTrajectoryOn (Icc 0 t) q v)
    (h0 : M.UStrict (q 0)) {τ s : ℝ} (hτ : 0 ≤ τ) {c : M.Contact × ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows (q τ) (v τ) s (c :: l)) (hst : τ + s < t)
    {N : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hN : TanAt M q v t τ N) {e : ℝ}
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v e A) {b : ℝ}
    (heb : e < b) (hτb : τ < b) (hb : b < τ + s) :
    ∃ (s₂ : ℝ) (l₂ : List (M.Contact × ℝ)), Follows (q e) (v e) s₂ l₂ ∧ totalTime s₂ l₂ = b - e ∧
      ∀ ξ, freeMap ι ν s (N ξ) =
        freeMap ι ν (τ + s - b) (tangentMap (q e) (v e) s₂ l₂ (A ξ)) := by
  have hreg' := (regularOn_iff _ _ _).1 hreg
  have he : 0 < e := hA.stab_pos
  have hr1 : ∀ u ∈ Icc τ (τ + s), M.RegularAt q v u := fun u hu =>
    hreg' u ⟨hτ.trans hu.1, hu.2.trans hst.le⟩
  have hnh := no_hit_in_flight hF hr1
  have hbs : M.UStrict (q b) := comi_strict_of_not_hit (hr1 b ⟨hτb.le, hb.le⟩) (hnh b ⟨hτb, hb⟩)
  obtain ⟨s₂, l₂, h1, h2, -⟩ := word_between heb
    (fun u hu => hreg' u ⟨he.le.trans hu.1, by linarith [hu.2]⟩) hbs
  refine ⟨s₂, l₂, h1, h2, fun ξ => ?_⟩
  have h3 := isTangent_append hreg h0 (by linarith) hA h1
  rw [h2, add_sub_cancel] at h3
  have h4 := hN b hτb (by linarith) fun u hu => hnh u ⟨hu.1, by linarith [hu.2]⟩
  have h5 := LinearMap.congr_fun (h3.stab_unique h4) ξ
  change tangentMap (q e) (v e) s₂ l₂ (A ξ) = freeMap ι ν (b - τ) (N ξ) at h5
  rw [h5, ← stab_freeMap_add]
  congr 2
  ring

/-- The same from the time `0`. -/
theorem before_hit_zero {q v : ℝ → Conf ι ν} {t : ℝ}
    (hreg : M.IsURegularTrajectoryOn (Icc 0 t) q v) {τ s : ℝ} (hτ : 0 ≤ τ) {c : M.Contact × ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows (q τ) (v τ) s (c :: l)) (hst : τ + s < t)
    {N : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hN : TanAt M q v t τ N) {b : ℝ}
    (hτb : τ < b) (hb : b < τ + s) :
    ∃ (s₂ : ℝ) (l₂ : List (M.Contact × ℝ)), Follows (q 0) (v 0) s₂ l₂ ∧ totalTime s₂ l₂ = b ∧
      endState (q 0) (v 0) s₂ l₂ = (q b, v b) ∧ v b = v τ ∧
      ∀ ξ, freeMap ι ν s (N ξ) = freeMap ι ν (τ + s - b) (tangentMap (q 0) (v 0) s₂ l₂ ξ) := by
  have hreg' := (regularOn_iff _ _ _).1 hreg
  have hr1 : ∀ u ∈ Icc τ (τ + s), M.RegularAt q v u := fun u hu =>
    hreg' u ⟨hτ.trans hu.1, hu.2.trans hst.le⟩
  have hnh := no_hit_in_flight hF hr1
  have hbs : M.UStrict (q b) := comi_strict_of_not_hit (hr1 b ⟨hτb.le, hb.le⟩) (hnh b ⟨hτb, hb⟩)
  obtain ⟨s₂, l₂, h1, h2, h2'⟩ := word_between (hτ.trans_lt hτb)
    (fun u hu => hreg' u ⟨hu.1, by linarith [hu.2]⟩) hbs
  rw [sub_zero] at h2
  have hv := (comi_flight (fun u (hu : u ∈ Ico τ (τ + s)) => hr1 u ⟨hu.1, hu.2.le⟩) hnh b
    ⟨hτb.le, hb⟩).1
  refine ⟨s₂, l₂, h1, h2, h2', hv, fun ξ => ?_⟩
  have h3 : M.IsTangent q v b (tangentMap (q 0) (v 0) s₂ l₂) := ⟨s₂, l₂, h1, h2, rfl⟩
  have h4 := hN b hτb (by linarith) fun u hu => hnh u ⟨hu.1, by linarith [hu.2]⟩
  have h5 := LinearMap.congr_fun (h3.stab_unique h4) ξ
  change tangentMap (q 0) (v 0) s₂ l₂ ξ = freeMap ι ν (b - τ) (N ξ) at h5
  rw [h5, ← stab_freeMap_add]
  congr 2
  ring

/-! ### The logarithm of the Jacobian -/

/-- The variation of the final position for a variation of the initial velocity, as a function of the
state. -/
@[expose] noncomputable def posFun (cs : List M.Contact) (T : ℝ) (y : Conf ι ν × Conf ι ν) :
    Conf ι ν →L[ℝ] Conf ι ν :=
  (ContinuousLinearMap.fst ℝ _ _).comp ((tanFun cs (y, T)).comp (ContinuousLinearMap.inr ℝ _ _))

theorem hasFDerivAt_posFun {x : Conf ι ν × Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows x.1 x.2 s l) (T : ℝ) :
    DifferentiableAt ℝ (posFun (l.map Prod.fst) T) x ∧ ∀ ξ,
      fderiv ℝ (posFun (l.map Prod.fst) T) x ξ = (ContinuousLinearMap.fst ℝ _ _).comp
        ((fderiv ℝ (tanFun (l.map Prod.fst)) (x, T) (ξ, 0)).comp (ContinuousLinearMap.inr ℝ _ _)) := by
  have h1 : HasFDerivAt (tanFun (l.map Prod.fst)) (fderiv ℝ (tanFun (l.map Prod.fst)) (x, T))
      (x, T) := (differentiableAt_tanFun l x.1 x.2 s hF T).hasFDerivAt
  have h2 : HasFDerivAt (fun y : Conf ι ν × Conf ι ν => (y, T))
      ((ContinuousLinearMap.id ℝ _).prod 0) x := (hasFDerivAt_id x).prodMk (hasFDerivAt_const T x)
  have h3 : HasFDerivAt (fun y : Conf ι ν × Conf ι ν => tanFun (l.map Prod.fst) (y, T))
      ((fderiv ℝ (tanFun (l.map Prod.fst)) (x, T)).comp ((ContinuousLinearMap.id ℝ _).prod 0)) x :=
    HasFDerivAt.comp x (g := tanFun (l.map Prod.fst)) h1 h2
  have h4 := (hasFDerivAt_const (ContinuousLinearMap.fst ℝ (Conf ι ν) (Conf ι ν)) x).clm_comp
    (h3.clm_comp (hasFDerivAt_const (ContinuousLinearMap.inr ℝ (Conf ι ν) (Conf ι ν)) x))
  have h5 : HasFDerivAt (posFun (l.map Prod.fst) T) _ x := h4
  refine ⟨h5.differentiableAt, fun ξ => ?_⟩
  rw [h5.fderiv]
  refine ContinuousLinearMap.ext fun w => ?_
  simp

/-- The logarithm of the Jacobian near a state, and its derivative. -/
theorem log_posJac [Nonempty ι] {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) {t : ℝ} (hT : totalTime s l = t) :
    DifferentiableAt ℝ (fun y => Real.log (posJac M t y)) x ∧
      ∃ G : Conf ι ν →ₗ[ℝ] Conf ι ν, (∀ w, G (tangentMap x.1 x.2 s l (0, w)).1 = w) ∧
        (∀ w, (tangentMap x.1 x.2 s l (0, G w)).1 = w) ∧
        ∀ ξ, fderiv ℝ (fun y => Real.log (posJac M t y)) x ξ = LinearMap.trace ℝ (Conf ι ν)
          (G ∘ₗ (fderiv ℝ (posFun (l.map Prod.fst) t) x ξ).toLinearMap) := by
  subst hT
  set f := posFun (l.map Prod.fst) (totalTime s l) with hf
  have hval : ∀ {y : Conf ι ν × Conf ι ν} {s' : ℝ} {l' : List (M.Contact × ℝ)},
      Follows y.1 y.2 s' l' → l'.map Prod.fst = l.map Prod.fst → totalTime s' l' = totalTime s l →
      (f y).toLinearMap = posBlock (tangentMap y.1 y.2 s' l') := by
    intro y s' l' h1 h2 h3
    rw [← tanFun_eq l' _ _ _ h1, h2, h3]
    rfl
  have hev : (fun y => Real.log (posJac M (totalTime s l) y)) =ᶠ[𝓝 x]
      fun y => Real.log |(f y).det| := by
    obtain ⟨F, -, -, hev⟩ := follows_persist_strict hF hx
    filter_upwards [hev] with y ⟨_, s', l', hl, hF', hT, _⟩
    rw [← hT, Twop.posJac_eq hF', ← hval hF' hl hT]
  have hfx := hval hF rfl rfl
  have hdet : (f x).det ≠ 0 := by
    change LinearMap.det (f x).toLinearMap ≠ 0
    rw [hfx]
    exact Twop.posBlock_det_ne hF
  obtain ⟨h1, h2⟩ := hasFDerivAt_log_det (hasFDerivAt_posFun hF (totalTime s l)).1 hdet
  refine ⟨h1.congr_of_eventuallyEq hev, ?_⟩
  set e := LinearMap.equivOfDetNeZero (f x).toLinearMap hdet with he
  have he' : ∀ w, e w = f x w := fun w => rfl
  have hfw : ∀ w, (tangentMap x.1 x.2 s l (0, w)).1 = f x w := fun w =>
    (LinearMap.congr_fun hfx w).symm
  refine ⟨e.symm.toLinearMap, fun w => ?_, fun w => ?_, fun ξ => ?_⟩
  · rw [hfw, ← he']; exact e.symm_apply_apply w
  · rw [hfw, ← he']; exact e.apply_symm_apply w
  · rw [hev.fderiv_eq]
    refine h2 _ ?_ ξ
    refine LinearMap.ext fun w => ?_
    exact e.symm_apply_apply w

/-! ### A change of the speed -/

/-- The scaling of the velocity part of a tangent vector. -/
@[expose] noncomputable def speedL (ι : Type*) [Fintype ι] (ν : ℕ) (r : ℝ)
    (ξ : Conf ι ν × Conf ι ν) : Conf ι ν × Conf ι ν := (ξ.1, r • ξ.2)

theorem hitTime_scale (c : M.Contact) (q V : Conf ι ν) {r : ℝ} (hr : 0 < r) :
    c.hitTime (q, r • V) = c.hitTime (q, V) / r := by
  rw [Contact.hitTime_def, Contact.hitTime_def]
  simp only
  rw [map_smul, real_inner_smul_right, norm_smul, Real.norm_eq_abs, abs_of_pos hr]
  have h1 : (r * inner ℝ (c.rel q) (c.e.relVel V)) ^ 2 -
      (r * ‖c.e.relVel V‖) ^ 2 * (‖c.rel q‖ ^ 2 - (2 * M.radius) ^ 2) =
      r ^ 2 * (inner ℝ (c.rel q) (c.e.relVel V) ^ 2 -
        ‖c.e.relVel V‖ ^ 2 * (‖c.rel q‖ ^ 2 - (2 * M.radius) ^ 2)) := by ring
  rw [h1, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr.le]
  rcases eq_or_ne ‖c.e.relVel V‖ 0 with h0 | h0
  · simp [h0]
  · field_simp

theorem out_smul (c : M.Contact) (q V : Conf ι ν) (r : ℝ) :
    c.out q (r • V) = r • c.out q V := map_smul (c.e.refl _) r V

theorem kick_scale (c : M.Contact) (q V p : Conf ι ν) {r : ℝ} (hr : r ≠ 0) :
    c.kick q (r • V) p = r • c.kick q V p := by
  have h1 : c.contactVar q (r • V) p = c.contactVar q V p := by
    rw [Contact.contactVar_apply, Contact.contactVar_apply, Contact.hitVar_apply,
      Contact.hitVar_apply, map_smul, real_inner_smul_right, smul_smul, mul_inv]
    congr 2
    field_simp
  rw [Contact.kick_apply, Contact.kick_apply, h1, map_smul, real_inner_smul_left,
    real_inner_smul_right]
  module

theorem hitMap_scale (c : M.Contact) (q V : Conf ι ν) {r : ℝ} (hr : 0 < r)
    (ξ : Conf ι ν × Conf ι ν) :
    hitMap c (q, r • V) (speedL ι ν r ξ) = speedL ι ν r (hitMap c (q, V) ξ) := by
  have h1 : ∀ x y : Conf ι ν, x + (c.hitTime (q, V) / r) • r • y = x + c.hitTime (q, V) • y :=
    fun x y => by rw [smul_smul, div_mul_cancel₀ _ hr.ne']
  rw [hitMap_apply, hitMap_apply]
  simp only [speedL, hitTime_scale c q V hr, h1, out_smul, kick_scale c _ V _ hr.ne', smul_add]

theorem tanFun_scale (cs : List M.Contact) : ∀ (q V : Conf ι ν) (T : ℝ) {r : ℝ}, 0 < r →
    ∀ ξ : Conf ι ν × Conf ι ν, tanFun cs ((q, r • V), T) (speedL ι ν r ξ) =
      speedL ι ν r (tanFun cs ((q, V), r * T) ξ) := by
  induction cs with
  | nil =>
    intro q V T r hr ξ
    rw [tanFun_nil, tanFun_nil]
    exact Prod.ext (by simp only [speedL]; module) rfl
  | cons c cs ih =>
    intro q V T r hr ξ
    have h1 : c.hitState (q, r • V) = ((c.hitState (q, V)).1, r • (c.hitState (q, V)).2) := by
      simp only [Contact.hitState, hitTime_scale c q V hr, out_smul, smul_smul,
        div_mul_cancel₀ _ hr.ne']
    have h2 : r * (T - c.hitTime (q, V) / r) = r * T - c.hitTime (q, V) := by field_simp
    rw [tanFun_cons, tanFun_cons, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
      hitMap_scale c q V hr]
    simp only
    rw [h1, ih _ _ _ hr, hitTime_scale c q V hr, h2]

/-- Along the flow, with a fixed final position, the final position as a function of the velocity
changes in an explicit way. -/
theorem posFun_flow {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows q V s l)
    {T u : ℝ} (hT : 0 < T) (hu : u < T) (w : Conf ι ν) :
    posFun (l.map Prod.fst) T (q + u • V, (1 - u / T) • V) w =
      (1 - u / T)⁻¹ • (tanFun (l.map Prod.fst) ((q, V), T) (-(u • w), w)).1 := by
  set r := 1 - u / T with hr
  have hr0 : 0 < r := by rw [hr, sub_pos, div_lt_one hT]; exact hu
  have h1 : r * T = T - u := by rw [hr]; field_simp
  have h2 : ((0, w) : Conf ι ν × Conf ι ν) = speedL ι ν r (0, r⁻¹ • w) := by
    simp only [speedL, smul_smul, mul_inv_cancel₀ hr0.ne', one_smul]
  change (tanFun (l.map Prod.fst) ((q + u • V, r • V), T) (0, w)).1 = _
  rw [h2, tanFun_scale _ _ _ _ hr0, h1]
  have h3 := tanFun_flow l hF T u (-(u • r⁻¹ • w), r⁻¹ • w)
  simp only [neg_add_cancel] at h3
  change (tanFun (l.map Prod.fst) ((q + u • V, V), T - u) (0, r⁻¹ • w)).1 = _
  rw [h3]
  have h4 : ((-(u • r⁻¹ • w), r⁻¹ • w) : Conf ι ν × Conf ι ν) = r⁻¹ • (-(u • w), w) := by
    refine Prod.ext ?_ rfl
    simp only [Prod.smul_fst]
    module
  rw [h4, map_smul]
  rfl

theorem fderiv_posFun_flow {q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows q V s l) {T : ℝ} (hT : 0 < T) (w : Conf ι ν) :
    fderiv ℝ (posFun (l.map Prod.fst) T) (q, V) (V, -(T⁻¹ • V)) w =
      T⁻¹ • (tanFun (l.map Prod.fst) ((q, V), T) (0, w)).1 -
        (tanFun (l.map Prod.fst) ((q, V), T) (w, 0)).1 := by
  have hd := (hasFDerivAt_posFun (x := (q, V)) hF T).1
  set f := posFun (l.map Prod.fst) T with hf
  set Λ := tanFun (l.map Prod.fst) ((q, V), T) with hΛ
  have h2 : HasDerivAt (fun u : ℝ => f (((q, V) : Conf ι ν × Conf ι ν) + u • (V, -(T⁻¹ • V))) w)
      (fderiv ℝ f (q, V) (V, -(T⁻¹ • V)) w) 0 := by
    have a2 := (comp_line hd.hasFDerivAt (V, -(T⁻¹ • V))).clm_apply (hasDerivAt_const (0 : ℝ) w)
    simpa using a2
  have h3 : (fun u : ℝ => f (((q, V) : Conf ι ν × Conf ι ν) + u • (V, -(T⁻¹ • V))) w) =ᶠ[𝓝 0]
      fun u => (1 - u / T)⁻¹ • ((Λ (0, w)).1 - u • (Λ (w, 0)).1) := by
    filter_upwards [gt_mem_nhds hT] with u hu
    have a1 : ((q, V) : Conf ι ν × Conf ι ν) + u • (V, -(T⁻¹ • V)) =
        (q + u • V, (1 - u / T) • V) := by
      refine Prod.ext rfl ?_
      simp only [Prod.snd_add, Prod.smul_snd]
      rw [div_eq_mul_inv]
      module
    rw [a1, posFun_flow hF hT hu]
    have a2 : ((-(u • w), w) : Conf ι ν × Conf ι ν) = (0, w) - u • (w, 0) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [a2, map_sub, map_smul]
    rfl
  have h4 : HasDerivAt (fun u : ℝ => (1 - u / T)⁻¹ • ((Λ (0, w)).1 - u • (Λ (w, 0)).1))
      (T⁻¹ • (Λ (0, w)).1 - (Λ (w, 0)).1) 0 := by
    have a1 : HasDerivAt (fun u : ℝ => (1 - u / T)⁻¹) T⁻¹ 0 := by
      have b1 : HasDerivAt (fun u : ℝ => 1 - u / T) (-(1 / T)) 0 :=
        ((hasDerivAt_id (0 : ℝ)).div_const T).const_sub 1
      have b2 := b1.fun_inv (by simp)
      refine b2.congr_deriv ?_
      simp
    have a2 : HasDerivAt (fun u : ℝ => (Λ (0, w)).1 - u • (Λ (w, 0)).1) (-(Λ (w, 0)).1) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (Λ (w, 0)).1).const_sub (Λ (0, w)).1
    refine (a1.fun_smul a2).congr_deriv ?_
    simp only [zero_div, sub_zero, inv_one, one_smul, zero_smul]
    abel
  exact h2.unique (h4.congr_of_eventuallyEq h3)

/-- The mass metric as a bilinear map. -/
theorem trace_le_mass {T : Conf ι ν →ₗ[ℝ] Conf ι ν} {K : ℝ}
    (h : ∀ x, M.massInner x x = 1 → |M.massInner x (T x)| ≤ K) :
    |LinearMap.trace ℝ (Conf ι ν) T| ≤ Module.finrank ℝ (Conf ι ν) * K := by
  refine trace_le_of_form M.massForm (fun x y => ?_) (fun x hx => ?_) ⊤ ⊥ (by simp)
    (fun x _ y hy => ?_) T (fun x _ hx => ?_) (fun x hx hx' => ?_)
  · rw [massForm_apply, massForm_apply, mInner_comm]
  · rw [massForm_apply]; exact mInner_self_pos hx
  · rw [(Submodule.mem_bot ℝ).1 hy, massForm_apply, mInner_zero_right]
  · rw [massForm_apply] at hx ⊢; exact h x hx
  · rw [massForm_apply] at hx' ⊢; exact h x hx'

theorem log_posJac_flow_deriv_le {δ : ℝ} (hδ : 0 < δ) {x : Conf ι ν × Conf ι ν} {t : ℝ}
    (ht : δ ≤ t) (hx : x ∈ M.regularTo t) (h0 : ∀ u ∈ Icc 0 δ, M.UStrict (x.1 + u • x.2)) :
    DifferentiableAt ℝ (fun y => Real.log (posJac M t y)) x ∧
      |fderiv ℝ (fun y => Real.log (posJac M t y)) x (x.2, -(t⁻¹ • x.2))| ≤
        Module.finrank ℝ (Conf ι ν) / δ := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hsub : Subsingleton (Conf ι ν) := inferInstance
    refine ⟨(hasFDerivAt_of_subsingleton _ x).differentiableAt, ?_⟩
    have : ((x.2, -(t⁻¹ • x.2)) : Conf ι ν × Conf ι ν) = 0 := Subsingleton.elim _ _
    rw [this, map_zero, abs_zero]
    positivity
  obtain ⟨hxs, s, l, hF, hT⟩ := hx
  have ht0 : 0 < t := hδ.trans_le ht
  obtain ⟨h1, G, hG1, hG2, h2⟩ := log_posJac hxs hF hT
  refine ⟨h1, ?_⟩
  rw [h2]
  have hδs : δ ≤ s := by
    cases l with
    | nil =>
      rw [stab_totalTime_nil] at hT
      rw [hT]
      exact ht
    | cons a l =>
      by_contra hcon
      exact stab_not_strict hF.2.2.1 (h0 s ⟨hF.1.le, (not_le.1 hcon).le⟩)
  obtain ⟨B, -, hB2, -, -, hB3⟩ := exists_focusSlope hF
  have hΛ : ∀ ξ, tanFun (l.map Prod.fst) ((x.1, x.2), t) ξ = tangentMap x.1 x.2 s l ξ := fun ξ => by
    rw [← hT]; exact LinearMap.congr_fun (tanFun_eq l _ _ _ hF) ξ
  have hop : ∀ w, (G ∘ₗ (fderiv ℝ (posFun (l.map Prod.fst) t) x (x.2, -(t⁻¹ • x.2))).toLinearMap) w =
      t⁻¹ • w - B w := by
    intro w
    change G (fderiv ℝ (posFun (l.map Prod.fst) t) (x.1, x.2) (x.2, -(t⁻¹ • x.2)) w) = _
    rw [fderiv_posFun_flow hF ht0, hΛ, hΛ, map_sub, map_smul, hG1, hB2 w 0, zero_add, hG1]
  rw [div_eq_mul_inv]
  refine trace_le_mass (M := M) fun w hw => ?_
  rw [hop, mInner_sub_right, mInner_smul_right, hw, mul_one]
  -- the slope lies between `0` and the reciprocal of the first flight time
  have h3 := hB3 w
  have h4 := mInner_self_nonneg (M := M) (B w)
  have hs : 0 < s := hF.pos
  have h5 : 0 ≤ M.massInner w (B w) := (mul_nonneg hs.le h4).trans h3
  have h6 : M.massInner w (B w) ≤ s⁻¹ := by
    have h7 := mInner_sq_nonneg (M := M) 1 s w (B w)
    rw [hw] at h7
    rw [← one_div, le_div_iff₀ hs]
    nlinarith
  have h8 : s⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ hδs
  have h9 : t⁻¹ ≤ δ⁻¹ := inv_anti₀ hδ ht
  have h10 : 0 < t⁻¹ := inv_pos.2 ht0
  rw [abs_le]
  constructor <;> linarith

variable (M) in
/-- The data of a regular trajectory of energy `1/2` on `[0, t]`, with hit speeds `σ`, such that a time
interval of length at most `δ` contains at most `N₀` hits. -/
structure Orbit (q v : ℝ → Conf ι ν) (σ : ℝ → ℝ) (t δ : ℝ) (N₀ : ℕ) : Prop where
  reg : M.IsURegularTrajectoryOn (Icc 0 t) q v
  strict : M.UStrict (q 0)
  mem : v 0 ∈ M.velSpace
  kin : M.kinetic (v 0) = 1 / 2
  speed : IsHitSpeed M q v σ
  pos : 0 < δ
  few : ∀ c d : ℝ, 0 ≤ c → c < d → d ≤ t → d - c ≤ δ →
    ∃ F : Finset ℝ, F.card ≤ N₀ ∧ ∀ h, M.IsHit q h → c < h → h < d → h ∈ F

variable {q v : ℝ → Conf ι ν} {σ : ℝ → ℝ} {t δ : ℝ} {N₀ : ℕ}

theorem Orbit.at (O : Orbit M q v σ t δ N₀) : ∀ u ∈ Icc 0 t, M.RegularAt q v u :=
  (regularOn_iff _ _ _).1 O.reg

theorem Orbit.unit (O : Orbit M q v σ t δ N₀) {u : ℝ} (hu : u ∈ Icc 0 t) :
    v u ∈ M.velSpace ∧ M.massInner (v u) (v u) = 1 ∧ M.massNorm (v u) ≤ 1 := by
  obtain ⟨h1, h2⟩ := unitVel_const O.reg ⟨O.mem, O.kin⟩ hu
  have h3 : M.massInner (v u) (v u) = 1 := by
    rw [kinetic] at h2; linarith
  refine ⟨h1, h3, ?_⟩
  unfold massNorm
  rw [h3, Real.sqrt_one]

/-- Short words are short and have bounded kicks. -/
theorem Orbit.short (O : Orbit M q v σ t δ N₀) {K g : ℝ} (hK : Comparable M K) (hg : 0 < g) {e b : ℝ}
    (he : 0 ≤ e) (heb : e < b) (hbt : b ≤ t) (hbe : b - e ≤ δ) {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows (q e) (v e) s l) (hT : totalTime s l = b - e)
    (hsp : ∀ u ∈ Ioo e b, M.IsHit q u → g ≤ σ u) :
    Kicks (16 * K ^ 9 / g) (q e) (v e) s l ∧ (l.length : ℝ) ≤ N₀ := by
  have h1 : e + totalTime s l = b := by rw [hT]; ring
  have h2 : ∀ u ∈ Icc e (e + totalTime s l), M.RegularAt q v u := fun u hu =>
    O.at u ⟨he.trans hu.1, by rw [h1] at hu; exact hu.2.trans hbt⟩
  refine ⟨kicks_of_speed hK hg O.speed l e s hF h2 (O.unit ⟨he, heb.le.trans hbt⟩).2.2
    fun u hu => hsp u (by rwa [h1] at hu), ?_⟩
  obtain ⟨F, hF1, hF2⟩ := O.few e b he heb hbt hbe
  have h3 := length_le_card l e s hF h2 F fun u hu hu1 hu2 => hF2 u hu hu1 (by rwa [h1] at hu2)
  exact_mod_cast h3.trans hF1

/-- The upper bound for the slopes after a time of at least `δ / 2`. -/
theorem slope_number {T W E k g n : ℝ} (hδ : 0 < δ) (hT : δ / 2 ≤ T) (hE : 0 ≤ E) (hk : 0 ≤ k)
    (hg : 0 < g) (hg1 : g ≤ 1) (hn : n ≤ N₀) (h : T * W ≤ (1 + n * (k / g) * T) * E) :
    W ≤ (2 / δ + N₀ * k) / g * E := by
  have hT0 : 0 < T := by linarith
  refine le_of_mul_le_mul_left (h.trans ?_) hT0
  have h1 : 1 ≤ T * (2 / δ) := by
    rw [mul_div_assoc', le_div_iff₀ hδ]; linarith
  have h2 : (1 : ℝ) ≤ 1 / g := (one_le_div hg).2 hg1
  calc (1 + n * (k / g) * T) * E ≤ (T * (2 / δ) * (1 / g) + N₀ * (k / g) * T) * E := by
        gcongr
        calc (1 : ℝ) = 1 * 1 := by ring
          _ ≤ T * (2 / δ) * (1 / g) := by gcongr
    _ = _ := by ring

section Hit

variable {τ s : ℝ} {c : M.Contact × ℝ} {l : List (M.Contact × ℝ)}
  {N : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)}

/-- The front of a point source before a hit has a bounded slope. -/
theorem Orbit.front_slope (O : Orbit M q v σ t δ N₀) {K g : ℝ} (hK : Comparable M K) (hg : 0 < g)
    (hg1 : g ≤ 1) (hτ : 0 ≤ τ) (hF : Follows (q τ) (v τ) s (c :: l)) (hst : τ + s < t)
    (hN : TanAt M q v t τ N) (hδa : δ < τ + s)
    (hsp : ∀ u ∈ Ioo 0 t, M.IsHit q u → |u - (τ + s)| ≤ δ → g ≤ σ u) (x : Conf ι ν) :
    0 ≤ M.massInner (freeMap ι ν s (N (0, x))).1 (freeMap ι ν s (N (0, x))).2 ∧
    M.massInner (freeMap ι ν s (N (0, x))).2 (freeMap ι ν s (N (0, x))).2 ≤
      (2 / δ + N₀ * (16 * K ^ 9)) / g *
        M.massInner (freeMap ι ν s (N (0, x))).1 (freeMap ι ν s (N (0, x))).2 := by
  have hδ := O.pos
  have hs := hF.pos
  have hK0 : 0 < K := by linarith [hK.1]
  set a := τ + s with ha
  obtain ⟨e, ⟨he1, he2⟩, hes⟩ := exists_free_right (a := a - δ) (b := a - 3 * δ / 4) (by linarith)
    fun u hu => O.at u ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have he0 : 0 < e := by linarith
  obtain ⟨s₁, l₁, h1, h2, -⟩ := word_between he0
    (fun u hu => O.at u ⟨hu.1, by linarith [hu.2]⟩) hes
  rw [sub_zero] at h2
  obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt (max_lt (by linarith : e < a)
    (by linarith : τ < a)) (by linarith : a - δ / 4 < a))
  have hb3 : e < b := ((le_max_left _ _).trans (le_max_left _ _)).trans_lt hb1
  have hb4 : τ < b := ((le_max_right _ _).trans (le_max_left _ _)).trans_lt hb1
  have hb5 : a - δ / 4 < b := (le_max_right _ _).trans_lt hb1
  obtain ⟨s₂, l₂, h3, h4, h5⟩ := before_hit O.reg O.strict hτ hF hst hN
    (⟨s₁, l₁, h1, h2, rfl⟩ : M.IsTangent q v e (tangentMap (q 0) (v 0) s₁ l₁)) hb3 hb4 hb2
  obtain ⟨h6, h7⟩ := O.short hK hg he0.le hb3 (by linarith) (by linarith) h3 h4 fun u hu hh =>
    hsp u ⟨he0.trans hu.1, by linarith [hu.2]⟩ hh (by
      rw [abs_le]; constructor <;> linarith [hu.1, hu.2])
  rw [h5 (0, x)]
  set ξ₁ := tangentMap (q 0) (v 0) s₁ l₁ (0, x) with hξ₁
  have h8 : 0 ≤ M.massInner ξ₁.1 ξ₁.2 := by
    have := tangentMap_monotone l₁ _ _ _ h1 (0, x)
    simp only [mInner_zero_left, zero_add] at this
    exact (mul_nonneg h1.pos.le (mInner_self_nonneg x)).trans this
  have h9 := front_up (by positivity) l₂ _ _ _ h3 h6 ξ₁.1 ξ₁.2 0 le_rfl (by rw [zero_mul]; exact h8)
  have h10 := tangentMap_monotone l₂ _ _ _ h3 (ξ₁.1, ξ₁.2)
  set ξ₂ := tangentMap (q e) (v e) s₂ l₂ (ξ₁.1, ξ₁.2) with hξ₂
  have h11 := mul_nonneg h3.pos.le (mInner_self_nonneg (M := M) ξ₁.2)
  have hE : 0 ≤ M.massInner ξ₂.1 ξ₂.2 := by
    simp only at h10; linarith
  rw [zero_add, h4] at h9
  have h12 := slope_number (N₀ := N₀) hδ (by linarith) hE (by positivity) hg hg1 h7 h9
  change 0 ≤ M.massInner (ξ₂.1 + (a - b) • ξ₂.2) ξ₂.2 ∧ M.massInner ξ₂.2 ξ₂.2 ≤
    _ * M.massInner (ξ₂.1 + (a - b) • ξ₂.2) ξ₂.2
  rw [mInner_add_left, mInner_smul_left]
  have h13 : 0 ≤ (a - b) * M.massInner ξ₂.2 ξ₂.2 :=
    mul_nonneg (by linarith) (mInner_self_nonneg _)
  refine ⟨by linarith, h12.trans ?_⟩
  gcongr
  linarith

/-- The spatial part of the front before a hit, when the slope is bounded from below at an earlier free
time. -/
theorem Orbit.front_size (O : Orbit M q v σ t δ N₀) (hτ : 0 ≤ τ)
    (hF : Follows (q τ) (v τ) s (c :: l)) (hst : τ + s < t) (hN : TanAt M q v t τ N) {e : ℝ}
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v e A)
    (hea : e < τ + s) {ξ : Conf ι ν × Conf ι ν} {m : ℝ} (hm : 0 ≤ m)
    (h : M.massInner (A ξ).1 (A ξ).1 ≤ m * M.massInner (A ξ).1 (A ξ).2)
    (h' : 0 ≤ M.massInner (A ξ).1 (A ξ).2) :
    M.massInner (freeMap ι ν s (N ξ)).1 (freeMap ι ν s (N ξ)).1 ≤ (m + (τ + s - e)) *
      M.massInner (freeMap ι ν s (N ξ)).1 (freeMap ι ν s (N ξ)).2 := by
  obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt hea (by linarith [hF.pos] : τ < τ + s))
  obtain ⟨s₂, l₂, h3, h4, h5⟩ := before_hit O.reg O.strict hτ hF hst hN hA
    ((le_max_left _ _).trans_lt hb1) ((le_max_right _ _).trans_lt hb1) hb2
  rw [h5 ξ]
  have h6 := front_low l₂ _ _ _ h3 (A ξ).1 (A ξ).2 m hm h h'
  rw [h4] at h6
  have h7 := flight_low (by linarith [(le_max_left _ _).trans_lt hb1]) (sub_pos.2 hb2) h6
  rw [show m + (b - e) + (τ + s - b) = m + (τ + s - e) by ring] at h7
  exact h7

/-- The same from the time `0`, for a point source. -/
theorem Orbit.front_size_zero (O : Orbit M q v σ t δ N₀) (hτ : 0 ≤ τ)
    (hF : Follows (q τ) (v τ) s (c :: l)) (hst : τ + s < t) (hN : TanAt M q v t τ N)
    (x : Conf ι ν) :
    M.massInner (freeMap ι ν s (N (0, x))).1 (freeMap ι ν s (N (0, x))).1 ≤ (τ + s) *
      M.massInner (freeMap ι ν s (N (0, x))).1 (freeMap ι ν s (N (0, x))).2 := by
  obtain ⟨b, hb1, hb2⟩ := exists_between (by linarith [hF.pos] : τ < τ + s)
  obtain ⟨s₂, l₂, h3, h4, -, -, h5⟩ := before_hit_zero O.reg hτ hF hst hN hb1 hb2
  rw [h5 (0, x)]
  have h6 := front_low l₂ _ _ _ h3 0 x 0 le_rfl (by rw [mInner_zero_left, zero_mul])
    (by rw [mInner_zero_left])
  rw [h4] at h6
  have h7 := flight_low (by linarith) (sub_pos.2 hb2) h6
  rw [show 0 + b + (τ + s - b) = τ + s by ring] at h7
  exact h7

theorem flight_decay (p w : Conf ι ν) (r : ℝ) : M.massInner (p + r • w) (p + r • w) ≤
    M.massInner p p + 2 * r * M.massInner (p + r • w) w := by
  rw [mInner_add_self, mInner_add_left, mInner_smul_left, mInner_smul_right, mInner_smul_left,
    mInner_smul_right]
  have hw := mul_nonneg (sq_nonneg r) (mInner_self_nonneg (M := M) w)
  nlinarith

/-- The loss of the spatial norm of a tangent vector up to a hit. -/
theorem Orbit.decay (O : Orbit M q v σ t δ N₀) (hτ : 0 ≤ τ)
    (hF : Follows (q τ) (v τ) s (c :: l)) (hst : τ + s < t) (hN : TanAt M q v t τ N) {e : ℝ}
    {A : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hA : M.IsTangent q v e A)
    (hea : e < τ + s) (ξ : Conf ι ν × Conf ι ν) :
    M.massInner (freeMap ι ν s (N ξ)).1 (freeMap ι ν s (N ξ)).1 ≤ M.massInner (A ξ).1 (A ξ).1 +
      2 * (τ + s - e) * M.massInner (freeMap ι ν s (N ξ)).1 (freeMap ι ν s (N ξ)).2 := by
  obtain ⟨b, hb1, hb2⟩ := exists_between (max_lt hea (by linarith [hF.pos] : τ < τ + s))
  have hb3 : e < b := (le_max_left _ _).trans_lt hb1
  obtain ⟨s₂, l₂, h3, h4, h5⟩ := before_hit O.reg O.strict hτ hF hst hN hA
    hb3 ((le_max_right _ _).trans_lt hb1) hb2
  rw [h5 ξ]
  have h6 := norm_decay l₂ _ _ _ h3 (A ξ).1 (A ξ).2
  rw [h4] at h6
  set ξ₂ := tangentMap (q e) (v e) s₂ l₂ (A ξ) with hξ₂
  change M.massInner ξ₂.1 ξ₂.1 ≤ _ + 2 * (b - e) * M.massInner ξ₂.1 ξ₂.2 at h6
  change M.massInner (ξ₂.1 + (τ + s - b) • ξ₂.2) (ξ₂.1 + (τ + s - b) • ξ₂.2) ≤ _ +
    2 * (τ + s - e) * M.massInner (ξ₂.1 + (τ + s - b) • ξ₂.2) ξ₂.2
  have h7 := flight_decay (M := M) ξ₂.1 ξ₂.2 (τ + s - b)
  have h8 : M.massInner ξ₂.1 ξ₂.2 ≤ M.massInner (ξ₂.1 + (τ + s - b) • ξ₂.2) ξ₂.2 := by
    rw [mInner_add_left, mInner_smul_left]
    have := mul_nonneg (sub_pos.2 hb2).le (mInner_self_nonneg (M := M) ξ₂.2)
    linarith
  have h9 : 2 * (b - e) * M.massInner ξ₂.1 ξ₂.2 ≤
      2 * (b - e) * M.massInner (ξ₂.1 + (τ + s - b) • ξ₂.2) ξ₂.2 :=
    mul_le_mul_of_nonneg_left h8 (by linarith)
  linarith

/-- The same from the time `0`. -/
theorem Orbit.decay_zero (O : Orbit M q v σ t δ N₀) (hτ : 0 ≤ τ)
    (hF : Follows (q τ) (v τ) s (c :: l)) (hst : τ + s < t) (hN : TanAt M q v t τ N)
    (ξ : Conf ι ν × Conf ι ν) :
    M.massInner (freeMap ι ν s (N ξ)).1 (freeMap ι ν s (N ξ)).1 ≤ M.massInner ξ.1 ξ.1 +
      2 * (τ + s) * M.massInner (freeMap ι ν s (N ξ)).1 (freeMap ι ν s (N ξ)).2 := by
  obtain ⟨b, hb1, hb2⟩ := exists_between (by linarith [hF.pos] : τ < τ + s)
  obtain ⟨s₂, l₂, h3, h4, -, -, h5⟩ := before_hit_zero O.reg hτ hF hst hN hb1 hb2
  rw [h5 ξ]
  have h6 := norm_decay l₂ _ _ _ h3 ξ.1 ξ.2
  rw [h4] at h6
  set ξ₂ := tangentMap (q 0) (v 0) s₂ l₂ ξ with hξ₂
  change M.massInner ξ₂.1 ξ₂.1 ≤ _ + 2 * b * M.massInner ξ₂.1 ξ₂.2 at h6
  change M.massInner (ξ₂.1 + (τ + s - b) • ξ₂.2) (ξ₂.1 + (τ + s - b) • ξ₂.2) ≤ _ +
    2 * (τ + s) * M.massInner (ξ₂.1 + (τ + s - b) • ξ₂.2) ξ₂.2
  have h7 := flight_decay (M := M) ξ₂.1 ξ₂.2 (τ + s - b)
  have h8 : M.massInner ξ₂.1 ξ₂.2 ≤ M.massInner (ξ₂.1 + (τ + s - b) • ξ₂.2) ξ₂.2 := by
    rw [mInner_add_left, mInner_smul_left]
    have := mul_nonneg (sub_pos.2 hb2).le (mInner_self_nonneg (M := M) ξ₂.2)
    linarith
  have h9 : 2 * b * M.massInner ξ₂.1 ξ₂.2 ≤
      2 * b * M.massInner (ξ₂.1 + (τ + s - b) • ξ₂.2) ξ₂.2 :=
    mul_le_mul_of_nonneg_left h8 (by linarith)
  linarith

/-- The slope of the focusing vectors just after a hit: up to the part `d` of the free propagation it
is bounded. -/
theorem Orbit.focus_slope (O : Orbit M q v σ t δ N₀) {K g : ℝ} (hK : Comparable M K) (hg : 0 < g)
    (hg1 : g ≤ 1) {a : ℝ} (ha : 0 < a) {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows (q a) (v a) s l) (hT : totalTime s l = t - a)
    (hsp : ∀ u ∈ Ioo 0 t, M.IsHit q u → |u - a| ≤ δ → g ≤ σ u) {B : Conf ι ν →ₗ[ℝ] Conf ι ν}
    (hB : ∀ p, (tangentMap (q a) (v a) s l (p, -B p)).1 = 0) :
    ∃ d : ℝ, 0 ≤ d ∧ ∀ y, 0 ≤ M.massInner y (B y - d • y) ∧
      M.massInner (B y - d • y) (B y - d • y) ≤
        (2 / δ + N₀ * (16 * K ^ 9)) / g * M.massInner y (B y - d • y) := by
  have hδ := O.pos
  have hK0 : 0 < K := by linarith [hK.1]
  have hat : a < t := by linarith [hF.totalTime_pos]
  rcases le_or_gt (t - a) δ with h1 | h1
  · obtain ⟨h2, h3⟩ := O.short hK hg ha.le hat le_rfl h1 hF hT fun u hu hh =>
      hsp u ⟨ha.trans hu.1, hu.2⟩ hh (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])
    refine ⟨(t - a)⁻¹, inv_nonneg.2 (by linarith), fun y => ?_⟩
    obtain ⟨h4, h5⟩ := focus_end (by positivity) l _ _ _ hF h2 y (-B y) (hB y)
    rw [hT] at h4 h5
    have h6 : -B y + (t - a)⁻¹ • y = -(B y - (t - a)⁻¹ • y) := by abel
    rw [h6] at h4 h5
    simp only [stab_neg_left, stab_neg_right, neg_neg] at h4 h5
    refine ⟨h4, h5.trans ?_⟩
    gcongr
    calc (l.length : ℝ) * (16 * K ^ 9 / g) ≤ N₀ * (16 * K ^ 9 / g) := by gcongr
      _ = (0 + N₀ * (16 * K ^ 9)) / g := by ring
      _ ≤ _ := by gcongr; positivity
  · obtain ⟨e, ⟨he1, he2⟩, hes⟩ := exists_free_right (a := a + δ / 2) (b := a + δ) (by linarith)
      fun u hu => O.at u ⟨by linarith [hu.1], by linarith [hu.2]⟩
    obtain ⟨s₃, l₃, h2, h3, -⟩ := word_between (by linarith : a < e)
      (fun u hu => O.at u ⟨by linarith [hu.1], by linarith [hu.2]⟩) hes
    obtain ⟨r, k, h4, h5⟩ := exists_rest l₃ _ _ _ _ _ h2 hF (by rw [h3, hT]; linarith)
    obtain ⟨h6, h7⟩ := O.short hK hg ha.le (by linarith : a < e) (by linarith) (by linarith) h2 h3
      fun u hu hh => hsp u ⟨ha.trans hu.1, by linarith [hu.2]⟩ hh
        (by rw [abs_le]; constructor <;> linarith [hu.1, hu.2])
    refine ⟨0, le_rfl, fun y => ?_⟩
    have h8 : M.massInner (tangentMap (q a) (v a) s₃ l₃ (y, -B y)).1
        (tangentMap (q a) (v a) s₃ l₃ (y, -B y)).2 ≤ 0 := by
      have g1 := tangentMap_monotone k _ _ _ h4 (tangentMap (q a) (v a) s₃ l₃ (y, -B y))
      rw [← h5, hB y, mInner_zero_left] at g1
      have g2 := mul_nonneg h4.pos.le
        (mInner_self_nonneg (M := M) (tangentMap (q a) (v a) s₃ l₃ (y, -B y)).2)
      linarith
    obtain ⟨h9, h10⟩ := focus_up (by positivity) l₃ _ _ _ h2 h6 y (-B y) h8
    simp only [stab_neg_left, stab_neg_right, neg_neg] at h9 h10
    rw [zero_smul, sub_zero]
    rw [h3] at h10
    exact ⟨h9, slope_number (N₀ := N₀) hδ (by linarith) h9 (by positivity) hg hg1 h7 h10⟩

end Hit

/-! ### The directions of the velocity and of the drift -/

theorem relVel_eq_zero_of_orthogonal {n : Conf ι ν} (hn : ∀ y ∈ M.velSpace, M.massInner y n = 0)
    (e : M.Symbol) : e.relVel n = 0 := by
  have h1 := hn _ (normalSpace_le e (lift_mem e (e.relVel n)))
  rw [mInner_comm, mInner_lift] at h1
  have h2 := redMass_pos e
  exact inner_self_eq_zero.1 ((mul_eq_zero.1 h1).resolve_left h2.ne')

variable (M) in
/-- The variations orthogonal to the velocity `V` in the velocity space. -/
@[expose] noncomputable def crossSpace (V : Conf ι ν) : Submodule ℝ (Conf ι ν) :=
  M.velSpace ⊓ LinearMap.ker (M.massForm V)

variable (M) in
/-- The variations in the direction of the velocity `V` and of the common drift. -/
@[expose] noncomputable def radialSpace (V : Conf ι ν) : Submodule ℝ (Conf ι ν) :=
  Submodule.span ℝ {V} ⊔ M.massForm.orthogonal M.velSpace

theorem mem_crossSpace {V x : Conf ι ν} (h : x ∈ crossSpace M V) :
    x ∈ M.velSpace ∧ M.massInner x V = 0 := by
  refine ⟨h.1, ?_⟩
  have h2 : M.massForm V x = 0 := h.2
  rwa [massForm_apply, mInner_comm] at h2

theorem mem_radialSpace {V x : Conf ι ν} (h : x ∈ radialSpace M V) :
    ∃ (r : ℝ) (n : Conf ι ν), (∀ y ∈ M.velSpace, M.massInner y n = 0) ∧ x = r • V + n := by
  obtain ⟨y, hy, n, hn, rfl⟩ := Submodule.mem_sup.1 h
  obtain ⟨r, rfl⟩ := Submodule.mem_span_singleton.1 hy
  exact ⟨r, n, fun y hy => LinearMap.BilinForm.mem_orthogonal_iff.1 hn y hy, rfl⟩

theorem cross_sup_radial (V : Conf ι ν) (hV : V ∈ M.velSpace) :
    crossSpace M V ⊔ radialSpace M V = ⊤ := by
  rw [eq_top_iff]
  intro u _
  obtain ⟨b, hb, h1⟩ := exists_decomp M M.velSpace u
  obtain ⟨r, hr, h2⟩ := exists_decomp M (Submodule.span ℝ {V}) b
  have hrV : r ∈ M.velSpace := by
    obtain ⟨x, rfl⟩ := Submodule.mem_span_singleton.1 hr
    exact M.velSpace.smul_mem x hV
  have e1 : b - r ∈ crossSpace M V := by
    refine ⟨M.velSpace.sub_mem hb hrV, ?_⟩
    change M.massForm V (b - r) = 0
    rw [massForm_apply, mInner_comm]
    exact h2 V (Submodule.mem_span_singleton_self V)
  have e2 : r + (u - b) ∈ radialSpace M V := by
    refine Submodule.add_mem_sup hr (LinearMap.BilinForm.mem_orthogonal_iff.2 fun y hy => ?_)
    change M.massInner y (u - b) = 0
    rw [mInner_comm]
    exact h1 y hy
  have e3 : u = (b - r) + (r + (u - b)) := by abel
  rw [e3]
  exact Submodule.add_mem_sup e1 e2

section Local

variable {τ s : ℝ} {c : M.Contact × ℝ} {l : List (M.Contact × ℝ)}
  {N : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)}

/-- The point source front before a hit: the pairings, the orthogonal directions and the radial
directions. -/
theorem Orbit.front_geometry (O : Orbit M q v σ t δ N₀) (hτ : 0 ≤ τ)
    (hF : Follows (q τ) (v τ) s (c :: l)) (hst : τ + s < t) (hN : TanAt M q v t τ N) :
    (∀ x x', M.massInner (freeMap ι ν s (N (0, x))).1 (freeMap ι ν s (N (0, x'))).2 =
      M.massInner (freeMap ι ν s (N (0, x))).2 (freeMap ι ν s (N (0, x'))).1) ∧
    (∀ x, x ≠ 0 → 0 < M.massInner (freeMap ι ν s (N (0, x))).1 (freeMap ι ν s (N (0, x))).2) ∧
    (∀ x ∈ crossSpace M (v 0), (freeMap ι ν s (N (0, x))).1 ∈ M.velSpace ∧
      M.massInner (freeMap ι ν s (N (0, x))).1 (v τ) = 0) ∧
    ∀ (r : ℝ) (n : Conf ι ν), (∀ y ∈ M.velSpace, M.massInner y n = 0) →
      freeMap ι ν s (N (0, r • v 0 + n)) = ((τ + s) • (r • v τ + n), r • v τ + n) := by
  obtain ⟨b, hb1, hb2⟩ := exists_between (by linarith [hF.pos] : τ < τ + s)
  obtain ⟨s₂, l₂, h3, h4, h5, h6, h7⟩ := before_hit_zero O.reg hτ hF hst hN hb1 hb2
  simp only [h7]
  have hr : 0 < τ + s - b := sub_pos.2 hb2
  have hfm : ∀ ξ : Conf ι ν × Conf ι ν, freeMap ι ν (τ + s - b) ξ =
      (ξ.1 + (τ + s - b) • ξ.2, ξ.2) := fun ξ => rfl
  simp only [hfm]
  refine ⟨fun x x' => ?_, fun x hx => ?_, fun x hx => ?_, fun r n hn => ?_⟩
  · have g1 := tangentMap_symplectic l₂ _ _ _ h3 (0, x) (0, x')
    simp only [mInner_zero_left, mInner_zero_right, sub_zero] at g1
    rw [mInner_add_left, mInner_add_right, mInner_smul_left, mInner_smul_right]
    linarith
  · have g1 := tangentMap_monotone l₂ _ _ _ h3 (0, x)
    simp only [mInner_zero_left, zero_add] at g1
    have g2 := mul_pos h3.pos (mInner_self_pos (M := M) hx)
    rw [mInner_add_left, mInner_smul_left]
    have g3 := mul_nonneg hr.le (mInner_self_nonneg (M := M)
      (tangentMap (q 0) (v 0) s₂ l₂ (0, x)).2)
    linarith
  · obtain ⟨g1, g2⟩ := mem_crossSpace hx
    obtain ⟨g3, g4⟩ := tangentMap_mem l₂ (q 0) (v 0) s₂ (0, x) M.velSpace.zero_mem g1
    obtain ⟨g5, g6⟩ := tangentMap_orthogonal h3 (mInner_zero_left (M := M) (v 0)) g2
    rw [h5, h6] at g5 g6
    refine ⟨M.velSpace.add_mem g3 (M.velSpace.smul_mem _ g4), ?_⟩
    rw [mInner_add_left, mInner_smul_left, g5, g6, mul_zero, add_zero]
  · have g1 := tangentMap_radial l₂ _ _ _ h3 0 n (fun e => map_zero _)
      (relVel_eq_zero_of_orthogonal hn) 0 r
    rw [zero_smul, zero_add, h4, h5, h6] at g1
    simp only at g1
    rw [g1]
    refine Prod.ext ?_ rfl
    simp only
    module

/-- The vectors whose position part vanishes at the end, in the radial directions. -/
theorem focusSlope_radial {Q V : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)}
    (hF : Follows Q V s l) {B : Conf ι ν →ₗ[ℝ] Conf ι ν}
    (hB2 : ∀ p w, (tangentMap Q V s l (p, w)).1 = (tangentMap Q V s l (0, w + B p)).1)
    (hB3 : ∀ w, (tangentMap Q V s l (0, w)).1 = 0 → w = 0) (r : ℝ) {n : Conf ι ν}
    (hn : ∀ e : M.Symbol, e.relVel n = 0) :
    B (r • V + n) = (totalTime s l)⁻¹ • (r • V + n) := by
  have hT := hF.totalTime_pos
  set T := totalTime s l with hTd
  have h1 := tangentMap_radial l Q V s hF n (-T⁻¹ • n) hn
    (fun e => by rw [map_smul, hn, smul_zero]) r (-T⁻¹ * r)
  have h2 : (tangentMap Q V s l (r • V + n, -T⁻¹ • (r • V + n))).1 = 0 := by
    have e1 : -T⁻¹ • (r • V + n) = (-T⁻¹ * r) • V + -T⁻¹ • n := by module
    rw [e1, h1]
    simp only [← hTd]
    have e2 : r + T * (-T⁻¹ * r) = 0 := by field_simp; ring
    have e3 : n + T • -T⁻¹ • n = 0 := by
      rw [smul_smul, mul_neg, mul_inv_cancel₀ hT.ne']; module
    rw [e2, e3, zero_smul, add_zero]
  rw [hB2] at h2
  have h3 := hB3 _ h2
  rw [neg_smul] at h3
  exact (neg_add_eq_zero.1 h3).symm

/-- **The trace at one hit.** -/
theorem Orbit.local_trace (O : Orbit M q v σ t δ N₀) {K₀ K g P lam : ℝ} (hK₀ : Comparable M K₀)
    (hK : K₀ + (2 / δ + N₀ * (16 * K₀ ^ 9)) + 16 * K₀ ^ 9 ≤ K) (hg : 0 < g) (hg1 : g ≤ 1)
    (hτ : 0 ≤ τ) (hF : Follows (q τ) (v τ) s (c :: l)) (hst : τ + totalTime s (c :: l) = t)
    (hN : TanAt M q v t τ N) (hδa : δ < τ + s)
    (hsp : ∀ u ∈ Ioo 0 t, M.IsHit q u → |u - (τ + s)| ≤ δ → g ≤ σ u) (hP : 0 ≤ P) (hl : 0 < lam)
    (hKl : 1 ≤ K * lam) {ξ : Conf ι ν × Conf ι ν}
    (hz : ∀ x ∈ crossSpace M (v 0), M.massInner (freeMap ι ν s (N (0, x))).1
      (freeMap ι ν s (N (0, x))).1 ≤ K * lam ^ 2 *
        M.massInner (freeMap ι ν s (N (0, x))).1 (freeMap ι ν s (N (0, x))).2)
    (hp : M.massInner (freeMap ι ν s (N ξ)).1 (freeMap ι ν s (N ξ)).1 ≤ P ^ 2 +
      2 * lam ^ 2 * M.massInner (freeMap ι ν s (N ξ)).1 (freeMap ι ν s (N ξ)).2)
    {G : Conf ι ν →ₗ[ℝ] Conf ι ν}
    (hG : ∀ w, (tangentMap (q τ) (v τ) s (c :: l) (N (0, G w))).1 = w)
    (hξ : (tangentMap (q τ) (v τ) s (c :: l) (N ξ)).1 = 0) {X : Conf ι ν →ₗ[ℝ] Conf ι ν}
    (hX : ∀ x, X x = (tangentMap (q τ + s • v τ) (c.1.out (q τ + s • v τ) (v τ)) c.2 l
      ((fderiv ℝ (hitMap c.1) (q τ, v τ) (N ξ) -
        c.1.hitVar (q τ + s • v τ) (v τ) ((N ξ).1 + s • (N ξ).2) •
          (shiftL ι ν).comp (hitMap c.1 (q τ, v τ))) (N (0, x)))).1) :
    |LinearMap.trace ℝ (Conf ι ν) (G ∘ₗ X)| ≤
      Module.finrank ℝ (Conf ι ν) * (200 * K ^ 12 * (√g)⁻¹ ^ 3 * P) := by
  have hδ := O.pos
  have hs := hF.pos
  have hs' := hF.2.2.2.2.totalTime_pos
  rw [totalTime_cons] at hst
  have hat : τ + s < t := by linarith
  have ha0 : 0 < τ + s := by linarith
  have hK00 : 0 < K₀ := by linarith [hK₀.1]
  set k := 16 * K₀ ^ 9 with hk
  have hk0 : 0 < k := by positivity
  set K₁ := 2 / δ + N₀ * k with hK₁
  have hK₁0 : 0 < K₁ := by positivity
  have hKK : Comparable M K := hK₀.mono (by linarith)
  have hK0 : 0 < K := by linarith
  obtain ⟨hv1, hv2, hv3⟩ := O.unit (u := τ) ⟨hτ, by linarith⟩
  obtain ⟨e1, e2⟩ := state_after_hit hF fun u hu =>
    O.at u ⟨hτ.trans hu.1, hu.2.trans hat.le⟩
  obtain ⟨f1, f2, f3, f4⟩ := O.front_geometry hτ hF hat hN
  have f5 := O.front_slope hK₀ hg hg1 hτ hF hat hN hδa hsp
  have hFc := hF
  obtain ⟨-, -, h3, h4, h5⟩ := hF
  set Q := q τ + s • v τ with hQ
  set V := v τ with hV
  have ht : c.1.hitTime (q τ, V) = s := c.1.hitTime_eq h3.1 h4
  have hσg : g ≤ -inner ℝ (c.1.rel Q) (c.1.e.relVel V) := by
    have g1 : c.1.Only (q (τ + s)) := by rw [e1]; exact h3
    have g2 := hsp (τ + s) ⟨ha0, hat⟩ (isHit_of_only g1) (by rw [sub_self, abs_zero]; exact hδ.le)
    rw [O.speed _ _ g1, e2, c.1.inner_rel_out _ _ g1.1, e1] at g2
    exact g2
  -- the focusing slope after the hit
  obtain ⟨B, hB1, hB2, hB3, hB4, hB5⟩ := exists_focusSlope h5
  obtain ⟨d, hd, hβ⟩ := O.focus_slope hK₀ hg hg1 ha0 (s := c.2) (l := l)
    (by rw [e2, e1]; exact h5) (by linarith) hsp (B := B) (by rw [e2, e1]; exact hB1)
  -- the tangent map up to the state after the hit
  set W : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν) := (freeMap ι ν s).comp N with hW
  have hWa : ∀ η, freeMap ι ν s (N η) = W η := fun η => rfl
  simp only [hWa] at f1 f2 f3 f4 f5 hz hp
  set H : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν) := (c.1.tangent Q V).comp W with hH
  have hHa : ∀ η, H η = (c.1.out Q (W η).1, c.1.out Q (W η).2 + c.1.kick Q V (W η).1) := fun η =>
    rfl
  have hHm : ∀ η, hitMap c.1 (q τ, V) (N η) = H η := fun η => by
    rw [hitMap_apply, ht]; rfl
  have hΛH : ∀ η, tangentMap (q τ) V s (c :: l) (N η) =
      tangentMap Q (c.1.out Q V) c.2 l (H η) := fun η => rfl
  -- the bilinear form
  set F₁ : Conf ι ν →ₗ[ℝ] Conf ι ν := (LinearMap.fst ℝ _ _).comp (H.comp (LinearMap.inr ℝ _ _)) with hF₁
  set F₂ : Conf ι ν →ₗ[ℝ] Conf ι ν := (LinearMap.snd ℝ _ _).comp (H.comp (LinearMap.inr ℝ _ _)) with hF₂
  have hF₁a : ∀ x, F₁ x = c.1.out Q (W (0, x)).1 := fun x => rfl
  have hF₂a : ∀ x, F₂ x = c.1.out Q (W (0, x)).2 + c.1.kick Q V (W (0, x)).1 := fun x => rfl
  set h : Conf ι ν →ₗ[ℝ] Conf ι ν →ₗ[ℝ] ℝ := M.massForm.compl₁₂ F₁ (F₂ + B ∘ₗ F₁) with hh
  have hha : ∀ x y, h x y = M.massInner (F₁ x) (F₂ y) + M.massInner (F₁ x) (B (F₁ y)) := by
    intro x y
    change M.massForm (F₁ x) (F₂ y + B (F₁ y)) = _
    rw [massForm_apply, mInner_add_right]
  -- the operator
  have hop : ∀ x, F₂ (G (X x)) + B (F₁ (G (X x))) =
      ((fderiv ℝ (hitMap c.1) (q τ, V) (N ξ) - c.1.hitVar Q V ((N ξ).1 + s • (N ξ).2) •
          (shiftL ι ν).comp (hitMap c.1 (q τ, V))) (N (0, x))).2 +
        B ((fderiv ℝ (hitMap c.1) (q τ, V) (N ξ) - c.1.hitVar Q V ((N ξ).1 + s • (N ξ).2) •
          (shiftL ι ν).comp (hitMap c.1 (q τ, V))) (N (0, x))).1 := by
    intro x
    set L := (fderiv ℝ (hitMap c.1) (q τ, V) (N ξ) - c.1.hitVar Q V ((N ξ).1 + s • (N ξ).2) •
          (shiftL ι ν).comp (hitMap c.1 (q τ, V))) (N (0, x)) with hL
    have g1 := hG (X x)
    rw [hΛH] at g1
    replace g1 := g1.trans (hX x)
    have g2 : (tangentMap Q (c.1.out Q V) c.2 l (0, F₂ (G (X x)) + B (F₁ (G (X x))))).1 =
        (tangentMap Q (c.1.out Q V) c.2 l (0, L.2 + B L.1)).1 := by
      rw [← hB2, ← hB2]; exact g1
    have g3 := hB3 (F₂ (G (X x)) + B (F₁ (G (X x))) - (L.2 + B L.1)) (by
      have g4 : ((0, F₂ (G (X x)) + B (F₁ (G (X x))) - (L.2 + B L.1)) : Conf ι ν × Conf ι ν) =
          (0, F₂ (G (X x)) + B (F₁ (G (X x)))) - (0, L.2 + B L.1) := by
        refine Prod.ext ?_ rfl
        simp
      rw [g4, map_sub, Prod.fst_sub, g2, sub_self])
    exact sub_eq_zero.1 g3
  have hchi : ∀ x, h x ((G ∘ₗ X) x) =
      -kc M c.1 * ((inner ℝ (c.1.contactVar Q V (W ξ).1) (c.1.e.relVel V) +
          inner ℝ (c.1.rel Q) (c.1.e.relVel (W ξ).2)) *
          inner ℝ (c.1.contactVar Q V (W (0, x)).1) (c.1.contactVar Q V (W (0, x)).1) -
        2 * (inner ℝ (c.1.contactVar Q V (W ξ).1) (c.1.contactVar Q V (W (0, x)).1) +
          c.1.hitVar Q V (W (0, x)).1 * inner ℝ (c.1.rel Q) (c.1.e.relVel (W ξ).2)) *
            inner ℝ (c.1.contactVar Q V (W (0, x)).1) (c.1.e.relVel V) +
        2 * inner ℝ (c.1.rel Q) (c.1.e.relVel V) * c.1.hitVar Q V (W (0, x)).1 *
          inner ℝ (c.1.contactVar Q V (W (0, x)).1) (c.1.e.relVel (W ξ).2)) +
      c.1.hitVar Q V (W ξ).1 * M.massInner (c.1.out Q (W (0, x)).2) (c.1.kick Q V (W (0, x)).1) -
      M.massInner (reflVar c.1 Q (c.1.contactVar Q V (W ξ).1) (W (0, x)).1)
        (c.1.out Q (W (0, x)).2 + c.1.kick Q V (W (0, x)).1) +
      M.massInner (B (F₁ x)) (reflVar c.1 Q (c.1.contactVar Q V (W ξ).1) (W (0, x)).1) -
      c.1.hitVar Q V (W ξ).1 * M.massInner (B (F₁ x)) (c.1.kick Q V (W (0, x)).1) := by
    intro x
    rw [hha, ← mInner_add_right]
    change M.massInner (F₁ x) (F₂ (G (X x)) + B (F₁ (G (X x)))) = _
    rw [hop x, mInner_add_right, ← hB4]
    exact hit_variation c.1 h3.1 h4 (N ξ) (N (0, x)) (B (F₁ x))
  -- the kicks of the front and of the focusing vector
  have hkn : ∀ y, 0 ≤ M.massInner (c.1.out Q y) (c.1.kick Q V y) := fun y =>
    kick_nonneg c.1 Q V y h3.1 h4
  have hself : ∀ x, h x x = M.massInner (W (0, x)).1 (W (0, x)).2 +
      M.massInner (c.1.out Q (W (0, x)).1) (c.1.kick Q V (W (0, x)).1) +
      M.massInner (F₁ x) (B (F₁ x) - d • F₁ x) + d * M.massInner (W (0, x)).1 (W (0, x)).1 := by
    intro x
    rw [hha, hF₂a, mInner_add_right, mInner_sub_right, mInner_smul_right, hF₁a,
      mInner_out _ _ _ _ h3.1, mInner_out _ _ _ _ h3.1]
    ring
  refine trace_le_of_form h (fun x y => ?_) (fun x hx => ?_) (crossSpace M (v 0))
    (radialSpace M (v 0)) (cross_sup_radial _ O.mem) (fun x hx y hy => ?_) (G ∘ₗ X)
    (fun x hx hx1 => ?_) (fun x hx _ => ?_)
  · -- symmetry
    rw [hha, hha, hF₂a, hF₂a, ← hB4, mInner_comm (B (F₁ x)), mInner_add_right, mInner_add_right,
      hF₁a, hF₁a, mInner_out _ _ _ _ h3.1, mInner_out _ _ _ _ h3.1, f1 x y,
      mInner_comm (W (0, x)).2, kick_symm c.1 Q V (W (0, x)).1 (W (0, y)).1 h3.1 h4.ne]
  · -- positivity
    rw [hself]
    have g1 := f2 x hx
    have g2 := hkn (W (0, x)).1
    have g3 := (hβ (F₁ x)).1
    have g4 := mul_nonneg hd (mInner_self_nonneg (M := M) (W (0, x)).1)
    linarith
  · -- orthogonality
    obtain ⟨r, n, hn, rfl⟩ := mem_radialSpace hy
    obtain ⟨g1, g2⟩ := f3 x hx
    have hn' := relVel_eq_zero_of_orthogonal hn
    have g3 := f4 r n hn
    set m := r • V + n with hm
    have g4 : c.1.kick Q V ((τ + s) • m) = 0 := by
      refine kick_eq_zero _ _ _ _ ?_
      rw [map_smul, hm, contactVar_radial c.1 Q V h4.ne hn' r, smul_zero]
    have g5 : c.1.out Q m = r • c.1.out Q V + n := by
      rw [hm]
      refine (map_add (c.1.e.refl _) _ _).trans ?_
      rw [map_smul]
      exact congrArg _ (out_drift c.1 Q hn')
    have g6 : F₁ (r • v 0 + n) = (τ + s) • c.1.out Q m := by
      rw [hF₁a, g3]; exact out_smul _ _ _ _
    have g7 : F₂ (r • v 0 + n) = c.1.out Q m := by rw [hF₂a, g3, g4, add_zero]
    have g8 : B (c.1.out Q m) = (totalTime c.2 l)⁻¹ • c.1.out Q m := by
      rw [g5]; exact focusSlope_radial h5 hB2 hB3 r hn'
    have g9 : M.massInner (F₁ x) (c.1.out Q m) = 0 := by
      rw [hF₁a, mInner_out _ _ _ _ h3.1, hm, mInner_add_right, mInner_smul_right, g2, hn _ g1]
      ring
    rw [hha, g6, g7, map_smul, g8, mInner_smul_right, mInner_smul_right, g9]
    ring
  · -- the estimate on the orthogonal directions
    rw [hchi]
    have g0 : B (F₁ x) = d • c.1.out Q (W (0, x)).1 + (B (F₁ x) - d • F₁ x) := by
      rw [hF₁a]; abel
    rw [g0]
    have hKg : ∀ {r w : ℝ}, r ≤ K → 0 ≤ w → r / g * w ≤ K / g * w := fun hr hw => by gcongr
    obtain ⟨b1, b2⟩ := f5 x
    obtain ⟨b3, b4⟩ := hβ (F₁ x)
    -- the focusing vector at the hit
    have hfoc : c.1.out Q (W ξ).2 + c.1.kick Q V (W ξ).1 = -B (c.1.out Q (W ξ).1) := by
      have g1 := hξ
      rw [hΛH, hHa, hB2] at g1
      exact eq_neg_of_add_eq_zero_left (hB3 _ g1)
    set p := (W ξ).1 with hpd
    set w := (W ξ).2 with hwd
    obtain ⟨b5, b6⟩ := hβ (c.1.out Q p)
    set β := B (c.1.out Q p) - d • c.1.out Q p with hβd
    have g1 : -M.massInner p w = d * M.massInner p p + M.massInner (c.1.out Q p) β +
        M.massInner (c.1.out Q p) (c.1.kick Q V p) := by
      have g2 : c.1.out Q w = -B (c.1.out Q p) - c.1.kick Q V p := by rw [← hfoc]; abel
      rw [← mInner_out c.1 Q p w h3.1, g2, mInner_sub_right, stab_neg_right, hβd, mInner_sub_right,
        mInner_smul_right, mInner_out _ _ _ _ h3.1]
      ring
    have g2 := hkn p
    have g3 := mul_nonneg hd (mInner_self_nonneg (M := M) p)
    have g4 : M.massInner (w + d • p) (w + d • p) ≤ K / g * -M.massInner p w := by
      have e3 : c.1.out Q (w + d • p) = (-1 : ℝ) • (β + c.1.kick Q V p) := by
        have : c.1.out Q (w + d • p) = c.1.out Q w + d • c.1.out Q p :=
          (map_add (c.1.e.refl _) _ _).trans (congrArg _ (map_smul (c.1.e.refl _) _ _))
        rw [this, hβd]
        have e4 : c.1.out Q w = -B (c.1.out Q p) - c.1.kick Q V p := by rw [← hfoc]; abel
        rw [e4]; module
      rw [← mInner_out c.1 Q _ _ h3.1, e3, mInner_smul_left, mInner_smul_right]
      have hU : ‖c.1.e.relVel V‖ ≤ K₀ := (norm_relVel_le hK₀ c.1.e V).trans (by nlinarith [hK₀.1])
      have e5 := sum_le_of_le' (x := β) (y := c.1.kick Q V p) (by positivity : 0 ≤ K₁ / g)
        (by positivity : 0 < k / g) b6 (kick_sq_le hK₀ c.1 Q V p h3.1 hU hg hσg) b5
      calc -1 * (-1 * M.massInner (β + c.1.kick Q V p) (β + c.1.kick Q V p)) =
            M.massInner (β + c.1.kick Q V p) (β + c.1.kick Q V p) := by ring
        _ ≤ (K₁ / g + k / g) * (M.massInner (c.1.out Q p) β +
              M.massInner (c.1.out Q p) (c.1.kick Q V p)) := e5
        _ ≤ (K₁ / g + k / g) * -M.massInner p w := by
            gcongr
            linarith
        _ = (K₁ + k) / g * -M.massInner p w := by ring
        _ ≤ K / g * -M.massInner p w := hKg (by linarith) (by linarith)
    refine hit_estimate hKK c.1 h3.1 hg hg1 hσg hv3 (E := -M.massInner p w) hd hl hKl hP
      (b2.trans (hKg (by linarith) b1)) (hz x hx) ?_ ?_ ?_ (by linarith) (by linarith) ?_ g4
    · rw [← hF₁a]
      exact b4.trans (hKg (by linarith) b3)
    · have := hself x
      rw [hx1, hF₁a] at this
      rw [hF₁a]
      linarith
    · refine le_of_sq_le_sq ?_ hP
      rw [rate_massNorm_sq]
      have : 0 ≤ 2 * lam ^ 2 * -M.massInner p w := by
        have : 0 ≤ -M.massInner p w := by linarith
        positivity
      linarith
    · have := mInner_self_nonneg (M := M) p
      linarith
  · -- the radial directions
    rw [hchi]
    obtain ⟨r, n, hn, rfl⟩ := mem_radialSpace hx
    have hn' := relVel_eq_zero_of_orthogonal hn
    have g3 := f4 r n hn
    set m := r • V + n with hm
    have g0 : c.1.contactVar Q V ((τ + s) • m) = 0 := by
      rw [map_smul, hm, contactVar_radial c.1 Q V h4.ne hn' r, smul_zero]
    have g4 : c.1.kick Q V ((τ + s) • m) = 0 := kick_eq_zero _ _ _ _ g0
    have g5 : c.1.out Q m = r • c.1.out Q V + n := by
      rw [hm]
      refine (map_add (c.1.e.refl _) _ _).trans ?_
      rw [map_smul]
      exact congrArg _ (out_drift c.1 Q hn')
    have g6 : F₁ (r • v 0 + n) = (τ + s) • c.1.out Q m := by
      rw [hF₁a, g3]; exact out_smul _ _ _ _
    have g8 : B (c.1.out Q m) = (totalTime c.2 l)⁻¹ • c.1.out Q m := by
      rw [g5]; exact focusSlope_radial h5 hB2 hB3 r hn'
    have g9 : M.massInner (c.1.out Q m) (reflVar c.1 Q (c.1.contactVar Q V (W ξ).1)
        ((τ + s) • m)) = 0 := by
      have e3 := mInner_out_reflVar c.1 Q ((τ + s) • m) (c.1.contactVar Q V (W ξ).1) h3.1
        (inner_rel_contactVar c.1 Q V (W ξ).1 h4.ne)
      rw [out_smul, mInner_smul_left] at e3
      exact (mul_eq_zero.1 e3).resolve_left ha0.ne'
    rw [g6, map_smul, g8, g3]
    simp only [g0, g4, inner_zero_left, inner_zero_right, mInner_zero_right, mInner_smul_left,
      add_zero, mul_zero, sub_zero]
    rw [mInner_comm (reflVar _ _ _ _), g9]
    simp only [mul_zero, sub_zero, add_zero, abs_zero, zero_add, neg_zero, zero_mul]
    positivity

end Local

theorem Orbit.strict_of_free (O : Orbit M q v σ t δ N₀) {u : ℝ} (hu : u ∈ Icc 0 t)
    (h : M.IsFree q u) : M.UStrict (q u) :=
  comi_strict_of_not_hit (O.at u hu) fun ⟨e, n, ha⟩ => h e n ha

/-- The size of the front and of the focusing vector before a hit, from a window or from the time
`0`. -/
theorem Orbit.size_data (O : Orbit M q v σ t δ N₀) {κ θ L K P : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hK1 : 1 + κ⁻¹ / δ ≤ K) (hK2 : (√(min L δ))⁻¹ ≤ K) {τ s : ℝ} {c : M.Contact × ℝ}
    {l : List (M.Contact × ℝ)} {N : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)} (hτ : 0 ≤ τ)
    (hF : Follows (q τ) (v τ) s (c :: l)) (hst : τ + s < t) (hN : TanAt M q v t τ N)
    (hδa : δ < τ + s) {ξ : Conf ι ν × Conf ι ν}
    (hw : M.massNorm ξ.1 ≤ P ∨ ∃ r > (0 : ℝ), r + δ ≤ τ + s ∧ r + L ≤ τ + s ∧
      M.WindowBound κ θ L q v r ∧ ∀ A, M.IsTangent q v r A → M.massNorm (A ξ).1 ≤ P) :
    0 ≤ P ∧ ∃ lam > (0 : ℝ), 1 ≤ K * lam ∧
      (∀ x ∈ crossSpace M (v 0), M.massInner (freeMap ι ν s (N (0, x))).1
        (freeMap ι ν s (N (0, x))).1 ≤ K * lam ^ 2 *
          M.massInner (freeMap ι ν s (N (0, x))).1 (freeMap ι ν s (N (0, x))).2) ∧
      M.massInner (freeMap ι ν s (N ξ)).1 (freeMap ι ν s (N ξ)).1 ≤ P ^ 2 +
        2 * lam ^ 2 * M.massInner (freeMap ι ν s (N ξ)).1 (freeMap ι ν s (N ξ)).2 := by
  have hδ := O.pos
  have hmin : 0 < min L δ := lt_min hL hδ
  have hκδ : 0 < κ⁻¹ / δ := by positivity
  have hK0 : 0 < K := by linarith
  have hlam : ∀ {r : ℝ}, min L δ ≤ r → 0 < √r ∧ 1 ≤ K * √r ∧ √r ^ 2 = r := by
    intro r hr
    have h1 : √(min L δ) ≤ √r := Real.sqrt_le_sqrt hr
    have h2 : 0 < √(min L δ) := Real.sqrt_pos.2 hmin
    refine ⟨h2.trans_le h1, ?_, Real.sq_sqrt (hmin.le.trans hr)⟩
    calc (1 : ℝ) = (√(min L δ))⁻¹ * √(min L δ) := by field_simp
      _ ≤ K * √r := by gcongr
  obtain ⟨-, f2, -, -⟩ := O.front_geometry hτ hF hst hN
  have hpair : ∀ x, 0 ≤ M.massInner (freeMap ι ν s (N (0, x))).1 (freeMap ι ν s (N (0, x))).2 := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · have : ((0, 0) : Conf ι ν × Conf ι ν) = 0 := rfl
      rw [this, map_zero, map_zero]
      exact (mInner_zero_left _).ge
    · exact (f2 x hx).le
  rcases hw with hw | ⟨r, hr, h1, h2, ⟨w1, w2, w3⟩, h4⟩
  · obtain ⟨g1, g2, g3⟩ := hlam ((min_le_right L δ).trans hδa.le)
    refine ⟨(rate_massNorm_nonneg _).trans hw, √(τ + s), g1, g2, fun x _ => ?_, ?_⟩
    · rw [g3]
      refine (O.front_size_zero hτ hF hst hN x).trans ?_
      have := hpair x
      have h5 : 0 < τ + s := by linarith
      gcongr
      nlinarith
    · rw [g3]
      refine (O.decay_zero hτ hF hst hN ξ).trans ?_
      have h5 : M.massInner ξ.1 ξ.1 ≤ P ^ 2 := by
        rw [← rate_massNorm_sq]
        have := rate_massNorm_nonneg (M := M) ξ.1
        gcongr
      linarith
  · -- the word up to the beginning of the window
    have hrt : r ≤ t := by linarith
    have hrs := O.strict_of_free ⟨hr.le, hrt⟩ w1
    obtain ⟨s₁, l₁, e1, e2, e3⟩ := word_between hr
      (fun u hu => O.at u ⟨hu.1, hu.2.trans hrt⟩) hrs
    rw [sub_zero] at e2
    have hA : M.IsTangent q v r (tangentMap (q 0) (v 0) s₁ l₁) := ⟨s₁, l₁, e1, e2, rfl⟩
    obtain ⟨g1, g2, g3⟩ := hlam ((min_le_right L δ).trans (by linarith : δ ≤ τ + s - r))
    have h5 := h4 _ hA
    refine ⟨(rate_massNorm_nonneg _).trans h5, √(τ + s - r), g1, g2, fun x hx => ?_, ?_⟩
    · -- the window
      have hLs := O.strict_of_free ⟨by linarith, by linarith⟩ w2
      obtain ⟨s₃, l₃, e4, e5, -⟩ := word_between (by linarith : r < r + L)
        (fun u hu => O.at u ⟨hr.le.trans hu.1, by linarith [hu.2]⟩) hLs
      rw [add_sub_cancel_left] at e5
      have hAw : M.IsTangent (shift q r) (shift v r) L (tangentMap (q r) (v r) s₃ l₃) := by
        refine ⟨s₃, l₃, ?_, e5, ?_⟩
        · rw [stab_shift_zero, stab_shift_zero]; exact e4
        · rw [stab_shift_zero, stab_shift_zero]
      have hA2 := isTangent_append O.reg O.strict hrt hA e4
      rw [e5] at hA2
      have hne : r + L < τ + s := by
        refine lt_of_le_of_ne h2 fun h => ?_
        obtain ⟨k1, -⟩ := state_after_hit hF fun u hu =>
          O.at u ⟨hτ.trans hu.1, hu.2.trans hst.le⟩
        rw [h, k1] at hLs
        exact stab_not_strict hF.2.2.1 hLs
      obtain ⟨m1, m2⟩ := mem_crossSpace hx
      obtain ⟨m3, m4⟩ := tangentMap_mem l₁ (q 0) (v 0) s₁ (0, x) M.velSpace.zero_mem m1
      obtain ⟨m5, m6⟩ := tangentMap_orthogonal e1 (mInner_zero_left (M := M) (v 0)) m2
      rw [e3] at m5 m6
      have m7 : 0 ≤ M.massInner (tangentMap (q 0) (v 0) s₁ l₁ (0, x)).1
          (tangentMap (q 0) (v 0) s₁ l₁ (0, x)).2 := by
        have := tangentMap_monotone l₁ _ _ _ e1 (0, x)
        simp only [mInner_zero_left, zero_add] at this
        exact (mul_nonneg e1.pos.le (mInner_self_nonneg x)).trans this
      have m8 := (w3 _ hAw _ m3 _ m4 m5 m6).1 m7
      set η := tangentMap (q r) (v r) s₃ l₃ (tangentMap (q 0) (v 0) s₁ l₁ (0, x)) with hη
      change κ * (M.massInner η.1 η.1 + M.massInner η.2 η.2) ≤ M.massInner η.1 η.2 at m8
      have n1 := mInner_self_nonneg (M := M) η.1
      have n2 := mInner_self_nonneg (M := M) η.2
      have n3 : 0 ≤ M.massInner η.1 η.2 := le_trans (by positivity) m8
      have n4 : M.massInner η.1 η.1 ≤ κ⁻¹ * M.massInner η.1 η.2 := by
        rw [← div_eq_inv_mul, le_div_iff₀ hκ]
        have : 0 ≤ κ * M.massInner η.2 η.2 := by positivity
        linarith
      have n5 := O.front_size hτ hF hst hN hA2 hne (ξ := (0, x)) (inv_nonneg.2 hκ.le) n4 n3
      rw [g3]
      refine n5.trans ?_
      have n6 := hpair x
      have n7 : κ⁻¹ + (τ + s - (r + L)) ≤ K * (τ + s - r) := by
        have n8 : κ⁻¹ ≤ κ⁻¹ / δ * (τ + s - r) := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hδ]
          gcongr
          linarith
        have n9 : 0 < τ + s - r := by linarith
        calc κ⁻¹ + (τ + s - (r + L)) ≤ κ⁻¹ / δ * (τ + s - r) + 1 * (τ + s - r) := by linarith
          _ = (1 + κ⁻¹ / δ) * (τ + s - r) := by ring
          _ ≤ K * (τ + s - r) := by gcongr
      gcongr
    · rw [g3]
      refine (O.decay hτ hF hst hN hA (by linarith) ξ).trans ?_
      have h6 : M.massInner (tangentMap (q 0) (v 0) s₁ l₁ ξ).1
          (tangentMap (q 0) (v 0) s₁ l₁ ξ).1 ≤ P ^ 2 := by
        rw [← rate_massNorm_sq]
        have := rate_massNorm_nonneg (M := M) (tangentMap (q 0) (v 0) s₁ l₁ ξ).1
        gcongr
      linarith

theorem comp_state_nil (x ζ : Conf ι ν × Conf ι ν) (T : ℝ) :
    fderiv ℝ (tanFun ([] : List M.Contact)) (x, T) (ζ, 0) = 0 := by
  have hd : DifferentiableAt ℝ (tanFun ([] : List M.Contact)) (x, T) := by
    refine differentiableAt_clm fun ξ => ?_
    have : ContDiff ℝ 1 fun y : (Conf ι ν × Conf ι ν) × ℝ => (ξ.1 + y.2 • ξ.2, ξ.2) := by
      fun_prop
    exact this.contDiffAt
  have h1 : HasDerivAt (fun r : ℝ => (((x, T) : (Conf ι ν × Conf ι ν) × ℝ) + r • (ζ, 0))) (ζ, 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const
      ((ζ, 0) : (Conf ι ν × Conf ι ν) × ℝ)).const_add ((x, T) : (Conf ι ν × Conf ι ν) × ℝ)
  have h2 : HasFDerivAt (tanFun ([] : List M.Contact)) (fderiv ℝ (tanFun ([] : List M.Contact)) (x, T))
      (((x, T) : (Conf ι ν × Conf ι ν) × ℝ) + (0 : ℝ) • (ζ, 0)) := by
    rw [zero_smul, add_zero]; exact hd.hasFDerivAt
  have h3 := h2.comp_hasDerivAt (0 : ℝ) h1
  have h4 : (tanFun ([] : List M.Contact)) ∘
      (fun r : ℝ => (((x, T) : (Conf ι ν × Conf ι ν) × ℝ) + r • (ζ, 0))) =
        fun _ => tanFun ([] : List M.Contact) (x, T) := by
    funext r
    refine ContinuousLinearMap.ext fun ξ => ?_
    change (ξ.1 + (T + r • (0 : ℝ)) • ξ.2, ξ.2) = (ξ.1 + T • ξ.2, ξ.2)
    rw [smul_zero, add_zero]
  rw [h4] at h3
  exact h3.unique (hasDerivAt_const _ _)

theorem sqrt_inv_cube {g : ℝ} (hg : 0 < g) : (√g)⁻¹ ^ 3 = g ^ (-(3 / 2) : ℝ) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hg.le, ← Real.rpow_natCast, ← Real.rpow_mul hg.le]
  norm_num

/-- The trace after the last hits, as a sum over the hits. -/
theorem Orbit.trace_sum (O : Orbit M q v σ t δ N₀) {κ θ L K₀ K : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hK₀ : Comparable M K₀) (hK : K₀ + (2 / δ + N₀ * (16 * K₀ ^ 9)) + 16 * K₀ ^ 9 ≤ K)
    (hK1 : 1 + κ⁻¹ / δ ≤ K) (hK2 : (√(min L δ))⁻¹ ≤ K) {g P : ℝ → ℝ} {ξ : Conf ι ν × Conf ι ν}
    (hfirst : ∀ a ∈ Ioo 0 t, M.IsHit q a → δ < a)
    (hg : ∀ a ∈ Ioo 0 t, M.IsHit q a → 0 < g a ∧ g a ≤ 1 ∧
      ∀ a' ∈ Ioo 0 t, M.IsHit q a' → |a' - a| ≤ δ → g a ≤ σ a')
    (hw : ∀ a ∈ Ioo 0 t, M.IsHit q a → M.massNorm ξ.1 ≤ P a ∨ ∃ r > (0 : ℝ), r + δ ≤ a ∧
      r + L ≤ a ∧ M.WindowBound κ θ L q v r ∧
        ∀ A, M.IsTangent q v r A → M.massNorm (A ξ).1 ≤ P a)
    {G : Conf ι ν →ₗ[ℝ] Conf ι ν} (l : List (M.Contact × ℝ)) :
    ∀ (τ s : ℝ) (N : (Conf ι ν × Conf ι ν) →ₗ[ℝ] (Conf ι ν × Conf ι ν)), 0 ≤ τ →
      Follows (q τ) (v τ) s l → τ + totalTime s l = t → TanAt M q v t τ N →
      (∀ w, (tangentMap (q τ) (v τ) s l (N (0, G w))).1 = w) →
      (tangentMap (q τ) (v τ) s l (N ξ)).1 = 0 →
      {a ∈ Ioo τ t | M.IsHit q a}.Finite ∧
      |LinearMap.trace ℝ (Conf ι ν) (G ∘ₗ (LinearMap.fst ℝ _ _ ∘ₗ
        (fderiv ℝ (tanFun (l.map Prod.fst)) ((q τ, v τ), t - τ) (N ξ, 0)).toLinearMap ∘ₗ
          N ∘ₗ LinearMap.inr ℝ _ _))| ≤ Module.finrank ℝ (Conf ι ν) * (200 * K ^ 12) *
        ∑ᶠ a ∈ {a ∈ Ioo τ t | M.IsHit q a}, P a * g a ^ (-(3 / 2) : ℝ) := by
  have hδ := O.pos
  induction l with
  | nil =>
    intro τ s N hτ hF hT hN hG hξ
    rw [stab_totalTime_nil] at hT
    have h1 : {a ∈ Ioo τ t | M.IsHit q a} = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      rintro a ⟨ha, hh⟩
      exact no_hit_in_flight hF (fun u hu => O.at u ⟨hτ.trans hu.1, by linarith [hu.2]⟩) a
        (by rwa [hT]) hh
    rw [h1]
    refine ⟨finite_empty, ?_⟩
    have h2 : fderiv ℝ (tanFun ([] : List M.Contact)) ((q τ, v τ), t - τ) (N ξ, 0) = 0 :=
      comp_state_nil _ _ _
    rw [List.map_nil, h2]
    have h3 : G ∘ₗ (LinearMap.fst ℝ (Conf ι ν) (Conf ι ν) ∘ₗ
        (0 : (Conf ι ν × Conf ι ν) →L[ℝ] (Conf ι ν × Conf ι ν)).toLinearMap ∘ₗ
          N ∘ₗ LinearMap.inr ℝ (Conf ι ν) (Conf ι ν)) = 0 := by
      refine LinearMap.ext fun x => ?_
      change G 0 = 0
      exact map_zero G
    rw [h3, map_zero, abs_zero]
    simp
  | cons c l ih =>
    intro τ s N hτ hF hT hN hG hξ
    have hs := hF.pos
    have hs' := hF.2.2.2.2.totalTime_pos
    have hT' := hT
    rw [totalTime_cons] at hT
    have hat : τ + s < t := by linarith
    have ha0 : 0 < τ + s := by linarith
    have hreg : ∀ u ∈ Icc τ (τ + s), M.RegularAt q v u := fun u hu =>
      O.at u ⟨hτ.trans hu.1, hu.2.trans hat.le⟩
    obtain ⟨e1, e2⟩ := state_after_hit hF hreg
    have hno := no_hit_in_flight hF hreg
    have hN' := tanAt_hit O.reg O.strict hτ hF hat hN
    have hFc := hF
    obtain ⟨-, -, h3, h4, h5⟩ := hF
    have hhit : M.IsHit q (τ + s) := isHit_of_only (by rw [e1]; exact h3)
    have haI : τ + s ∈ Ioo 0 t := ⟨ha0, hat⟩
    have ht : c.1.hitTime (q τ, v τ) = s := c.1.hitTime_eq h3.1 h4
    have hst : ((q (τ + s), v (τ + s)) : Conf ι ν × Conf ι ν) =
        (q τ + s • v τ, c.1.out (q τ + s • v τ) (v τ)) := by rw [e2, e1]
    have hst1 : v (τ + s) = c.1.out (q τ + s • v τ) (v τ) := by rw [e2, e1]
    -- the tangent map after the hit
    have hstep : ∀ η, tangentMap (q τ) (v τ) s (c :: l) η =
        tangentMap (q (τ + s)) (v (τ + s)) c.2 l (hitMap c.1 (q τ, v τ) η) := by
      intro η
      rw [e1, hst1, hitMap_apply, ht]
      rfl
    obtain ⟨i1, i2⟩ := ih (τ + s) c.2 ((hitMap c.1 (q τ, v τ)).toLinearMap.comp N) ha0.le
      (by rw [e1, hst1]; exact h5) (by linarith) hN'
      (fun w => (congrArg Prod.fst (hstep _)).symm.trans (hG w))
      ((congrArg Prod.fst (hstep _)).symm.trans hξ)
    -- the hits
    have hset : {a ∈ Ioo τ t | M.IsHit q a} = insert (τ + s) {a ∈ Ioo (τ + s) t | M.IsHit q a} := by
      ext a
      constructor
      · rintro ⟨⟨h6, h7⟩, h8⟩
        rcases lt_trichotomy a (τ + s) with h9 | h9 | h9
        · exact absurd h8 (hno a ⟨h6, h9⟩)
        · exact Or.inl h9
        · exact Or.inr ⟨⟨h9, h7⟩, h8⟩
      · rintro (h6 | ⟨⟨h6, h7⟩, h8⟩)
        · rw [h6]; exact ⟨⟨by linarith, hat⟩, hhit⟩
        · exact ⟨⟨by linarith, h7⟩, h8⟩
    refine ⟨by rw [hset]; exact i1.insert _, ?_⟩
    have hnot : τ + s ∉ {a ∈ Ioo (τ + s) t | M.IsHit q a} := fun h => lt_irrefl _ h.1.1
    rw [hset, finsum_mem_insert _ hnot i1]
    -- the contribution of the hit
    set X : Conf ι ν →ₗ[ℝ] Conf ι ν := LinearMap.fst ℝ _ _ ∘ₗ
      (tangentMap (q τ + s • v τ) (c.1.out (q τ + s • v τ) (v τ)) c.2 l) ∘ₗ
        (fderiv ℝ (hitMap c.1) (q τ, v τ) (N ξ) -
          c.1.hitVar (q τ + s • v τ) (v τ) ((N ξ).1 + s • (N ξ).2) •
            (shiftL ι ν).comp (hitMap c.1 (q τ, v τ))).toLinearMap ∘ₗ
              N ∘ₗ LinearMap.inr ℝ _ _ with hXd
    obtain ⟨g1, g2, g3⟩ := hg _ haI hhit
    obtain ⟨hP, lam, k1, k2, k3, k4⟩ := O.size_data hκ hL hK1 hK2 hτ hFc hat hN
      (hfirst _ haI hhit) (hw _ haI hhit)
    have hloc := O.local_trace hK₀ hK g1 g2 hτ hFc hT' hN (hfirst _ haI hhit)
      g3 hP k1 k2 k3 k4 hG hξ (X := X) fun x => rfl
    rw [sqrt_inv_cube g1] at hloc
    have hsplit : LinearMap.fst ℝ (Conf ι ν) (Conf ι ν) ∘ₗ
        (fderiv ℝ (tanFun ((c :: l).map Prod.fst)) ((q τ, v τ), t - τ) (N ξ, 0)).toLinearMap ∘ₗ
          N ∘ₗ LinearMap.inr ℝ (Conf ι ν) (Conf ι ν) =
        (LinearMap.fst ℝ (Conf ι ν) (Conf ι ν) ∘ₗ
          (fderiv ℝ (tanFun (l.map Prod.fst)) ((q (τ + s), v (τ + s)), t - (τ + s))
            (((hitMap c.1 (q τ, v τ)).toLinearMap.comp N) ξ, 0)).toLinearMap ∘ₗ
              ((hitMap c.1 (q τ, v τ)).toLinearMap.comp N) ∘ₗ
                LinearMap.inr ℝ (Conf ι ν) (Conf ι ν)) + X := by
      have h6 := fderiv_tanFun_cons hFc (t - τ) (N ξ)
      have h7 : t - τ - s = totalTime c.2 l := by linarith
      have h8 : (tanFun (l.map Prod.fst) ((q τ + s • v τ, c.1.out (q τ + s • v τ) (v τ)),
          totalTime c.2 l)).toLinearMap =
            tangentMap (q τ + s • v τ) (c.1.out (q τ + s • v τ) (v τ)) c.2 l :=
        tanFun_eq l _ _ _ h5
      have h9 : t - (τ + s) = totalTime c.2 l := by linarith
      refine LinearMap.ext fun x => ?_
      rw [h6, hst, h9, h7, hXd, ← h8]
      rfl
    rw [hsplit, LinearMap.comp_add, map_add]
    refine (abs_add_le _ _).trans ?_
    calc _ ≤ Module.finrank ℝ (Conf ι ν) * (200 * K ^ 12) *
            ∑ᶠ a ∈ {a ∈ Ioo (τ + s) t | M.IsHit q a}, P a * g a ^ (-(3 / 2) : ℝ) +
          Module.finrank ℝ (Conf ι ν) *
            (200 * K ^ 12 * g (τ + s) ^ (-(3 / 2) : ℝ) * P (τ + s)) := add_le_add i2 hloc
      _ = _ := by ring

theorem log_posJac_deriv_le (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {N₀ : ℕ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) {κ θ L δ : ℝ} (hκ : 0 < κ) (hL : 0 < L)
    (hδ : 0 < δ) :
    ∃ C > (0 : ℝ), ∀ (x : M.LState) (q v : ℝ → Conf ι ν) (t : ℝ) (σ g P : ℝ → ℝ) (ξ : Conf ι ν × Conf ι ν),
      M.kinetic x.2.1 = 1 / 2 → 0 < t → M.Through (Icc 0 t) q v x → M.IsFree q t →
      (∀ u ∈ Icc 0 δ, M.UStrict (x.1 + u • x.2.1)) → ξ.1 ∈ M.velSpace →
      M.massInner ξ.1 x.2.1 = 0 → (∀ A, M.IsTangent q v t A → (A ξ).1 = 0) →
      IsHitSpeed M q v σ →
      (∀ a ∈ Ioo 0 t, M.IsHit q a → 0 < g a ∧ g a ≤ 1 ∧
        ∀ a' ∈ Ioo 0 t, M.IsHit q a' → |a' - a| ≤ δ → g a ≤ σ a') →
      (∀ a ∈ Ioo 0 t, M.IsHit q a → M.massNorm ξ.1 ≤ P a ∨ ∃ s > (0 : ℝ), s + δ ≤ a ∧
        s + L ≤ a ∧ M.WindowBound κ θ L q v s ∧
        ∀ A, M.IsTangent q v s A → M.massNorm (A ξ).1 ≤ P a) →
      |fderiv ℝ (fun y => Real.log (posJac M t y)) (x.1, x.2.1) ξ| ≤
        C * ∑ᶠ a ∈ {a ∈ Ioo 0 t | M.IsHit q a}, P a * g a ^ (-(3 / 2) : ℝ) := by
  have hne : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨K₀, hK₀⟩ := exists_comparable M
  set δ₁ := min δ (ε₀ / 2) with hδ₁
  have hδ₁0 : 0 < δ₁ := lt_min hδ (by positivity)
  have hδδ : δ₁ ≤ δ := min_le_left _ _
  have hK₀1 := hK₀.1
  have hK₀0 : 0 < K₀ := by linarith
  set K := K₀ + (2 / δ₁ + N₀ * (16 * K₀ ^ 9)) + 16 * K₀ ^ 9 + (1 + κ⁻¹ / δ₁) +
    (√(min L δ₁))⁻¹ with hK
  have p1 : 0 < 2 / δ₁ + N₀ * (16 * K₀ ^ 9) := by positivity
  have p2 : 0 < 16 * K₀ ^ 9 := by positivity
  have p3 : 0 < 1 + κ⁻¹ / δ₁ := by positivity
  have p4 : 0 < (√(min L δ₁))⁻¹ := inv_pos.2 (Real.sqrt_pos.2 (lt_min hL hδ₁0))
  have hK0 : 0 < K := by linarith
  have hfr : 0 < Module.finrank ℝ (Conf ι ν) := by
    have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
      rw [Module.finrank_pi_fintype]
      simp
    rw [h1]
    exact Nat.mul_pos (by omega) (by omega)
  refine ⟨Module.finrank ℝ (Conf ι ν) * (200 * K ^ 12), by positivity, ?_⟩
  rintro x q v t σ g P ξ hkin ht ⟨hreg, hq0, hv0⟩ hfree h0 - - hfoc hσ hg hw
  have hreg' := (regularOn_iff _ _ _).1 hreg
  have hs0 : M.UStrict (q 0) := by
    have := h0 0 ⟨le_rfl, hδ.le⟩
    rwa [zero_smul, add_zero, ← hq0] at this
  have hkin' : M.kinetic (v 0) = 1 / 2 := by rw [hv0]; exact hkin
  have hmem : v 0 ∈ M.velSpace := by rw [hv0]; exact x.2.2
  have hn1 : M.massNorm (v 0) = 1 := by
    unfold massNorm
    have : M.massInner (v 0) (v 0) = 1 := by rw [kinetic] at hkin'; linarith
    rw [this, Real.sqrt_one]
  have O : Orbit M q v σ t δ₁ N₀ :=
    { reg := hreg
      strict := hs0
      mem := hmem
      kin := hkin'
      speed := hσ
      pos := hδ₁0
      few := fun c d hc hcd hdt hdc => comi_few_hits (b := 1) hε₀ hcoll one_pos
        (fun u hu => hreg' u ⟨hu.1, hu.2.le.trans hdt⟩) hmem (by rw [hn1]; norm_num)
        (by rw [hn1]; norm_num) hc hcd (by
          rw [mul_one]
          exact hdc.trans (min_le_right _ _)) }
  -- the first hit
  have hfirst : ∀ a ∈ Ioo 0 t, M.IsHit q a → δ₁ < a := by
    intro a ha hh
    by_contra hcon
    push Not at hcon
    have hstr : ∀ u ∈ Icc 0 a, M.UStrict (q 0 + u • v 0) := fun u hu => by
      rw [hq0, hv0]; exact h0 u ⟨hu.1, hu.2.trans (hcon.trans hδδ)⟩
    have h1 := comi_first_free (q := q) (v := v) (s := a) (d := a) le_rfl
      (fun u hu => hreg' u ⟨hu.1, hu.2.le.trans ha.2.le⟩) hstr
    have h2 := (comi_flight_end ha.1 (fun u hu => hreg' u ⟨hu.1, hu.2.trans ha.2.le⟩) h1).1
    rw [sub_zero] at h2
    refine comi_not_hit_of_strict ?_ hh
    rw [h2]
    exact hstr a ⟨ha.1.le, le_rfl⟩
  -- the word of the orbit
  obtain ⟨s, l, hF, hT, -⟩ := word_between ht hreg' (O.strict_of_free ⟨ht.le, le_rfl⟩ hfree)
  rw [sub_zero] at hT
  have hx : ((x.1, x.2.1) : Conf ι ν × Conf ι ν) = (q 0, v 0) := by rw [hq0, hv0]
  rw [hx]
  obtain ⟨-, G, hG1, hG2, h2⟩ := log_posJac (x := (q 0, v 0)) hs0 hF hT
  rw [h2, (hasFDerivAt_posFun (x := (q 0, v 0)) hF t).2]
  have h3 := (O.trace_sum (K := K) hκ hL hK₀ (by linarith) (by linarith) (by linarith) hfirst
    (fun a ha hh => ⟨(hg a ha hh).1, (hg a ha hh).2.1, fun a' ha' hh' hd =>
      (hg a ha hh).2.2 a' ha' hh' (hd.trans hδδ)⟩)
    (fun a ha hh => (hw a ha hh).imp id fun ⟨r, hr, h4, h5⟩ => ⟨r, hr, by linarith, h5⟩)
    (G := G) (ξ := ξ) l 0 s LinearMap.id le_rfl hF (by rw [hT, zero_add]) (tanAt_zero hreg')
    (fun w => hG2 w) (hfoc _ ⟨s, l, hF, hT, rfl⟩)).2
  rw [sub_zero] at h3
  exact h3

end Dist

alias log_posJac_flow_deriv_le := Dist.log_posJac_flow_deriv_le
alias log_posJac_deriv_le := Dist.log_posJac_deriv_le

end Model

end HardBallsBox
