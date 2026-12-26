-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.SingularChart
public import HardBallsBox.Proofs.SingularNull
public import HardBallsBox.Proofs.PhaseNull

/-!
# Null sets of the singular section and their flow-outs

A simple outgoing singular state `(q, V)` of energy `1/2`, the length `u` of a short free flight after
it and a factor `c` of the speed are differentiable functions of the state `(q + u V, c V)`: the factor
is the norm of the velocity, and the time of the singularity is the time of the closest approach to the
contact at a tangency and the time of the last hit at a double contact. So the product of a set `A` of
singular states with two intervals is null in the dimension of the hypersurfaces when the flow-out of
`A` is null.

Locally the singular states satisfy three equations with independent differentials. A linear projection
to a coordinate space of dimension `dim Conf + dim 𝒵 - 3` has a Lipschitz inverse on them. By Fubini the
projection of `A` is a Lebesgue null set, hence `A` is null.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Sflo

/-! ### Sets with three independent equations -/

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- A linear map onto a coordinate space that is injective on the kernel of a surjective map. -/
theorem sflo_exists_projection (L : E →L[ℝ] G) (hL : Function.Surjective L) :
    ∃ (m : ℕ) (p : E →L[ℝ] (Fin m → ℝ)), Module.finrank ℝ E = m + Module.finrank ℝ G ∧
      ∀ v, p v = 0 → L v = 0 → v = 0 := by
  obtain ⟨P, hP⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ)
    (LinearMap.ker L.toLinearMap)
  set m := Module.finrank ℝ (LinearMap.ker L.toLinearMap) with hm
  let e : LinearMap.ker L.toLinearMap ≃ₗ[ℝ] (Fin m → ℝ) := LinearEquiv.ofFinrankEq _ _ (by simp [hm])
  refine ⟨m, LinearMap.toContinuousLinearMap (e.toLinearMap.comp P.toLinearMap), ?_, fun v hv hv' => ?_⟩
  · have h1 := LinearMap.finrank_range_add_finrank_ker L.toLinearMap
    rw [LinearMap.range_eq_top.2 hL, finrank_top] at h1
    omega
  · have h1 : e (P v) = 0 := hv
    rw [LinearEquiv.map_eq_zero_iff] at h1
    have h2 := hP ⟨v, hv'⟩
    rw [h1] at h2
    exact (congrArg Subtype.val h2).symm

/-- Near a point where the derivative of `g` is injective on the kernel of `p`, the map `p` has a
Lipschitz inverse on the level sets of `g`. -/
theorem sflo_antilipschitz_level {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {g : E → G}
    {x₀ : E} {L : E →L[ℝ] G} (hg : HasStrictFDerivAt g L x₀) (p : E →L[ℝ] F)
    (hp : ∀ v, p v = 0 → L v = 0 → v = 0) :
    ∃ K : ℝ≥0, ∃ U : Set E, IsOpen U ∧ x₀ ∈ U ∧ ∀ x ∈ U, ∀ y ∈ U, g x = g y →
      dist x y ≤ K * dist (p x) (p y) := by
  obtain ⟨K, hK, hanti⟩ := (LinearMap.exists_antilipschitzWith
    ((p.prod L : E →L[ℝ] F × G) : E →ₗ[ℝ] F × G) (by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have hv' : (p v, L v) = 0 := hv
      exact hp v (congrArg Prod.fst hv') (congrArg Prod.snd hv')))
  have hKpos : (0 : ℝ) < K := hK
  have hbound : ∀ v, ‖v‖ ≤ K * max ‖p v‖ ‖L v‖ := fun v => by
    have := hanti.le_mul_dist v 0
    rw [dist_zero_right, map_zero, dist_zero_right] at this
    exact this
  have hlo := hg.isLittleO.def (show (0 : ℝ) < 1 / (2 * K) by positivity)
  rw [nhds_prod_eq] at hlo
  obtain ⟨V, hV, hVV⟩ := (eventually_prod_self_iff'.1 hlo)
  obtain ⟨U, hUV, hU, hxU⟩ := mem_nhds_iff.1 hV
  refine ⟨2 * K, U, hU, hxU, fun x hx y hy hxy => ?_⟩
  have h1 := hVV x (hUV hx) y (hUV hy)
  simp only [hxy, sub_self, zero_sub, norm_neg] at h1
  have h2 := hbound (x - y)
  have h3 : K * ‖L (x - y)‖ ≤ ‖x - y‖ / 2 := by
    calc K * ‖L (x - y)‖ ≤ K * (1 / (2 * K) * ‖x - y‖) := by gcongr
      _ = ‖x - y‖ / 2 := by field_simp
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  push_cast
  rcases le_total ‖p (x - y)‖ ‖L (x - y)‖ with h | h
  · rw [max_eq_right h] at h2
    have h4 : ‖x - y‖ ≤ 0 := by linarith [norm_nonneg (x - y)]
    exact h4.trans (by positivity)
  · rw [max_eq_left h] at h2
    have : (0 : ℝ) ≤ K * ‖p (x - y)‖ := by positivity
    linarith

/-- A set is null when its image under a map with a Lipschitz inverse is null. -/
theorem sflo_null_of_image_null {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y] {s : Set X} {p : X → Y} {K : ℝ≥0}
    (h : ∀ x ∈ s, ∀ y ∈ s, dist x y ≤ K * dist (p x) (p y)) {d : ℝ} (hd : 0 ≤ d)
    (h0 : μH[d] (p '' s) = 0) : μH[d] s = 0 := by
  have hanti : AntilipschitzWith K (fun x : s => p x) :=
    AntilipschitzWith.of_le_mul_dist fun x y => h x x.2 y y.2
  have h1 := hanti.le_hausdorffMeasure_image hd univ
  have h2 : (fun x : s => p x) '' univ = p '' s := by
    rw [image_univ, image_eq_range]
  rw [h2, h0, mul_zero, nonpos_iff_eq_zero] at h1
  have h3 := (isometry_subtypeVal (s := s)).hausdorffMeasure_image (Or.inl hd) univ
  rw [h1, image_univ, Subtype.range_coe] at h3
  exact h3

variable [MeasurableSpace E] [BorelSpace E]

/-- When the product of `S` with two intervals is contained in the image of a null set, the linear
projections of `S` to a space with two dimensions less are Lebesgue null sets. -/
theorem sflo_projection_null {m : ℕ} (hm : Module.finrank ℝ E = m + 3) (p : E →L[ℝ] (Fin m → ℝ))
    {S B : Set E} {R : E → E × ℝ × ℝ} (hB : μH[(Module.finrank ℝ E : ℝ) - 1] B = 0) {I J : Set ℝ}
    (hI : volume I ≠ 0) (hJ : volume J ≠ 0)
    (h : ∀ x ∈ S, ∀ u ∈ I, ∀ c ∈ J, ∃ y ∈ B, DifferentiableAt ℝ R y ∧ R y = (x, u, c)) :
    volume (p '' S) = 0 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := secondCountable_of_proper
  have hd : (Module.finrank ℝ E : ℝ) - 1 = (Module.finrank ℝ ((Fin m → ℝ) × ℝ × ℝ) : ℝ) := by
    rw [Module.finrank_prod, Module.finrank_prod, hm, Module.finrank_fin_fun, Module.finrank_self]
    push_cast
    ring
  rw [hd] at hB
  have h1 := Ssnu.ssnu_image_null (f := R) (A := {y ∈ B | DifferentiableAt ℝ R y})
    (fun x hx => hx.2) (Nat.cast_nonneg _) (measure_mono_null (sep_subset _ _) hB)
  let P : E × ℝ × ℝ →L[ℝ] (Fin m → ℝ) × ℝ × ℝ := p.prodMap (ContinuousLinearMap.id ℝ (ℝ × ℝ))
  have h2 := P.lipschitzWith.hausdorffMeasure_image_le
    (Nat.cast_nonneg (Module.finrank ℝ ((Fin m → ℝ) × ℝ × ℝ)))
    (R '' {y ∈ B | DifferentiableAt ℝ R y})
  rw [h1, mul_zero, nonpos_iff_eq_zero] at h2
  have h3 : μH[(Module.finrank ℝ ((Fin m → ℝ) × ℝ × ℝ) : ℝ)] ((p '' S) ×ˢ I ×ˢ J) = 0 := by
    refine measure_mono_null ?_ h2
    rintro ⟨_, u, c⟩ ⟨⟨x, hx, rfl⟩, hu, hc⟩
    obtain ⟨y, hy, hyd, hyR⟩ := h x hx u hu c hc
    exact ⟨(x, u, c), ⟨y, ⟨hy, hyd⟩, hyR⟩, rfl⟩
  have i1 : ((volume : Measure ℝ).prod (volume : Measure ℝ)).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume volume
  have i2 : ((volume : Measure (Fin m → ℝ)).prod
      ((volume : Measure ℝ).prod (volume : Measure ℝ))).IsAddHaarMeasure :=
    Measure.prod.instIsAddHaarMeasure volume _
  have h4 := Measure.absolutelyContinuous_isAddHaarMeasure
    ((volume : Measure (Fin m → ℝ)).prod ((volume : Measure ℝ).prod (volume : Measure ℝ)))
    μH[(Module.finrank ℝ ((Fin m → ℝ) × ℝ × ℝ) : ℝ)] h3
  rw [Measure.prod_prod, Measure.prod_prod] at h4
  simpa [hI, hJ] using h4

/-- A set on which three functions with independent differentials are constant is null when its product
with two intervals is contained in the image of a null set. -/
theorem sflo_null {S B : Set E} {g : E → ℝ × ℝ × ℝ}
    (hg : ∀ x ∈ S, ∃ L : E →L[ℝ] ℝ × ℝ × ℝ, HasStrictFDerivAt g L x ∧ Function.Surjective L)
    (hS : ∀ x ∈ S, ∀ y ∈ S, g x = g y) {R : E → E × ℝ × ℝ}
    (hB : μH[(Module.finrank ℝ E : ℝ) - 1] B = 0) {I J : Set ℝ}
    (hI : volume I ≠ 0) (hJ : volume J ≠ 0)
    (h : ∀ x ∈ S, ∀ u ∈ I, ∀ c ∈ J, ∃ y ∈ B, DifferentiableAt ℝ R y ∧ R y = (x, u, c)) :
    μH[(Module.finrank ℝ E : ℝ) - 3] S = 0 := by
  have : ProperSpace E := FiniteDimensional.proper_real E
  have : SecondCountableTopology E := secondCountable_of_proper
  refine measure_null_of_locally_null S fun x₀ hx₀ => ?_
  obtain ⟨L, hL, hLs⟩ := hg x₀ hx₀
  obtain ⟨m, p, hm, hp⟩ := sflo_exists_projection L hLs
  have hm3 : Module.finrank ℝ E = m + 3 := by
    rw [hm, Module.finrank_prod, Module.finrank_prod, Module.finrank_self]
  obtain ⟨K, U, hU, hxU, hK⟩ := sflo_antilipschitz_level hL p hp
  refine ⟨S ∩ U, inter_mem_nhdsWithin S (hU.mem_nhds hxU), ?_⟩
  have hd : (Module.finrank ℝ E : ℝ) - 3 = (Fintype.card (Fin m) : ℝ) := by
    rw [hm3, Fintype.card_fin]; push_cast; ring
  rw [hd]
  refine sflo_null_of_image_null (s := S ∩ U) (p := p) (K := K)
    (fun x hx y hy => hK x hx.2 y hy.2 (hS x hx.1 y hy.1)) (Nat.cast_nonneg _) ?_
  rw [hausdorffMeasure_pi_real]
  exact measure_mono_null (image_mono inter_subset_left) (sflo_projection_null hm3 p hB hI hJ h)

/-- The derivative in a direction along which the function is a quadratic polynomial. -/
theorem sflo_fderiv_of_quadratic {g : E → G} {x ξ : E} {a b : G} (hg : DifferentiableAt ℝ g x)
    (h : ∀ t : ℝ, g (x + t • ξ) = g x + t • a + t ^ 2 • b) : fderiv ℝ g x ξ = a := by
  have h1 : HasDerivAt (fun t : ℝ => g (x + t • ξ)) (fderiv ℝ g x ξ) 0 :=
    hg.hasFDerivAt.hasLineDerivAt ξ
  have h2 : HasDerivAt (fun t : ℝ => g x + t • a + t ^ 2 • b) a 0 := by
    have h3 := (((hasDerivAt_id (0 : ℝ)).smul_const a).const_add (g x)).add
      (((hasDerivAt_id (0 : ℝ)).pow 2).smul_const b)
    exact h3.congr_deriv (by simp)
  simp only [h] at h1
  exact h1.unique h2

/-- A map to `ℝ³` with a diagonal of nonzero values is surjective. -/
theorem sflo_surjective {L : E →L[ℝ] ℝ × ℝ × ℝ} {ξ₁ ξ₂ ξ₃ : E} {a₁ a₂ a₃ : ℝ} (h₁ : L ξ₁ = (a₁, 0, 0))
    (h₂ : L ξ₂ = (0, a₂, 0)) (h₃ : L ξ₃ = (0, 0, a₃)) (ha₁ : a₁ ≠ 0) (ha₂ : a₂ ≠ 0) (ha₃ : a₃ ≠ 0) :
    Function.Surjective L := by
  rintro ⟨y₁, y₂, y₃⟩
  refine ⟨(y₁ / a₁) • ξ₁ + (y₂ / a₂) • ξ₂ + (y₃ / a₃) • ξ₃, ?_⟩
  simp [h₁, h₂, h₃, ha₁, ha₂, ha₃]

end General

/-! ### The equations of the singular states -/

section Physical

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem sflo_rel_add (c : M.Contact) (q w : Conf ι ν) (t : ℝ) :
    c.rel (q + t • w) = c.rel q + t • c.e.relVel w := by
  simp only [Contact.rel, map_add, map_smul]; abel

theorem sflo_contDiff_energy {N : WithTop ℕ∞} : ContDiff ℝ N fun V : Conf ι ν => M.massInner V V := by
  unfold massInner
  refine ContDiff.sum fun i _ => contDiff_const.mul ?_
  have h1 : ContDiff ℝ N fun V : Conf ι ν => V i :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => EuclideanSpace ℝ (Fin ν)) i).contDiff
  exact h1.inner ℝ h1

theorem sflo_contDiff_incl {N : WithTop ℕ∞} :
    ContDiff ℝ N fun x : M.LState => ((x.1, x.2.1) : Conf ι ν × Conf ι ν) :=
  contDiff_fst.prodMk (M.velSpace.subtypeL.contDiff.comp contDiff_snd)

/-- The three functions of a tangency. -/
noncomputable def sfloTan (c : M.Contact) (x : M.LState) : ℝ × ℝ × ℝ :=
  (‖c.rel x.1‖ ^ 2, inner ℝ (c.rel x.1) (c.e.relVel x.2.1), M.massInner x.2.1 x.2.1)

/-- The three functions of a double contact. -/
noncomputable def sfloDbl (c c' : M.Contact) (x : M.LState) : ℝ × ℝ × ℝ :=
  (‖c.rel x.1‖ ^ 2, ‖c'.rel x.1‖ ^ 2, M.massInner x.2.1 x.2.1)

theorem sflo_contDiff_tan (c : M.Contact) {N : WithTop ℕ∞} : ContDiff ℝ N (sfloTan c) := by
  have h1 := (c.sing_contDiff_rel (N := N)).comp (sflo_contDiff_incl (M := M))
  have h2 := (c.sing_contDiff_relVel (N := N)).comp (sflo_contDiff_incl (M := M))
  exact (h1.norm_sq ℝ).prodMk ((h1.inner ℝ h2).prodMk
    (sflo_contDiff_energy.comp (contDiff_snd.comp (sflo_contDiff_incl (M := M)))))

theorem sflo_contDiff_dbl (c c' : M.Contact) {N : WithTop ℕ∞} : ContDiff ℝ N (sfloDbl c c') := by
  have h1 := (c.sing_contDiff_rel (N := N)).comp (sflo_contDiff_incl (M := M))
  have h2 := (c'.sing_contDiff_rel (N := N)).comp (sflo_contDiff_incl (M := M))
  exact (h1.norm_sq ℝ).prodMk ((h2.norm_sq ℝ).prodMk
    (sflo_contDiff_energy.comp (contDiff_snd.comp (sflo_contDiff_incl (M := M)))))

theorem sflo_energy_line (V : Conf ι ν) (t : ℝ) :
    M.massInner (V + t • V) (V + t • V) =
      M.massInner V V + t * (2 * M.massInner V V) + t ^ 2 * M.massInner V V := by
  simp only [mInner_add_left, mInner_add_right, mInner_smul_left, mInner_smul_right]
  ring

/-- At a tangency the three functions have independent differentials. -/
theorem sflo_strict_tan (c : M.Contact) {x : M.LState} (hr : c.rel x.1 ≠ 0)
    (h0 : inner ℝ (c.rel x.1) (c.e.relVel x.2.1) = 0) (hU : c.e.relVel x.2.1 ≠ 0)
    (hE : M.massInner x.2.1 x.2.1 ≠ 0) :
    ∃ L : M.LState →L[ℝ] ℝ × ℝ × ℝ, HasStrictFDerivAt (sfloTan c) L x ∧ Function.Surjective L := by
  have hcd := (sflo_contDiff_tan c (N := 1)).contDiffAt (x := x)
  have hdiff := hcd.differentiableAt one_ne_zero
  refine ⟨fderiv ℝ (sfloTan c) x, hcd.hasStrictFDerivAt_fderiv one_ne_zero, ?_⟩
  refine sflo_surjective (ξ₁ := (c.e.lift (c.rel x.1), 0)) (ξ₂ := (c.e.lift (c.e.relVel x.2.1), 0))
    (ξ₃ := (0, x.2)) (a₁ := 2 * ‖c.rel x.1‖ ^ 2) (a₂ := ‖c.e.relVel x.2.1‖ ^ 2)
    (a₃ := 2 * M.massInner x.2.1 x.2.1)
    (sflo_fderiv_of_quadratic (b := (‖c.rel x.1‖ ^ 2, 0, 0)) hdiff fun t => ?_)
    (sflo_fderiv_of_quadratic (b := (‖c.e.relVel x.2.1‖ ^ 2, 0, 0)) hdiff fun t => ?_)
    (sflo_fderiv_of_quadratic (b := (0, 0, M.massInner x.2.1 x.2.1)) hdiff fun t => ?_)
    (by positivity) (by positivity) (by positivity)
  · simp only [sfloTan, Prod.fst_add, Prod.snd_add, smul_zero, add_zero,
      sflo_rel_add, relVel_lift, norm_add_smul_sq, inner_add_left, real_inner_smul_left, h0,
      real_inner_self_eq_norm_sq, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero, Prod.mk.injEq,
      and_true]
    ring
  · simp only [sfloTan, Prod.fst_add, Prod.snd_add, smul_zero, add_zero,
      sflo_rel_add, relVel_lift, norm_add_smul_sq, inner_add_left, real_inner_smul_left, h0,
      real_inner_self_eq_norm_sq, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero]
  · simp only [sfloTan, Prod.fst_add, Prod.snd_add, smul_zero, add_zero,
      Submodule.coe_add, Submodule.coe_smul, map_add, map_smul, inner_add_right,
      real_inner_smul_right, h0, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero,
      sflo_energy_line]

/-- A vector that is orthogonal to the second of two independent vectors and not to the first. -/
theorem sflo_dual {a b : Conf ι ν} (h : LinearIndependent ℝ ![a, b]) :
    ∃ w, M.massInner w a ≠ 0 ∧ M.massInner w b = 0 := by
  have hb : b ≠ 0 := h.ne_zero 1
  have hbb := (mInner_self_pos (M := M) hb).ne'
  set r := M.massInner a b / M.massInner b b with hr
  have h1 : M.massInner (a - r • b) b = 0 := by
    rw [mInner_sub_left, mInner_smul_left, hr, div_mul_cancel₀ _ hbb, sub_self]
  refine ⟨a - r • b, fun h2 => ?_, h1⟩
  have h3 : M.massInner (a - r • b) (a - r • b) = 0 := by
    rw [mInner_sub_right, mInner_smul_right, h1, h2, mul_zero, sub_zero]
  have h4 := (LinearIndependent.pair_iff.1 h) 1 (-r) (by
    rw [one_smul, neg_smul, ← sub_eq_add_neg]; exact mInner_self_eq_zero.1 h3)
  exact one_ne_zero h4.1

/-- At a double contact the three functions have independent differentials. -/
theorem sflo_strict_dbl (c c' : M.Contact) {x : M.LState}
    (h : LinearIndependent ℝ ![c.e.lift (c.rel x.1), c'.e.lift (c'.rel x.1)])
    (hE : M.massInner x.2.1 x.2.1 ≠ 0) :
    ∃ L : M.LState →L[ℝ] ℝ × ℝ × ℝ, HasStrictFDerivAt (sfloDbl c c') L x ∧ Function.Surjective L := by
  have hcd := (sflo_contDiff_dbl c c' (N := 1)).contDiffAt (x := x)
  have hdiff := hcd.differentiableAt one_ne_zero
  obtain ⟨w₁, ha₁, hb₁⟩ := sflo_dual (M := M) h
  obtain ⟨w₂, hb₂, ha₂⟩ := sflo_dual (M := M) (LinearIndependent.pair_symm_iff.1 h)
  have hm := (redMass_pos c.e).ne'
  have hm' := (redMass_pos c'.e).ne'
  rw [mInner_lift] at ha₁ ha₂ hb₁ hb₂
  replace ha₁ : inner ℝ (c.rel x.1) (c.e.relVel w₁) ≠ 0 := by
    rw [real_inner_comm]; exact right_ne_zero_of_mul ha₁
  replace hb₂ : inner ℝ (c'.rel x.1) (c'.e.relVel w₂) ≠ 0 := by
    rw [real_inner_comm]; exact right_ne_zero_of_mul hb₂
  replace hb₁ : inner ℝ (c'.rel x.1) (c'.e.relVel w₁) = 0 := by
    rw [real_inner_comm]; exact (mul_eq_zero.1 hb₁).resolve_left hm'
  replace ha₂ : inner ℝ (c.rel x.1) (c.e.relVel w₂) = 0 := by
    rw [real_inner_comm]; exact (mul_eq_zero.1 ha₂).resolve_left hm
  refine ⟨fderiv ℝ (sfloDbl c c') x, hcd.hasStrictFDerivAt_fderiv one_ne_zero, ?_⟩
  refine sflo_surjective (ξ₁ := (w₁, 0)) (ξ₂ := (w₂, 0)) (ξ₃ := (0, x.2))
    (a₁ := 2 * inner ℝ (c.rel x.1) (c.e.relVel w₁)) (a₂ := 2 * inner ℝ (c'.rel x.1) (c'.e.relVel w₂))
    (a₃ := 2 * M.massInner x.2.1 x.2.1)
    (sflo_fderiv_of_quadratic (b := (‖c.e.relVel w₁‖ ^ 2, ‖c'.e.relVel w₁‖ ^ 2, 0)) hdiff fun t => ?_)
    (sflo_fderiv_of_quadratic (b := (‖c.e.relVel w₂‖ ^ 2, ‖c'.e.relVel w₂‖ ^ 2, 0)) hdiff fun t => ?_)
    (sflo_fderiv_of_quadratic (b := (0, 0, M.massInner x.2.1 x.2.1)) hdiff fun t => ?_)
    (by positivity) (by positivity) (by positivity)
  · simp only [sfloDbl, Prod.fst_add, Prod.snd_add, smul_zero, add_zero,
      sflo_rel_add, norm_add_smul_sq, hb₁, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero,
      Prod.mk.injEq, and_true]
    ring
  · simp only [sfloDbl, Prod.fst_add, Prod.snd_add, smul_zero, add_zero,
      sflo_rel_add, norm_add_smul_sq, ha₂, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero,
      Prod.mk.injEq, and_true, true_and]
    ring
  · simp only [sfloDbl, Prod.fst_add, Prod.snd_add, smul_zero, add_zero,
      Submodule.coe_add, Submodule.coe_smul, Prod.mk_add_mk, Prod.smul_mk, smul_eq_mul, mul_zero,
      sflo_energy_line]

/-! ### The way back from the flow-out -/

/-- The singular state of energy `1/2`, the length of the flight and the factor of the speed, as
functions of the state after the flight, when `σ` is the time since the singularity. -/
noncomputable def sfloBack (M : Model ι ν) (σ : Conf ι ν × Conf ι ν → ℝ) (y : M.LState) :
    M.LState × ℝ × ℝ :=
  ((y.1 - σ (y.1, y.2.1) • y.2.1, (M.massNorm y.2.1)⁻¹ • y.2),
    M.massNorm y.2.1 * σ (y.1, y.2.1), M.massNorm y.2.1)

theorem sflo_back_props {σ : Conf ι ν × Conf ι ν → ℝ} {x y : M.LState} {u c : ℝ} (hc : 0 < c)
    (hx : M.massInner x.2.1 x.2.1 = 1) (h1 : y.1 = x.1 + u • x.2.1) (h2 : y.2 = c • x.2)
    (hσ : σ (y.1, y.2.1) = u / c) (hd : DifferentiableAt ℝ σ (y.1, y.2.1)) :
    DifferentiableAt ℝ (sfloBack M σ) y ∧ sfloBack M σ y = (x, u, c) := by
  have h3 : y.2.1 = c • x.2.1 := by rw [h2]; rfl
  have hE : M.massInner y.2.1 y.2.1 = c ^ 2 := by
    rw [h3, mInner_smul_left, mInner_smul_right, hx]; ring
  have hn : M.massNorm y.2.1 = c := by rw [massNorm, hE, Real.sqrt_sq hc.le]
  constructor
  · have hincl : DifferentiableAt ℝ (fun x : M.LState => ((x.1, x.2.1) : Conf ι ν × Conf ι ν)) y :=
      (sflo_contDiff_incl (M := M) (N := 1)).contDiffAt.differentiableAt one_ne_zero
    have d1 : DifferentiableAt ℝ (fun y : M.LState => σ (y.1, y.2.1)) y :=
      DifferentiableAt.comp (g := σ) y hd hincl
    have d2 : DifferentiableAt ℝ (fun y : M.LState => y.2.1) y := hincl.snd
    have d3 : DifferentiableAt ℝ (fun y : M.LState => M.massNorm y.2.1) y := by
      refine DifferentiableAt.sqrt ?_ (by rw [hE]; positivity)
      exact DifferentiableAt.comp (g := fun V : Conf ι ν => M.massInner V V) y
        ((sflo_contDiff_energy (M := M) (N := 1)).contDiffAt.differentiableAt one_ne_zero) d2
    exact ((differentiableAt_fst.sub (d1.smul d2)).prodMk
      ((d3.inv (by rw [hn]; exact hc.ne')).smul differentiableAt_snd)).prodMk ((d3.mul d1).prodMk d3)
  · have hc' := hc.ne'
    simp only [sfloBack, hσ, hn]
    refine Prod.ext (Prod.ext ?_ ?_) (Prod.ext ?_ rfl)
    · change y.1 - (u / c) • y.2.1 = x.1
      rw [h1, h3, smul_smul, div_mul_cancel₀ _ hc', add_sub_cancel_right]
    · change c⁻¹ • y.2 = x.2
      rw [h2, smul_smul, inv_mul_cancel₀ hc', one_smul]
    · change c * (u / c) = u
      field_simp

/-- A simple outgoing singular state flies freely for a short time. -/
theorem sflo_free {q V : Conf ι ν} (h : M.SimpleSingular q V) :
    ∃ k : ℕ, ∀ u ∈ Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)), M.UStrict (q + u • V) := by
  have hr := M.radius_pos
  have key : ∀ E : Set M.Contact, (∀ c ∈ E, ‖c.rel q‖ = 2 * M.radius ∧
      0 ≤ inner ℝ (c.rel q) (c.e.relVel V) ∧ c.e.relVel V ≠ 0) →
      (∀ c ∉ E, 2 * M.radius < ‖c.rel q‖) →
      ∃ k : ℕ, ∀ u ∈ Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)), M.UStrict (q + u • V) := by
    intro E hE hE'
    have hcont : Continuous fun u : ℝ => q + u • V := by fun_prop
    have h1 : ∀ᶠ u in 𝓝 (0 : ℝ), q + u • V ∈ {q : Conf ι ν | ∀ c : M.Contact, c ∉ E →
        2 * M.radius < ‖c.rel q‖} :=
      hcont.continuousAt.eventually ((isOpen_avoid E).mem_nhds (by
        change ∀ c : M.Contact, c ∉ E → 2 * M.radius < ‖c.rel (q + (0 : ℝ) • V)‖
        rw [zero_smul, add_zero]
        exact hE'))
    obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 h1
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ
    refine ⟨k, fun u hu c => ?_⟩
    by_cases hc : c ∈ E
    · obtain ⟨h2, h3, h4⟩ := hE c hc
      rw [sflo_rel_add]
      exact sing_lt_before (by positivity) h2 h3 h4 hu.1
    · exact hball (by rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]; exact hu.2.trans_lt hk) c hc
  rcases h with ⟨c, honly, htan, hU⟩ | ⟨c₁, c₂, hne, hn₁, hn₂, hoth, hli, ho₁, ho₂⟩
  · refine key {c} (fun c' hc' => ?_) fun c' hc' => honly.2 c' hc'
    rw [mem_singleton_iff.1 hc']
    exact ⟨honly.1, htan.ge, hU⟩
  · have hU : ∀ c : M.Contact, 0 < inner ℝ (c.rel q) (c.e.relVel V) → c.e.relVel V ≠ 0 := by
      intro c hc h0
      rw [h0, inner_zero_right] at hc
      exact lt_irrefl _ hc
    refine key {c₁, c₂} (fun c' hc' => ?_) fun c' hc' => ?_
    · rcases hc' with rfl | hc'
      · exact ⟨hn₁, ho₁.le, hU _ ho₁⟩
      · rw [mem_singleton_iff.1 hc']
        exact ⟨hn₂, ho₂.le, hU _ ho₂⟩
    · simp only [mem_insert_iff, mem_singleton_iff, not_or] at hc'
      exact hoth c' hc'.1 hc'.2

/-! ### The two kinds of singular states -/

/-- The flow-out of a set of singular states, with speeds near one. -/
def sfloOut (M : Model ι ν) (A : Set (Conf ι ν × Conf ι ν)) (b : ℝ) : Set M.LState :=
  {y : M.LState | ∃ x ∈ A, ∃ u > (0 : ℝ),
      (∀ u' ∈ Ioc 0 u, M.UStrict (x.1 + u' • x.2)) ∧ ∃ c ∈ Ioo b⁻¹ b,
        y.1 = x.1 + u • x.2 ∧ y.2.1 = c • x.2}

/-- The states of `A` of energy `1/2` that fly freely for a given time. -/
def sfloFree (M : Model ι ν) (A : Set (Conf ι ν × Conf ι ν)) (k : ℕ) : Set M.LState :=
  {x : M.LState | (x.1, x.2.1) ∈ A ∧ M.massInner x.2.1 x.2.1 = 1 ∧
    ∀ u ∈ Ioc (0 : ℝ) (1 / ((k : ℝ) + 1)), M.UStrict (x.1 + u • x.2.1)}

/-- A part of `A` on which three functions with independent differentials are constant is null, when the
time of the singularity is a differentiable function of the later state. -/
theorem sflo_piece {A : Set (Conf ι ν × Conf ι ν)} {b : ℝ} (hb : 1 < b)
    (h : μH[(Module.finrank ℝ M.LState : ℝ) - 1] (sfloOut M A b) = 0) {k : ℕ} {S : Set M.LState}
    (hS : S ⊆ sfloFree M A k) {g : M.LState → ℝ × ℝ × ℝ}
    (hg : ∀ x ∈ S, ∃ L : M.LState →L[ℝ] ℝ × ℝ × ℝ, HasStrictFDerivAt g L x ∧ Function.Surjective L)
    (hg' : ∀ x ∈ S, ∀ y ∈ S, g x = g y) {σ : Conf ι ν × Conf ι ν → ℝ}
    (hσ : ∀ x ∈ S, ∀ u c : ℝ, 0 < u → 0 < c → σ (x.1 + u • x.2.1, c • x.2.1) = u / c ∧
      DifferentiableAt ℝ σ (x.1 + u • x.2.1, c • x.2.1)) :
    μH[(Module.finrank ℝ M.LState : ℝ) - 3] S = 0 := by
  have hb0 : 0 < b := one_pos.trans hb
  have hk : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
  refine sflo_null hg hg' (R := sfloBack M σ) h (I := Ioo 0 (1 / ((k : ℝ) + 1))) (J := Ioo b⁻¹ b)
    ?_ ?_ fun x hx u hu c hc => ?_
  · rw [Real.volume_Ioo, sub_zero]
    exact (ENNReal.ofReal_pos.2 hk).ne'
  · rw [Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.2 (sub_pos.2 ((inv_lt_one_of_one_lt₀ hb).trans hb))).ne'
  have hc0 : 0 < c := (inv_pos.2 hb0).trans hc.1
  obtain ⟨h1, h2, h3⟩ := hS hx
  obtain ⟨h4, h5⟩ := hσ x hx u c hu.1 hc0
  exact ⟨(x.1 + u • x.2.1, c • x.2), ⟨(x.1, x.2.1), h1, u, hu.1,
    fun u' hu' => h3 u' ⟨hu'.1, hu'.2.trans hu.2.le⟩, c, hc, rfl, rfl⟩,
    sflo_back_props hc0 h2 rfl rfl h4 h5⟩

theorem sflo_step_back (q V : Conf ι ν) (u : ℝ) {c : ℝ} (hc : 0 < c) :
    q + u • V - (u / c) • (c • V) = q := by
  rw [smul_smul, div_mul_cancel₀ _ hc.ne', add_sub_cancel_right]

theorem sflo_tan_null {A : Set (Conf ι ν × Conf ι ν)} {b : ℝ} (hb : 1 < b)
    (h : μH[(Module.finrank ℝ M.LState : ℝ) - 1] (sfloOut M A b) = 0) (k : ℕ) (c : M.Contact) :
    μH[(Module.finrank ℝ M.LState : ℝ) - 3] {x ∈ sfloFree M A k | ‖c.rel x.1‖ = 2 * M.radius ∧
      inner ℝ (c.rel x.1) (c.e.relVel x.2.1) = 0 ∧ c.e.relVel x.2.1 ≠ 0} = 0 := by
  have hr := M.radius_pos
  refine sflo_piece hb h (sep_subset _ _) (g := sfloTan c) (σ := c.singTime) ?_ ?_ ?_
  · rintro x ⟨⟨-, hE, -⟩, h1, h2, h3⟩
    refine sflo_strict_tan c ?_ h2 h3 (by rw [hE]; exact one_ne_zero)
    intro h0
    rw [h0, norm_zero] at h1
    linarith
  · rintro x ⟨⟨-, hE, -⟩, h1, h2, -⟩ y ⟨⟨-, hE', -⟩, h1', h2', -⟩
    simp only [sfloTan, hE, h1, h2, hE', h1', h2']
  · rintro x ⟨-, h1, h2, h3⟩ u a - ha
    have hU : c.e.relVel (a • x.2.1) ≠ 0 := by
      rw [map_smul]; exact smul_ne_zero ha.ne' h3
    refine ⟨c.singTime_eq (x := (x.1 + u • x.2.1, a • x.2.1)) hU ?_, ?_⟩
    · change inner ℝ (c.rel (x.1 + u • x.2.1 - (u / a) • (a • x.2.1))) (c.e.relVel (a • x.2.1)) = 0
      rw [sflo_step_back _ _ _ ha, map_smul, real_inner_smul_right, h2, mul_zero]
    · have e1 := ((c.sing_contDiff_rel (N := 1)).inner ℝ c.sing_contDiff_relVel).contDiffAt
        (x := (x.1 + u • x.2.1, a • x.2.1))
      have e2 := ((c.sing_contDiff_relVel (N := 1)).norm_sq ℝ).contDiffAt
        (x := (x.1 + u • x.2.1, a • x.2.1))
      have e3 := (e1.div e2 (by
        have : ‖c.e.relVel (a • x.2.1)‖ ≠ 0 := norm_ne_zero_iff.2 hU
        positivity)).differentiableAt one_ne_zero
      have e4 : ∀ᶠ z : Conf ι ν × Conf ι ν in 𝓝 (x.1 + u • x.2.1, a • x.2.1), c.e.relVel z.2 ≠ 0 :=
        (c.sing_contDiff_relVel (N := 0)).continuous.continuousAt.eventually_ne hU
      refine e3.congr_of_eventuallyEq ?_
      filter_upwards [e4] with z hz
      have hz' : ‖c.e.relVel z.2‖ ≠ 0 := norm_ne_zero_iff.2 hz
      exact (eq_div_iff (by positivity)).2 (c.singTime_mul hz)

theorem sflo_dbl_null {A : Set (Conf ι ν × Conf ι ν)} {b : ℝ} (hb : 1 < b)
    (h : μH[(Module.finrank ℝ M.LState : ℝ) - 1] (sfloOut M A b) = 0) (k : ℕ) (c c' : M.Contact) :
    μH[(Module.finrank ℝ M.LState : ℝ) - 3] {x ∈ sfloFree M A k | ‖c.rel x.1‖ = 2 * M.radius ∧
      ‖c'.rel x.1‖ = 2 * M.radius ∧
      LinearIndependent ℝ ![c.e.lift (c.rel x.1), c'.e.lift (c'.rel x.1)] ∧
      0 < inner ℝ (c.rel x.1) (c.e.relVel x.2.1)} = 0 := by
  refine sflo_piece hb h (sep_subset _ _) (g := sfloDbl c c') (σ := c.singBack) ?_ ?_ ?_
  · rintro x ⟨⟨-, hE, -⟩, -, -, h1, -⟩
    exact sflo_strict_dbl c c' h1 (by rw [hE]; exact one_ne_zero)
  · rintro x ⟨⟨-, hE, -⟩, h1, h2, -⟩ y ⟨⟨-, hE', -⟩, h1', h2', -⟩
    simp only [sfloDbl, hE, h1, h2, hE', h1', h2']
  · rintro x ⟨-, h1, -, -, h2⟩ u a - ha
    obtain ⟨e1, e2, -⟩ := c.singBack_props (x := (x.1 + u • x.2.1, a • x.2.1)) (s := u / a)
      (by rw [sflo_step_back _ _ _ ha]; exact h1)
      (by
        rw [sflo_step_back _ _ _ ha, map_smul, real_inner_smul_right]
        exact mul_pos ha h2)
    exact ⟨e1, e2.differentiableAt⟩

theorem sectionNull_of_flowout (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {A : Set (Conf ι ν × Conf ι ν)} (hA : A ⊆ M.outgoingSection) {b : ℝ} (hb : 1 < b)
    (h : μH[(Module.finrank ℝ M.LState : ℝ) - 1] {y : M.LState | ∃ x ∈ A, ∃ u > (0 : ℝ),
      (∀ u' ∈ Ioc 0 u, M.UStrict (x.1 + u' • x.2)) ∧ ∃ c ∈ Ioo b⁻¹ b,
        y.1 = x.1 + u • x.2 ∧ y.2.1 = c • x.2} = 0) :
    M.SectionNull A := by
  have := Brid.countable_contact M
  have hd : (Module.finrank ℝ M.LState : ℝ) =
      (Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) := by
    rw [Module.finrank_prod, Nat.cast_add]
  have hd0 : (0 : ℝ) ≤ (Module.finrank ℝ M.LState : ℝ) - 3 := by
    have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
      simp [Conf, Module.finrank_pi_fintype]
    have h2 : 4 ≤ Module.finrank ℝ M.LState := by
      rw [Module.finrank_prod, h1]
      nlinarith
    have h3 : (4 : ℝ) ≤ (Module.finrank ℝ M.LState : ℝ) := by exact_mod_cast h2
    linarith
  unfold SectionNull
  rw [← hd]
  -- the inclusion of the lifted states is an isometry
  let j : M.LState → Conf ι ν × Conf ι ν := fun x => (x.1, x.2.1)
  have hj : Isometry j := Isometry.prodMap isometry_id isometry_subtypeVal
  let T : ℕ → M.Contact → Set M.LState := fun k c =>
    {x ∈ sfloFree M A k | ‖c.rel x.1‖ = 2 * M.radius ∧
      inner ℝ (c.rel x.1) (c.e.relVel x.2.1) = 0 ∧ c.e.relVel x.2.1 ≠ 0}
  let D : ℕ → M.Contact → M.Contact → Set M.LState := fun k c c' =>
    {x ∈ sfloFree M A k | ‖c.rel x.1‖ = 2 * M.radius ∧ ‖c'.rel x.1‖ = 2 * M.radius ∧
      LinearIndependent ℝ ![c.e.lift (c.rel x.1), c'.e.lift (c'.rel x.1)] ∧
      0 < inner ℝ (c.rel x.1) (c.e.relVel x.2.1)}
  have hcov : A ⊆ j '' ((⋃ k, ⋃ c, T k c) ∪ ⋃ k, ⋃ c, ⋃ c', D k c c') := by
    rintro ⟨q, V⟩ hx
    obtain ⟨hV, hK, hsing⟩ := hA hx
    obtain ⟨k, hk⟩ := sflo_free hsing
    have hE : M.massInner V V = 1 := by
      have h1 : 1 / 2 * M.massInner V V = 1 / 2 := hK
      linarith
    have hfree : ((q, ⟨V, hV⟩) : M.LState) ∈ sfloFree M A k := ⟨hx, hE, hk⟩
    refine ⟨(q, ⟨V, hV⟩), ?_, rfl⟩
    rcases hsing with ⟨c, honly, htan, hU⟩ | ⟨c₁, c₂, -, hn₁, hn₂, -, hli, ho₁, -⟩
    · exact Or.inl (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨c, hfree, honly.1, htan, hU⟩⟩)
    · exact Or.inr (mem_iUnion.2 ⟨k, mem_iUnion.2 ⟨c₁, mem_iUnion.2 ⟨c₂, hfree, hn₁, hn₂, hli, ho₁⟩⟩⟩)
  refine measure_mono_null hcov ?_
  rw [hj.hausdorffMeasure_image (Or.inl hd0)]
  refine measure_union_null ?_ ?_
  · exact measure_iUnion_null fun k => measure_iUnion_null fun c => sflo_tan_null hb h k c
  · exact measure_iUnion_null fun k => measure_iUnion_null fun c => measure_iUnion_null fun c' =>
      sflo_dbl_null hb h k c c'

end Physical

end Sflo

alias sectionNull_of_flowout := Sflo.sectionNull_of_flowout

end Model

end HardBallsBox
