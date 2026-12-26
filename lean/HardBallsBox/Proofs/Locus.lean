-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import Mathlib

/-!
# The rank test and the exact exceptional locus

One analytic function tests whether the kernel of an analytic family of linear maps is larger than
its minimal dimension: a coefficient of the characteristic polynomial of the Gram matrix. If an
analytic function that is not identically zero vanishes on a smooth hypersurface, then near
suitable points of the hypersurface its zeros are exactly the hypersurface: at a point where the
order of vanishing along a transversal direction is minimal, Rolle's theorem excludes other zeros.
-/

public section

namespace HardBallsBox

open Set Filter Topology Module
open scoped BigOperators ContDiff

section RankTest

open Matrix in
/-- For a Gram matrix the multiplicity of the eigenvalue zero is the dimension of the kernel. -/
theorem locus_gram_rootMultiplicity_add_rank {m n : Type*} [Fintype m] [Fintype n] [DecidableEq n]
    (M : Matrix m n ℝ) :
    (Mᵀ * M).charpoly.rootMultiplicity 0 + M.rank = Fintype.card n := by
  set N : Matrix n n ℝ := Mᵀ * M with hN
  set b : Basis n ℝ (EuclideanSpace ℝ n) := (EuclideanSpace.basisFun n ℝ).toBasis with hb
  set T : EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n := Matrix.toLin b b N with hT
  have hherm : N.IsHermitian := by
    rw [hN]
    simpa using Matrix.isHermitian_conjTranspose_mul_self M
  have hsymm : T.IsSymmetric := by
    have h := Matrix.isSymmetric_toEuclideanLin_iff.2 hherm
    rwa [Matrix.toEuclideanLin_eq_toLin_orthonormal] at h
  have hchar : T.charpoly = N.charpoly := by
    rw [← LinearMap.charpoly_toMatrix T b, hT, LinearMap.toMatrix_toLin]
  have hker : finrank ℝ (LinearMap.ker T) = N.charpoly.rootMultiplicity 0 := by
    rw [← hchar, ← LinearMap.finrank_maxGenEigenspace_eq,
      hsymm.isFinitelySemisimple.maxGenEigenspace_eq_eigenspace, Module.End.eigenspace_zero]
  have hrank : finrank ℝ (LinearMap.range T) = M.rank := by
    rw [← Matrix.rank_transpose_mul_self M, ← hN, Matrix.rank_eq_finrank_range_toLin N b b]
  have h := T.finrank_range_add_finrank_ker
  rw [hker, hrank, finrank_euclideanSpace] at h
  omega

/-- A coefficient of the characteristic polynomial is analytic in the entries. -/
theorem locus_analyticOnNhd_charpoly_coeff {E n : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Fintype n] [DecidableEq n] {U : Set E} {N : E → Matrix n n ℝ}
    (hN : ∀ i j, AnalyticOnNhd ℝ (fun x => N x i j) U) (d : ℕ) :
    AnalyticOnNhd ℝ (fun x => (N x).charpoly.coeff d) U := by
  have h := AnalyticOnNhd.aeval_mvPolynomial (𝕜 := ℝ) (A := ℝ) (B := ℝ) (s := U)
    (f := fun x (p : n × n) => N x p.1 p.2) (fun p => hN p.1 p.2)
    ((Matrix.charpoly.univ ℝ n).coeff d)
  refine (congrArg (fun f : E → ℝ => AnalyticOnNhd ℝ f U) (funext fun x => ?_)).mp h
  have h1 := Matrix.charpoly.univ_coeff_eval₂Hom n (algebraMap ℝ ℝ)
    (fun p : n × n => N x p.1 p.2) d
  exact h1

/-- The value of an analytic family of linear maps at a fixed vector is analytic. -/
theorem locus_analyticAt_apply {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] [NormedAddCommGroup K] [NormedSpace ℝ K]
    {A : E → H →L[ℝ] K} {x : E} (hA : AnalyticAt ℝ A x) (v : H) :
    AnalyticAt ℝ (fun y => A y v) x :=
  ((ContinuousLinearMap.apply ℝ K v).analyticAt (A x)).comp hA

end RankTest

section Lines

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The repeated derivatives of a function in one fixed direction. -/
@[expose] noncomputable def locusDeriv (g : E → ℝ) (e : E) : ℕ → E → ℝ
  | 0 => g
  | k + 1 => fun x => fderiv ℝ (locusDeriv g e k) x e

theorem locusDeriv_analyticOnNhd {W : Set E} {g : E → ℝ} (hg : AnalyticOnNhd ℝ g W) (e : E) :
    ∀ k, AnalyticOnNhd ℝ (locusDeriv g e k) W
  | 0 => hg
  | k + 1 => fun x hx =>
      locus_analyticAt_apply (locusDeriv_analyticOnNhd hg e k x hx).fderiv e

theorem locusDeriv_hasDerivAt {W : Set E} {g : E → ℝ} (hg : AnalyticOnNhd ℝ g W) {x e : E}
    {s θ : ℝ} (hx : x + (θ * s) • e ∈ W) (k : ℕ) :
    HasDerivAt (fun r : ℝ => locusDeriv g e k (x + (r * s) • e))
      (s * locusDeriv g e (k + 1) (x + (θ * s) • e)) θ := by
  have h1 := (locusDeriv_analyticOnNhd hg e k _ hx).differentiableAt.hasFDerivAt
  have h2 : HasDerivAt (fun r : ℝ => x + (r * s) • e) ((1 * s) • e) θ :=
    (((hasDerivAt_id θ).mul_const s).smul_const e).const_add x
  have h3 := h1.comp_hasDerivAt θ h2
  refine h3.congr_deriv ?_
  simp [locusDeriv]

/-- Repeated use of Rolle's theorem: if the first `k` directional derivatives vanish at `x` and the
function vanishes at another point of the line, the next derivative vanishes in between. -/
theorem locusDeriv_rolle {W : Set E} {g : E → ℝ} (hg : AnalyticOnNhd ℝ g W) {x e : E} {s : ℝ}
    (hs : s ≠ 0) (hseg : ∀ θ ∈ Icc (0 : ℝ) 1, x + (θ * s) • e ∈ W) (h1 : g (x + s • e) = 0) :
    ∀ k, (∀ j < k, locusDeriv g e j x = 0) →
      ∃ θ ∈ Ioc (0 : ℝ) 1, locusDeriv g e k (x + (θ * s) • e) = 0
  | 0, _ => ⟨1, by simp, by simpa [locusDeriv] using h1⟩
  | k + 1, h0 => by
      obtain ⟨θ, hθ, hz⟩ := locusDeriv_rolle hg hs hseg h1 k fun j hj => h0 j (by omega)
      have hW : ∀ r ∈ Icc (0 : ℝ) θ, x + (r * s) • e ∈ W := fun r hr =>
        hseg r ⟨hr.1, hr.2.trans hθ.2⟩
      obtain ⟨c, hc, hc0⟩ := exists_hasDerivAt_eq_zero hθ.1
        (f := fun r : ℝ => locusDeriv g e k (x + (r * s) • e))
        (f' := fun r : ℝ => s * locusDeriv g e (k + 1) (x + (r * s) • e))
        (fun r hr => (locusDeriv_hasDerivAt hg (hW r hr) k).continuousAt.continuousWithinAt)
        (by simpa [hz] using h0 k (by omega))
        (fun r hr => locusDeriv_hasDerivAt hg (hW r (Ioo_subset_Icc_self hr)) k)
      exact ⟨c, ⟨hc.1, hc.2.le.trans hθ.2⟩, (mul_eq_zero.1 hc0).resolve_left hs⟩

theorem locusDeriv_iteratedDeriv {W : Set E} (hW : IsOpen W) {g : E → ℝ}
    (hg : AnalyticOnNhd ℝ g W) {x e : E} {s : ℝ} (k : ℕ) :
    ∀ θ : ℝ, x + (θ * s) • e ∈ W →
      iteratedDeriv k (fun r : ℝ => g (x + (r * s) • e)) θ =
        s ^ k * locusDeriv g e k (x + (θ * s) • e) := by
  induction k with
  | zero => intro θ _; simp [locusDeriv]
  | succ k ih =>
    intro θ hθ
    have hcont : Continuous fun r : ℝ => x + (r * s) • e := by fun_prop
    have hev : iteratedDeriv k (fun r : ℝ => g (x + (r * s) • e)) =ᶠ[𝓝 θ]
        fun r => s ^ k * locusDeriv g e k (x + (r * s) • e) :=
      (hcont.continuousAt.eventually (hW.mem_nhds hθ)).mono fun r hr => ih r hr
    rw [iteratedDeriv_succ, hev.deriv_eq,
      ((locusDeriv_hasDerivAt hg hθ k).const_mul (s ^ k)).deriv]
    ring

/-- If all directional derivatives vanish at `x`, the function vanishes along the segment. -/
theorem locusDeriv_eq_zero_of_forall {W : Set E} (hW : IsOpen W) {g : E → ℝ}
    (hg : AnalyticOnNhd ℝ g W) {x e : E} {s : ℝ}
    (hseg : ∀ θ ∈ Icc (0 : ℝ) 1, x + (θ * s) • e ∈ W) (h0 : ∀ k, locusDeriv g e k x = 0) :
    g (x + s • e) = 0 := by
  have hf : AnalyticOnNhd ℝ (fun r : ℝ => g (x + (r * s) • e)) (Icc 0 1) := by
    intro r hr
    have h1 : AnalyticAt ℝ (fun r : ℝ => x + (r * s) • e) r := by fun_prop
    exact AnalyticAt.comp (g := g) (f := fun r : ℝ => x + (r * s) • e) (hg _ (hseg r hr)) h1
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  have htop : analyticOrderAt (fun r : ℝ => g (x + (r * s) • e)) 0 = ⊤ := by
    refine ENat.eq_top_iff_forall_ge.2 fun n => ?_
    refine (natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero (hf 0 h00)).2 fun i _ => ?_
    rw [locusDeriv_iteratedDeriv hW hg i 0 (hseg 0 h00)]
    simp [h0 i]
  have h := hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_Icc h00
    (analyticOrderAt_eq_top.1 htop) (show (1 : ℝ) ∈ Icc (0 : ℝ) 1 by simp)
  simpa using h

/-- A function with a positive derivative in the direction `e` at a zero has a zero on every nearby
line in this direction. -/
theorem locus_exists_zero_on_line_of_pos {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {x₁ e : E}
    (hc : ∀ᶠ y in 𝓝 x₁, ContinuousAt φ y) (h0 : φ x₁ = 0) (hd : HasFDerivAt φ φ' x₁)
    (he : 0 < φ' e) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x₁, ∃ s : ℝ, |s| < ε ∧ φ (y + s • e) = 0 := by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff_ball.1 hc
  have hline : HasDerivAt (fun r : ℝ => φ (x₁ + r • e)) (φ' e) 0 := by
    have h2 : HasDerivAt (fun r : ℝ => x₁ + r • e) ((1 : ℝ) • e) 0 :=
      ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x₁
    have h1 : HasFDerivAt φ φ' (x₁ + (0 : ℝ) • e) := by simpa using hd
    exact (h1.comp_hasDerivAt (0 : ℝ) h2).congr_deriv (by simp)
  have hsign := eventually_nhdsWithin_sign_eq_of_deriv_pos (f := fun r : ℝ => φ (x₁ + r • e))
    (x₀ := 0) (by rw [hline.deriv]; exact he) (by simpa using h0)
  have hneg : Tendsto (fun a : ℝ => -a) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg (G := ℝ)).tendsto 0
  have hsmall : ∀ᶠ a : ℝ in 𝓝 0, ‖a • e‖ < δ / 2 := by
    have h1 : Tendsto (fun a : ℝ => ‖a • e‖) (𝓝 0) (𝓝 0) := by
      have h2 : Continuous fun a : ℝ => ‖a • e‖ := by fun_prop
      simpa using h2.tendsto 0
    exact h1.eventually (gt_mem_nhds (by positivity))
  have hall := (hsign.and ((hneg.eventually hsign).and
    ((gt_mem_nhds hε : ∀ᶠ a : ℝ in 𝓝 0, a < ε).and hsmall)))
  obtain ⟨a, ⟨hs1, hs2, haε, hae⟩, ha⟩ :=
    ((hall.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
  have ha : 0 < a := ha
  have hp : 0 < φ (x₁ + a • e) := by
    rw [sub_zero, sign_pos ha] at hs1
    exact sign_eq_one_iff.1 hs1
  have hm : φ (x₁ + (-a) • e) < 0 := by
    rw [sub_zero, sign_neg (neg_lt_zero.2 ha)] at hs2
    exact sign_eq_neg_one_iff.1 hs2
  have hmem : ∀ y ∈ Metric.ball x₁ (δ / 2), ∀ r ∈ Icc (-a) a, y + r • e ∈ Metric.ball x₁ δ := by
    intro y hy r hr
    rw [mem_ball_iff_norm] at hy ⊢
    have h1 : ‖r • e‖ ≤ ‖a • e‖ := by
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha]
      exact mul_le_mul_of_nonneg_right (abs_le.2 hr) (norm_nonneg e)
    calc ‖y + r • e - x₁‖ = ‖(y - x₁) + r • e‖ := by congr 1; abel
      _ ≤ ‖y - x₁‖ + ‖r • e‖ := norm_add_le _ _
      _ < δ := by linarith
  have hx₁ : x₁ ∈ Metric.ball x₁ (δ / 2) := Metric.mem_ball_self (by positivity)
  have hshift : ∀ r ∈ Icc (-a) a, ContinuousAt (fun y => φ (y + r • e)) x₁ := fun r hr =>
    ContinuousAt.comp (f := fun y => y + r • e) (g := φ) (hball _ (hmem x₁ hx₁ r hr))
      (by fun_prop)
  have e1 := (hshift a ⟨by linarith, le_rfl⟩).eventually (lt_mem_nhds hp)
  have e2 := (hshift (-a) ⟨le_rfl, by linarith⟩).eventually (gt_mem_nhds hm)
  filter_upwards [e1, e2, Metric.ball_mem_nhds x₁ (show 0 < δ / 2 by positivity)]
    with y hy1 hy2 hy3
  have hcont : ContinuousOn (fun r : ℝ => φ (y + r • e)) (Icc (-a) a) := fun r hr =>
    (ContinuousAt.comp (f := fun r : ℝ => y + r • e) (g := φ) (hball _ (hmem y hy3 r hr))
      (by fun_prop)).continuousWithinAt
  obtain ⟨r, hr, hr0⟩ := intermediate_value_Icc (by linarith : -a ≤ a) hcont ⟨hy2.le, hy1.le⟩
  exact ⟨r, (abs_le.2 hr).trans_lt haε, hr0⟩

/-- A function with a nonzero derivative in the direction `e` at a zero has a zero on every nearby
line in this direction. -/
theorem locus_exists_zero_on_line {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {x₁ e : E}
    (hc : ∀ᶠ y in 𝓝 x₁, ContinuousAt φ y) (h0 : φ x₁ = 0) (hd : HasFDerivAt φ φ' x₁)
    (he : φ' e ≠ 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ y in 𝓝 x₁, ∃ s : ℝ, |s| < ε ∧ φ (y + s • e) = 0 := by
  rcases lt_or_gt_of_ne he with h | h
  · have h1 := locus_exists_zero_on_line_of_pos (φ := -φ) (φ' := -φ') (e := e)
      (hc.mono fun y hy => hy.neg) (by simp [h0]) hd.neg (by simpa using h) hε
    simpa using h1
  · exact locus_exists_zero_on_line_of_pos hc h0 hd h hε

/-- Near a zero `x₁` of `φ`, each point is joined to a zero of `φ` by a segment in the direction `e`
inside a given ball. -/
theorem locus_exists_zero_segment {φ : E → ℝ} {φ' : E →L[ℝ] ℝ} {x₁ e : E}
    (hc : ∀ᶠ y in 𝓝 x₁, ContinuousAt φ y) (h0 : φ x₁ = 0) (hd : HasFDerivAt φ φ' x₁)
    (he : φ' e ≠ 0) {ρ : ℝ} (hρ : 0 < ρ) :
    ∀ᶠ y in 𝓝 x₁, ∃ (x : E) (s : ℝ), y = x + s • e ∧ φ x = 0 ∧
      ∀ θ ∈ Icc (0 : ℝ) 1, x + (θ * s) • e ∈ Metric.ball x₁ ρ := by
  have hpos : 0 < ρ / (2 * (‖e‖ + 1)) := by positivity
  filter_upwards [locus_exists_zero_on_line hc h0 hd he hpos,
    Metric.ball_mem_nhds x₁ (show 0 < ρ / 2 by positivity)] with y ⟨s, hs, hy0⟩ hy
  refine ⟨y + s • e, -s, by simp, hy0, fun θ hθ => ?_⟩
  rw [mem_ball_iff_norm] at hy ⊢
  have h1 : ‖((1 - θ) * s) • e‖ ≤ ρ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith [hθ.2] : 0 ≤ 1 - θ)]
    have h2 : (1 - θ) * |s| ≤ ρ / (2 * (‖e‖ + 1)) := by
      nlinarith [abs_nonneg s, hθ.1, hθ.2]
    calc (1 - θ) * |s| * ‖e‖ ≤ ρ / (2 * (‖e‖ + 1)) * (‖e‖ + 1) := by
          gcongr
          linarith
      _ = ρ / 2 := by field_simp
  calc ‖y + s • e + (θ * -s) • e - x₁‖ = ‖(y - x₁) + ((1 - θ) * s) • e‖ := by
        congr 1; module
    _ ≤ ‖y - x₁‖ + ‖((1 - θ) * s) • e‖ := norm_add_le _ _
    _ < ρ := by linarith

end Lines

section Locus

variable {E H K : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
  [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]

/-- One analytic function tests whether the kernel of an analytic family of linear maps has more
than its minimal dimension. -/
theorem exists_analytic_rank_test {U : Set E} {A : E → H →L[ℝ] K} (hA : AnalyticOnNhd ℝ A U)
    {d : ℕ} (hd : ∀ x ∈ U, d ≤ finrank ℝ (LinearMap.ker (A x).toLinearMap)) :
    ∃ g : E → ℝ, AnalyticOnNhd ℝ g U ∧
      ∀ x ∈ U, g x = 0 ↔ d < finrank ℝ (LinearMap.ker (A x).toLinearMap) := by
  classical
  set bH := Module.finBasis ℝ H with hbH
  set bK := Module.finBasis ℝ K with hbK
  set M : E → Matrix (Fin (finrank ℝ K)) (Fin (finrank ℝ H)) ℝ :=
    fun x => LinearMap.toMatrix bH bK (A x).toLinearMap with hM
  have hentry : ∀ i j, AnalyticOnNhd ℝ (fun x => M x i j) U := by
    intro i j x hx
    have h1 : AnalyticAt ℝ (fun y => A y (bH j)) x := locus_analyticAt_apply (hA x hx) _
    have h2 := AnalyticAt.comp (f := fun y => A y (bH j)) (x := x)
      ((LinearMap.toContinuousLinearMap (bK.coord i)).analyticAt (A x (bH j))) h1
    refine h2.congr (Eventually.of_forall fun y => ?_)
    simp [hM, LinearMap.toMatrix_apply]
  refine ⟨fun x => ((M x).transpose * M x).charpoly.coeff d,
    locus_analyticOnNhd_charpoly_coeff (fun i j x hx => ?_) d, fun x hx => ?_⟩
  · simp only [Matrix.mul_apply, Matrix.transpose_apply]
    exact Finset.analyticAt_fun_sum _ fun k _ => (hentry k i x hx).mul (hentry k j x hx)
  · have h1 := locus_gram_rootMultiplicity_add_rank (M x)
    have h2 : (M x).rank = finrank ℝ (LinearMap.range (A x).toLinearMap) := by
      rw [Matrix.rank_eq_finrank_range_toLin (M x) bK bH, hM, Matrix.toLin_toMatrix]
    have h3 := (A x).toLinearMap.finrank_range_add_finrank_ker
    rw [Fintype.card_fin, h2] at h1
    have h4 : ((M x).transpose * M x).charpoly.rootMultiplicity 0 =
        finrank ℝ (LinearMap.ker (A x).toLinearMap) := by omega
    have hne : ((M x).transpose * M x).charpoly ≠ 0 := (Matrix.charpoly_monic _).ne_zero
    have h5 := hd x hx
    rw [← h4] at h5 ⊢
    rw [Polynomial.rootMultiplicity_eq_natTrailingDegree'] at h5 ⊢
    constructor
    · intro h0
      refine lt_of_le_of_ne h5 fun he => ?_
      rw [he] at h0
      exact Polynomial.trailingCoeff_ne_zero.2 hne h0
    · exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree

/-- If an analytic function `g`, not identically zero near `x₀`, vanishes on the smooth hypersurface
`φ = 0`, then near points of the hypersurface arbitrarily close to `x₀` the zeros of `g` are
exactly the hypersurface. No simple zero is assumed. -/
theorem exists_exact_locus {W : Set E} (hW : IsOpen W) {φ g : E → ℝ}
    (hφ : AnalyticOnNhd ℝ φ W) (hg : AnalyticOnNhd ℝ g W) {x₀ : E} (hx : x₀ ∈ W) (h0 : φ x₀ = 0)
    (hd : fderiv ℝ φ x₀ ≠ 0) (hz : ∀ x ∈ W, φ x = 0 → g x = 0) (hne : ∃ᶠ x in 𝓝 x₀, g x ≠ 0) :
    ∃ᶠ x₁ in 𝓝 x₀, φ x₁ = 0 ∧ ∀ᶠ x in 𝓝 x₁, g x = 0 → φ x = 0 := by
  obtain ⟨e, he⟩ : ∃ e, fderiv ℝ φ x₀ e ≠ 0 := by
    by_contra! h
    exact hd (ContinuousLinearMap.ext h)
  rw [Filter.frequently_iff]
  intro V hV
  have hder : ∀ᶠ x in 𝓝 x₀, fderiv ℝ φ x e ≠ 0 :=
    (locus_analyticAt_apply (hφ x₀ hx).fderiv e).continuousAt.eventually_ne he
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.1
    ((hW.eventually_mem hx).and ((show ∀ᶠ x in 𝓝 x₀, x ∈ V from hV).and hder))
  have hφc : ∀ x ∈ W, ∀ᶠ y in 𝓝 x, ContinuousAt φ y := fun x hx' =>
    (hW.eventually_mem hx').mono fun y hy => (hφ y hy).continuousAt
  have hφd : ∀ x ∈ W, HasFDerivAt φ (fderiv ℝ φ x) x := fun x hx' =>
    (hφ x hx').differentiableAt.hasFDerivAt
  by_cases hP : ∃ k, ∃ x ∈ Metric.ball x₀ r, φ x = 0 ∧ locusDeriv g e k x ≠ 0
  · classical
    obtain ⟨x₁, hx₁, hφ₁, hk⟩ := Nat.find_spec hP
    have hmin : ∀ j < Nat.find hP, ∀ x ∈ Metric.ball x₀ r, φ x = 0 → locusDeriv g e j x = 0 := by
      intro j hj x hx' hφx
      by_contra hne'
      exact Nat.find_min hP hj ⟨x, hx', hφx, hne'⟩
    set k := Nat.find hP
    obtain ⟨hW₁, hV₁, hd₁⟩ := hball x₁ hx₁
    refine ⟨x₁, hV₁, hφ₁, ?_⟩
    have hk' : ∀ᶠ x in 𝓝 x₁, locusDeriv g e k x ≠ 0 :=
      (locusDeriv_analyticOnNhd hg e k x₁ hW₁).continuousAt.eventually_ne hk
    obtain ⟨ρ, hρ, hball'⟩ := Metric.eventually_nhds_iff_ball.1
      ((Metric.isOpen_ball.eventually_mem hx₁).and hk')
    filter_upwards [locus_exists_zero_segment (hφc x₁ hW₁) hφ₁ (hφd x₁ hW₁) hd₁ hρ]
      with y ⟨x, s, hy, hφx, hseg⟩ hgy
    by_cases hs : s = 0
    · simpa [hy, hs] using hφx
    · exfalso
      have hxb : x ∈ Metric.ball x₁ ρ := by simpa using hseg 0 (by simp)
      obtain ⟨θ, hθ, hθ0⟩ := locusDeriv_rolle hg hs
        (fun θ hθ => (hball _ (hball' _ (hseg θ hθ)).1).1) (hy ▸ hgy) k
        fun j hj => hmin j hj x (hball' x hxb).1 hφx
      exact (hball' _ (hseg θ (Ioc_subset_Icc_self hθ))).2 hθ0
  · exfalso
    push Not at hP
    refine hne ?_
    filter_upwards [locus_exists_zero_segment (hφc x₀ hx) h0 (hφd x₀ hx) he hr]
      with y ⟨x, s, hy, hφx, hseg⟩
    have hxb : x ∈ Metric.ball x₀ r := by simpa using hseg 0 (by simp)
    rw [not_not, hy]
    exact locusDeriv_eq_zero_of_forall hW hg (fun θ hθ => (hball _ (hseg θ hθ)).1)
      fun k => hP k x hxb hφx

end Locus

end HardBallsBox
