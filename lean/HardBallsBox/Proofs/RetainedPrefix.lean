-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.VirtualSpace
public import HardBallsBox.Proofs.VirtualKernel
public import HardBallsBox.Proofs.PhysicalChart
public import HardBallsBox.Proofs.SingularChart
public import HardBallsBox.Proofs.EndpointLift
public import HardBallsBox.Proofs.ConstantRank

/-!
# The retained prefix

A shorter prefix of the word decides the exceptional set when the later directions are frozen, and
near a suitable point of the hypersurface the rank of `(V_h, N_h)` is constant. The frozen
directions are those of the given state. The length `h` is the least one for which the frozen test
describes the hypersurface: length zero is impossible because the conormal has a nonzero position
part, and by minimality the direction `h - 1` moves the zero set of the test function on the image
of the endpoint map.
-/

set_option linter.unusedSectionVars false

public section

namespace HardBallsBox

open Set Filter Topology Module
open scoped BigOperators

namespace Model

namespace Retain

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {n : ℕ}

/-- A function that vanishes along a curve has a vanishing derivative in the direction of the
curve. -/
theorem retain_deriv_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {φ : E → ℝ} {x : E}
    {γ : ℝ → E} {ξ : E} (hφ : DifferentiableAt ℝ φ x) (h0 : γ 0 = x) (hγ : HasDerivAt γ ξ 0)
    (hz : ∀ᶠ s in 𝓝 (0 : ℝ), φ (γ s) = 0) : fderiv ℝ φ x ξ = 0 := by
  subst h0
  have h1 : HasDerivAt (φ ∘ γ) (fderiv ℝ φ (γ 0) ξ) 0 := hφ.hasFDerivAt.comp_hasDerivAt 0 hγ
  have h2 : HasDerivAt (φ ∘ γ) 0 0 :=
    (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hz
  exact h1.unique h2

/-- The linear map that replaces the direction `j` of a virtual point. -/
noncomputable def retainReplace (j : Fin n) :
    VPoint ι ν n × EuclideanSpace ℝ (Fin ν) →L[ℝ] VPoint ι ν n :=
  ((ContinuousLinearMap.fst ℝ (Conf ι ν) (Fin n → EuclideanSpace ℝ (Fin ν))).comp
    (ContinuousLinearMap.fst ℝ (VPoint ι ν n) (EuclideanSpace ℝ (Fin ν)))).prod
    (ContinuousLinearMap.pi fun i => if i = j then
      ContinuousLinearMap.snd ℝ (VPoint ι ν n) (EuclideanSpace ℝ (Fin ν)) else
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => EuclideanSpace ℝ (Fin ν)) i).comp
        ((ContinuousLinearMap.snd ℝ (Conf ι ν) (Fin n → EuclideanSpace ℝ (Fin ν))).comp
          (ContinuousLinearMap.fst ℝ (VPoint ι ν n) (EuclideanSpace ℝ (Fin ν)))))

theorem retainReplace_fst (j : Fin n) (z : VPoint ι ν n) (b : EuclideanSpace ℝ (Fin ν)) :
    (retainReplace j (z, b)).1 = z.1 := by
  simp [retainReplace]

theorem retainReplace_same (j : Fin n) (z : VPoint ι ν n) (b : EuclideanSpace ℝ (Fin ν)) :
    (retainReplace j (z, b)).2 j = b := by
  simp [retainReplace]

theorem retainReplace_ne {i j : Fin n} (hij : i ≠ j) (z : VPoint ι ν n)
    (b : EuclideanSpace ℝ (Fin ν)) : (retainReplace j (z, b)).2 i = z.2 i := by
  simp [retainReplace, hij]

theorem retainReplace_self (j : Fin n) (z : VPoint ι ν n) : retainReplace j (z, z.2 j) = z := by
  refine Prod.ext (by simp only [retainReplace_fst]) (funext fun i => ?_)
  by_cases hij : i = j
  · subst hij; exact retainReplace_same _ _ _
  · exact retainReplace_ne hij _ _

theorem retainReplace_replace (j : Fin n) (z : VPoint ι ν n) (b : EuclideanSpace ℝ (Fin ν)) :
    retainReplace j (retainReplace j (z, b), z.2 j) = z := by
  refine Prod.ext (by simp only [retainReplace_fst]) (funext fun i => ?_)
  by_cases hij : i = j
  · subst hij; exact retainReplace_same _ _ _
  · rw [retainReplace_ne hij, retainReplace_ne hij]

section Virtual

variable (es : Fin n → M.Symbol)

/-- The frames, velocities and neutral spaces up to the hit `k` depend only on the first `k`
directions. -/
theorem retain_prefix_congr {z z' : VPoint ι ν n} {k : ℕ} (h0 : z.1 = z'.1)
    (hs : ∀ i : Fin n, (i : ℕ) < k → z.2 i = z'.2 i) :
    vvel es z k = vvel es z' k ∧ vneutralEnd es z k = vneutralEnd es z' k := by
  have hf : ∀ j ≤ k, vframe es z.2 j = vframe es z'.2 j := by
    intro j
    induction j with
    | zero => intro _; rfl
    | succ j ih =>
      intro hj
      by_cases hjn : j < n
      · simp only [vframe, hjn, dite_true, ih (by omega), hs ⟨j, hjn⟩ (by simp; omega)]
      · simp only [vframe, hjn, dite_false, ih (by omega)]
  have hv : ∀ j ≤ k, vvel es z j = vvel es z' j := fun j hj => by
    simp only [vvel, hf j hj, h0]
  have hN : vneutral es z k = vneutral es z' k := by
    unfold vneutral
    congr 1
    refine iInf_congr fun i => iInf_congr fun hi => ?_
    rw [hf i hi.le, hv i hi.le]
  exact ⟨hv k le_rfl, by unfold vneutralEnd; rw [hN, hf k le_rfl]⟩

/-- Two virtual points with the same `(V_h, N_h)` give the same dimension after the later directions
are frozen. -/
theorem retain_splice_congr {z z' : VPoint ι ν n} {h m : ℕ} (hhm : h ≤ m)
    {ω₀ : Fin n → EuclideanSpace ℝ (Fin ν)} (hω : ∀ i, ω₀ i ≠ 0)
    (hz : ∀ i : Fin n, (i : ℕ) < h → z.2 i ≠ 0) (hz' : ∀ i : Fin n, (i : ℕ) < h → z'.2 i ≠ 0)
    (hv : vvel es z h = vvel es z' h) (hN : vneutralEnd es z h = vneutralEnd es z' h) :
    finrank ℝ (vneutral es (vsplice h ω₀ z) (m + 1)) =
      finrank ℝ (vneutral es (vsplice h ω₀ z') (m + 1)) := by
  have key : ∀ y : VPoint ι ν n, vvel es (vsplice h ω₀ y) h = vvel es y h ∧
      vneutralEnd es (vsplice h ω₀ y) h = vneutralEnd es y h := fun y =>
    retain_prefix_congr es rfl fun i hi => by simp [vsplice, hi]
  have hne : ∀ y : VPoint ι ν n, (∀ i : Fin n, (i : ℕ) < h → y.2 i ≠ 0) →
      ∀ i : Fin n, (i : ℕ) < m + 1 → (vsplice h ω₀ y).2 i ≠ 0 := by
    intro y hy i _
    by_cases hi : (i : ℕ) < h
    · simpa [vsplice, hi] using hy i hi
    · simpa [vsplice, hi] using hω i
  have h1 := (suffix_congr es (z := vsplice h ω₀ z) (z' := vsplice h ω₀ z') (k := h)
    (by rw [(key z).1, (key z').1, hv]) (by rw [(key z).2, (key z').2, hN])
    (fun i hi => by simp [vsplice, Nat.not_lt.2 hi]) (m + 1) (by omega)).2
  rw [← finrank_vneutralEnd es (hne z hz), ← finrank_vneutralEnd es (hne z' hz'), h1]

/-- The condition that all hits are transverse is open. -/
theorem retain_good_eventually {z : VPoint ι ν n} {k : ℕ} (h : VGood es z k) :
    ∀ᶠ z' in 𝓝 z, VGood es z' k := by
  refine eventually_all.2 fun i => ?_
  by_cases hi : (i : ℕ) < k
  · have h1 : ContinuousAt (fun z' : VPoint ι ν n => z'.2 i) z := by fun_prop
    have h2 : ContinuousAt (fun z' : VPoint ι ν n => vvel es z' i) z :=
      (contDiffAt_vvel es (N := 0) fun r hr => (h r (hr.trans hi)).1).continuousAt
    have h3 : ContinuousAt (fun z' : VPoint ι ν n => (es i).relVel (vvel es z' i)) z :=
      (LinearMap.continuous_of_finiteDimensional (es i).relVel).continuousAt.comp h2
    filter_upwards [h1.eventually_ne (h i hi).1, (h1.inner h3).eventually_ne (h i hi).2]
      with z' a b _ using ⟨a, b⟩
  · exact Eventually.of_forall fun z' hi' => absurd hi' hi

/-- The endpoint map is smooth. -/
theorem retain_contDiffAt_vend {N : WithTop ℕ∞} {z : VPoint ι ν n} {k : ℕ} (h : VGood es z k) :
    ContDiffAt ℝ N (fun z : VPoint ι ν n => vend es z k) z :=
  contDiffAt_fst.prodMk (contDiffAt_vvel es fun i hi => (h i hi).1)

end Virtual

section Physical

variable (cs : Fin n → M.Contact)

/-- The frozen test of length `h` describes the hypersurface `φ = 0` near `x₁`. -/
def RetainTest (φ : Conf ι ν × Conf ι ν → ℝ) (d m h : ℕ) (x₁ : Conf ι ν × Conf ι ν) : Prop :=
  ∀ᶠ y in 𝓝 x₁, (φ y = 0 ↔ d < finrank ℝ (vneutral (fun i => (cs i).e)
    (vsplice h (pmap cs x₁).2 (pmap cs y)) (m + 1)))

theorem retain_test_top {φ : Conf ι ν × Conf ι ν → ℝ} {d m : ℕ} {x₁ : Conf ι ν × Conf ι ν}
    (hexact : ∀ᶠ x in 𝓝 x₁,
      (φ x = 0 ↔ d < finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) (m + 1)))) :
    RetainTest cs φ d m m x₁ := by
  filter_upwards [hexact] with x hx
  rw [hx, (vneutral_congr (fun i => (cs i).e) (z := vsplice m (pmap cs x₁).2 (pmap cs x))
    (z' := pmap cs x) (k := m + 1) rfl fun i hi => by simp [vsplice, Nat.lt_of_succ_lt_succ hi]).1]

theorem retain_test_zero {φ : Conf ι ν × Conf ι ν → ℝ} {d m : ℕ} {x₁ : Conf ι ν × Conf ι ν}
    (hφ : DifferentiableAt ℝ φ x₁) (h0 : φ x₁ = 0) {σ : ℝ} {α : Conf ι ν} (hα : α ≠ 0)
    (hD : ∀ ξ, fderiv ℝ φ x₁ ξ = M.massInner α (ξ.1 - σ • ξ.2)) :
    ¬ RetainTest cs φ d m 0 x₁ := by
  intro ht
  have hγ : HasDerivAt (fun s : ℝ => ((x₁.1 + s • α, x₁.2) : Conf ι ν × Conf ι ν)) (α, 0) 0 := by
    have h1 : HasDerivAt (fun s : ℝ => x₁.1 + s • α) α 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const α).const_add x₁.1
    exact h1.prodMk (hasDerivAt_const _ _)
  have hγ0 : (fun s : ℝ => ((x₁.1 + s • α, x₁.2) : Conf ι ν × Conf ι ν)) 0 = x₁ := by simp
  have ht0 := (ht.self_of_nhds).1 h0
  have hc : Tendsto (fun s : ℝ => ((x₁.1 + s • α, x₁.2) : Conf ι ν × Conf ι ν)) (𝓝 0) (𝓝 x₁) := by
    have := hγ.continuousAt.tendsto
    rwa [zero_smul, add_zero] at this
  have h2 := retain_deriv_zero hφ hγ0 hγ (by
    filter_upwards [hc.eventually ht] with s hs
    exact hs.2 ht0)
  rw [hD] at h2
  exact hα (mInner_self_eq_zero.1 (by simpa using h2))

/-- The data of a smooth choice `σ` of states with given endpoint pairs `E_h`, near `x₁`. -/
structure RetainLift (x₁ : Conf ι ν × Conf ι ν) (h : ℕ)
    (σ : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν) : Prop where
  smooth_pmap : ContDiffAt ℝ 2 (pmap cs) x₁
  good : ∀ᶠ z in 𝓝 (pmap cs x₁), VGood (fun i => (cs i).e) z h
  dim : ∀ᶠ z in 𝓝 (pmap cs x₁), finrank ℝ (vneutral (fun i => (cs i).e) z h) =
    finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₁) h)
  rank : ∀ᶠ z in 𝓝 (pmap cs x₁),
    finrank ℝ (LinearMap.range (fderiv ℝ
      (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z h) z).toLinearMap) =
    finrank ℝ (LinearMap.range (fderiv ℝ
      (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z h) (pmap cs x₁)).toLinearMap)
  phys : ∀ᶠ x in 𝓝 x₁,
    finrank ℝ (LinearMap.range (fderiv ℝ
      (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x).toLinearMap) =
    finrank ℝ (LinearMap.range (fderiv ℝ
      (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x₁).toLinearMap)
  smooth : ContDiffAt ℝ 2 σ (vend (fun i => (cs i).e) (pmap cs x₁) h)
  base : σ (vend (fun i => (cs i).e) (pmap cs x₁) h) = x₁
  lift : ∀ᶠ z in 𝓝 (pmap cs x₁),
    vend (fun i => (cs i).e) (pmap cs (σ (vend (fun i => (cs i).e) z h))) h =
      vend (fun i => (cs i).e) z h ∧
    vneutralEnd (fun i => (cs i).e) (pmap cs (σ (vend (fun i => (cs i).e) z h))) h =
      vneutralEnd (fun i => (cs i).e) z h ∧
    LinearMap.range (fderiv ℝ (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z h)
      (pmap cs (σ (vend (fun i => (cs i).e) z h)))).toLinearMap =
    LinearMap.range (fderiv ℝ
      (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z h) z).toLinearMap

/-- The composition of the endpoint map with the choice `σ` tends to the state `x₁`. -/
theorem retain_return {x₁ : Conf ι ν × Conf ι ν} {h : ℕ}
    {σ : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν}
    (hgood : VGood (fun i => (cs i).e) (pmap cs x₁) h)
    (hσ : ContDiffAt ℝ 2 σ (vend (fun i => (cs i).e) (pmap cs x₁) h))
    (hσ0 : σ (vend (fun i => (cs i).e) (pmap cs x₁) h) = x₁) :
    ContDiffAt ℝ 2 (fun z => σ (vend (fun i => (cs i).e) z h)) (pmap cs x₁) ∧
    Tendsto (fun z => σ (vend (fun i => (cs i).e) z h)) (𝓝 (pmap cs x₁)) (𝓝 x₁) := by
  have h1 : ContDiffAt ℝ 2 (fun z => σ (vend (fun i => (cs i).e) z h)) (pmap cs x₁) :=
    hσ.comp (pmap cs x₁) (retain_contDiffAt_vend _ hgood)
  have h2 := h1.continuousAt.tendsto
  rw [hσ0] at h2
  exact ⟨h1, h2⟩

theorem exists_retainLift {x₁ : Conf ι ν × Conf ι ν} (hx₁ : FollowsWord cs x₁) {m : ℕ} (hm : m < n)
    (hd : ∀ᶠ x in 𝓝 x₁, ∀ k ≤ m, finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) k) =
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₁) k)) {h : ℕ} (hh : h ≤ m) :
    ∃ σ, RetainLift cs x₁ h σ := by
  have hp : ContDiffAt ℝ 2 (pmap cs) x₁ := (pmap_props cs hx₁).1.contDiffAt
  have hgood : VGood (fun i => (cs i).e) (pmap cs x₁) h := fun i _ => (pmap_props cs hx₁).2.1 i i.2
  have hg := retain_good_eventually _ hgood
  have hdim := (exists_endpoint_lift cs hx₁ hm.le hd h hh).1
  have hrank : ∀ᶠ z in 𝓝 (pmap cs x₁),
      finrank ℝ (LinearMap.range (fderiv ℝ
        (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z h) z).toLinearMap) =
      finrank ℝ (LinearMap.range (fderiv ℝ
        (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z h) (pmap cs x₁)).toLinearMap) := by
    filter_upwards [hg, hdim] with z h1 h2
    have h3 := finrank_range_vend _ h1
    have h4 := finrank_range_vend _ hgood
    omega
  have hphys : ∀ᶠ x in 𝓝 x₁,
      finrank ℝ (LinearMap.range (fderiv ℝ
        (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x).toLinearMap) =
      finrank ℝ (LinearMap.range (fderiv ℝ
        (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x₁).toLinearMap) := by
    filter_upwards [hp.continuousAt.tendsto.eventually hrank,
      (isOpen_followsWord cs).mem_nhds hx₁] with x h1 h2
    rw [range_vend_pmap cs h2 (by omega), range_vend_pmap cs hx₁ (by omega), h1]
  obtain ⟨σ, hσ, hσ0, hσz⟩ := exists_local_lift (n := 2) two_ne_zero (π := pmap cs)
    (f := fun z : VPoint ι ν n => vend (fun i => (cs i).e) z h) (x₀ := x₁) hp
    (retain_contDiffAt_vend _ hgood) hrank
    (by rw [← range_vend_pmap cs hx₁ (show h ≤ n by omega)]; rfl)
  have ht := (retain_return cs hgood hσ hσ0).2
  refine ⟨σ, hp, hg, hdim, hrank, hphys, hσ, hσ0, ?_⟩
  filter_upwards [hσz, hg, (hp.continuousAt.tendsto.comp ht).eventually hg] with z h1 h2 h3
  exact ⟨h1.1, vneutralEnd_eq_of_range _ h3 h2 h1.2, h1.2⟩

variable {cs} {x₁ : Conf ι ν × Conf ι ν} {h m d : ℕ}
  {σ : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν} {φ : Conf ι ν × Conf ι ν → ℝ}

theorem RetainLift.tendsto (H : RetainLift cs x₁ h σ) :
    Tendsto (fun z => σ (vend (fun i => (cs i).e) z h)) (𝓝 (pmap cs x₁)) (𝓝 x₁) :=
  (retain_return cs H.good.self_of_nhds H.smooth H.base).2

theorem RetainLift.tendsto_pmap (H : RetainLift cs x₁ h σ) :
    Tendsto (fun z => pmap cs (σ (vend (fun i => (cs i).e) z h))) (𝓝 (pmap cs x₁))
      (𝓝 (pmap cs x₁)) :=
  H.smooth_pmap.continuousAt.tendsto.comp H.tendsto

/-- The function `F = φ ∘ σ ∘ E_h` on the virtual space is smooth. -/
theorem RetainLift.contDiffAt (H : RetainLift cs x₁ h σ) (hφ : ContDiffAt ℝ 2 φ x₁) :
    ContDiffAt ℝ 2 (fun z => φ (σ (vend (fun i => (cs i).e) z h))) (pmap cs x₁) := by
  have h1 := (retain_return cs H.good.self_of_nhds H.smooth H.base).1
  have h2 : ContDiffAt ℝ 2 φ (σ (vend (fun i => (cs i).e) (pmap cs x₁) h)) := by rwa [H.base]
  exact h2.comp (pmap cs x₁) h1

/-- The zeros of `F` are described by the frozen test. -/
theorem RetainLift.test (H : RetainLift cs x₁ h σ) (hh : h ≤ m) (hω : ∀ i, (pmap cs x₁).2 i ≠ 0)
    (ht : RetainTest cs φ d m h x₁) :
    ∀ᶠ z in 𝓝 (pmap cs x₁), (φ (σ (vend (fun i => (cs i).e) z h)) = 0 ↔
      d < finrank ℝ (vneutral (fun i => (cs i).e) (vsplice h (pmap cs x₁).2 z) (m + 1))) := by
  filter_upwards [H.tendsto.eventually ht, H.lift, H.good, H.tendsto_pmap.eventually H.good]
    with z h1 h2 h3 h4
  rw [h1, retain_splice_congr _ hh hω (fun i hi => (h4 i hi).1) (fun i hi => (h3 i hi).1)
    (congrArg Prod.snd h2.1) h2.2.1]

/-- The derivative of `F` does not vanish. -/
theorem RetainLift.fderiv_ne (H : RetainLift cs x₁ h σ) (hh : h ≤ m)
    (hω : ∀ i, (pmap cs x₁).2 i ≠ 0) (ht : RetainTest cs φ d m h x₁) (hφ : ContDiffAt ℝ 2 φ x₁)
    (h0 : φ x₁ = 0) (hdφ : fderiv ℝ φ x₁ ≠ 0) :
    fderiv ℝ (fun z => φ (σ (vend (fun i => (cs i).e) z h))) (pmap cs x₁) ≠ 0 := by
  intro hF
  refine hdφ (ContinuousLinearMap.ext fun ξ => ?_)
  have hφd : DifferentiableAt ℝ φ x₁ := hφ.differentiableAt two_ne_zero
  have hpd : DifferentiableAt ℝ (pmap cs) x₁ := H.smooth_pmap.differentiableAt two_ne_zero
  have hEc := retain_contDiffAt_vend (N := 2) (fun i => (cs i).e) H.good.self_of_nhds
  have hgc : ContDiffAt ℝ 2 (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x₁ :=
    hEc.comp x₁ H.smooth_pmap
  have hκc : ContDiffAt ℝ 2 (fun x => σ (vend (fun i => (cs i).e) (pmap cs x) h)) x₁ :=
    ContDiffAt.comp x₁ H.smooth hgc
  set κ : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν :=
    fun x => σ (vend (fun i => (cs i).e) (pmap cs x) h) with hκ
  have hκ0 : κ x₁ = x₁ := H.base
  have hκd : HasFDerivAt κ (fderiv ℝ κ x₁) x₁ := (hκc.differentiableAt two_ne_zero).hasFDerivAt
  -- the derivative of `φ ∘ κ` vanishes
  have h1 : ∀ η, fderiv ℝ φ x₁ (fderiv ℝ κ x₁ η) = 0 := by
    intro η
    have h2 : HasFDerivAt (fun x => φ (κ x)) (fderiv ℝ φ x₁ ∘L fderiv ℝ κ x₁) x₁ := by
      have h3 : HasFDerivAt φ (fderiv ℝ φ x₁) (κ x₁) := by rw [hκ0]; exact hφd.hasFDerivAt
      exact h3.comp x₁ hκd
    have h4 : HasFDerivAt (fun x => φ (κ x)) ((0 : VPoint ι ν n →L[ℝ] ℝ) ∘L
        fderiv ℝ (pmap cs) x₁) x₁ := by
      have h5 := ((H.contDiffAt hφ).differentiableAt two_ne_zero).hasFDerivAt
      rw [hF] at h5
      exact h5.comp x₁ hpd.hasFDerivAt
    have h6 := congrArg (fun T => T η) (h2.unique h4)
    simpa using h6
  -- `κ` preserves the endpoint map
  have h2 : fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x₁
      (fderiv ℝ κ x₁ ξ - ξ) = 0 := by
    have hgd := (hgc.differentiableAt two_ne_zero).hasFDerivAt
    have h3 : HasFDerivAt (fun x => vend (fun i => (cs i).e) (pmap cs (κ x)) h)
        (fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x₁ ∘L fderiv ℝ κ x₁) x₁ := by
      have h4 : HasFDerivAt (fun x => vend (fun i => (cs i).e) (pmap cs x) h)
          (fderiv ℝ (fun x => vend (fun i => (cs i).e) (pmap cs x) h) x₁) (κ x₁) := by
        rw [hκ0]; exact hgd
      exact h4.comp x₁ hκd
    have h5 : (fun x => vend (fun i => (cs i).e) (pmap cs (κ x)) h) =ᶠ[𝓝 x₁]
        fun x => vend (fun i => (cs i).e) (pmap cs x) h := by
      filter_upwards [H.smooth_pmap.continuousAt.tendsto.eventually H.lift] with x hx using hx.1
    have h6 := congrArg (fun T => T ξ) ((h3.congr_of_eventuallyEq h5.symm).unique hgd)
    rw [map_sub, sub_eq_zero]
    exact h6
  obtain ⟨γ, hγ0, hγ, hγs⟩ := exists_curve_in_fibre two_ne_zero hgc H.phys h2
  have hγt : Tendsto γ (𝓝 0) (𝓝 x₁) := by
    have := hγ.continuousAt.tendsto
    rwa [hγ0] at this
  have h3 := retain_deriv_zero hφd hγ0 hγ (by
    filter_upwards [hγs, hγt.eventually ht,
      (H.smooth_pmap.continuousAt.tendsto.comp hγt).eventually (H.test hh hω ht)] with s a1 a2 a3
    simp only [Function.comp_apply] at a3
    rw [a2, ← a3, a1, H.base, h0])
  rw [map_sub, h1, zero_sub, neg_eq_zero] at h3
  simpa using h3

/-- If the direction with index `k` does not move the zeros of `F`, then the frozen test of length
`k` describes the hypersurface. -/
theorem RetainLift.case_product {k : ℕ} (H : RetainLift cs x₁ (k + 1) σ) (hh : k + 1 ≤ m)
    (hω : ∀ i, (pmap cs x₁).2 i ≠ 0) (ht : RetainTest cs φ d m (k + 1) x₁)
    (hφ : ContDiffAt ℝ 2 φ x₁) (h0 : φ x₁ = 0) (hdφ : fderiv ℝ φ x₁ ≠ 0) {j : Fin n}
    (hj : (j : ℕ) = k)
    (hz : ∀ᶠ z in 𝓝 (pmap cs x₁), φ (σ (vend (fun i => (cs i).e) z (k + 1))) = 0 →
      ∀ b, fderiv ℝ (fun z => φ (σ (vend (fun i => (cs i).e) z (k + 1)))) z
        (retainReplace j (0, b)) = 0) :
    RetainTest cs φ d m k x₁ := by
  have hFc := H.contDiffAt hφ
  have hFd := H.fderiv_ne hh hω ht hφ h0 hdφ
  have hFt := H.test hh hω ht
  set F : VPoint ι ν n → ℝ := fun z => φ (σ (vend (fun i => (cs i).e) z (k + 1))) with hF
  set z₀ := pmap cs x₁ with hz₀
  have hs : retainReplace j (z₀, z₀.2 j) = z₀ := retainReplace_self j z₀
  have hFc' : ContDiffAt ℝ 2 F (retainReplace j (z₀, z₀.2 j)) := by rwa [hs]
  have hUc : ContDiff ℝ 2 (retainReplace (ι := ι) (ν := ν) j) :=
    ContinuousLinearMap.contDiff (retainReplace (ι := ι) (ν := ν) j)
  have hUt : Tendsto (retainReplace j) (𝓝 (z₀, z₀.2 j)) (𝓝 z₀) := by
    have := (retainReplace (ι := ι) (ν := ν) j).continuous.tendsto (z₀, z₀.2 j)
    rwa [hs] at this
  have hchain : ∀ᶠ p in 𝓝 (z₀, z₀.2 j), ∀ q, fderiv ℝ (F ∘ retainReplace j) p q =
      fderiv ℝ F (retainReplace j p) (retainReplace j q) := by
    filter_upwards [hUt.eventually (hFc.eventually (by simp))] with p hp q
    have h1 := (hp.differentiableAt two_ne_zero).hasFDerivAt.comp p
      (retainReplace j).hasFDerivAt
    rw [h1.fderiv]; rfl
  obtain ⟨O, hO, hOp⟩ := zero_locus_product (f := F ∘ retainReplace j) (z₀ := (z₀, z₀.2 j))
    (hFc'.comp _ hUc.contDiffAt)
    (by simp only [Function.comp_apply, hs, hF]; rw [H.base, h0])
    (by
      intro h1
      refine hFd (ContinuousLinearMap.ext fun ζ => ?_)
      have h2 := hchain.self_of_nhds (ζ, ζ.2 j)
      rw [h1, hs, retainReplace_self] at h2
      simpa using h2.symm)
    (by
      filter_upwards [hchain, hUt.eventually hz] with p h1 h2 h3 b
      rw [h1]
      exact h2 h3 b)
  have hpt : Tendsto (pmap cs) (𝓝 x₁) (𝓝 z₀) := H.smooth_pmap.continuousAt.tendsto
  have hc1 : Tendsto (fun y => (pmap cs y, (pmap cs y).2 j)) (𝓝 x₁) (𝓝 (z₀, z₀.2 j)) :=
    hpt.prodMk_nhds (((continuous_apply j).comp continuous_snd).tendsto z₀ |>.comp hpt)
  have hc2 : Tendsto (fun y => (pmap cs y, z₀.2 j)) (𝓝 x₁) (𝓝 (z₀, z₀.2 j)) :=
    hpt.prodMk_nhds tendsto_const_nhds
  unfold RetainTest
  filter_upwards [ht, hpt.eventually hFt, hc1.eventually hO, hc2.eventually hO,
    (hUt.comp hc2).eventually hFt] with y h1 h2 h3 h4 h5
  have h6 := hOp _ _ _ h3 h4
  simp only [Function.comp_apply] at h6 h5
  rw [retainReplace_self] at h6
  rw [h1, ← h2]
  refine h6.trans (h5.trans ?_)
  have h7 : vsplice (k + 1) z₀.2 (retainReplace j (pmap cs y, z₀.2 j)) =
      vsplice k z₀.2 (pmap cs y) := by
    refine Prod.ext (by simp only [vsplice, retainReplace_fst]) (funext fun i => ?_)
    simp only [vsplice]
    by_cases hi : i = j
    · subst hi
      rw [retainReplace_same, ite_eq_left (by omega), ite_eq_right (by omega)]
    · have hi' : (i : ℕ) ≠ k := fun h => hi (Fin.ext (h.trans hj.symm))
      rw [retainReplace_ne hi]
      by_cases hik : (i : ℕ) < k
      · rw [ite_eq_left (by omega), ite_eq_left hik]
      · rw [ite_eq_right (by omega), ite_eq_right hik]
  exact iff_of_eq (congrArg (fun z : VPoint ι ν n =>
    d < finrank ℝ (vneutral (fun i => (cs i).e) z (m + 1))) h7)

/-- The rank of `(V_h, N_h)` is a function of the endpoint pair. -/
theorem RetainLift.exists_rank (H : RetainLift cs x₁ h σ) :
    ∃ r : Conf ι ν × Conf ι ν → ℕ, ∀ᶠ w in 𝓝 (pmap cs x₁),
      finrank ℝ (LinearMap.range (fderiv ℝ
        (fun z : VPoint ι ν n => vpair (fun i => (cs i).e) z h) w).toLinearMap) =
      r (vend (fun i => (cs i).e) w h) := by
  set z₀ := pmap cs x₁ with hz₀
  set E : VPoint ι ν n → Conf ι ν × Conf ι ν := fun z => vend (fun i => (cs i).e) z h with hE
  set Ψ : VPoint ι ν n → Conf ι ν × (Conf ι ν →L[ℝ] Conf ι ν) :=
    fun z => vpair (fun i => (cs i).e) z h with hΨ
  refine ⟨fun y => finrank ℝ ((LinearMap.range (fderiv ℝ E (pmap cs (σ y))).toLinearMap).map
    (fderiv ℝ (fun y => Ψ (pmap cs (σ y))) y).toLinearMap), ?_⟩
  have hEc : ContDiffAt ℝ 2 E z₀ := retain_contDiffAt_vend _ H.good.self_of_nhds
  have hΨc : ContDiffAt ℝ 2 Ψ z₀ := contDiffAt_vpair _ H.good.self_of_nhds H.dim
  have hpc : ContDiffAt ℝ 2 (fun y => pmap cs (σ y)) (E z₀) := by
    have h1 : ContDiffAt ℝ 2 (pmap cs) (σ (E z₀)) := by
      rw [show σ (E z₀) = x₁ from H.base]; exact H.smooth_pmap
    exact h1.comp (E z₀) H.smooth
  have hcc : ContDiffAt ℝ 2 (fun y => Ψ (pmap cs (σ y))) (E z₀) := by
    have h1 : ContDiffAt ℝ 2 Ψ (pmap cs (σ (E z₀))) := by
      rw [show σ (E z₀) = x₁ from H.base]; exact hΨc
    exact ContDiffAt.comp (E z₀) h1 hpc
  have heq : ∀ᶠ w in 𝓝 z₀, Ψ (pmap cs (σ (E w))) = Ψ w := by
    filter_upwards [H.lift] with w hw
    simp only [hΨ, vpair]
    rw [show vvel _ (pmap cs (σ (E w))) h = _ from congrArg Prod.snd hw.1,
      show vneutralEnd _ (pmap cs (σ (E w))) h = _ from hw.2.1]
    rfl
  filter_upwards [heq.eventually_nhds, hEc.eventually (by simp),
    hEc.continuousAt.tendsto.eventually (hcc.eventually (by simp)), H.lift] with w h1 h2 h3 h4
  have h5 : HasFDerivAt (fun w => Ψ (pmap cs (σ (E w))))
      (fderiv ℝ (fun y => Ψ (pmap cs (σ y))) (E w) ∘L fderiv ℝ E w) w :=
    (h3.differentiableAt two_ne_zero).hasFDerivAt.comp w
      (h2.differentiableAt two_ne_zero).hasFDerivAt
  have h6 : fderiv ℝ Ψ w = fderiv ℝ (fun y => Ψ (pmap cs (σ y))) (E w) ∘L fderiv ℝ E w := by
    rw [← h5.fderiv]
    exact (Filter.EventuallyEq.fderiv_eq h1).symm
  have h7 : LinearMap.range (fderiv ℝ E (pmap cs (σ (E w)))).toLinearMap =
    LinearMap.range (fderiv ℝ E w).toLinearMap := h4.2.2
  change finrank ℝ (LinearMap.range (fderiv ℝ Ψ w).toLinearMap) =
    finrank ℝ ((LinearMap.range (fderiv ℝ E (pmap cs (σ (E w)))).toLinearMap).map
      (fderiv ℝ (fun y => Ψ (pmap cs (σ y))) (E w)).toLinearMap)
  rw [h7, h6, ← LinearMap.range_comp]
  rfl

/-- If the direction with index `k` moves the zeros of `F` at points arbitrarily near, then the
hypersurface contains points arbitrarily near where the rank of `(V_h, N_h)`, `h = k + 1`, is
locally constant. -/
theorem RetainLift.case_transverse {k : ℕ} (H : RetainLift cs x₁ (k + 1) σ)
    (ht : RetainTest cs φ d m (k + 1) x₁) (hφ : ContDiffAt ℝ 2 φ x₁) {j : Fin n} (hj : (j : ℕ) = k)
    (hz : ∃ᶠ z in 𝓝 (pmap cs x₁), φ (σ (vend (fun i => (cs i).e) z (k + 1))) = 0 ∧
      ∃ b, fderiv ℝ (fun z => φ (σ (vend (fun i => (cs i).e) z (k + 1)))) z
        (retainReplace j (0, b)) ≠ 0) {O : Set (Conf ι ν × Conf ι ν)} (hO : O ∈ 𝓝 x₁) :
    ∃ x₂ ∈ O, φ x₂ = 0 ∧
      (∀ᶠ x in 𝓝 x₂, (φ x = 0 ↔ d < finrank ℝ (vneutral (fun i => (cs i).e)
        (vsplice (k + 1) (pmap cs x₁).2 (pmap cs x)) (m + 1)))) ∧
      ∀ᶠ z in 𝓝 (pmap cs x₂),
        finrank ℝ (LinearMap.range (fderiv ℝ
          (fun z : VPoint ι ν n => vpair (fun i => (cs i).e) z (k + 1)) z).toLinearMap) =
        finrank ℝ (LinearMap.range (fderiv ℝ
          (fun z : VPoint ι ν n => vpair (fun i => (cs i).e) z (k + 1))
          (pmap cs x₂)).toLinearMap) := by
  obtain ⟨r, hr⟩ := H.exists_rank
  have hFc := H.contDiffAt hφ
  have hT := H.tendsto
  have hTp := H.tendsto_pmap
  have hEc : ContDiffAt ℝ 1 (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z (k + 1))
    (pmap cs x₁) := retain_contDiffAt_vend _ H.good.self_of_nhds
  have hΨc : ContDiffAt ℝ 1 (fun z : VPoint ι ν n => vpair (fun i => (cs i).e) z (k + 1))
    (pmap cs x₁) := contDiffAt_vpair _ H.good.self_of_nhds H.dim
  obtain ⟨O₁, hO₁, hsame⟩ := exists_same_values hEc H.rank
  set F : VPoint ι ν n → ℝ := fun z => φ (σ (vend (fun i => (cs i).e) z (k + 1))) with hF
  set E : VPoint ι ν n → Conf ι ν × Conf ι ν := fun z => vend (fun i => (cs i).e) z (k + 1) with hE
  set R : VPoint ι ν n → ℕ := fun w => finrank ℝ (LinearMap.range (fderiv ℝ
    (fun z : VPoint ι ν n => vpair (fun i => (cs i).e) z (k + 1)) w).toLinearMap) with hR
  -- an open set where all the local statements hold
  have hdim : ∀ᶠ z in 𝓝 (pmap cs x₁), ∀ᶠ z' in 𝓝 z,
      finrank ℝ (vneutral (fun i => (cs i).e) z' (k + 1)) =
        finrank ℝ (vneutral (fun i => (cs i).e) z (k + 1)) := by
    filter_upwards [H.dim.eventually_nhds, H.dim] with z h1 h2
    filter_upwards [h1] with z' h3
    rw [h3, h2]
  obtain ⟨W, hWp, hWo, hW₀⟩ := eventually_nhds_iff.1 ((H.good.and hdim).and
    (((hΨc.eventually (by simp)).and ((hFc.of_le one_le_two).eventually (by simp))).and
    (((hT.eventually hO).and (hT.eventually ht.eventually_nhds)).and
    (((hr.eventually_nhds).and (hTp.eventually hr.eventually_nhds)).and
    ((H.lift.and (hO₁ : ∀ᶠ z in 𝓝 (pmap cs x₁), z ∈ O₁)).and (hTp.eventually hO₁))))))
  obtain ⟨z, ⟨hz0, b, hb⟩, hzW⟩ := (hz.and_eventually (hWo.mem_nhds hW₀)).exists
  -- points of the zero set over an open set of the other coordinates
  have hs : retainReplace j (z, z.2 j) = z := retainReplace_self j z
  have hUc : ContDiff ℝ 1 (retainReplace (ι := ι) (ν := ν) j) :=
    ContinuousLinearMap.contDiff (retainReplace (ι := ι) (ν := ν) j)
  have hFz : ContDiffAt ℝ 1 F (retainReplace j (z, z.2 j)) := by
    rw [hs]; exact (hWp z hzW).2.1.2
  have hopen := zero_locus_open (f := F ∘ retainReplace j) (a₀ := z) (b₀ := z.2 j) (b := b)
    (hFz.comp _ hUc.contDiffAt)
    (by simp only [Function.comp_apply, hs]; exact hz0)
    (by
      have h1 := (hFz.differentiableAt one_ne_zero).hasFDerivAt.comp (z, z.2 j)
        (retainReplace j).hasFDerivAt
      rw [h1.fderiv, hs]
      exact hb) (retainReplace j ⁻¹' W)
    ((hWo.preimage (retainReplace j).continuous).mem_nhds (by simpa only [mem_preimage, hs]))
  obtain ⟨A, hAp, hAo, hzA⟩ := eventually_nhds_iff.1 (hopen.and (hWo.mem_nhds hzW))
  obtain ⟨z₁, hz₁A, hz₁r⟩ := exists_constant_rank_point
    (f := fun z : VPoint ι ν n => vpair (fun i => (cs i).e) z (k + 1)) hAo ⟨z, hzA⟩
    (fun a ha => (hWp a (hAp a ha).2).2.1.1.contDiffWithinAt)
  obtain ⟨⟨b', hb'W, hb'0⟩, hz₁W⟩ := hAp z₁ hz₁A
  set z₂ := retainReplace j (z₁, b') with hz₂
  have hz₂W : z₂ ∈ W := hb'W
  have hz₂0 : F z₂ = 0 := hb'0
  -- the rank is locally constant near `z₂`
  have hrank₂ : ∀ᶠ w in 𝓝 z₂, R w = R z₁ := by
    have hc : Tendsto (fun w => retainReplace j (w, z₁.2 j)) (𝓝 z₂) (𝓝 z₁) := by
      have h1 : Continuous fun w : VPoint ι ν n => retainReplace j (w, z₁.2 j) :=
        (retainReplace j).continuous.comp (Continuous.prodMk_left _)
      have h2 := h1.tendsto z₂
      rwa [hz₂, retainReplace_replace] at h2
    filter_upwards [hc.eventually hz₁r, hc.eventually (hWo.mem_nhds hz₁W), hWo.mem_nhds hz₂W]
      with w h1 h2 h3
    refine Eq.trans ?_ h1
    exact finrank_range_vpair_congr _ (hWp w h3).1.1 (hWp _ h2).1.1 (hWp w h3).1.2 (hWp _ h2).1.2
      (retainReplace_fst _ _ _).symm fun i hi =>
        (retainReplace_ne (fun h => hi (by rw [h, hj])) _ _).symm
  obtain ⟨-, -, ⟨hx₂O, hx₂t⟩, ⟨hr₂, hr₂'⟩, ⟨hl, hO₂⟩, hO₂'⟩ := hWp z₂ hz₂W
  refine ⟨σ (E z₂), hx₂O, hz₂0, hx₂t, ?_⟩
  have hfin : ∀ᶠ w in 𝓝 (pmap cs (σ (E z₂))), R w = R z₁ := by
    filter_upwards [hsame z₂ hO₂ _ hO₂' hl.1.symm _ (hrank₂.and hr₂), hr₂'] with w h1 h2
    obtain ⟨w', ⟨h3, h4⟩, h5⟩ := h1
    rw [← h3]
    exact h2.trans ((congrArg r h5).symm.trans h4.symm)
  filter_upwards [hfin] with w hw
  exact hw.trans hfin.self_of_nhds.symm

end Physical

variable (cs : Fin n → M.Contact)

/-- Lemmas 6.7 and 6.8: a shorter prefix, of length `h ≥ 1`, decides the test when the later
directions are frozen, and near the chosen point the rank of `(V_h, N_h)` is constant. -/
theorem exists_retained_prefix {x₁ : Conf ι ν × Conf ι ν} (hx₁ : FollowsWord cs x₁) {m : ℕ}
    (hm : m < n) {φ : Conf ι ν × Conf ι ν → ℝ} (hφ : AnalyticAt ℝ φ x₁) (h0 : φ x₁ = 0)
    (hconormal : ∀ᶠ x in 𝓝 x₁, φ x = 0 → ∃ (σ : ℝ) (α : Conf ι ν), α ≠ 0 ∧
      ∀ ξ, fderiv ℝ φ x ξ = M.massInner α (ξ.1 - σ • ξ.2))
    (hd : ∀ᶠ x in 𝓝 x₁, ∀ k ≤ m, finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) k) =
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₁) k))
    {d : ℕ} (hexact : ∀ᶠ x in 𝓝 x₁,
      (φ x = 0 ↔ d < finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) (m + 1)))) :
    ∃ h, 1 ≤ h ∧ h ≤ m ∧ ∃ ω₀ : Fin n → EuclideanSpace ℝ (Fin ν), ∀ O ∈ 𝓝 x₁, ∃ x₂ ∈ O, φ x₂ = 0 ∧
      (∀ᶠ x in 𝓝 x₂, (φ x = 0 ↔
        d < finrank ℝ (vneutral (fun i => (cs i).e) (vsplice h ω₀ (pmap cs x)) (m + 1)))) ∧
      ∀ᶠ z in 𝓝 (pmap cs x₂),
        finrank ℝ (LinearMap.range (fderiv ℝ
          (fun z : VPoint ι ν n => vpair (fun i => (cs i).e) z h) z).toLinearMap) =
        finrank ℝ (LinearMap.range (fderiv ℝ
          (fun z : VPoint ι ν n => vpair (fun i => (cs i).e) z h) (pmap cs x₂)).toLinearMap) := by
  classical
  obtain ⟨s, α, hα, hD⟩ := hconormal.self_of_nhds h0
  have hφ2 : ContDiffAt ℝ 2 φ x₁ := hφ.contDiffAt
  have hω : ∀ i, (pmap cs x₁).2 i ≠ 0 := fun i => ((pmap_props cs hx₁).2.1 i i.2).1
  have hdφ : fderiv ℝ φ x₁ ≠ 0 := by
    intro h1
    have h2 := hD (α, 0)
    rw [h1] at h2
    exact hα (mInner_self_eq_zero.1 (by simpa using h2.symm))
  have hex : ∃ h, RetainTest cs φ d m h x₁ := ⟨m, retain_test_top cs hexact⟩
  have hmin := fun h (hh : h < Nat.find hex) => Nat.find_min hex hh
  have ht := Nat.find_spec hex
  have hle : Nat.find hex ≤ m := Nat.find_min' hex (retain_test_top cs hexact)
  obtain ⟨k, hk⟩ : ∃ k, Nat.find hex = k + 1 := by
    refine Nat.exists_eq_succ_of_ne_zero fun h1 => ?_
    rw [h1] at ht
    exact retain_test_zero cs hφ.differentiableAt h0 hα hD ht
  rw [hk] at ht hle hmin
  refine ⟨k + 1, by omega, hle, (pmap cs x₁).2, fun O hO => ?_⟩
  obtain ⟨σ, H⟩ := exists_retainLift cs hx₁ hm hd hle
  refine H.case_transverse ht hφ2 (j := ⟨k, by omega⟩) rfl ?_ hO
  by_contra hno
  refine hmin k (Nat.lt_succ_self k) (H.case_product hle hω ht hφ2 h0 hdφ (j := ⟨k, by omega⟩) rfl ?_)
  rw [not_frequently] at hno
  filter_upwards [hno] with z hz hz0 b
  by_contra hb
  exact hz ⟨hz0, b, hb⟩

end Retain

alias exists_retained_prefix := Retain.exists_retained_prefix

end Model

end HardBallsBox
