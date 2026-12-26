-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.VirtualSpace
public import HardBallsBox.Proofs.VirtualKernel
public import HardBallsBox.Proofs.PhysicalChart
public import HardBallsBox.Proofs.SingularChart
public import HardBallsBox.Proofs.ConstantRank

/-!
# Lifts of virtual endpoint pairs to physical states

Where the prefixes have constant neutral dimensions on the physical chart, they have the same
constant dimensions on the virtual space. The dimension of the neutral space after the next hit
depends only on the pair `(V_k, N_k)`, and near a given physical state every such pair of a virtual
point is attained by a physical state, by the constant rank theorem for the endpoint map.
-/

public section

namespace HardBallsBox

open Set Filter Topology Module
open scoped BigOperators

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {n : ℕ}

namespace Lift

section Virtual

variable (es : Fin n → M.Symbol)

omit [Fintype ι] in
theorem lift_vgood_mono {z : VPoint ι ν n} {k l : ℕ} (hkl : k ≤ l) (h : VGood es z l) :
    VGood es z k := fun i hi => h i (hi.trans_le hkl)

/-- Transversality at the first `k` hits is an open condition. -/
theorem lift_vgood_eventually {z : VPoint ι ν n} {k : ℕ} (h : VGood es z k) :
    ∀ᶠ z' in 𝓝 z, VGood es z' k := by
  refine eventually_all.2 fun i => ?_
  by_cases hi : (i : ℕ) < k
  · have h2 : ContinuousAt (fun z' : VPoint ι ν n => z'.2 i) z :=
      ((continuous_apply i).comp continuous_snd).continuousAt
    have hv : ContinuousAt (fun z' : VPoint ι ν n => vvel es z' i) z :=
      (contDiffAt_vvel (N := 0) es fun j hj => (h j (hj.trans hi)).1).continuousAt
    have hr : ContinuousAt (fun z' : VPoint ι ν n => (es i).relVel (vvel es z' i)) z :=
      (LinearMap.continuous_of_finiteDimensional (es i).relVel).continuousAt.comp hv
    have hin := ContinuousAt.inner (𝕜 := ℝ) h2 hr
    filter_upwards [h2.eventually_ne (h i hi).1, hin.eventually_ne (h i hi).2]
      with z' h1 h3 _ using ⟨h1, h3⟩
  · exact Eventually.of_forall fun z' hi' => absurd hi' hi

theorem lift_contDiffAt_vend {N : WithTop ℕ∞} {z : VPoint ι ν n} {k : ℕ} (h : VGood es z k) :
    ContDiffAt ℝ N (fun z : VPoint ι ν n => vend es z k) z :=
  contDiffAt_fst.prodMk (contDiffAt_vvel es fun i hi => (h i hi).1)

theorem lift_mem_vneutral {z : VPoint ι ν n} {k : ℕ} {w : Conf ι ν} :
    w ∈ vneutral es z k ↔ w ∈ M.velSpace ∧ ∀ i : Fin n, (i : ℕ) < k →
      (es i).relVel (vframe es z.2 i w) ∈ Submodule.span ℝ {(es i).relVel (vvel es z i)} := by
  simp [vneutral, Submodule.mem_iInf]

/-- The neutral dimension after the next hit is a function of the pair `(V_k, N_k)`. -/
theorem lift_finrank_succ {z : VPoint ι ν n} {k : ℕ} (hk : k < n)
    (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) :
    finrank ℝ (vneutral es z (k + 1)) =
      finrank ℝ (vneutralEnd es z k ⊓ (Submodule.span ℝ
        {(es ⟨k, hk⟩).relVel (vvel es z k)}).comap (es ⟨k, hk⟩).relVel : Submodule ℝ (Conf ι ν)) := by
  have hinj : Function.Injective (vframe es z.2 k) :=
    Function.LeftInverse.injective (vframe_props es h).2.1
  have hN : vneutral es z (k + 1) = vneutral es z k ⊓ ((Submodule.span ℝ
      {(es ⟨k, hk⟩).relVel (vvel es z k)}).comap (es ⟨k, hk⟩).relVel).comap (vframe es z.2 k) := by
    ext w
    simp only [Submodule.mem_inf, Submodule.mem_comap, lift_mem_vneutral]
    refine ⟨fun hw => ⟨⟨hw.1, fun i hi => hw.2 i (hi.trans k.lt_succ_self)⟩,
      hw.2 ⟨k, hk⟩ k.lt_succ_self⟩, fun hw => ⟨hw.1.1, fun i hi => ?_⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | hi
    · exact hw.1.2 i hi
    · obtain rfl : i = ⟨k, hk⟩ := Fin.ext hi
      exact hw.2
  rw [vneutralEnd, Submodule.map_inf_eq_map_inf_comap, ← hN]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq

/-- Two virtual points with the same pair `(V_k, N_k)` have the same neutral dimension after the
next hit, whatever its direction is. -/
theorem lift_finrank_succ_congr {z z' : VPoint ι ν n} {k : ℕ} (hk : k < n)
    (h : ∀ i : Fin n, (i : ℕ) < k → z.2 i ≠ 0) (h' : ∀ i : Fin n, (i : ℕ) < k → z'.2 i ≠ 0)
    (hv : vvel es z k = vvel es z' k) (hN : vneutralEnd es z k = vneutralEnd es z' k) :
    finrank ℝ (vneutral es z (k + 1)) = finrank ℝ (vneutral es z' (k + 1)) := by
  rw [lift_finrank_succ es hk h, lift_finrank_succ es hk h', hv, hN]

/-- Before the first hit the neutral space is `𝒵`. -/
theorem lift_vneutral_zero (z : VPoint ι ν n) : vneutral es z 0 = M.velSpace := by
  ext w
  simp [lift_mem_vneutral]

end Virtual

section Physical

variable (cs : Fin n → M.Contact)

theorem lift_tendsto {x₁ : Conf ι ν × Conf ι ν} {k : ℕ}
    {σ : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν}
    (hσ : ContDiffAt ℝ 2 σ (vend (fun i => (cs i).e) (pmap cs x₁) k))
    (hσ₁ : σ (vend (fun i => (cs i).e) (pmap cs x₁) k) = x₁)
    (hf : ContinuousAt (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z k) (pmap cs x₁)) :
    Tendsto (fun z : VPoint ι ν n => σ (vend (fun i => (cs i).e) z k)) (𝓝 (pmap cs x₁))
      (𝓝 x₁) := by
  have h1 : Tendsto σ (𝓝 (vend (fun i => (cs i).e) (pmap cs x₁) k)) (𝓝 x₁) := by
    have h2 := hσ.continuousAt.tendsto
    rwa [hσ₁] at h2
  exact h1.comp hf.tendsto

/-- Where the virtual neutral dimension is constant, the constant rank theorem lifts the nearby
virtual endpoint pairs to physical states. -/
theorem lift_of_dim {x₁ : Conf ι ν × Conf ι ν} (h : FollowsWord cs x₁) {k : ℕ} (hk : k ≤ n)
    (hd : ∀ᶠ z in 𝓝 (pmap cs x₁), finrank ℝ (vneutral (fun i => (cs i).e) z k) =
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₁) k)) :
    ∃ σ : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν,
      ContDiffAt ℝ 2 σ (vend (fun i => (cs i).e) (pmap cs x₁) k) ∧
      σ (vend (fun i => (cs i).e) (pmap cs x₁) k) = x₁ ∧
      ∀ᶠ z in 𝓝 (pmap cs x₁), FollowsWord cs (σ (vend (fun i => (cs i).e) z k)) ∧
        vend (fun i => (cs i).e) (pmap cs (σ (vend (fun i => (cs i).e) z k))) k =
          vend (fun i => (cs i).e) z k ∧
        vneutralEnd (fun i => (cs i).e) (pmap cs (σ (vend (fun i => (cs i).e) z k))) k =
          vneutralEnd (fun i => (cs i).e) z k := by
  have hg : VGood (fun i => (cs i).e) (pmap cs x₁) k :=
    lift_vgood_mono _ hk (pmap_props cs h).2.1
  have hge := lift_vgood_eventually _ hg
  have hf : ContDiffAt ℝ 2 (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z k) (pmap cs x₁) :=
    lift_contDiffAt_vend _ hg
  obtain ⟨σ, hσ, hσ₁, hev⟩ := exists_local_lift (n := 2) two_ne_zero
    (pmap_props cs h).1.contDiffAt hf
    (by
      filter_upwards [hge, hd] with z hz hdz
      have h1 := finrank_range_vend _ hz
      have h2 := finrank_range_vend _ hg
      omega)
    (congrArg (fun S : Submodule ℝ (Conf ι ν × Conf ι ν) => finrank ℝ S)
      (range_vend_pmap cs h hk))
  refine ⟨σ, hσ, hσ₁, ?_⟩
  have hc := lift_tendsto cs hσ hσ₁ hf.continuousAt
  have hfol : ∀ᶠ z in 𝓝 (pmap cs x₁), FollowsWord cs (σ (vend (fun i => (cs i).e) z k)) :=
    hc.eventually ((isOpen_followsWord cs).mem_nhds h)
  filter_upwards [hev, hfol, hge] with z hz hz' hzg
  exact ⟨hz', hz.1, vneutralEnd_eq_of_range _
    (lift_vgood_mono _ hk (pmap_props cs hz').2.1) hzg hz.2⟩

/-- If the endpoint pairs of length `k` lift, then the virtual neutral dimension after the next hit
is constant where the physical one is. -/
theorem lift_dim_succ {x₁ : Conf ι ν × Conf ι ν} (h : FollowsWord cs x₁) {k : ℕ} (hk : k < n)
    (hd : ∀ᶠ z in 𝓝 (pmap cs x₁), finrank ℝ (vneutral (fun i => (cs i).e) z k) =
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₁) k))
    (hd' : ∀ᶠ x in 𝓝 x₁, finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) (k + 1)) =
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₁) (k + 1))) :
    ∀ᶠ z in 𝓝 (pmap cs x₁), finrank ℝ (vneutral (fun i => (cs i).e) z (k + 1)) =
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₁) (k + 1)) := by
  obtain ⟨σ, hσ, hσ₁, hev⟩ := lift_of_dim cs h hk.le hd
  have hg : VGood (fun i => (cs i).e) (pmap cs x₁) k :=
    lift_vgood_mono _ hk.le (pmap_props cs h).2.1
  have hf : ContDiffAt ℝ 2 (fun z : VPoint ι ν n => vend (fun i => (cs i).e) z k) (pmap cs x₁) :=
    lift_contDiffAt_vend _ hg
  have hc := lift_tendsto cs hσ hσ₁ hf.continuousAt
  filter_upwards [hev, lift_vgood_eventually _ hg, hc.eventually hd'] with z hz hzg hzd
  rw [← hzd]
  exact lift_finrank_succ_congr _ hk (fun i hi => (hzg i hi).1)
    (fun i hi => (lift_vgood_mono _ hk.le (pmap_props cs hz.1).2.1 i hi).1)
    (congrArg Prod.snd hz.2.1).symm hz.2.2.symm

/-- Lemma 6.5: where the prefixes have constant neutral dimensions on the physical chart, they have
the same constant dimensions on the virtual space, every nearby virtual endpoint pair is attained
by a physical state, chosen smoothly, and the neutral space is a function of the endpoint pair. -/
theorem exists_endpoint_lift {x₁ : Conf ι ν × Conf ι ν} (h : FollowsWord cs x₁) {m : ℕ}
    (hm : m ≤ n)
    (hd : ∀ᶠ x in 𝓝 x₁, ∀ k ≤ m, finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x) k) =
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₁) k)) :
    ∀ k ≤ m,
      (∀ᶠ z in 𝓝 (pmap cs x₁), finrank ℝ (vneutral (fun i => (cs i).e) z k) =
        finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₁) k)) ∧
      ∃ σ : Conf ι ν × Conf ι ν → Conf ι ν × Conf ι ν,
        ContDiffAt ℝ 2 σ (vend (fun i => (cs i).e) (pmap cs x₁) k) ∧
        σ (vend (fun i => (cs i).e) (pmap cs x₁) k) = x₁ ∧
        ∀ᶠ z in 𝓝 (pmap cs x₁),
          vend (fun i => (cs i).e) (pmap cs (σ (vend (fun i => (cs i).e) z k))) k =
            vend (fun i => (cs i).e) z k ∧
          vneutralEnd (fun i => (cs i).e) (pmap cs (σ (vend (fun i => (cs i).e) z k))) k =
            vneutralEnd (fun i => (cs i).e) z k := by
  have hdim : ∀ k ≤ m, ∀ᶠ z in 𝓝 (pmap cs x₁), finrank ℝ (vneutral (fun i => (cs i).e) z k) =
      finrank ℝ (vneutral (fun i => (cs i).e) (pmap cs x₁) k) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine Eventually.of_forall fun z => ?_
      rw [lift_vneutral_zero, lift_vneutral_zero]
    | succ k ih =>
      intro hk
      exact lift_dim_succ cs h (hk.trans hm) (ih (k.le_succ.trans hk))
        (hd.mono fun x hx => hx (k + 1) hk)
  intro k hk
  obtain ⟨σ, hσ, hσ₁, hev⟩ := lift_of_dim cs h (hk.trans hm) (hdim k hk)
  exact ⟨hdim k hk, σ, hσ, hσ₁, hev.mono fun z hz => hz.2⟩

end Physical

end Lift

alias exists_endpoint_lift := Lift.exists_endpoint_lift

end Model

end HardBallsBox
