-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.BalancedWindow
public import HardBallsBox.Proofs.FreeFactor
public import HardBallsBox.Proofs.WithinBase
public import HardBallsBox.Proofs.SmoothDrifts
public import HardBallsBox.Proofs.SignFlips
public import HardBallsBox.Proofs.AvoidingVolume
public import HardBallsBox.Proofs.TailKinds
public import HardBallsBox.Proofs.Counting

/-!
# Balanced parities on all axes

When the parities are balanced on all axes, a change of signs turns the orbit into an orbit of the
system in which all axes are periodic. A state of this system has an internal part and a common
part `(c, b)`, the common translation and the common drift. The internal part decides whether
there is a sufficient window later on. So outside a null set of internal parts the orbits form a
thin set by the result for orbits with a window. For a fixed internal part and a fixed translation
almost every drift is excluded: two balls `i` and `j` of the given system never meet with the
parity opposite to the balanced one, and in the changed coordinates the relative vector of this
contact contains twice the common translation and twice the common drift.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

/-! ### A free linear factor -/

section Linear

variable {X E₂ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
  [MeasurableSpace X] [BorelSpace X] [NormedAddCommGroup E₂] [NormedSpace ℝ E₂]
  [FiniteDimensional ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂]

/-- The splitting of a space by a linear injection `J` with the left inverse `π` into the kernel of
`π` and the range of `J`. -/
theorem ball_exists_split (J : E₂ →ₗ[ℝ] X) (π : X →ₗ[ℝ] E₂) (hπ : ∀ y, π (J y) = y) :
    ∃ (K : Submodule ℝ X) (T : (K × E₂) ≃L[ℝ] X), ∀ p, T p = (p.1 : X) + J p.2 := by
  let L : (LinearMap.ker π × E₂) →ₗ[ℝ] X :=
    (LinearMap.ker π).subtype.comp (LinearMap.fst ℝ _ _) + J.comp (LinearMap.snd ℝ _ _)
  have hL : ∀ p, L p = (p.1 : X) + J p.2 := fun _ => rfl
  have hker : ∀ z : LinearMap.ker π, π (z : X) = 0 := fun z => z.2
  have hbij : Function.Bijective L := by
    refine ⟨(injective_iff_map_eq_zero L).2 fun p hp => ?_, fun x => ?_⟩
    · rw [hL] at hp
      have h1 : p.2 = 0 := by
        have h2 := congrArg π hp
        rwa [map_add, hker, hπ, zero_add, map_zero] at h2
      rw [h1, map_zero, add_zero] at hp
      exact Prod.ext (Subtype.ext hp) h1
    · refine ⟨(⟨x - J (π x), ?_⟩, π x), ?_⟩
      · rw [LinearMap.mem_ker, map_sub, hπ, sub_self]
      · rw [hL]
        exact sub_add_cancel _ _
  exact ⟨_, (LinearEquiv.ofBijective L hbij).toContinuousLinearEquiv, hL⟩

/-- Linear isomorphisms preserve the null sets of the Hausdorff measures. -/
theorem ball_image_null {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [MeasurableSpace Y]
    [BorelSpace Y] (T : X →L[ℝ] Y) {d : ℝ} (hd : 0 ≤ d) {s : Set X} (hs : μH[d] s = 0) :
    μH[d] (T '' s) = 0 := by
  have h1 := T.lipschitzWith.hausdorffMeasure_image_le hd s
  rw [hs, mul_zero] at h1
  exact le_antisymm h1 bot_le

/-- A part `A` of an analytic hypersurface is null when it is null outside a null set `B` that is
invariant under the translations by the vectors `J y`, and when for every point almost all of these
translations are excluded. -/
theorem ball_null_of_free_translations (hX : (0 : ℝ) ≤ (Module.finrank ℝ X : ℝ) - 1)
    (J : E₂ →ₗ[ℝ] X) (π : X →ₗ[ℝ] E₂) (hπ : ∀ y, π (J y) = y) (μ : Measure X) [μ.IsAddHaarMeasure]
    (μ₂ : Measure E₂) [μ₂.IsAddHaarMeasure] {B : Set X} (hB : μ B = 0)
    (hBJ : ∀ x y, x + J y ∈ B ↔ x ∈ B) {W : Set X} (hW : IsOpen W) {φ : X → ℝ}
    (hφ : AnalyticOnNhd ℝ φ W) (hd : ∀ x ∈ W, φ x = 0 → fderiv ℝ φ x ≠ 0) {A : Set X}
    (hA : MeasurableSet A)
    (h1 : μH[(Module.finrank ℝ X : ℝ) - 1] {x ∈ W | φ x = 0 ∧ x ∈ A ∧ x ∉ B} = 0)
    (h2 : ∀ x, μ₂ {y | x + J y ∈ A} = 0) :
    μH[(Module.finrank ℝ X : ℝ) - 1] {x ∈ W | φ x = 0 ∧ x ∈ A} = 0 := by
  obtain ⟨K, T, hT⟩ := ball_exists_split J π hπ
  have hdim : Module.finrank ℝ (K × E₂) = Module.finrank ℝ X := T.toLinearEquiv.finrank_eq
  let μ₁ : Measure K := Measure.addHaar
  have hN : μ₁ {p : K | (p : X) ∈ B} = 0 := by
    have h3 : (μ₁.prod μ₂) (T ⁻¹' B) = 0 := by
      have h4 : (μ₁.prod μ₂).map T ≪ μ := Measure.absolutelyContinuous_isAddHaarMeasure _ _
      exact Measure.preimage_null_of_map_null T.continuous.aemeasurable (h4 hB)
    have h5 : T ⁻¹' B = {p : K | (p : X) ∈ B} ×ˢ (univ : Set E₂) := by
      ext p
      rw [mem_preimage, hT, hBJ]
      simp
    rw [h5, Measure.prod_prod, mul_eq_zero] at h3
    exact h3.resolve_right (NeZero.ne _)
  have hderiv : ∀ p ∈ T ⁻¹' W,
      fderiv ℝ (φ ∘ T) p = (fderiv ℝ φ (T p)).comp (T : (K × E₂) →L[ℝ] X) :=
    fun p hp => (((hφ _ hp).differentiableAt.hasFDerivAt).comp p T.hasFDerivAt).fderiv
  have hd' : ∀ p ∈ T ⁻¹' W, (φ ∘ T) p = 0 → fderiv ℝ (φ ∘ T) p ≠ 0 := by
    intro p hp hp0 h0
    refine hd _ hp hp0 ?_
    ext x
    have h3 := DFunLike.congr_fun ((hderiv p hp).symm.trans h0) (T.symm x)
    simpa using h3
  have key := Model.null_of_free_factor μ₁ μ₂ hN (hW.preimage T.continuous) (φ := φ ∘ T)
    (fun p hp => (hφ _ hp).comp (T.toContinuousLinearMap.analyticAt p)) hd'
    (P := {L | L ≠ 0}) (fun p hp hp0 hr hl => hd' p hp hp0 (by
      refine ContinuousLinearMap.ext fun q => ?_
      have h3 : q = ContinuousLinearMap.inl ℝ K E₂ q.1 + ContinuousLinearMap.inr ℝ K E₂ q.2 := by
        simp
      have h4 := DFunLike.congr_fun hl q.1
      have h5 := DFunLike.congr_fun hr q.2
      rw [h3, map_add]
      rw [ContinuousLinearMap.comp_apply] at h4 h5
      rw [h4, h5]
      simp))
    (A := T ⁻¹' A) (T.continuous.measurable hA) ?_ ?_
  · rw [hdim] at key
    refine measure_mono_null (fun x hx => ?_) (ball_image_null T.toContinuousLinearMap hX key)
    refine ⟨T.symm x, ⟨?_, ?_, ?_⟩, T.apply_symm_apply x⟩
    · rw [mem_preimage, T.apply_symm_apply]; exact hx.1
    · rw [Function.comp_apply, T.apply_symm_apply]; exact hx.2.1
    · rw [mem_preimage, T.apply_symm_apply]; exact hx.2.2
  · rw [hdim]
    refine measure_mono_null (fun p hp => ?_) (ball_image_null T.symm.toContinuousLinearMap hX h1)
    refine ⟨T p, ⟨hp.1, hp.2.1, hp.2.2.1, fun h3 => hp.2.2.2 ?_⟩, T.symm_apply_apply p⟩
    rw [hT, hBJ] at h3
    exact h3
  · intro W₁ φ₁ _ _ _
    refine measure_mono_null (t := ∅) (fun p hp => hp.2.2 ?_) measure_empty
    have h3 : {y | ((p, y) : K × E₂) ∈ T ⁻¹' A} = {y | (p : X) + J y ∈ A} := by
      ext y
      rw [mem_ofPred_eq, mem_preimage, hT]
      rfl
    rw [h3]
    exact h2 p

end Linear

namespace Model

namespace Ball

open Rfam Avoi Kind

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

section Drift

variable [Nonempty ι]

/-! ### Common drifts of the periodic system -/

/-- A regular trajectory stays regular when a common translation and a common drift are added. -/
theorem ball_trajectory_common {I : Set ℝ} {q v : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn I q v)
    (c b : EuclideanSpace ℝ (Fin ν)) :
    M.IsURegularTrajectoryOn I (fun t => q t + common M (c + t • b))
      (fun t => v t + common M b) := by
  rw [regularOn_iff] at h ⊢
  intro t ht
  obtain ⟨vm, ε, hε, hl, hr, hc⟩ := h t ht
  have hflight : ∀ (u : ℝ) (w : Conf ι ν), q t + (u - t) • w + common M (c + u • b) =
      q t + common M (c + t • b) + (u - t) • (w + common M b) := by
    intro u w
    simp only [map_add, map_smul]
    module
  refine ⟨vm + common M b, ε, hε, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hl u hu
    exact ⟨by simp only [h1], by simp only [h2]; exact hflight u vm⟩
  · obtain ⟨h1, h2⟩ := hr u hu
    exact ⟨by simp only [h1], by simp only [h2]; exact hflight u (v t)⟩
  · rcases hc with ⟨h1, h2⟩ | ⟨a, h1, h2, h3⟩
    · exact Or.inl ⟨by simp only [h1], (sameRel_common _ _).ustrict h2⟩
    · have hs := sameRel_common (M := M) (q t) (c + t • b)
      refine Or.inr ⟨a, hs.only h1, ?_, ?_⟩
      · rw [← hs.rel a, map_add, relVel_common, add_zero]
        exact h2
      · simp only [h3]
        rw [Contact.out, Contact.out, ← hs.rel a, refl_apply, refl_apply, map_add, relVel_common,
          add_zero]
        abel

/-- A common drift does not change the internal velocity. -/
theorem ball_internalFun_common (V : Conf ι ν) (b : EuclideanSpace ℝ (Fin ν)) :
    M.internalFun (V + common M b) = M.internalFun V := by
  have hm : (∑ i, M.mass i) ≠ 0 :=
    (Finset.sum_pos (fun i _ => M.mass_pos i) Finset.univ_nonempty).ne'
  funext i
  ext s
  change (V i s + common M b i s) - (if s ∈ M.box then 0 else
    (∑ j, M.mass j * (V j s + common M b j s)) / ∑ j, M.mass j) =
      V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j
  by_cases hs : s ∈ M.box
  · simp [common_apply, hs]
  · simp only [common_apply, hs, ite_false, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul]
    field_simp
    ring

/-- A later sufficient window does not depend on the common translation and the common drift. -/
theorem ball_windowLater_common {x : Conf ι ν × Conf ι ν} (h : M.WindowLater x)
    (c b : EuclideanSpace ℝ (Fin ν)) :
    M.WindowLater (x.1 + common M c, x.2 + common M b) := by
  obtain ⟨q, v, ⟨hq, h0⟩, t, ht, hfree, s, l, hF, hn⟩ := h
  have hq' := ball_trajectory_common hq c b
  subst h0
  refine ⟨_, _, ⟨hq', by simp⟩, t, ht, ?_, s, l, ?_⟩
  · have h1 : M.UStrict (q t) := hfree.stab_strict hq ht.le
    exact ((ustrict_iff _).1 ((sameRel_common (q t) (c + t • b)).ustrict h1)).2
  · obtain ⟨h1, h2⟩ := follows_congr l _ _ _ _ s (sameRel_common (q t) (c + t • b))
      (sameRel_common (v t) b) hF
    refine ⟨h1, ?_⟩
    simp only
    rw [← h2, ← neutral_congr _ _ _ (sameRel_common (v t) b), ball_internalFun_common]
    exact hn

theorem ball_windowLater_common_iff (x : Conf ι ν × Conf ι ν)
    (c b : EuclideanSpace ℝ (Fin ν)) :
    M.WindowLater (x.1 + common M c, x.2 + common M b) ↔ M.WindowLater x := by
  refine ⟨fun h => ?_, fun h => ball_windowLater_common h c b⟩
  have h1 := ball_windowLater_common h (-c) (-b)
  simpa [map_neg] using h1

theorem ball_ustrict_common_iff (q : Conf ι ν) (c : EuclideanSpace ℝ (Fin ν)) :
    M.UStrict (q + common M c) ↔ M.UStrict q :=
  ⟨fun h c' => by rw [(sameRel_common q c).rel c']; exact h c', (sameRel_common q c).ustrict⟩

/-! ### The change of signs on all axes -/

/-- All balls together are not an empty set of balls. -/
theorem ball_nonempty_univ : Nonempty (Finset.univ : Finset ι) :=
  ⟨⟨Classical.arbitrary ι, Finset.mem_univ _⟩⟩

local instance : Nonempty (Finset.univ : Finset ι) := ball_nonempty_univ

theorem ball_signDiag_signDiag (τ : Fin ν → ℤˣ) (z : EuclideanSpace ℝ (Fin ν)) :
    signDiag τ (signDiag τ z) = z := by
  ext s
  rw [signDiag_apply, signDiag_apply, ← mul_assoc, unit_sq, one_mul]

/-- The change of the signs of all coordinates as an embedding of the periodic system. -/
@[expose] def ballEmbed (hS : Finset.univ ⊆ M.box) (σ : Fin ν → ι → ℤˣ) :
    SignedEmbedding M (M.sub Finset.univ Finset.univ hS) :=
  embedSub (M := M) Finset.univ Finset.univ hS (fun k s => σ s k)
    fun s hs _ => absurd (hS (Finset.mem_univ s)) hs

theorem ballEmbed_apply (hS : Finset.univ ⊆ M.box) (σ : Fin ν → ι → ℤˣ) (q : Conf ι ν)
    (k : (Finset.univ : Finset ι)) :
    (ballEmbed hS σ).map q k = signDiag (fun s => σ s k) (q k) := rfl

theorem ballEmbed_map (hS : Finset.univ ⊆ M.box) (σ : Fin ν → ι → ℤˣ) (q : Conf ι ν) :
    signFlips Finset.univ σ q = (ballEmbed hS σ).map q := by
  funext k
  ext s
  change (if s ∈ Finset.univ then ((σ s k : ℤ) : ℝ) * q k s else q k s) = ((σ s k : ℤ) : ℝ) * q k s
  simp

/-- The change of signs is invertible. -/
theorem ballEmbed_surjective (hS : Finset.univ ⊆ M.box) (σ : Fin ν → ι → ℤˣ) :
    Function.Surjective (ballEmbed hS σ).map := by
  intro p
  refine ⟨fun i => signDiag (fun s => σ s i) (p ⟨i, Finset.mem_univ i⟩), ?_⟩
  funext k
  rw [ballEmbed_apply, ball_signDiag_signDiag]

/-- The common translations before the change of signs. -/
@[expose] noncomputable def ballShift (σ : Fin ν → ι → ℤˣ) :
    EuclideanSpace ℝ (Fin ν) →ₗ[ℝ] Conf ι ν :=
  LinearMap.pi fun i => signDiag fun s => σ s i

theorem ballShift_apply (σ : Fin ν → ι → ℤˣ) (c : EuclideanSpace ℝ (Fin ν)) (i : ι) :
    ballShift σ c i = signDiag (fun s => σ s i) c := rfl

theorem ballEmbed_shift (hS : Finset.univ ⊆ M.box) (σ : Fin ν → ι → ℤˣ)
    (c : EuclideanSpace ℝ (Fin ν)) :
    (ballEmbed hS σ).map (ballShift σ c) = common (M.sub Finset.univ Finset.univ hS) c := by
  funext k
  rw [ballEmbed_apply, ballShift_apply, ball_signDiag_signDiag]
  ext s
  have hs : s ∉ (M.sub Finset.univ Finset.univ hS).box := fun h =>
    (Finset.mem_sdiff.1 h).2 (Finset.mem_univ s)
  rw [common_apply, ite_eq_right hs]

/-! ### The orbits with a fixed internal part -/

/-- The change of signs turns an orbit with balanced parities into one of the periodic system. -/
theorem ball_flip_orbit (hS : Finset.univ ⊆ M.box) {σ : Fin ν → ι → ℤˣ} {x : Conf ι ν × Conf ι ν}
    (hx : x ∈ M.Within (M.balancedSymbols Finset.univ σ)) :
    ∃ q v, M.OrbitOf (Ici 0) q v x ∧
      (M.sub Finset.univ Finset.univ hS).IsURegularTrajectoryOn (Ici 0)
        (fun t => (ballEmbed hS σ).map (q t)) (fun t => (ballEmbed hS σ).map (v t)) := by
  obtain ⟨hx0, q, v, ⟨hq, h0⟩, hσ⟩ := hx
  subst h0
  refine ⟨q, v, ⟨hq, rfl⟩, ?_⟩
  have h1 : M.symbolsOn (Ici 0) q v ⊆ M.balancedSymbols Finset.univ σ := by
    intro e he
    obtain ⟨t, ht, c, hc, hc'⟩ := (mem_symbolsOn_iff hq subset_rfl e).1 he
    rcases (mem_Ici.1 ht).eq_or_lt with h2 | h2
    · rw [← h2] at hc'
      exact absurd hc' (hx0 c).ne'
    · exact hσ ((mem_symbolsOn_iff hq Ioi_subset_Ici_self e).2 ⟨t, h2, c, hc, hc'⟩)
  have h2 := (flips_trajectory hq hS h1).1
  simpa only [ballEmbed_map hS] using h2

/-- The orbit without the common translation and the common drift. -/
theorem ball_internal_orbit (hS : Finset.univ ⊆ M.box) {σ : Fin ν → ι → ℤˣ}
    {x : Conf ι ν × Conf ι ν} {c b : EuclideanSpace ℝ (Fin ν)}
    (hx : (x.1 + ballShift σ c, x.2 + ballShift σ b) ∈
      M.Within (M.balancedSymbols Finset.univ σ)) :
    ∃ q p w : ℝ → _, (∀ t ∈ Ici (0 : ℝ), M.UAdmissible (q t)) ∧
      (M.sub Finset.univ Finset.univ hS).IsURegularTrajectoryOn (Ici 0) p w ∧
      p 0 = (ballEmbed hS σ).map x.1 ∧ w 0 = (ballEmbed hS σ).map x.2 ∧
      ∀ t, (ballEmbed hS σ).map (q t) =
        p t + common (M.sub Finset.univ Finset.univ hS) (c + t • b) := by
  obtain ⟨q, v, ⟨hq, h0⟩, hq'⟩ := ball_flip_orbit hS hx
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h0
  simp only at h1 h2
  refine ⟨q, _, _, fun t ht => (hq t ht).1, ball_trajectory_common hq' (-c) (-b), ?_, ?_,
    fun t => ?_⟩
  · simp only [h1, map_add, ballEmbed_shift, zero_smul, add_zero, map_neg]
    abel
  · simp only [h2, map_add, ballEmbed_shift, map_neg]
    abel
  · simp only [map_add, map_neg, smul_neg]
    abel

/-- For a fixed internal part and a fixed common translation almost no common drift gives an orbit
with balanced parities on all axes. -/
theorem ball_drifts_null (hS : Finset.univ ⊆ M.box) (σ : Fin ν → ι → ℤˣ) {i j : ι} (hij : i ≠ j)
    (x : Conf ι ν × Conf ι ν) (c : EuclideanSpace ℝ (Fin ν)) :
    volume {b : EuclideanSpace ℝ (Fin ν) | (x.1 + ballShift σ c, x.2 + ballShift σ b) ∈
      M.Within (M.balancedSymbols Finset.univ σ)} = 0 := by
  rcases Set.eq_empty_or_nonempty {b : EuclideanSpace ℝ (Fin ν) |
    (x.1 + ballShift σ c, x.2 + ballShift σ b) ∈ M.Within (M.balancedSymbols Finset.univ σ)} with
    h0 | ⟨b₀, hb₀⟩
  · rw [h0, measure_empty]
  obtain ⟨-, p, w, -, hp, hp0, hw0, -⟩ := ball_internal_orbit hS hb₀
  have ht : Tendsto (fun k : ℕ => 2 * (k : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.const_mul_atTop two_pos
  have hr : 0 < 2 * M.radius := by linarith [M.radius_pos]
  refine measure_mono_null (fun b hb => ?_) (drifts_null (P := M.period) period_pos hr 0
    (fun k => p k ⟨i, Finset.mem_univ i⟩ + p k ⟨j, Finset.mem_univ j⟩ + (2 : ℝ) • c) ht)
  refine Eventually.of_forall fun k n => ?_
  obtain ⟨q, p', w', hadm, hp', hp0', hw0', hq⟩ := ball_internal_orbit hS hb
  have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
  have hpp : p' k = p k :=
    (stab_regular_unique (T := (k : ℝ))
      (fun τ hτ => (regularOn_iff _ _ _).1 hp' τ hτ.1)
      (fun τ hτ => (regularOn_iff _ _ _).1 hp τ hτ.1)
      (hp0'.trans hp0.symm) (hw0'.trans hw0.symm) k ⟨hk, le_rfl⟩).1
  have hqk := hq k
  rw [hpp] at hqk
  have hcoord : ∀ (l : ι) (s : Fin ν), ((σ s l : ℤ) : ℝ) * q k l s =
      p k ⟨l, Finset.mem_univ l⟩ s + (c s + k * b s) := by
    intro l s
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin ν) => z s)
      (congrFun hqk ⟨l, Finset.mem_univ l⟩)
    have hs : s ∉ (M.sub Finset.univ Finset.univ hS).box := fun h =>
      (Finset.mem_sdiff.1 h).2 (Finset.mem_univ s)
    simp only [Pi.add_apply, PiLp.add_apply] at h1
    rw [common_apply, ite_eq_right hs] at h1
    exact h1
  have h1 := hadm k hk i j hij (fun s => -(σ s i * σ s j))
    (fun s hs => absurd (hS (Finset.mem_univ s)) hs) (fun s => (σ s i : ℤ) * n s)
  have h2 : M.urel (q k) i j (fun s => -(σ s i * σ s j)) (fun s => (σ s i : ℤ) * n s) =
      signDiag (fun s => σ s i) (p k ⟨i, Finset.mem_univ i⟩ + p k ⟨j, Finset.mem_univ j⟩ +
        (2 : ℝ) • c + (2 * (k : ℝ)) • b - 0 - WithLp.toLp 2 (fun s => n s * M.period s)) := by
    ext s
    change q k i s - (((-(σ s i * σ s j) : ℤˣ) : ℤ) : ℝ) * q k j s -
      (((σ s i : ℤ) * n s : ℤ) : ℝ) * M.period s = ((σ s i : ℤ) : ℝ) *
        (p k ⟨i, Finset.mem_univ i⟩ s + p k ⟨j, Finset.mem_univ j⟩ s + 2 * c s + 2 * (k : ℝ) * b s -
          0 - n s * M.period s)
    push_cast
    linear_combination ((σ s i : ℤ) : ℝ) * hcoord i s + ((σ s i : ℤ) : ℝ) * hcoord j s -
      q k i s * unit_sq (σ s i)
  rwa [h2, norm_signDiag] at h1

/-- A linear form with a negative quadratic form is not zero. -/
theorem ball_negForm_ne_zero {L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ} (h : M.NegForm L) : L ≠ 0 := by
  rintro rfl
  obtain ⟨z, w, h1, h2⟩ := h
  have h3 := h2 (w, 0)
  have h4 : M.massInner w 0 = 0 := by simp [massInner]
  rw [h4, add_zero] at h3
  exact h1.ne h3.symm

/-- The states without a later window form a null set, also after the change of signs. -/
theorem ball_null_preimage (hS : Finset.univ ⊆ M.box) (σ : Fin ν → ι → ℤˣ)
    (hs : (M.sub Finset.univ Finset.univ hS).Settled) :
    (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
      {x | (M.sub Finset.univ Finset.univ hS).UStrict ((ballEmbed hS σ).map x.1) ∧
        ¬ (M.sub Finset.univ Finset.univ hS).WindowLater
          ((ballEmbed hS σ).map x.1, (ballEmbed hS σ).map x.2)} = 0 := by
  let L := (ballEmbed hS σ).map.prodMap (ballEmbed hS σ).map
  have hsurj : Function.Surjective L :=
    (ballEmbed_surjective hS σ).prodMap (ballEmbed_surjective hS σ)
  obtain ⟨a, -, ha⟩ := L.exists_map_addHaar_eq_smul_addHaar (Measure.addHaar)
    (Measure.addHaar) hsurj
  have h1 := ae_iff.1 hs.window
  have h2 : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)).map L {y | ¬ (
      (M.sub Finset.univ Finset.univ hS).UStrict y.1 →
        (M.sub Finset.univ Finset.univ hS).WindowLater y)} = 0 := by
    rw [ha, smul_apply, h1, smul_zero]
  refine measure_mono_null (fun x hx => ?_) (Measure.preimage_null_of_map_null
    (LinearMap.continuous_of_finiteDimensional L).aemeasurable h2)
  exact fun h => hx.2 (h hx.1)

end Drift

/-- The orbits with balanced parities on all axes form a thin set. -/
theorem thin_balanced_all (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs)
    (hbox : M.box = Finset.univ) (hs : M.SmallerSettled) (σ : Fin ν → ι → ℤˣ) :
    M.Thin (M.Within (M.balancedSymbols Finset.univ σ)) := by
  intro W φ hW hWs hφ hneg
  have hS : Finset.univ ⊆ M.box := hbox.ge
  obtain ⟨i, j, hij⟩ : ∃ a b : ι, a ≠ b := Fintype.exists_pair_of_one_lt_card (by omega)
  have : Nonempty ι := ⟨i⟩
  have : Nonempty (Finset.univ : Finset ι) := ⟨⟨i, Finset.mem_univ i⟩⟩
  have hne : (Finset.univ : Finset (Fin ν)).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have hset := hs Finset.univ Finset.univ hS (by simpa using hN) (Or.inr hne)
  let J : (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) →ₗ[ℝ] (Conf ι ν × Conf ι ν) :=
    (ballShift σ).prodMap (ballShift σ)
  let π₀ : Conf ι ν →ₗ[ℝ] EuclideanSpace ℝ (Fin ν) :=
    (signDiag fun s => σ s i).comp (LinearMap.proj i)
  have hπ₀ : ∀ c, π₀ (ballShift σ c) = c := fun c => ball_signDiag_signDiag _ c
  have hX : (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
    have h1 : 0 < Module.finrank ℝ (Conf ι ν × Conf ι ν) := by
      have h2 : 0 < Fintype.card ι := Fintype.card_pos
      have h3 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
        simp [Conf, Module.finrank_pi_fintype]
      rw [Module.finrank_prod, h3]
      positivity
    have h4 : (1 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) := by exact_mod_cast h1
    linarith
  have hA := measurableSet_within (M := M) (M.balancedSymbols Finset.univ σ)
  refine ball_null_of_free_translations hX J (π₀.prodMap π₀)
    (fun y => Prod.ext (hπ₀ y.1) (hπ₀ y.2)) Measure.addHaar
    ((volume : Measure (EuclideanSpace ℝ (Fin ν))).prod volume) (ball_null_preimage hS σ hset)
    (fun x y => ?_) hW hφ (fun x hx h0 => ball_negForm_ne_zero (hneg x hx h0)) hA ?_ fun x => ?_
  · change (_ ∧ ¬ _) ↔ (_ ∧ ¬ _)
    have h1 : (ballEmbed hS σ).map (x + J y).1 = (ballEmbed hS σ).map x.1 +
        common (M.sub Finset.univ Finset.univ hS) y.1 := by
      rw [← ballEmbed_shift hS σ, ← map_add]; rfl
    have h2 : (ballEmbed hS σ).map (x + J y).2 = (ballEmbed hS σ).map x.2 +
        common (M.sub Finset.univ Finset.univ hS) y.2 := by
      rw [← ballEmbed_shift hS σ, ← map_add]; rfl
    rw [h1, h2, ball_ustrict_common_iff]
    exact and_congr_right fun _ => not_congr (ball_windowLater_common_iff
      ((ballEmbed hS σ).map x.1, (ballEmbed hS σ).map x.2) y.1 y.2)
  · refine measure_mono_null (fun x hx => ?_)
      (thin_balanced_window hν hN hin hS hne hset σ W φ hW hWs hφ hneg)
    obtain ⟨h1, h2, h3, h4⟩ := hx
    refine ⟨h1, h2, h3, ?_⟩
    rw [ballEmbed_map hS, ballEmbed_map hS]
    by_contra h5
    exact h4 ⟨(ballEmbed hS σ).map_strict h3.1, h5⟩
  · have hJ : Continuous fun y => x + J y :=
      continuous_const.add (LinearMap.continuous_of_finiteDimensional J)
    refine (Measure.measure_prod_null (hJ.measurable hA)).2 (ae_of_all _ fun c => ?_)
    exact ball_drifts_null hS σ hij x c

end Ball

alias thin_balanced_all := Ball.thin_balanced_all

end Model

end HardBallsBox
