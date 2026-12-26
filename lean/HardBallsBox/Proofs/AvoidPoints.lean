-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.AvoidingNull
public import HardBallsBox.Proofs.AvoidingVolume
public import HardBallsBox.Proofs.SmoothDrifts
public import HardBallsBox.Proofs.Slices
public import HardBallsBox.Proofs.Stable
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Orbits that stay away from given points at given times

For a settled system the given points have, modulo the periods, a limit point, and the ball stays away
from a neighbourhood of it at infinitely many of the times, so the result for open sets of
positions applies. A single ball flies freely. In coordinates in which all periods are one its
position at the time `t` is `p + t b`. For a fixed position `p` almost no drift `b` avoids the
points. On a hypersurface whose conormal has a spatial component one coordinate of `p` is a smooth
function of the other coordinates and of `b`, and the same holds with this smooth offset.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Avpt

/-! ### Drifts of one point in coordinates with periods one -/

section Coordinates

variable {κ : Type*} [Fintype κ]

/-- The pairs of a position and a drift that avoid the set `O`, moved by the points `z k` and by the
integer vectors, at all times `t k ≥ 0`. -/
@[expose] def avptAvoid (O : Set (κ → ℝ)) (z : ℕ → κ → ℝ) (t : ℕ → ℝ) : Set ((κ → ℝ) × (κ → ℝ)) :=
  {x | ∀ k, 0 ≤ t k → ∀ m : κ → ℤ, (fun s => z k s + x.1 s + t k * x.2 s - m s) ∉ O}

omit [Fintype κ] in
theorem avpt_isClosed {O : Set (κ → ℝ)} (hO : IsOpen O) (z : ℕ → κ → ℝ) (t : ℕ → ℝ) :
    IsClosed (avptAvoid O z t) := by
  simp only [avptAvoid, ofPred_forall]
  refine isClosed_iInter fun k => isClosed_iInter fun _ => isClosed_iInter fun m => ?_
  refine hO.isClosed_compl.preimage (f := fun x : (κ → ℝ) × (κ → ℝ) =>
    fun s => z k s + x.1 s + t k * x.2 s - m s) ?_
  fun_prop

/-- For a fixed position almost no drift avoids the set. -/
theorem avpt_volume_null {O : Set (κ → ℝ)} (hO : IsOpen O) (hO0 : O.Nonempty) (z : ℕ → κ → ℝ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) :
    ((volume : Measure (κ → ℝ)).prod volume) (avptAvoid O z t) = 0 := by
  rw [Measure.measure_prod_null (avpt_isClosed hO z t).measurableSet]
  refine Eventually.of_forall fun p => ?_
  refine measure_mono_null ?_ (drifts_null_offset hO hO0 z ht isOpen_univ
    (f := fun _ => p) contDiffOn_const)
  intro b hb
  refine ⟨mem_univ _, ?_⟩
  filter_upwards [ht.eventually_ge_atTop 0] with k hk m
  exact hb k hk m

variable [DecidableEq κ]

/-- When all coordinates of the position but one are fixed, the avoiding states on a hypersurface that is
transverse to this coordinate form a null set. -/
theorem avpt_slice_null {O : Set (κ → ℝ)} (hO : IsOpen O) (hO0 : O.Nonempty) (z : ℕ → κ → ℝ)
    {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) (s₀ : κ) (p : κ → ℝ) {W : Set ((κ → ℝ) × ℝ)}
    (hW : IsOpen W) {φ : (κ → ℝ) × ℝ → ℝ} (hφ : ContDiffOn ℝ 1 φ W) {B : Set ((κ → ℝ) × ℝ)}
    (hB : ∀ x ∈ B, x ∈ W ∧ φ x = 0 ∧ fderiv ℝ φ x (0, 1) ≠ 0 ∧
      (Function.update p s₀ x.2, x.1) ∈ avptAvoid O z t) :
    μH[(Module.finrank ℝ ((κ → ℝ) × ℝ) : ℝ) - 1] B = 0 := by
  refine measure_null_of_locally_null B fun x hx => ?_
  obtain ⟨hxW, h0, hd, -⟩ := hB x hx
  have hc : ContDiffAt ℝ 1 φ x := hφ.contDiffAt (hW.mem_nhds hxW)
  have hinv : (fderiv ℝ φ x ∘L .inr ℝ (κ → ℝ) ℝ).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.unitsEquivAut ℝ (Units.mk0 _ hd), ?_⟩
    ext
    simp
  set g := hc.implicitFunction one_ne_zero hinv with hg
  have hgc : ContDiffAt ℝ 1 g x.1 := hc.contDiffAt_implicitFunction one_ne_zero hinv
  obtain ⟨U, hUsub, hU, hxU⟩ := eventually_nhds_iff.1 (hgc.eventually (by simp))
  have hev := hc.eventually_apply_eq_iff_implicitFunction one_ne_zero hinv
  have hf : ContDiffOn ℝ 1 (fun b => Function.update p s₀ (g b)) U := by
    refine contDiffOn_pi.2 fun s => ?_
    by_cases hs : s = s₀
    · subst hs
      simp only [Function.update_self]
      exact fun b hb => (hUsub b hb).contDiffWithinAt
    · simpa [Function.update_of_ne hs] using contDiffOn_const
  have hN := drifts_null_offset hO hO0 z ht hU hf
  refine ⟨B ∩ {v | (φ v = φ x ↔ g v.1 = v.2) ∧ v.1 ∈ U}, inter_mem_nhdsWithin _ ?_, ?_⟩
  · exact hev.and (continuous_fst.continuousAt.eventually (hU.mem_nhds hxU))
  · refine null_of_projection volume hN hW hφ (fun v hv => (hB v hv.1).1) ?_
    rintro v ⟨hvB, hv1, hv2⟩
    obtain ⟨h1, h2, h3, h4⟩ := hB v hvB
    refine ⟨h2, ⟨hv2, ?_⟩, 1, h3⟩
    have h5 : g v.1 = v.2 := hv1.1 (h2.trans h0.symm)
    filter_upwards [ht.eventually_ge_atTop 0] with k hk m
    rw [h5]
    exact h4 k hk m

/-- Splits off one coordinate of the position. -/
noncomputable def avptSplit (s₀ : κ) :
    (((κ → ℝ) × ℝ) × ({s // s ≠ s₀} → ℝ)) ≃L[ℝ] (κ → ℝ) × (κ → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun x => (fun s => if h : s = s₀ then x.1.2 else x.2 ⟨s, h⟩, x.1.1)
      invFun := fun y => ((y.2, y.1 s₀), fun j => y.1 j)
      map_add' := fun x y => by
        ext s
        · by_cases h : s = s₀ <;> simp [h]
        · simp
      map_smul' := fun c x => by
        ext s
        · by_cases h : s = s₀ <;> simp [h]
        · simp
      left_inv := fun x => by
        ext s
        · simp
        · simp
        · simp [s.2]
      right_inv := fun y => by
        ext s
        · by_cases h : s = s₀ <;> simp [h]
        · simp }

theorem avptSplit_apply (s₀ : κ) (b : κ → ℝ) (a : ℝ) (y : {s // s ≠ s₀} → ℝ) :
    avptSplit s₀ ((b, a), y) =
      (Function.update (fun s => if h : s = s₀ then 0 else y ⟨s, h⟩) s₀ a, b) := by
  ext s
  · by_cases h : s = s₀
    · subst h; simp [avptSplit]
    · simp [avptSplit, h]
  · simp [avptSplit]

/-- Linear isomorphisms preserve the null sets of the Hausdorff measures. -/
theorem avpt_null_preimage {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] (L : E ≃L[ℝ] F) {S : Set F} {d : ℝ} (hd : 0 ≤ d) (h : μH[d] S = 0) :
    μH[d] (L ⁻¹' S) = 0 := by
  have h1 : L ⁻¹' S = L.symm '' S := (L.symm.image_eq_preimage_symm S).symm
  rw [h1]
  have h2 := (ContinuousLinearMap.lipschitzWith (L.symm : F →L[ℝ] E)).hausdorffMeasure_image_le hd S
  rw [h, mul_zero] at h2
  exact le_antisymm h2 zero_le

/-- The avoiding states on a hypersurface whose conormal has a spatial component form a null set. -/
theorem avpt_hypersurface_null {O : Set (κ → ℝ)} (hO : IsOpen O) (hO0 : O.Nonempty)
    (z : ℕ → κ → ℝ) {t : ℕ → ℝ} (ht : Tendsto t atTop atTop) {W : Set ((κ → ℝ) × (κ → ℝ))}
    (hW : IsOpen W) {φ : (κ → ℝ) × (κ → ℝ) → ℝ} (hφ : ContDiffOn ℝ 1 φ W)
    (hd : ∀ x ∈ W, φ x = 0 → ∃ ξ : κ → ℝ, fderiv ℝ φ x (ξ, 0) ≠ 0) :
    μH[(Module.finrank ℝ ((κ → ℝ) × (κ → ℝ)) : ℝ) - 1]
      {x ∈ W | φ x = 0 ∧ x ∈ avptAvoid O z t} = 0 := by
  let D : κ → Set ((κ → ℝ) × (κ → ℝ)) := fun s₀ =>
    {x ∈ W | φ x = 0 ∧ x ∈ avptAvoid O z t ∧ fderiv ℝ φ x (Pi.single s₀ 1, 0) ≠ 0}
  have hcov : {x ∈ W | φ x = 0 ∧ x ∈ avptAvoid O z t} ⊆ ⋃ s₀, D s₀ := by
    rintro x ⟨hxW, h0, hx⟩
    by_contra hcon
    simp only [D, mem_iUnion, not_exists] at hcon
    have h1 : ∀ s₀, fderiv ℝ φ x (Pi.single s₀ 1, 0) = 0 := by
      intro s₀
      by_contra h2
      exact hcon s₀ ⟨hxW, h0, hx, h2⟩
    obtain ⟨ξ, hξ⟩ := hd x hxW h0
    apply hξ
    have h3 : ((ξ, 0) : (κ → ℝ) × (κ → ℝ)) =
        ∑ s, ξ s • ((Pi.single s 1, 0) : (κ → ℝ) × (κ → ℝ)) := by
      ext s
      · simp [Prod.fst_sum, Finset.sum_apply, Pi.single_apply]
      · simp [Prod.snd_sum]
    rw [h3, map_sum]
    exact Finset.sum_eq_zero fun s _ => by rw [map_smul, h1 s, smul_zero]
  refine measure_mono_null hcov (measure_iUnion_null fun s₀ => ?_)
  have hdim : (0 : ℝ) ≤ (Module.finrank ℝ ((κ → ℝ) × (κ → ℝ)) : ℝ) - 1 := by
    have : Nonempty κ := ⟨s₀⟩
    have h1 : 1 ≤ Module.finrank ℝ ((κ → ℝ) × (κ → ℝ)) := Module.finrank_pos
    have : (1 : ℝ) ≤ Module.finrank ℝ ((κ → ℝ) × (κ → ℝ)) := by exact_mod_cast h1
    linarith
  set J := avptSplit s₀ with hJ
  have hDm : MeasurableSet (D s₀) := by
    have h1 : IsOpen (W ∩ φ ⁻¹' {0}ᶜ) :=
      hφ.continuousOn.isOpen_inter_preimage hW isOpen_compl_singleton
    have h2 : D s₀ = (W \ (W ∩ φ ⁻¹' {0}ᶜ)) ∩ avptAvoid O z t ∩
        {x | fderiv ℝ φ x (Pi.single s₀ 1, 0) = 0}ᶜ := by
      ext x
      simp only [D, mem_ofPred_eq, mem_inter_iff, Set.mem_sdiff, mem_preimage, mem_compl_iff,
        mem_singleton_iff]
      tauto
    rw [h2]
    refine ((hW.measurableSet.diff h1.measurableSet).inter
      (avpt_isClosed hO z t).measurableSet).inter (MeasurableSet.compl ?_)
    exact measurableSet_eq_fun ((measurable_fderiv ℝ φ).apply_continuousLinearMap _)
      measurable_const
  have hder : ∀ x, J x ∈ W → ∀ ξ, fderiv ℝ (φ ∘ J) x ξ = fderiv ℝ φ (J x) (J ξ) := by
    intro x hx ξ
    have h1 : DifferentiableAt ℝ φ (J x) :=
      (hφ.contDiffAt (hW.mem_nhds hx)).differentiableAt one_ne_zero
    rw [fderiv_comp x h1 J.differentiableAt, J.fderiv]
    rfl
  have hJ1 : J ((0, 1), 0) = (Pi.single s₀ 1, 0) := by
    rw [hJ, avptSplit_apply]
    ext s
    · by_cases h : s = s₀
      · subst h; simp
      · simp [h]
    · rfl
  have hB : μH[(Module.finrank ℝ (((κ → ℝ) × ℝ) × ({s // s ≠ s₀} → ℝ)) : ℝ) - 1]
      (J ⁻¹' D s₀) = 0 := by
    refine null_of_slices (volume : Measure ({s // s ≠ s₀} → ℝ)) (W := J ⁻¹' W)
      (φ := φ ∘ J) (hW.preimage J.continuous) (hφ.comp J.contDiff.contDiffOn fun x hx => hx)
      (J.continuous.measurable hDm) (fun x hx => hx.1) ?_ ?_
    · intro x hx
      refine ⟨hx.2.1, (0, 1), ?_⟩
      rw [hder x hx.1, hJ1]
      exact hx.2.2.2
    · refine Eventually.of_forall fun y => ?_
      have hι : ContDiff ℝ 1 fun x : (κ → ℝ) × ℝ => J (x, y) := by fun_prop
      refine avpt_slice_null hO hO0 z ht s₀ (fun s => if h : s = s₀ then 0 else y ⟨s, h⟩)
        (W := (fun x => J (x, y)) ⁻¹' W) (φ := fun x => φ (J (x, y)))
        (hW.preimage hι.continuous) (hφ.comp hι.contDiffOn fun x hx => hx) ?_
      intro x hx
      refine ⟨hx.1, hx.2.1, ?_, ?_⟩
      · have h1 : DifferentiableAt ℝ φ (J (x, y)) :=
          (hφ.contDiffAt (hW.mem_nhds hx.1)).differentiableAt one_ne_zero
        have h2 : HasFDerivAt (fun x : (κ → ℝ) × ℝ => J (x, y))
            ((J : _ →L[ℝ] _) ∘L ContinuousLinearMap.inl ℝ ((κ → ℝ) × ℝ) ({s // s ≠ s₀} → ℝ)) x :=
          J.hasFDerivAt.comp x (hasFDerivAt_prodMk_left x y)
        have h3 := (h1.hasFDerivAt.comp x h2).fderiv
        have h4 : fderiv ℝ (fun x => φ (J (x, y))) x (0, 1) =
            fderiv ℝ φ (J (x, y)) (J ((0, 1), 0)) := by
          rw [show (fun x => φ (J (x, y))) = φ ∘ fun x => J (x, y) from rfl, h3]
          rfl
        rw [h4, hJ1]
        exact hx.2.2.2
      · have h1 := hx.2.2.1
        rw [hJ, avptSplit_apply s₀ x.1 x.2 y] at h1
        exact h1
  rw [J.toLinearEquiv.finrank_eq] at hB
  have h1 := avpt_null_preimage J.symm hdim hB
  rwa [← preimage_comp, J.self_comp_symm, preimage_id] at h1

end Coordinates

variable {ι : Type*} {ν : ℕ} {M : Model ι ν}

theorem avpt_period_pos (s : Fin ν) : 0 < M.period s := by
  unfold period
  split_ifs with h
  · have := M.box_len s h
    unfold width
    linarith
  · exact M.len_pos s

theorem avpt_shiftVec_apply (n : Fin ν → ℤ) (s : Fin ν) : M.shiftVec n s = n s * M.period s := rfl

theorem avpt_shiftVec_add (n k : Fin ν → ℤ) : M.shiftVec (n + k) = M.shiftVec n + M.shiftVec k := by
  ext s
  simp only [avpt_shiftVec_apply, PiLp.add_apply, Pi.add_apply]
  push_cast
  ring

theorem avpt_shiftVec_sub (n k : Fin ν → ℤ) : M.shiftVec (n - k) = M.shiftVec n - M.shiftVec k := by
  ext s
  simp only [avpt_shiftVec_apply, PiLp.sub_apply, Pi.sub_apply]
  push_cast
  ring

variable [Fintype ι] [LinearOrder ι]

/-! ### A single ball -/

/-- A single ball flies freely. -/
theorem avpt_free (h1 : Fintype.card ι = 1) {q v : ℝ → Conf ι ν} {x : Conf ι ν × Conf ι ν}
    (h : M.OrbitOf (Ici 0) q v x) {u : ℝ} (hu : 0 ≤ u) : q u = x.1 + u • x.2 := by
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1.le
  have hstrict : ∀ p : Conf ι ν, M.UStrict p := fun p c =>
    absurd (Subsingleton.elim c.e.i c.e.j) c.e.ne
  obtain ⟨hreg, h0⟩ := h
  rw [regularOn_iff] at hreg
  refine (stab_regular_unique (T := u) (q' := fun u => x.1 + u • x.2) (v' := fun _ => x.2)
    (fun w hw => hreg w hw.1) (fun w _ => ?_) ?_ (congrArg Prod.snd h0) u ⟨hu, le_rfl⟩).1
  · exact ⟨x.2, 1, one_pos, fun w _ => ⟨rfl, by module⟩, fun w _ => ⟨rfl, by module⟩,
      Or.inl ⟨rfl, hstrict _⟩⟩
  · simp [← h0]

variable (M) in
/-- The coordinates of a single ball in which all periods are one. -/
noncomputable def avptCoord [Unique ι] : Conf ι ν ≃L[ℝ] (Fin ν → ℝ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun q s => q default s / M.period s
      invFun := fun a _ => WithLp.toLp 2 fun s => a s * M.period s
      map_add' := fun q p => by ext s; simp [add_div]
      map_smul' := fun c q => by ext s; simp [mul_div_assoc]
      left_inv := fun q => by
        ext i s
        rw [Unique.eq_default i]
        simp [(avpt_period_pos (M := M) s).ne']
      right_inv := fun a => by
        ext s
        simp [(avpt_period_pos (M := M) s).ne'] }

omit [LinearOrder ι] in
theorem avptCoord_apply [Unique ι] (q : Conf ι ν) (s : Fin ν) :
    avptCoord M q s = q default s / M.period s := by rfl

/-- The case of a single ball. -/
theorem avpt_single (h1 : Fintype.card ι = 1) (i : ι) {t : ℕ → ℝ}
    (y : ℕ → EuclideanSpace ℝ (Fin ν)) (ht : Tendsto t atTop atTop)
    {A : Set (Conf ι ν × Conf ι ν)} (hA : ∀ x ∈ A, ∃ q v, M.OrbitOf (Ici 0) q v x ∧
      ∀ k, 0 ≤ t k → ∀ n, M.radius ≤ ‖q (t k) i - y k - M.shiftVec n‖) :
    M.Thin A ∧ (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) A = 0 := by
  have hsub : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 h1.le
  let _ : Unique ι := ⟨⟨i⟩, fun j => Subsingleton.elim j i⟩
  have hi : (default : ι) = i := rfl
  let O : Set (Fin ν → ℝ) :=
    {u | ‖(WithLp.toLp 2 fun s => u s * M.period s : EuclideanSpace ℝ (Fin ν))‖ < M.radius}
  have hO : IsOpen O := isOpen_lt (by fun_prop) continuous_const
  have hO0 : O.Nonempty := by
    refine ⟨0, ?_⟩
    have h2 : (WithLp.toLp 2 fun s => (0 : Fin ν → ℝ) s * M.period s : EuclideanSpace ℝ (Fin ν))
        = 0 := by
      ext s; simp
    change ‖_‖ < _
    rw [h2, norm_zero]
    exact M.radius_pos
  let z : ℕ → Fin ν → ℝ := fun k s => -(y k s / M.period s)
  let L : (Conf ι ν × Conf ι ν) ≃L[ℝ] (Fin ν → ℝ) × (Fin ν → ℝ) :=
    (avptCoord M).prodCongr (avptCoord M)
  have hAL : A ⊆ L ⁻¹' avptAvoid O z t := by
    intro x hx k hk m hm
    obtain ⟨q, v, horb, hav⟩ := hA x hx
    have h2 := hav k hk m
    rw [avpt_free h1 horb hk] at h2
    refine absurd h2 (not_le.2 ?_)
    refine lt_of_eq_of_lt (congrArg norm ?_) hm
    ext s
    have hP := (avpt_period_pos (M := M) s).ne'
    change x.1 i s + t k * x.2 i s - y k s - m s * M.period s =
      (-(y k s / M.period s) + x.1 i s / M.period s + t k * (x.2 i s / M.period s) - m s) *
        M.period s
    field_simp
    ring
  refine ⟨?_, ?_⟩
  · intro W φ hW hWi hφ hd
    rcases Nat.eq_zero_or_pos ν with hν | hν
    · -- in dimension zero there are no conormals with a negative form
      subst hν
      refine measure_mono_null (t := ∅) ?_ measure_empty
      rintro x ⟨hxW, h0, -⟩
      exfalso
      obtain ⟨a, b, hab, -⟩ := hd x hxW h0
      simp [massInner, Subsingleton.elim _ (0 : EuclideanSpace ℝ (Fin 0))] at hab
    have hφ' : ContDiffOn ℝ 1 φ W := fun x hx => (hφ x hx).contDiffAt.contDiffWithinAt
    have hfin : Module.finrank ℝ (Conf ι ν × Conf ι ν) =
        Module.finrank ℝ ((Fin ν → ℝ) × (Fin ν → ℝ)) := L.toLinearEquiv.finrank_eq
    have h3 := avpt_hypersurface_null hO hO0 z ht (W := L.symm ⁻¹' W) (φ := φ ∘ L.symm)
      (hW.preimage L.symm.continuous) (hφ'.comp L.symm.contDiff.contDiffOn fun x hx => hx) (by
        intro x hx h0
        obtain ⟨a, b, hab, hL⟩ := hd (L.symm x) hx h0
        refine ⟨avptCoord M b, ?_⟩
        have h4 : DifferentiableAt ℝ φ (L.symm x) := (hφ _ hx).differentiableAt
        have h5 : L.symm (avptCoord M b, 0) = (b, 0) := by
          rw [ContinuousLinearEquiv.symm_apply_eq]
          simp [L]
        rw [fderiv_comp x h4 L.symm.differentiableAt, L.symm.fderiv]
        change fderiv ℝ φ (L.symm x) (L.symm (avptCoord M b, 0)) ≠ 0
        rw [h5, hL]
        simpa [massInner] using hab.ne)
    have hdim : (0 : ℝ) ≤ (Module.finrank ℝ ((Fin ν → ℝ) × (Fin ν → ℝ)) : ℝ) - 1 := by
      have : Nonempty (Fin ν) := ⟨⟨0, hν⟩⟩
      have h1 : 1 ≤ Module.finrank ℝ ((Fin ν → ℝ) × (Fin ν → ℝ)) := Module.finrank_pos
      have : (1 : ℝ) ≤ Module.finrank ℝ ((Fin ν → ℝ) × (Fin ν → ℝ)) := by exact_mod_cast h1
      linarith
    have h6 := avpt_null_preimage L hdim h3
    rw [hfin]
    refine measure_mono_null ?_ h6
    rintro x ⟨hxW, h0, hxA⟩
    refine ⟨?_, ?_, hAL hxA⟩
    · simpa using hxW
    · simpa using h0
  · have h2 : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)).map L (avptAvoid O z t) = 0 := by
      have h3 : ((Measure.addHaar : Measure (Conf ι ν × Conf ι ν)).map L).IsAddHaarMeasure :=
        L.isAddHaarMeasure_map _
      have h4 : ((volume : Measure (Fin ν → ℝ)).prod
          (volume : Measure (Fin ν → ℝ))).IsAddHaarMeasure :=
        Measure.prod.instIsAddHaarMeasure _ _
      exact Measure.absolutelyContinuous_isAddHaarMeasure _ _ (avpt_volume_null hO hO0 z ht)
    rw [Measure.map_apply L.continuous.measurable (avpt_isClosed hO z t).measurableSet] at h2
    exact measure_mono_null hAL h2

/-! ### Settled systems -/

omit [Fintype ι] [LinearOrder ι] in
/-- A sequence of points has a limit point modulo the lattice of the periods. -/
theorem avpt_exists_limit (y : ℕ → EuclideanSpace ℝ (Fin ν)) :
    ∃ (n : ℕ → Fin ν → ℤ) (y₀ : EuclideanSpace ℝ (Fin ν)), ∀ ε > (0 : ℝ),
      ∃ᶠ k in atTop, ‖y k - M.shiftVec (n k) - y₀‖ < ε := by
  let n : ℕ → Fin ν → ℤ := fun k s => ⌊y k s / M.period s⌋
  let K : Set (EuclideanSpace ℝ (Fin ν)) := WithLp.toLp 2 '' Icc (0 : Fin ν → ℝ) M.period
  have hK : IsCompact K := isCompact_Icc.image (PiLp.continuous_toLp 2 _)
  have hmem : ∀ k, y k - M.shiftVec (n k) ∈ K := by
    intro k
    refine ⟨fun s => y k s - n k s * M.period s, ⟨fun s => ?_, fun s => ?_⟩, ?_⟩
    · have hP := avpt_period_pos (M := M) s
      have h1 := (le_div_iff₀ hP).1 (Int.floor_le (y k s / M.period s))
      simpa [n] using h1
    · have hP := avpt_period_pos (M := M) s
      have h1 := (div_lt_iff₀ hP).1 (Int.lt_floor_add_one (y k s / M.period s))
      simp only [n]
      linarith
    · ext s
      simp [avpt_shiftVec_apply]
  obtain ⟨y₀, -, θ, hθ, hlim⟩ := hK.tendsto_subseq hmem
  refine ⟨n, y₀, fun ε hε => ?_⟩
  have h1 : ∀ᶠ m in atTop, ‖y (θ m) - M.shiftVec (n (θ m)) - y₀‖ < ε := by
    filter_upwards [Metric.tendsto_nhds.1 hlim ε hε] with m hm
    simpa [dist_eq_norm] using hm
  exact hθ.tendsto_atTop.frequently h1.frequently

/-- The case of a settled system. -/
theorem avpt_settled [Nonempty ι] (hν : 2 ≤ ν) (hin : SemialgebraicGraphs) (hM : M.Settled)
    (hN : 2 ≤ Fintype.card ι) (i : ι) {t : ℕ → ℝ} {y : ℕ → EuclideanSpace ℝ (Fin ν)}
    (ht : Tendsto t atTop atTop) (hy : ∀ k, ∃ q, M.UStrict q ∧ ‖q i - y k‖ ≤ M.radius / 2)
    {A : Set (Conf ι ν × Conf ι ν)} (hA : ∀ x ∈ A, M.UStrict x.1 ∧ ∃ q v,
      M.OrbitOf (Ici 0) q v x ∧ ∀ k, 0 ≤ t k → ∀ n, M.radius ≤ ‖q (t k) i - y k - M.shiftVec n‖) :
    M.Thin (A \ {x | M.UStrict x.1 ∧ ¬ M.WindowLater x}) ∧
      (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) A = 0 := by
  have hr := M.radius_pos
  obtain ⟨n, y₀, hlim⟩ := avpt_exists_limit (M := M) y
  have hfreq := hlim (M.radius / 8) (by positivity)
  let O : Set (Conf ι ν) := ⋃ m : Fin ν → ℤ, {q | ‖q i - y₀ - M.shiftVec m‖ < 3 * M.radius / 4}
  have hO : IsOpen O := isOpen_iUnion fun m => isOpen_lt (by fun_prop) continuous_const
  have hinv : M.LatticeInvariant O := by
    intro m q hq
    obtain ⟨m', hm'⟩ := mem_iUnion.1 hq
    refine mem_iUnion.2 ⟨m' + m i, ?_⟩
    have h1 : q i + M.shiftVec (m i) - y₀ - M.shiftVec (m' + m i) =
        q i - y₀ - M.shiftVec m' := by
      rw [avpt_shiftVec_add]; abel
    change ‖q i + M.shiftVec (m i) - y₀ - M.shiftVec (m' + m i)‖ < _
    rw [h1]
    exact hm'
  have hne : ∃ q ∈ O, M.UStrict q := by
    obtain ⟨k, hk⟩ := hfreq.exists
    obtain ⟨q, hq, hqy⟩ := hy k
    refine ⟨q, mem_iUnion.2 ⟨n k, ?_⟩, hq⟩
    have h1 : q i - y₀ - M.shiftVec (n k) = (q i - y k) + (y k - M.shiftVec (n k) - y₀) := by
      abel
    change ‖_‖ < _
    rw [h1]
    have h2 := norm_add_le (q i - y k) (y k - M.shiftVec (n k) - y₀)
    linarith
  let Θ : Set ℝ := {u | ∃ k, t k = u ∧ ‖y k - M.shiftVec (n k) - y₀‖ < M.radius / 8}
  have hΘ : ∀ a, ∃ u ∈ Θ, a < u := by
    intro a
    obtain ⟨k, hk, hak⟩ := (hfreq.and_eventually (ht.eventually_gt_atTop a)).exists
    exact ⟨t k, ⟨k, rfl, hk⟩, hak⟩
  have havoid : ∀ q : ℝ → Conf ι ν,
      (∀ k, 0 ≤ t k → ∀ n, M.radius ≤ ‖q (t k) i - y k - M.shiftVec n‖) →
      ∀ u ∈ Θ, 0 < u → q u ∉ O := by
    rintro q hq _ ⟨k, rfl, hk⟩ h0 hmem
    obtain ⟨m, hm⟩ := mem_iUnion.1 hmem
    have hm' : ‖q (t k) i - y₀ - M.shiftVec m‖ < 3 * M.radius / 4 := hm
    have h1 := hq k h0.le (m - n k)
    have h2 : q (t k) i - y k - M.shiftVec (m - n k) =
        (q (t k) i - y₀ - M.shiftVec m) - (y k - M.shiftVec (n k) - y₀) := by
      rw [avpt_shiftVec_sub]; abel
    rw [h2] at h1
    have h3 := norm_sub_le (q (t k) i - y₀ - M.shiftVec m) (y k - M.shiftVec (n k) - y₀)
    linarith
  obtain ⟨N₀, ε₀, hε₀, hcoll⟩ := hM.collision
  obtain ⟨T, hT, hmix⟩ := hM.flow
  refine ⟨?_, ?_⟩
  · intro W φ hW hWi hφ hd
    have hφ' : ContDiffOn ℝ 1 φ W := fun x hx => (hφ x hx).contDiffAt.contDiffWithinAt
    refine measure_mono_null ?_ (avoiding_null hν hN hM.nondegenerate hin hε₀ hcoll hT hmix hW hWi
      hφ' (fun x hx h0 => hd x hx h0) hO hinv hne hΘ)
    rintro x ⟨hxW, h0, hxA, hxN⟩
    obtain ⟨hxs, q, v, horb, hav⟩ := hA x hxA
    have hwin : M.WindowLater x := by
      by_contra h
      exact hxN ⟨hxs, h⟩
    obtain ⟨q', v', horb', b, hb, hfree, hw⟩ := hwin
    refine ⟨hxW, h0, q', v', horb', ⟨b, hb, hfree, hw⟩, 0, fun u hu hu0 => ?_⟩
    have h1 : q' u = q u := (stab_regular_unique (T := u)
      (fun w hw => (regularOn_iff _ _ _).1 horb'.1 w hw.1)
      (fun w hw => (regularOn_iff _ _ _).1 horb.1 w hw.1)
      ((congrArg Prod.fst horb'.2).trans (congrArg Prod.fst horb.2).symm)
      ((congrArg Prod.snd horb'.2).trans (congrArg Prod.snd horb.2).symm) u ⟨hu0.le, le_rfl⟩).1
    rw [h1]
    exact havoid q hav u hu hu0
  · refine measure_mono_null ?_ (avoiding_volume_null (by omega) hN hT hmix hO hinv hne hΘ)
    intro x hx
    obtain ⟨hxs, q, v, horb, hav⟩ := hA x hx
    exact ⟨hxs, q, v, horb, 0, fun u hu hu0 => havoid q hav u hu hu0⟩

/-! ### The result -/

/-- A ball of a settled system, or a single free ball, comes near given points at given times that tend to
infinity, for almost every state and for almost every state on a hypersurface with a negative
quadratic form. -/
theorem avoid_points [Nonempty ι] (hν : 2 ≤ ν) (hin : SemialgebraicGraphs)
    (hM : M.Settled ∧ 2 ≤ Fintype.card ι ∨ Fintype.card ι = 1) :
    ∃ N : Set (Conf ι ν × Conf ι ν), (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) N = 0 ∧
      ∀ (i : ι) (t : ℕ → ℝ) (y : ℕ → EuclideanSpace ℝ (Fin ν)), Tendsto t atTop atTop →
        (∀ k, ∃ q, M.UStrict q ∧ ‖q i - y k‖ ≤ M.radius / 2) →
        ∀ A : Set (Conf ι ν × Conf ι ν), (∀ x ∈ A, M.UStrict x.1 ∧ ∃ q v, M.OrbitOf (Ici 0) q v x ∧
          ∀ k, 0 ≤ t k → ∀ n, M.radius ≤ ‖q (t k) i - y k - M.shiftVec n‖) →
        M.Thin (A \ N) ∧ (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) A = 0 := by
  rcases hM with ⟨hs, hN⟩ | h1
  · refine ⟨{x | M.UStrict x.1 ∧ ¬ M.WindowLater x}, ?_, ?_⟩
    · refine measure_mono_null ?_ (ae_iff.1 hs.window)
      rintro x ⟨h1, h2⟩ h3
      exact h2 (h3 h1)
    · intro i t y ht hy A hA
      exact avpt_settled hν hin hs hN i ht hy hA
  · refine ⟨∅, measure_empty, ?_⟩
    intro i t y ht _ A hA
    rw [sdiff_empty]
    exact avpt_single h1 i y ht fun x hx => (hA x hx).2

end Avpt

alias avoid_points := Avpt.avoid_points

end Model

end HardBallsBox
