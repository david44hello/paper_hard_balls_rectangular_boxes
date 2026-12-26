-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.ModeDefs
public import HardBallsBox.Proofs.ModeBase
public import HardBallsBox.Proofs.BalancedNeutral
public import HardBallsBox.Proofs.TailAntipodal
public import HardBallsBox.Proofs.ConstantRank

/-!
# Windows in the smaller systems from generic ranks

A state whose orbit has exactly a given type is mapped, for every cluster, to a state of a smaller
system with a rich orbit, and, for both halves of an antipodal pair, to a state of two balls on a
torus. A word of the original system is mapped to words of these smaller systems, and its neutral
vectors to neutral vectors.

For two balls on a torus one hit already determines the neutral space. For a cluster there are states
arbitrarily near whose image has only the line of its velocity as neutral space. Since the
dimension of the neutral space in the original system does not drop near the given state, every
neutral vector there is a limit of neutral vectors of the nearby states. Hence its image is a
multiple of the image of the velocity, up to common translations. Every neutral vector of the smaller
system extends by zero to the other balls, so the given state has a window in every cluster.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology Module
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Wnge

/-! ### Kernels of continuous families of linear maps -/

section Kernels

variable {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- When the dimension of the kernels does not drop near `x₀`, every vector of the kernel at `x₀` is a
limit of vectors of the kernels nearby. -/
theorem wnge_ker_near {A : X → E →L[ℝ] F} {x₀ : X} (hA : ContinuousAt A x₀)
    (hd : ∀ᶠ x in 𝓝 x₀, finrank ℝ (LinearMap.ker (A x₀).toLinearMap) ≤
      finrank ℝ (LinearMap.ker (A x).toLinearMap)) {u₀ : E} (hu : A x₀ u₀ = 0) {U : Set E}
    (hU : U ∈ 𝓝 u₀) : ∀ᶠ x in 𝓝 x₀, ∃ u ∈ U, A x u = 0 := by
  have hcomp : CompleteSpace E := FiniteDimensional.completeSpace ℝ E
  set K := LinearMap.ker (A x₀).toLinearMap with hK
  obtain ⟨Q, hQ⟩ := Submodule.ClosedComplemented.of_finiteDimensional (𝕜 := ℝ) K
  set P : E →L[ℝ] E := K.subtypeL ∘L Q with hP
  have hPK : ∀ v ∈ K, P v = v := fun v hv => congrArg Subtype.val (hQ ⟨v, hv⟩)
  have hAP : ∀ v, A x₀ (P v) = 0 := fun v => (Q v).2
  obtain ⟨L, hL, hPL⟩ : ∃ L : F →L[ℝ] E, (∀ v, L (A x₀ v) = v - P v) ∧ ∀ z, P (L z) = 0 := by
    set N := LinearMap.ker Q.toLinearMap with hN
    set B : N →ₗ[ℝ] F := (A x₀).toLinearMap ∘ₗ N.subtype with hB
    have hBi : LinearMap.ker B = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro v hv
      have h1 : (v : E) ∈ K := hv
      have h2 : Q (v : E) = 0 := v.2
      have h3 := hPK _ h1
      refine Subtype.ext ?_
      rw [← h3]
      change ((Q (v : E) : K) : E) = 0
      rw [h2]; rfl
    obtain ⟨G, hG⟩ := B.exists_leftInverse_of_injective hBi
    refine ⟨LinearMap.toContinuousLinearMap (N.subtype ∘ₗ G), fun v => ?_, fun z => ?_⟩
    · have h0 : v - P v ∈ N := by
        change Q (v - P v) = 0
        rw [map_sub]
        exact sub_eq_zero.2 (hQ (Q v)).symm
      have h1 : A x₀ v = B ⟨v - P v, h0⟩ := by
        change A x₀ v = A x₀ (v - P v)
        rw [map_sub, hAP, sub_zero]
      change ((G (A x₀ v) : N) : E) = v - P v
      rw [h1]
      exact congrArg Subtype.val (LinearMap.congr_fun hG _)
    · have h2 : Q ((G z : N) : E) = 0 := (G z).2
      change ((Q ((G z : N) : E) : K) : E) = 0
      rw [h2]; rfl
  set S : X → E →L[ℝ] E := fun x => L ∘L A x + P with hS
  have hSc : ContinuousAt S x₀ := (continuousAt_const.clm_comp hA).add continuousAt_const
  have hS₀ : S x₀ = 1 := by
    ext v
    change L (A x₀ v) + P v = v
    rw [hL, sub_add_cancel]
  have hSu : ∀ᶠ x in 𝓝 x₀, IsUnit (S x) := by
    refine hSc (Units.isOpen.mem_nhds ?_)
    change IsUnit (S x₀)
    rw [hS₀]
    exact isUnit_one
  have hSi : ContinuousAt (fun x => Ring.inverse (S x) u₀) x₀ := by
    have h1 : ContinuousAt (Ring.inverse : (E →L[ℝ] E) → _) (S x₀) := by
      rw [hS₀]
      exact NormedRing.inverse_continuousAt (1 : (E →L[ℝ] E)ˣ)
    exact (ContinuousAt.comp (g := Ring.inverse) (f := S) h1 hSc).clm_apply continuousAt_const
  have hU' : ∀ᶠ x in 𝓝 x₀, Ring.inverse (S x) u₀ ∈ U := by
    refine hSi (?_ : U ∈ 𝓝 (Ring.inverse (S x₀) u₀))
    rw [hS₀, Ring.inverse_one]
    exact hU
  filter_upwards [hSu, hU', hd] with x hx hxU hdx
  refine ⟨_, hxU, ?_⟩
  set u := Ring.inverse (S x) u₀ with hu'
  have h1 : L (A x u) + P u = u₀ := DFunLike.congr_fun (Ring.mul_inverse_cancel _ hx) u₀
  have h2 : P u = u₀ := by
    have h3 := congrArg P h1
    rw [map_add, hPL, zero_add, hPK u₀ hu, hPK (P u) (Q u).2] at h3
    exact h3
  have h4 : L (A x u) = 0 := by rw [h2] at h1; exact add_eq_right.1 h1
  -- the kernels of `A x` and of `L ∘ A x` are equal
  have hinj : Function.Injective (S x) := by
    intro v w hvw
    have h5 : ∀ v, Ring.inverse (S x) (S x v) = v := fun v =>
      DFunLike.congr_fun (Ring.inverse_mul_cancel _ hx) v
    rw [← h5 v, ← h5 w, hvw]
  have hle : LinearMap.ker (A x).toLinearMap ≤ LinearMap.ker (L ∘L A x).toLinearMap := by
    intro v hv
    have h5 : A x v = 0 := hv
    change L (A x v) = 0
    rw [h5, map_zero]
  have hmap : (LinearMap.ker (L ∘L A x).toLinearMap).map (S x).toLinearMap ≤ K := by
    rintro _ ⟨v, hv, rfl⟩
    have h5 : L (A x v) = 0 := hv
    change L (A x v) + P v ∈ K
    rw [h5, zero_add]
    exact (Q v).2
  have hfr : finrank ℝ (LinearMap.ker (L ∘L A x).toLinearMap) ≤
      finrank ℝ (LinearMap.ker (A x).toLinearMap) := by
    refine le_trans ?_ hdx
    rw [LinearEquiv.finrank_eq (Submodule.equivMapOfInjective (S x).toLinearMap hinj _)]
    exact Submodule.finrank_mono hmap
  have h6 : u ∈ LinearMap.ker (A x).toLinearMap := by
    rw [Submodule.eq_of_le_of_finrank_le hle hfr]
    exact h4
  exact h6

end Kernels

/-! ### The neutral dimension is upper semicontinuous -/

section Semicontinuity

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} {n : ℕ}
  {cs : Fin n → M.Contact} {x : Conf ι ν × Conf ι ν}

/-- Near a state that follows a word the neutral spaces of the word are the kernels of a continuous
family of linear maps. -/
theorem wnge_exists_family (h : FollowsWord cs x) :
    ∃ A : Conf ι ν × Conf ι ν → (Conf ι ν →L[ℝ] ((Fin ν → ℝ) × (Fin n → EuclideanSpace ℝ (Fin ν)))),
      ContinuousAt A x ∧ ∀ᶠ y in 𝓝 x, LinearMap.ker (A y).toLinearMap =
        vneutral (fun i => (cs i).e) (pmap cs y) n := by
  obtain ⟨A, hA, hker⟩ := exists_analytic_neutral (M := M) (fun i => (cs i).e) n
  refine ⟨fun y => A (pmap cs y), ?_, ?_⟩
  · obtain ⟨h1, h2, -⟩ := pmap_props cs h
    exact ContinuousAt.comp (g := A) (f := pmap cs) (hA _ fun i hi => (h2 i hi).1).continuousAt
      h1.continuousAt
  · filter_upwards [(isOpen_followsWord cs).mem_nhds h] with y hy
    exact hker _ (pmap_props cs hy).2.1

theorem wnge_neutralDim_le (h : FollowsWord cs x) :
    ∀ᶠ y in 𝓝 x, neutralDim cs y ≤ neutralDim cs x := by
  obtain ⟨A, hA, hker⟩ := wnge_exists_family h
  filter_upwards [hker, crank_eventually_le hA] with y h1 h2
  have h3 := LinearMap.finrank_range_add_finrank_ker (A x).toLinearMap
  have h4 := LinearMap.finrank_range_add_finrank_ker (A y).toLinearMap
  rw [hker.self_of_nhds] at h3
  rw [h1] at h4
  unfold neutralDim
  omega

/-- When the ranks are generic, neutral vectors are limits of neutral vectors of the states nearby. -/
theorem wnge_neutral_near (h : FollowsWord cs x)
    (hg : ∀ᶠ y in 𝓝 x, neutralDim cs x ≤ neutralDim cs y) {u₀ : Conf ι ν}
    (hu : u₀ ∈ vneutral (fun i => (cs i).e) (pmap cs x) n) {U : Set (Conf ι ν)} (hU : U ∈ 𝓝 u₀) :
    ∀ᶠ y in 𝓝 x, ∃ u ∈ U, u ∈ vneutral (fun i => (cs i).e) (pmap cs y) n := by
  obtain ⟨A, hA, hker⟩ := wnge_exists_family h
  have h1 : ∀ᶠ y in 𝓝 x, finrank ℝ (LinearMap.ker (A x).toLinearMap) ≤
      finrank ℝ (LinearMap.ker (A y).toLinearMap) := by
    filter_upwards [hker, hg] with y h2 h3
    rw [h2, hker.self_of_nhds]
    exact h3
  have h2 : A x u₀ = 0 := by
    have h3 : u₀ ∈ LinearMap.ker (A x).toLinearMap := by rw [hker.self_of_nhds]; exact hu
    exact h3
  filter_upwards [hker, wnge_ker_near hA h1 h2 hU] with y h3 ⟨u, h4, h5⟩
  refine ⟨u, h4, ?_⟩
  rw [← h3]
  exact h5

end Semicontinuity

/-! ### Common drifts and flat vectors -/

section Drift

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

open Bneu Rfam

theorem wnge_internal_add (V W : Conf ι ν) :
    M.internalFun (V + W) = M.internalFun V + M.internalFun W := by
  ext i s
  change (V + W) i s - (if s ∈ M.box then 0 else (∑ j, M.mass j * (V + W) j s) / ∑ j, M.mass j) =
    (V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j) +
      (W i s - if s ∈ M.box then 0 else (∑ j, M.mass j * W j s) / ∑ j, M.mass j)
  by_cases hs : s ∈ M.box
  · simp [hs]
  · simp [hs, mul_add, Finset.sum_add_distrib, add_div]; ring

theorem wnge_internal_smul (a : ℝ) (V : Conf ι ν) :
    M.internalFun (a • V) = a • M.internalFun V := by
  ext i s
  change (a • V) i s - (if s ∈ M.box then 0 else (∑ j, M.mass j * (a • V) j s) / ∑ j, M.mass j) =
    a * (V i s - if s ∈ M.box then 0 else (∑ j, M.mass j * V j s) / ∑ j, M.mass j)
  by_cases hs : s ∈ M.box
  · simp [hs]
  · have h : ∑ j, M.mass j * (a * V j s) = a * ∑ j, M.mass j * V j s := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => by ring
    simp [hs, h]; ring

theorem wnge_internal_of_mem {V : Conf ι ν} (hV : V ∈ M.velSpace) : M.internalFun V = V := by
  ext i s
  rw [bneu_internal_apply]
  by_cases hs : s ∈ M.box
  · simp [hs]
  · simp [hs, hV s hs]

theorem wnge_internal_mem (V : Conf ι ν) : M.internalFun V ∈ M.velSpace := by
  rcases isEmpty_or_nonempty ι with h | h
  · intro s _
    exact Finset.sum_of_isEmpty _
  · exact bneu_internal_mem M V

theorem wnge_internal_common {V : Conf ι ν} (hV : V ∈ M.commonSpace) : M.internalFun V = 0 := by
  ext i s
  rw [bneu_internal_apply]
  change _ = (0 : ℝ)
  by_cases hs : s ∈ M.box
  · simp [hs, hV.1 s hs i]
  · have : Nonempty ι := ⟨i⟩
    have hm : 0 < ∑ i, M.mass i := Finset.sum_pos (fun i _ => M.mass_pos i) Finset.univ_nonempty
    have h1 : ∑ j, M.mass j * V j s = (∑ j, M.mass j) * V i s := by
      rw [Finset.sum_mul]
      exact Finset.sum_congr rfl fun j _ => by rw [hV.2 s hs j i]
    rw [h1]
    simp only [hs, ite_false]
    field_simp
    ring

theorem wnge_sub_internal_mem (V : Conf ι ν) : V - M.internalFun V ∈ M.commonSpace := by
  refine ⟨fun s hs i => ?_, fun s hs i j => ?_⟩
  · change V i s - M.internalFun V i s = 0
    rw [bneu_internal_apply]; simp [hs]
  · change V i s - M.internalFun V i s = V j s - M.internalFun V j s
    rw [bneu_internal_apply, bneu_internal_apply]; simp [hs]

/-- Vectors without relative projections are common translations. -/
theorem wnge_common_of_rel (hN : 2 ≤ Fintype.card ι) {d : Conf ι ν}
    (h : ∀ e : M.Symbol, e.relVel d = 0) : d ∈ M.commonSpace := by
  have key : ∀ (e : M.Symbol) (s : Fin ν), d e.i s - ((e.ε s : ℤ) : ℝ) * d e.j s = 0 := by
    intro e s
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin ν) => z s) (h e)
    exact h1
  have hone : ∀ i j : ι, i ≠ j → ∀ s, d i s = d j s := by
    intro i j hij s
    have h1 := key ⟨i, j, fun _ => 1, hij, fun _ _ => rfl⟩ s
    simp only [Units.val_one, Int.cast_one, one_mul] at h1
    linarith
  refine ⟨fun s hs i => ?_, fun s _ i j => ?_⟩
  · obtain ⟨j, hj⟩ : ∃ j, j ≠ i := Fintype.exists_ne_of_one_lt_card (by omega) i
    have h1 := key ⟨i, j, fun t => if t = s then -1 else 1, hj.symm, fun t ht => by
      have h2 : t ≠ s := fun h3 => ht (h3 ▸ hs)
      simp [h2]⟩ s
    simp only [ite_true, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one] at h1
    have h2 := hone i j hj.symm s
    linarith
  · rcases eq_or_ne i j with rfl | hij
    · rfl
    · exact hone i j hij s

theorem wnge_internal_congr (hN : 2 ≤ Fintype.card ι) {a b : Conf ι ν} (h : SameRel M a b) :
    M.internalFun a = M.internalFun b := by
  have h1 : a - b ∈ M.commonSpace := wnge_common_of_rel hN fun e => by
    rw [map_sub, h e, sub_self]
  have h2 := wnge_internal_add (M := M) b (a - b)
  rwa [add_sub_cancel, wnge_internal_common h1, add_zero] at h2

/-- Membership in the span of the velocity and of the common translations. -/
theorem wnge_mem_flatSpace {w V : Conf ι ν} :
    w ∈ M.flatSpace V ↔ M.internalFun w ∈ Submodule.span ℝ {M.internalFun V} := by
  constructor
  · intro h
    obtain ⟨a, ha, k, hk, rfl⟩ := Submodule.mem_sup.1 h
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 ha
    rw [wnge_internal_add, wnge_internal_smul, wnge_internal_common hk, add_zero]
    exact Submodule.mem_span_singleton.2 ⟨c, rfl⟩
  · intro h
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h
    have h1 : w = c • V + ((w - M.internalFun w) - c • (V - M.internalFun V)) := by
      rw [← hc]; module
    rw [h1]
    exact Submodule.add_mem_sup (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self _))
      (Submodule.sub_mem _ (wnge_sub_internal_mem w)
        (Submodule.smul_mem _ _ (wnge_sub_internal_mem V)))

theorem wnge_flat_congr (hN : 2 ≤ Fintype.card ι) {w w' V : Conf ι ν} (h : SameRel M w w') :
    w ∈ M.flatSpace V ↔ w' ∈ M.flatSpace V := by
  rw [wnge_mem_flatSpace, wnge_mem_flatSpace, wnge_internal_congr hN h]

/-- A flat vector has relative projections that are a fixed multiple of the relative velocities. -/
theorem wnge_flat_rel {w V : Conf ι ν} (h : w ∈ M.flatSpace V) :
    ∃ c : ℝ, ∀ e : M.Symbol, e.relVel (w - c • V) = 0 := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (wnge_mem_flatSpace.1 h)
  refine ⟨c, fun e => ?_⟩
  rw [map_sub, map_smul, ← bneu_internal_sameRel M w e, ← hc, map_smul,
    bneu_internal_sameRel M V e, sub_self]

/-- The internal velocity is neutral. -/
theorem wnge_internal_neutral (w : M.Word) (V : Conf ι ν) : M.internalFun V ∈ Word.neutral w V := by
  rw [← neutral_congr w _ _ (bneu_internal_sameRel M V)]
  exact Word.self_mem_neutral _ (wnge_internal_mem V)

/-- A neutral space of dimension at most one is the line of the internal velocity. -/
theorem wnge_span {w : M.Word} {V : Conf ι ν} (h : finrank ℝ (Word.neutral w V) ≤ 1)
    (h0 : M.internalFun V ≠ 0) :
    Word.neutral w V = Submodule.span ℝ {M.internalFun V} := by
  symm
  refine Submodule.eq_of_le_of_finrank_le ?_ ?_
  · rw [Submodule.span_singleton_le_iff_mem]
    exact wnge_internal_neutral w V
  · rwa [finrank_span_singleton h0]

/-- For two balls on a torus one hit determines the neutral space. -/
theorem wnge_torus_line (hN : Fintype.card ι = 2) (hbox : M.box = ∅) {q V : Conf ι ν} {s : ℝ}
    {l : List (M.Contact × ℝ)} (hl : l ≠ []) :
    Word.neutral (wordOf q V s l) V = Submodule.span ℝ {M.internalFun V} := by
  refine le_antisymm (fun u hu => ?_) ?_
  · cases l with
    | nil => exact absurd rfl hl
    | cons a l =>
      obtain ⟨h1, h2, -⟩ := Word.mem_neutral_cons.1 hu
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 h2
      have h3 : ∀ s, u a.1.e.i s - u a.1.e.j s = c * (V a.1.e.i s - V a.1.e.j s) := by
        intro s
        have h4 := congrArg (fun z : EuclideanSpace ℝ (Fin ν) => z s) hc
        change c * a.1.e.relVel V s = a.1.e.relVel u s at h4
        rw [relVel_apply, relVel_apply, a.1.e.parity s (by rw [hbox]; simp)] at h4
        simp only [Units.val_one, Int.cast_one, one_mul] at h4
        exact h4.symm
      have htwo : ∀ k : ι, k = a.1.e.i ∨ k = a.1.e.j := by
        intro k
        by_contra! hk
        have h5 : ({k, a.1.e.i, a.1.e.j} : Finset ι).card ≤ 2 := hN ▸ Finset.card_le_univ _
        rw [Finset.card_eq_three.2 ⟨k, a.1.e.i, a.1.e.j, hk.1, hk.2, a.1.e.ne, rfl⟩] at h5
        omega
      have h6 : SameRel M u (c • V) := by
        intro e
        ext s
        rw [relVel_apply, relVel_apply, e.parity s (by rw [hbox]; simp)]
        have h7 := h3 s
        have h8 : ∀ k, (c • V) k s = c * V k s := fun _ => rfl
        rw [h8, h8]
        simp only [Units.val_one, Int.cast_one, one_mul]
        rcases htwo e.i with hi | hi <;> rcases htwo e.j with hj | hj
        · exact absurd (hi.trans hj.symm) e.ne
        · rw [hi, hj]; linarith
        · rw [hi, hj]; linarith
        · exact absurd (hi.trans hj.symm) e.ne
      rw [← wnge_internal_of_mem h1, wnge_internal_congr hN.ge h6, wnge_internal_smul]
      exact Submodule.mem_span_singleton.2 ⟨c, rfl⟩
  · rw [Submodule.span_singleton_le_iff_mem]
    exact wnge_internal_neutral _ V

end Drift

/-- The neutral space of the word of a state. -/
@[expose] noncomputable def wngeNeut {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}
    (q V : Conf ι ν) (s : ℝ) (l : List (M.Contact × ℝ)) : Submodule ℝ (Conf ι ν) :=
  Word.neutral (wordOf q V s l) V

theorem wnge_neut_internal {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}
    {q V z : Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hz : z ∈ wngeNeut q V s l) :
    M.internalFun z = z := wnge_internal_of_mem (Word.neutral_le _ _ hz)

/-- The lift of a relative vector. -/
@[expose] noncomputable def wngeLift {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}
    (e : M.Symbol) (z : EuclideanSpace ℝ (Fin ν)) : Conf ι ν := e.lift z

/-! ### Longer words of the same state -/

section Prefix

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The contacts of a word are the first contacts of every longer word of the same state. -/
theorem wnge_prefix (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s s' : ℝ)
    (l' : List (M.Contact × ℝ)), Follows q V s l → Follows q V s' l' →
    totalTime s l < totalTime s' l' → ∃ k, l'.map Prod.fst = l.map Prod.fst ++ k := by
  induction l with
  | nil => intro q V s s' l' _ _ _; exact ⟨_, rfl⟩
  | cons a l ih =>
    intro q V s s' l' hF hF' hT
    obtain ⟨hs, h1, h2, h3, h4⟩ := hF
    cases l' with
    | nil =>
      exfalso
      obtain ⟨hs', h1'⟩ := hF'
      have h5 := h4.totalTime_pos
      rw [totalTime_cons, stab_totalTime_nil] at hT
      exact stab_not_strict h2 (h1' s ⟨hs, by linarith⟩)
    | cons b l' =>
      obtain ⟨hs', h1', h2', h3', h4'⟩ := hF'
      obtain rfl : s = s' := by
        rcases lt_trichotomy s s' with h | h | h
        · exact absurd (h1' s ⟨hs, h⟩) (stab_not_strict h2)
        · exact h
        · exact absurd (h1 s' ⟨hs', h⟩) (stab_not_strict h2')
      obtain ⟨c, x⟩ := a
      obtain ⟨c', x'⟩ := b
      obtain rfl : c = c' := by
        by_contra h
        exact (h2'.2 c h).ne' h2.1
      rw [totalTime_cons, totalTime_cons] at hT
      obtain ⟨k, hk⟩ := ih _ _ _ _ _ h4 h4' (by simpa using hT)
      exact ⟨k, by simp [hk]⟩

/-- A longer word of the same state has a smaller neutral space. -/
theorem wnge_neutral_prefix (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s s' : ℝ)
    (l' : List (M.Contact × ℝ)) (k : List M.Contact), Follows q V s l → Follows q V s' l' →
    l'.map Prod.fst = l.map Prod.fst ++ k →
    Word.neutral (wordOf q V s' l') V ≤ Word.neutral (wordOf q V s l) V := by
  induction l with
  | nil => intro q V s s' l' k _ _ _; exact Word.neutral_le _ _
  | cons a l ih =>
    intro q V s s' l' k hF hF' hk
    obtain ⟨hs, h1, h2, h3, h4⟩ := hF
    cases l' with
    | nil => simp at hk
    | cons b l' =>
      obtain ⟨hs', h1', h2', h3', h4'⟩ := hF'
      obtain rfl : s = s' := by
        rcases lt_trichotomy s s' with h | h | h
        · exact absurd (h1' s ⟨hs, h⟩) (stab_not_strict h2)
        · exact h
        · exact absurd (h1 s' ⟨hs', h⟩) (stab_not_strict h2')
      obtain ⟨c, x⟩ := a
      obtain ⟨c', x'⟩ := b
      simp only [List.map_cons, List.cons_append, List.cons.injEq] at hk
      obtain ⟨rfl, hk⟩ := hk
      intro u hu
      obtain ⟨h5, h6, h7⟩ := Word.mem_neutral_cons.1 hu
      exact Word.mem_neutral_cons.2 ⟨h5, h6, ih _ _ _ _ _ k h4 h4' hk h7⟩

end Prefix

/-! ### Images of words under a linear map to a smaller system -/

section Image

variable {ι κ : Type*} [Fintype ι] [LinearOrder ι] [Fintype κ] [LinearOrder κ] {ν : ℕ}
  {M : Model ι ν} {M' : Model κ ν}

/-- The contact `c` is seen by the smaller system as the contact `c'`. -/
structure WngeHit (π : Conf ι ν →ₗ[ℝ] Conf κ ν) (c : M.Contact) (c' : M'.Contact) : Prop where
  only : ∀ q, c.Only q → c'.Only (π q)
  inner : ∀ q V, inner ℝ (c'.rel (π q)) (c'.e.relVel (π V)) = inner ℝ (c.rel q) (c.e.relVel V)
  out : ∀ q V, c'.out (π q) (π V) = π (c.out q V)
  rel : ∀ u, c'.e.relVel (π u) = 0 ↔ c.e.relVel u = 0

/-- The contact `c` is not seen by the smaller system. -/
structure WngeMiss (M' : Model κ ν) (π : Conf ι ν →ₗ[ℝ] Conf κ ν) (c : M.Contact) : Prop where
  strict : ∀ q, c.Only q → M'.UStrict (π q)
  out : ∀ q V, π (c.out q V) = π V

theorem wnge_mem_span_iff {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    (R : E →ₗ[ℝ] F) (u v : E) : R u ∈ Submodule.span ℝ {R v} ↔ ∃ k : ℝ, R (u - k • v) = 0 := by
  rw [Submodule.mem_span_singleton]
  refine exists_congr fun k => ?_
  rw [map_sub, map_smul, sub_eq_zero, eq_comm]

theorem WngeHit.span_iff {π : Conf ι ν →ₗ[ℝ] Conf κ ν} {c : M.Contact} {c' : M'.Contact}
    (h : WngeHit π c c') (u v : Conf ι ν) :
    c'.e.relVel (π u) ∈ Submodule.span ℝ {c'.e.relVel (π v)} ↔
      c.e.relVel u ∈ Submodule.span ℝ {c.e.relVel v} := by
  rw [wnge_mem_span_iff, wnge_mem_span_iff]
  refine exists_congr fun k => ?_
  rw [← map_smul, ← map_sub, h.rel]

theorem wnge_out_of_rel {c : M.Contact} {u : Conf ι ν} (h : c.e.relVel u = 0) (q : Conf ι ν) :
    c.out q u = u := by
  rw [c.out_eq, h, inner_zero_right, mul_zero, zero_smul, sub_zero]

/-- A word whose contacts are either seen or not seen by the smaller system is mapped to a word of the
smaller system, neutral vectors are mapped to neutral vectors, and the vectors of `Z`, which the
other contacts do not see, are neutral if their images are neutral. -/
theorem wnge_image (π : Conf ι ν →ₗ[ℝ] Conf κ ν) (hs : ∀ q, M.UStrict q → M'.UStrict (π q))
    (P : M.Contact → Prop) (Z : Submodule ℝ (Conf ι ν)) (L : List M.Contact) :
    (∀ c ∈ L, P c → (∃ c' : M'.Contact, WngeHit π c c') ∧ ∀ q, ∀ u ∈ Z, c.out q u ∈ Z) →
    (∀ c ∈ L, ¬ P c → WngeMiss M' π c ∧ ∀ u ∈ Z, c.e.relVel u = 0) →
    ∃ L' : List M'.Contact, ((∃ c ∈ L, P c) → L' ≠ []) ∧
      ∀ (q V : Conf ι ν) (s : ℝ) (l : List (M.Contact × ℝ)), l.map Prod.fst = L → Follows q V s l →
        ∃ (s' : ℝ) (l' : List (M'.Contact × ℝ)), Follows (π q) (π V) s' l' ∧ l'.map Prod.fst = L' ∧
          totalTime s' l' = totalTime s l ∧
          (∀ u ∈ Word.neutral (wordOf q V s l) V, ∀ w ∈ M'.velSpace, Rfam.SameRel M' w (π u) →
            w ∈ Word.neutral (wordOf (π q) (π V) s' l') (π V)) ∧
          ∀ u ∈ Z, π u ∈ Word.neutral (wordOf (π q) (π V) s' l') (π V) →
            ∀ w ∈ M.velSpace, Rfam.SameRel M w u → w ∈ Word.neutral (wordOf q V s l) V := by
  classical
  induction L with
  | nil =>
    intro _ _
    refine ⟨[], fun ⟨c, hc, _⟩ => absurd hc List.not_mem_nil, ?_⟩
    rintro q V s l hl hF
    obtain rfl : l = [] := List.map_eq_nil_iff.1 hl
    obtain ⟨h1, h2⟩ := hF
    refine ⟨s, [], ⟨h1, fun u hu => ?_⟩, rfl, rfl, fun u _ w hw _ => hw, fun u _ _ w hw _ => hw⟩
    have h3 := hs _ (h2 u hu)
    rwa [map_add, map_smul] at h3
  | cons c L ih =>
    intro hH hM
    obtain ⟨L', hL', himg⟩ := ih (fun d hd => hH d (List.mem_cons_of_mem _ hd))
      fun d hd => hM d (List.mem_cons_of_mem _ hd)
    by_cases hc : P c
    · obtain ⟨⟨c', hcc⟩, hZ⟩ := hH c List.mem_cons_self hc
      refine ⟨c' :: L', fun _ => List.cons_ne_nil _ _, ?_⟩
      rintro q V s l hl hF
      cases l with
      | nil => simp at hl
      | cons a l =>
        obtain ⟨d, t⟩ := a
        simp only [List.map_cons, List.cons.injEq] at hl
        obtain ⟨rfl, hl⟩ := hl
        obtain ⟨h0, h1, h2, h3, h4⟩ := hF
        obtain ⟨s', l', g1, g2, g3, g4, g5⟩ := himg _ _ _ _ hl h4
        have hf : π q + s • π V = π (q + s • V) := by rw [map_add, map_smul]
        refine ⟨s, (c', s') :: l', ⟨h0, fun u hu => ?_, ?_, ?_, ?_⟩, by simp [g2], ?_, ?_, ?_⟩
        · have h5 := hs _ (h1 u hu)
          rwa [map_add, map_smul] at h5
        · rw [hf]; exact hcc.only _ h2
        · rw [hf, hcc.inner]; exact h3
        · rw [hf, hcc.out]; exact g1
        · rw [totalTime_cons, totalTime_cons]; simp only [g3]
        · intro u hu w hw hr
          obtain ⟨-, h5, h6⟩ := Word.mem_neutral_cons.1 hu
          refine Word.mem_neutral_cons.2 ⟨hw, ?_, ?_⟩
          · change c'.e.relVel w ∈ Submodule.span ℝ {c'.e.relVel (π V)}
            rw [hr c'.e]
            exact (hcc.span_iff u V).2 h5
          · change c'.out (π q + s • π V) w ∈ Word.neutral (wordOf (π q + s • π V)
              (c'.out (π q + s • π V) (π V)) s' l') (c'.out (π q + s • π V) (π V))
            have h7 : Rfam.SameRel M' (c'.out (π q + s • π V) w) (π (d.out (q + s • V) u)) := by
              rw [← hcc.out, hf]
              exact hr.refl _ _
            have h8 := g4 _ h6 _ (refl_mem_velSpace _ _ hw) h7
            rw [hf] at h8
            rw [hf, hcc.out]
            exact h8
        · intro u hu hu' w hw hr
          obtain ⟨-, h5, h6⟩ := Word.mem_neutral_cons.1 hu'
          refine Word.mem_neutral_cons.2 ⟨hw, ?_, ?_⟩
          · change d.e.relVel w ∈ Submodule.span ℝ {d.e.relVel V}
            rw [hr d.e]
            exact (hcc.span_iff u V).1 h5
          · refine g5 (d.out (q + s • V) u) (hZ _ u hu) ?_ _ (refl_mem_velSpace _ _ hw) (hr.refl _ _)
            change c'.out (π q + s • π V) (π u) ∈ Word.neutral (wordOf (π q + s • π V)
              (c'.out (π q + s • π V) (π V)) s' l') (c'.out (π q + s • π V) (π V)) at h6
            rw [hf, hcc.out, hcc.out] at h6
            exact h6
    · obtain ⟨hcm, hZ⟩ := hM c List.mem_cons_self hc
      refine ⟨L', fun ⟨d, hd, hd'⟩ => hL' ⟨d, ?_, hd'⟩, ?_⟩
      · rcases List.mem_cons.1 hd with rfl | hd
        · exact absurd hd' hc
        · exact hd
      rintro q V s l hl hF
      cases l with
      | nil => simp at hl
      | cons a l =>
        obtain ⟨d, t⟩ := a
        simp only [List.map_cons, List.cons.injEq] at hl
        obtain ⟨rfl, hl⟩ := hl
        obtain ⟨h0, h1, h2, h3, h4⟩ := hF
        obtain ⟨s', l', g1, g2, g3, g4, g5⟩ := himg _ _ _ _ hl h4
        have hf : π (q + s • V) = π q + s • π V := by rw [map_add, map_smul]
        simp only at g1 g3 g4 g5 h2 h3
        rw [hcm.out, hf] at g1 g4 g5
        have hfree : ∀ u ∈ Ioc 0 s, M'.UStrict (π q + u • π V) := by
          intro u hu
          rcases hu.2.eq_or_lt with rfl | h5
          · have h6 := hcm.strict _ h2
            rwa [hf] at h6
          · have h6 := hs _ (h1 u ⟨hu.1, h5⟩)
            rwa [map_add, map_smul] at h6
        obtain ⟨f1, -⟩ := Follows.prolong h0 hfree g1
        refine ⟨s + s', l', f1, g2, ?_, ?_, ?_⟩
        · rw [totalTime_cons]
          unfold totalTime at g3 ⊢
          simp only
          rw [← g3]; ring
        · intro u hu w hw hr
          obtain ⟨-, -, h6⟩ := Word.mem_neutral_cons.1 hu
          rw [Rfam.wordOf_prolong]
          refine g4 _ h6 w hw fun e => ?_
          have h7 : π (d.e.refl ((2 * M.radius)⁻¹ • d.rel (q + s • V)) u) = π u :=
            hcm.out (q + s • V) u
          rw [h7]
          exact hr e
        · intro u hu hu' w hw hr
          rw [Rfam.wordOf_prolong] at hu'
          have h5 : d.e.relVel w = 0 := by rw [hr d.e]; exact hZ u hu
          refine Word.mem_neutral_cons.2 ⟨hw, ?_, ?_⟩
          · change d.e.relVel w ∈ _
            rw [h5]; exact Submodule.zero_mem _
          · change d.out (q + s • V) w ∈ _
            rw [wnge_out_of_rel h5]
            exact g5 u hu hu' w hw hr

/-- Vectors whose relative projections are, for each contact of `P`, a fixed multiple of the relative
velocity are neutral, provided that contacts with different multiples do not see each other. -/
theorem wnge_linked_neutral {k : M.Contact → ℝ} {P : M.Contact → Prop}
    (hk : ∀ c c' : M.Contact, P c → P c' → k c = k c' ∨ ∀ z, c'.e.relVel (c.e.lift z) = 0)
    (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ) (u : Conf ι ν), (∀ a ∈ l, P a.1) →
    u ∈ M.velSpace → (∀ c, P c → c.e.relVel u = k c • c.e.relVel V) →
    u ∈ Word.neutral (wordOf q V s l) V := by
  induction l with
  | nil => intro q V s u _ hu _; exact hu
  | cons a l ih =>
    intro q V s u hP hu hr
    have ha := hP a List.mem_cons_self
    refine Word.mem_neutral_cons.2 ⟨hu, ?_, ?_⟩
    · exact Submodule.mem_span_singleton.2 ⟨k a.1, (hr a.1 ha).symm⟩
    · refine ih (q + s • V) (a.1.out (q + s • V) V) a.2 (a.1.out (q + s • V) u)
        (fun b hb => hP b (List.mem_cons_of_mem _ hb)) (refl_mem_velSpace _ _ hu) fun c hc => ?_
      rw [Contact.out_eq, Contact.out_eq, map_sub, map_sub, map_smul, map_smul, hr c hc]
      rcases hk a.1 c ha hc with h1 | h1
      · rw [hr a.1 ha, inner_smul_right, h1]
        module
      · rw [h1, smul_zero, smul_zero, sub_zero, sub_zero]

end Image

/-! ### Clusters -/

section Cluster

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem wnge_lift_of_ne (e : M.Symbol) (z : EuclideanSpace ℝ (Fin ν)) {k : ι} (hi : k ≠ e.i)
    (hj : k ≠ e.j) : e.lift z k = 0 := by
  have h1 : ∀ s, e.gen s k = 0 := by
    intro s
    change (Pi.single e.i _ : Conf ι ν) k - (Pi.single e.j _ : Conf ι ν) k = 0
    rw [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hj, sub_zero]
  change (e.redMass • ∑ s, z s • e.gen s) k = 0
  rw [Pi.smul_apply, Finset.sum_apply]
  simp [h1]

theorem wnge_part_unique (m : TailMode M) {V W : Finset ι} (hV : V ∈ m.parts) (hW : W ∈ m.parts)
    {i : ι} (hiV : i ∈ V) (hiW : i ∈ W) : V = W := by
  by_contra h
  exact Finset.disjoint_left.1 (m.disjoint V hV W hW h) hiV hiW

/-- The restriction to a cluster with the change of signs, as a signed embedding. -/
@[expose] def wngeEmb (m : TailMode M) (V : Finset ι) : Kind.SignedEmbedding M (m.small V) :=
  Kind.embedSub V (m.bal V) (m.bal_sub V) (fun k s => if s ∈ m.bal V then m.sign s k else 1)
    fun s hs k => by
      have h1 : s ∉ m.bal V := fun h => hs (m.bal_sub V h)
      simp [h1]

theorem wnge_proj_apply (m : TailMode M) (V : Finset ι) (p : Conf ι ν) (k : V) (s : Fin ν) :
    m.proj V p k s = if s ∈ m.bal V then ((m.sign s k : ℤ) : ℝ) * p k s else p k s := rfl

theorem wnge_emb_map (m : TailMode M) (V : Finset ι) (p : Conf ι ν) :
    (wngeEmb m V).map p = m.proj V p := by
  ext k s
  rw [Kind.SignedEmbedding.map_apply, wnge_proj_apply]
  change (((if s ∈ m.bal V then m.sign s k else 1 : ℤˣ) : ℤ) : ℝ) * p k s = _
  split_ifs <;> simp

/-- The configurations that vanish outside of a cluster. -/
@[expose] def wngeOut (ν : ℕ) (V : Finset ι) : Submodule ℝ (Conf ι ν) where
  carrier := {u | ∀ i ∉ V, u i = 0}
  zero_mem' := fun _ _ => rfl
  add_mem' := by
    intro a b ha hb i hi
    rw [Pi.add_apply, ha i hi, hb i hi, add_zero]
  smul_mem' := by
    intro c a ha i hi
    rw [Pi.smul_apply, ha i hi, smul_zero]

/-- The extension by zero to the balls outside of the cluster, with the change of signs. -/
@[expose] noncomputable def wngeExt (m : TailMode M) (V : Finset ι) (z : Conf V ν) : Conf ι ν :=
  fun i => if h : i ∈ V then
    WithLp.toLp 2 fun s => if s ∈ m.bal V then ((m.sign s i : ℤ) : ℝ) * z ⟨i, h⟩ s else z ⟨i, h⟩ s
  else 0

theorem wnge_ext_out (m : TailMode M) (V : Finset ι) (z : Conf V ν) :
    wngeExt m V z ∈ wngeOut ν V := fun i hi => by
  simp [wngeExt, hi]

theorem wnge_ext_proj (m : TailMode M) (V : Finset ι) (z : Conf V ν) :
    m.proj V (wngeExt m V z) = z := by
  ext k s
  have h1 : wngeExt m V z k s =
      if s ∈ m.bal V then ((m.sign s k : ℤ) : ℝ) * z k s else z k s := by
    unfold wngeExt
    rw [dite_eq_left k.2]
  rw [wnge_proj_apply, h1]
  split_ifs
  · linear_combination (z k s) * unit_sq (m.sign s k)
  · rfl

theorem wnge_ext_continuous (m : TailMode M) (V : Finset ι) :
    Continuous (wngeExt m V : Conf V ν → Conf ι ν) := by
  refine continuous_pi fun i => ?_
  by_cases hi : i ∈ V
  · simp only [wngeExt, hi, dite_true]
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
    by_cases hs : s ∈ m.bal V
    · simp only [hs, ite_true]; fun_prop
    · simp only [hs, ite_false]; fun_prop
  · simp only [wngeExt, hi, dite_false]
    exact continuous_const

theorem wnge_proj_continuous (m : TailMode M) (V : Finset ι) :
    Continuous (m.proj V : Conf ι ν → Conf V ν) := (m.proj V).continuous_of_finiteDimensional

theorem wnge_proj_strict (m : TailMode M) (V : Finset ι) (q : Conf ι ν) (h : M.UStrict q) :
    (m.small V).UStrict (m.proj V q) := by
  rw [← wnge_emb_map]
  exact (wngeEmb m V).map_strict h

theorem wnge_signDiag_eq_zero {τ : Fin ν → ℤˣ} {z : EuclideanSpace ℝ (Fin ν)} :
    Kind.signDiag τ z = 0 ↔ z = 0 := by
  rw [← norm_eq_zero, Kind.norm_signDiag, norm_eq_zero]

theorem wnge_proj_sameRel (m : TailMode M) (V : Finset ι) (u u' : Conf ι ν)
    (h : Rfam.SameRel M u u') : Rfam.SameRel (m.small V) (m.proj V u) (m.proj V u') := by
  intro e
  rw [← wnge_emb_map, ← wnge_emb_map, Kind.SignedEmbedding.relVel_map,
    Kind.SignedEmbedding.relVel_map, h]

/-- The contacts of a cluster come from the smaller system. -/
theorem wnge_exists_contact (m : TailMode M) {V : Finset ι} (hV : V ∈ m.parts) {c : M.Contact}
    (hc : c.e ∈ m.symbols) (hi : c.e.i ∈ V) : ∃ c', (wngeEmb m V).contact c' = c := by
  obtain ⟨W, hW, hi', hj, hb, -⟩ := hc
  obtain rfl := wnge_part_unique m hV hW hi hi'
  refine (wngeEmb m V).exists_contact c (k := ⟨c.e.i, hi⟩) (l := ⟨c.e.j, hj⟩) rfl rfl fun s hs => ?_
  change (if s ∈ m.bal V then m.sign s c.e.i else 1) * c.e.ε s *
    (if s ∈ m.bal V then m.sign s c.e.j else 1) = 1
  split_ifs with h
  · rw [hb s h]
    rcases Int.units_eq_one_or (m.sign s c.e.i) with h3 | h3 <;>
      rcases Int.units_eq_one_or (m.sign s c.e.j) with h4 | h4 <;> simp [h3, h4]
  · have h3 : s ∉ M.box := fun h4 => hs (Finset.mem_sdiff.2 ⟨h4, h⟩)
    rw [c.e.parity s h3, one_mul, one_mul]

theorem wnge_notMem (m : TailMode M) {V : Finset ι} (hV : V ∈ m.parts) {e : M.Symbol}
    (hc : e ∈ m.symbols) (hi : e.i ∉ V) : e.j ∉ V := by
  obtain ⟨W, hW, hi', hj, -⟩ := hc
  intro h
  obtain rfl := wnge_part_unique m hV hW h hj
  exact hi hi'

theorem wnge_cluster_hit (m : TailMode M) {V : Finset ι} (hV : V ∈ m.parts) {c : M.Contact}
    (hc : c.e ∈ m.symbols) (hi : c.e.i ∈ V) :
    ∃ c' : (m.small V).Contact, WngeHit (m.proj V) c c' := by
  obtain ⟨c', rfl⟩ := wnge_exists_contact m hV hc hi
  refine ⟨c', fun q h => ?_, fun q W => ?_, fun q W => ?_, fun u => ?_⟩
  · rw [← wnge_emb_map]; exact (wngeEmb m V).map_only h
  · rw [← wnge_emb_map, ← wnge_emb_map]; exact (wngeEmb m V).inner_rel_map c' q W
  · rw [← wnge_emb_map, ← wnge_emb_map, ← wnge_emb_map]; exact (wngeEmb m V).out_map c' q W
  · rw [← wnge_emb_map, Kind.SignedEmbedding.relVel_map, wnge_signDiag_eq_zero]; rfl

theorem wnge_cluster_miss (m : TailMode M) {V : Finset ι} (hV : V ∈ m.parts) {c : M.Contact}
    (hc : c.e ∈ m.symbols) (hi : c.e.i ∉ V) : WngeMiss (m.small V) (m.proj V) c := by
  have hj := wnge_notMem m hV hc hi
  have h1 : ∀ k, (wngeEmb m V).f k ≠ c.e.i ∧ (wngeEmb m V).f k ≠ c.e.j := fun k =>
    ⟨fun h => hi (h ▸ k.2), fun h => hj (h ▸ k.2)⟩
  refine ⟨fun q h => ?_, fun q W => ?_⟩
  · rw [← wnge_emb_map]; exact (wngeEmb m V).map_strict_of_only h1 h
  · rw [← wnge_emb_map, ← wnge_emb_map]; exact (wngeEmb m V).map_out_of_ne h1 q W

open Bneu in
/-- A cluster with a rich orbit in the smaller system: every sufficiently long word of the state gives a
window there, and for the states nearby the neutral vectors of this word are flat in the cluster. -/
theorem wnge_cluster (hν : 2 ≤ ν) {m : TailMode M} {V : Finset ι}
    (hrich : (m.small V).RichWordsTheorem) {q v : ℝ → Conf ι ν} {x : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x.1) (hq : M.OrbitOf (Ici 0) q v x) (hm : m.Exact q v 0)
    (hg : M.GenericRanks x) (hV : V ∈ m.parts) (h2 : 2 ≤ V.card) (hna : V ∉ m.anti) :
    ∃ T₀ : ℝ, ∀ T ≥ T₀, ∀ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l →
      totalTime s l = T → (∀ a ∈ l, a.1.e ∈ m.symbols) →
      (m.small V).HasWindow (m.proj V x.1, m.proj V x.2) ∧
        ∀ᶠ y in 𝓝 x, ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' →
          l'.map Prod.fst = l.map Prod.fst → ∀ w ∈ Word.neutral (wordOf y.1 y.2 s' l') y.2,
            m.proj V w ∈ (m.small V).flatSpace (m.proj V y.2) := by
  classical
  obtain ⟨hreg, rfl⟩ := hq
  have hN : 2 ≤ Fintype.card V := by rw [Fintype.card_coe]; exact h2
  have hne : Nonempty V := Fintype.card_pos_iff.1 (by omega)
  -- the orbit of the smaller system
  have hreg' : (m.small V).IsURegularTrajectoryOn (Ici 0)
      (fun t => m.proj V (q t)) (fun t => m.proj V (v t)) := by
    have h1 := (wngeEmb m V).trajectory hreg fun c hc => ?_
    · simpa only [wnge_emb_map] using h1
    have h3 : c.e ∈ m.symbols := by
      refine hm.1 ?_
      obtain ⟨τ, hτ, c₀, h2, h3⟩ := (mem_symbolsOn_iff hreg subset_rfl c.e).1 hc
      refine (mem_symbolsOn_iff hreg (fun t ht => le_of_lt ht) c.e).2 ⟨τ, ?_, c₀, h2, h3⟩
      refine lt_of_le_of_ne hτ ?_
      rintro rfl
      exact (hx c₀).ne' h3
    by_cases hi : c.e.i ∈ V
    · exact Or.inl (wnge_exists_contact m hV h3 hi)
    · have hj := wnge_notMem m hV h3 hi
      exact Or.inr fun k => ⟨fun h => hi (h ▸ k.2), fun h => hj (h ▸ k.2)⟩
  have h0' : (m.small V).IsFree (fun t => m.proj V (q t)) 0 :=
    ((ustrict_iff _).1 (wnge_proj_strict m V _ hx)).2
  obtain ⟨hv, T₀, hT₀, -, n, cs₀, s₀, l₀, hF₀, hTt₀, hl₀, hw₀, hfreq⟩ :=
    bneu_rich_state hν hN hrich hreg' h0' fun a _ => hm.2.1 V hV h2 hna a
  refine ⟨T₀ + 1, fun T hT s l hF hTl hsym => ?_⟩
  simp only at hF hv hfreq hF₀ hw₀ ⊢
  -- the images of the words with the contacts of `l`
  set L := l.map Prod.fst with hL
  have hsymL : ∀ c ∈ L, c.e ∈ m.symbols := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact hsym a ha
  obtain ⟨L', -, himg⟩ := wnge_image (M' := m.small V) (m.proj V) (wnge_proj_strict m V)
    (fun c => c.e.i ∈ V) (wngeOut ν V) L
    (fun c hc hi => ⟨wnge_cluster_hit m hV (hsymL c hc) hi, fun p u hu i hiV => by
      obtain ⟨W, hW, hi', hj, -⟩ := hsymL c hc
      obtain rfl := wnge_part_unique m hV hW hi hi'
      rw [c.out_eq, Pi.sub_apply, Pi.smul_apply, hu i hiV, wnge_lift_of_ne c.e _
        (show i ≠ c.e.i from fun h => hiV (by rw [h]; exact hi))
        (show i ≠ c.e.j from fun h => hiV (by rw [h]; exact hj)), smul_zero, sub_zero]⟩)
    (fun c hc hi => ⟨wnge_cluster_miss m hV (hsymL c hc) hi, fun u hu => by
      have hj := wnge_notMem m hV (hsymL c hc) hi
      ext s
      rw [relVel_apply, hu _ hi, hu _ hj]
      simp⟩)
  obtain ⟨s₁, l₁, f1, f2, f3, -, f5⟩ := himg _ _ _ _ rfl hF
  obtain ⟨k, hk⟩ := wnge_prefix l₀ _ _ _ _ l₁ hF₀ f1 (by rw [hTt₀, f3]; linarith)
  rw [f2, hl₀] at hk
  let csM : Fin L.length → M.Contact := L.get
  have hofn : List.ofFn csM = L := List.ofFn_get L
  have hwM : FollowsWord csM (q 0, v 0) := ⟨hx, s, l, hF, hofn.symm⟩
  -- the projection of the states
  have hπc : Continuous fun y : Conf ι ν × Conf ι ν => (m.proj V y.1, m.proj V y.2) :=
    ((wnge_proj_continuous m V).comp continuous_fst).prodMk
      ((wnge_proj_continuous m V).comp continuous_snd)
  have hint : Continuous fun u : Conf ι ν => (m.small V).internalFun (m.proj V u) :=
    (bneu_internal_continuous _).comp (wnge_proj_continuous m V)
  have hvne : ∀ᶠ y : Conf ι ν × Conf ι ν in 𝓝 (q 0, v 0),
      (m.small V).internalFun (m.proj V y.2) ≠ 0 :=
    (hint.comp continuous_snd).continuousAt.eventually_ne hv
  have hfreq' : ∃ᶠ y : Conf ι ν × Conf ι ν in 𝓝 (q 0, v 0),
      neutralDim cs₀ (m.proj V y.1, m.proj V y.2) = 1 := by
    let S : Conf V ν × Conf V ν → Conf ι ν × Conf ι ν := fun z =>
      (q 0 + wngeExt m V (z.1 - m.proj V (q 0)), v 0 + wngeExt m V (z.2 - m.proj V (v 0)))
    have hSc : Continuous S := by
      have h1 := wnge_ext_continuous m V
      exact (continuous_const.add (h1.comp (continuous_fst.sub continuous_const))).prodMk
        (continuous_const.add (h1.comp (continuous_snd.sub continuous_const)))
    have hz : wngeExt m V (0 : Conf V ν) = 0 := by
      ext i s
      by_cases hi : i ∈ V <;> simp [wngeExt, hi]
    have hS₀ : S (m.proj V (q 0), m.proj V (v 0)) = (q 0, v 0) := by
      simp only [S, sub_self, hz, add_zero]
    have h1 := hSc.tendsto (m.proj V (q 0), m.proj V (v 0))
    rw [hS₀] at h1
    refine h1.frequently (hfreq.mono fun z hz => ?_)
    have h3 : ∀ (p : Conf ι ν) (z : Conf V ν),
        m.proj V (p + wngeExt m V (z - m.proj V p)) = z := by
      intro p z
      rw [map_add, wnge_ext_proj, add_sub_cancel]
    simp only [S, h3]
    exact hz
  -- the images of the neutral vectors are multiples of the image of the velocity
  have key : ∀ u₀ ∈ vneutral (fun i => (csM i).e) (pmap csM (q 0, v 0)) L.length,
      (m.small V).internalFun (m.proj V u₀) ∈
        Submodule.span ℝ {(m.small V).internalFun (m.proj V (v 0))} := by
    intro u₀ hu₀
    obtain ⟨i₀, t₀, hit⟩ : ∃ i t, (m.small V).internalFun (m.proj V (v 0)) i t ≠ 0 := by
      by_contra! h
      exact hv (by ext i t; exact h i t)
    let Φ : (Conf ι ν × Conf ι ν) × Conf ι ν → Conf V ν := fun p =>
      ((m.small V).internalFun (m.proj V p.1.2) i₀ t₀) • (m.small V).internalFun (m.proj V p.2) -
        ((m.small V).internalFun (m.proj V p.2) i₀ t₀) • (m.small V).internalFun (m.proj V p.1.2)
    have hΦ : Continuous Φ := by
      have h1 : Continuous fun p : (Conf ι ν × Conf ι ν) × Conf ι ν =>
          (m.small V).internalFun (m.proj V p.1.2) :=
        hint.comp (continuous_snd.comp continuous_fst)
      have h2 : Continuous fun p : (Conf ι ν × Conf ι ν) × Conf ι ν =>
          (m.small V).internalFun (m.proj V p.2) := hint.comp continuous_snd
      have h3 : Continuous fun a : Conf V ν => a i₀ t₀ := by fun_prop
      exact ((h3.comp h1).smul h2).sub ((h3.comp h2).smul h1)
    have hlim : Φ ((q 0, v 0), u₀) = 0 := by
      by_contra hne0
      have h1 : {p | Φ p ≠ 0} ∈ 𝓝 ((q 0, v 0), u₀) := hΦ.continuousAt.eventually_ne hne0
      rw [nhds_prod_eq] at h1
      obtain ⟨O, hO, U, hU, hOU⟩ := Filter.mem_prod_iff.1 h1
      have h3 := wnge_neutral_near hwM (hg _ csM hwM) hu₀ hU
      have h4 : ∀ᶠ y : Conf ι ν × Conf ι ν in 𝓝 (q 0, v 0),
          FollowsWord cs₀ (m.proj V y.1, m.proj V y.2) :=
        hπc.continuousAt.eventually ((isOpen_followsWord cs₀).mem_nhds hw₀)
      obtain ⟨y, h5, ⟨u, huU, hu⟩, h6, h7, h8, h9⟩ := (hfreq'.and_eventually
        (h3.and (h4.and (hvne.and ((show ∀ᶠ y in 𝓝 (q 0, v 0), y ∈ O from hO).and
          ((isOpen_followsWord csM).mem_nhds hwM)))))).exists
      obtain ⟨hy0, sy, ly, hFy, hly⟩ := id h9
      rw [vneutral_pmap csM h9 hFy hly] at hu
      obtain ⟨s₂, l₂, g1, g2, -, g4, -⟩ := himg y.1 y.2 sy ly (hly.trans hofn) hFy
      have g5 := g4 u hu ((m.small V).internalFun (m.proj V u)) (wnge_internal_mem _)
        (bneu_internal_sameRel _ _)
      obtain ⟨-, s₃, l₃, g6, g7⟩ := id h6
      have g8 : (m.small V).internalFun (m.proj V u) ∈
          wngeNeut (m.proj V y.1) (m.proj V y.2) s₃ l₃ :=
        wnge_neutral_prefix l₃ _ _ _ _ l₂ k g6 g1 (by rw [g2, hk, g7]) g5
      have g9 : wngeNeut (m.proj V y.1) (m.proj V y.2) s₃ l₃ =
          Submodule.span ℝ {(m.small V).internalFun (m.proj V y.2)} :=
        (vneutral_pmap cs₀ h6 g6 g7).symm.trans (bneu_span h6 h5 h7)
      rw [g9] at g8
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 g8
      refine hOU (show (y, u) ∈ O ×ˢ U from ⟨h8, huU⟩) ?_
      change ((m.small V).internalFun (m.proj V y.2) i₀ t₀) • (m.small V).internalFun (m.proj V u) -
        ((m.small V).internalFun (m.proj V u) i₀ t₀) • (m.small V).internalFun (m.proj V y.2) = 0
      rw [← hc]
      change _ - (c * (m.small V).internalFun (m.proj V y.2) i₀ t₀) • _ = _
      module
    have h1 := sub_eq_zero.1 hlim
    simp only at h1
    refine Submodule.mem_span_singleton.2
      ⟨((m.small V).internalFun (m.proj V (v 0)) i₀ t₀)⁻¹ *
        (m.small V).internalFun (m.proj V u₀) i₀ t₀, ?_⟩
    rw [mul_smul, ← h1, smul_smul, inv_mul_cancel₀ hit, one_smul]
  -- the window
  have hwin : wngeNeut (m.proj V (q 0)) (m.proj V (v 0)) s₁ l₁ =
      Submodule.span ℝ {(m.small V).internalFun (m.proj V (v 0))} := by
    refine le_antisymm (fun z hz => ?_) ?_
    · have h1 := f5 (wngeExt m V z) (wnge_ext_out m V z) (by rw [wnge_ext_proj]; exact hz)
        (M.internalFun (wngeExt m V z)) (wnge_internal_mem _) (bneu_internal_sameRel _ _)
      rw [← vneutral_pmap csM hwM hF hofn.symm] at h1
      have h3 := key _ h1
      rwa [wnge_internal_congr hN (wnge_proj_sameRel m V _ _ (bneu_internal_sameRel M _)),
        wnge_ext_proj, wnge_neut_internal hz] at h3
    · rw [Submodule.span_singleton_le_iff_mem]
      exact wnge_internal_neutral _ _
  refine ⟨⟨s₁, l₁, f1, hwin⟩, ?_⟩
  -- the states nearby
  let cs₁ : Fin L'.length → (m.small V).Contact := L'.get
  have hofn₁ : List.ofFn cs₁ = L' := List.ofFn_get L'
  have hw₁ : FollowsWord cs₁ (m.proj V (q 0), m.proj V (v 0)) :=
    ⟨wnge_proj_strict m V _ hx, s₁, l₁, f1, f2.trans hofn₁.symm⟩
  have hdim : neutralDim cs₁ (m.proj V (q 0), m.proj V (v 0)) = 1 := by
    rw [Rfam.neutralDim_eq hw₁ f1 (f2.trans hofn₁.symm)]
    exact (congrArg (fun S : Submodule ℝ (Conf V ν) => finrank ℝ S) hwin).trans
      (finrank_span_singleton hv)
  have h1 : ∀ᶠ y : Conf ι ν × Conf ι ν in 𝓝 (q 0, v 0),
      FollowsWord cs₁ (m.proj V y.1, m.proj V y.2) ∧
        neutralDim cs₁ (m.proj V y.1, m.proj V y.2) ≤ 1 := by
    rw [← hdim]
    have h3 : ∀ᶠ z in 𝓝 (m.proj V (q 0), m.proj V (v 0)), FollowsWord cs₁ z :=
      (isOpen_followsWord cs₁).mem_nhds hw₁
    exact (hπc.tendsto (q 0, v 0)).eventually (h3.and (wnge_neutralDim_le hw₁))
  filter_upwards [h1, hvne] with y h3 h4 s' l' hFy hly w hw
  obtain ⟨s₂, l₂, g1, g2, -, g4, -⟩ := himg y.1 y.2 s' l' hly hFy
  have g5 := g4 w hw ((m.small V).internalFun (m.proj V w)) (wnge_internal_mem _)
    (bneu_internal_sameRel _ _)
  rw [wnge_span (by rw [← Rfam.neutralDim_eq h3.1 g1 (g2.trans hofn₁.symm)]; exact h3.2) h4] at g5
  exact wnge_mem_flatSpace.2 g5

end Cluster

/-! ### Antipodal pairs -/

section Antipodal

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem wnge_half_apply (m : TailMode M) (V : Finset ι) (hV : V.Nonempty) (b : ℤˣ) (p : Conf ι ν)
    (k : V) (s : Fin ν) : m.half V hV b p k s = (if (k : ι) = V.min' hV then (1 : ℝ) else -1) *
      ((p (V.min' hV) s - (((b • m.par V) s : ℤ) : ℝ) * p (V.max' hV) s) / 2) := rfl

/-- The two balls of a pair. -/
theorem wnge_pair {V : Finset ι} (hV : V.Nonempty) (h2 : V.card = 2) :
    V.min' hV < V.max' hV ∧ ∀ k ∈ V, k = V.min' hV ∨ k = V.max' hV := by
  have h1 : V.min' hV < V.max' hV := Finset.min'_lt_max'_of_card V (by omega)
  refine ⟨h1, fun k hk => ?_⟩
  by_contra! h
  have h5 : ({k, V.min' hV, V.max' hV} : Finset ι).card ≤ V.card := by
    refine Finset.card_le_card fun a ha => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl | rfl
    · exact hk
    · exact V.min'_mem hV
    · exact V.max'_mem hV
  rw [Finset.card_eq_three.2 ⟨k, _, _, h.1, h.2, h1.ne, rfl⟩] at h5
  omega

theorem wnge_pair_ends {V : Finset ι} (hV : V.Nonempty) (h2 : V.card = 2) {a b : ι} (ha : a ∈ V)
    (hb : b ∈ V) (hab : a < b) : a = V.min' hV ∧ b = V.max' hV := by
  obtain ⟨h1, h3⟩ := wnge_pair hV h2
  rcases h3 a ha with h | h <;> rcases h3 b hb with h' | h'
  · exact absurd (h.trans h'.symm) hab.ne
  · exact ⟨h, h'⟩
  · rw [h, h'] at hab; exact absurd hab h1.asymm
  · exact absurd (h.trans h'.symm) hab.ne

variable (m : TailMode M) {V : Finset ι} (hV : V ∈ m.anti) (hne : V.Nonempty) (b : ℤˣ)

/-- The contact of the given system between the two balls with the parities of one half. -/
@[expose] def wngeBase (n : Fin ν → ℤ) : M.Contact where
  e := ⟨V.min' hne, V.max' hne, b • m.par V, (wnge_pair hne (m.anti_pair V hV).1).1.ne, fun s hs =>
    absurd ((m.anti_pair V hV).2.1 ▸ Finset.mem_univ s) hs⟩
  n := n
  lt := (wnge_pair hne (m.anti_pair V hV).1).1

theorem wnge_base_eq {c : M.Contact} (hi : c.e.i ∈ V) (hj : c.e.j ∈ V) (hε : c.e.ε = b • m.par V) :
    c = wngeBase m hV hne b c.n := by
  obtain ⟨h1, h2⟩ := wnge_pair_ends hne (m.anti_pair V hV).1 hi hj c.lt
  exact Anti.anti_contact_ext h1 h2 hε rfl

theorem wnge_torus_box : (m.torus V).box = ∅ := Finset.sdiff_self _

theorem wnge_torus_sign (e : (m.torus V).Symbol) (s : Fin ν) : e.ε s = 1 :=
  e.parity s (by rw [wnge_torus_box]; exact Finset.notMem_empty s)

theorem wnge_half_relVel (c' : (m.torus V).Contact) (n : Fin ν → ℤ) (w : Conf ι ν) :
    c'.e.relVel (m.half V hne b w) = (wngeBase m hV hne b n).e.relVel w := by
  obtain ⟨h1, h2⟩ := wnge_pair_ends hne (m.anti_pair V hV).1 c'.e.i.2 c'.e.j.2 c'.lt
  have h3 := (wnge_pair hne (m.anti_pair V hV).1).1.ne'
  ext s
  rw [relVel_apply, relVel_apply, wnge_torus_sign, wnge_half_apply, wnge_half_apply,
    ite_eq_left h1, ite_eq_right (h2.trans_ne h3)]
  change _ = w (V.min' hne) s - (((b • m.par V) s : ℤ) : ℝ) * w (V.max' hne) s
  push_cast
  ring

theorem wnge_half_rel (c' : (m.torus V).Contact) (w : Conf ι ν) :
    c'.rel (m.half V hne b w) = (wngeBase m hV hne b c'.n).rel w := by
  change c'.e.relVel (m.half V hne b w) - (m.torus V).shiftVec c'.n =
    (wngeBase m hV hne b c'.n).e.relVel w - M.shiftVec c'.n
  rw [wnge_half_relVel m hV hne b c' c'.n]
  congr 1
  ext s
  change (c'.n s : ℝ) * (m.torus V).period s = c'.n s * M.period s
  rw [show (m.torus V).period s = M.period s from Kind.kind_period_sub V M.box subset_rfl s]

include hV in
theorem wnge_half_strict (q : Conf ι ν) (h : M.UStrict q) :
    (m.torus V).UStrict (m.half V hne b q) := by
  intro c'
  rw [wnge_half_rel m hV hne b c']
  exact h _

include hV in
theorem wnge_half_congr {u u' : Conf ι ν} (h : Rfam.SameRel M u u') :
    m.half V hne b u = m.half V hne b u' := by
  ext k s
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin ν) => z s) (h (wngeBase m hV hne b 0).e)
  change u (V.min' hne) s - (((b • m.par V) s : ℤ) : ℝ) * u (V.max' hne) s =
    u' (V.min' hne) s - (((b • m.par V) s : ℤ) : ℝ) * u' (V.max' hne) s at h1
  rw [wnge_half_apply, wnge_half_apply, h1]

/-- The contact of the torus with a given lattice shift. -/
@[expose] def wngeTorus (n : Fin ν → ℤ) : (m.torus V).Contact where
  e := ⟨⟨V.min' hne, V.min'_mem hne⟩, ⟨V.max' hne, V.max'_mem hne⟩, fun _ => 1,
    fun h => (wnge_pair hne (m.anti_pair V hV).1).1.ne (congrArg Subtype.val h), fun _ _ => rfl⟩
  n := n
  lt := (wnge_pair hne (m.anti_pair V hV).1).1

/-- The lift of a relative vector for one half. -/
theorem wnge_half_lift (n : Fin ν → ℤ) (z : EuclideanSpace ℝ (Fin ν)) :
    m.half V hne b ((wngeBase m hV hne b n).e.lift z) = wngeLift (wngeTorus m hV hne n).e z := by
  obtain ⟨h2, -, -, hm⟩ := m.anti_pair V hV
  have hmm : M.mass (V.min' hne) = M.mass (V.max' hne) :=
    hm _ (V.min'_mem hne) _ (V.max'_mem hne)
  have h3 := (wnge_pair hne h2).1.ne'
  ext k s
  have h4 : (wngeBase m hV hne b n).e.lift z (V.min' hne) s = z s / 2 :=
    Anti.anti_lift_fst (wngeBase m hV hne b n).e hmm z s
  have h5 : (wngeBase m hV hne b n).e.lift z (V.max' hne) s =
      -((((b • m.par V) s : ℤ) : ℝ) * z s / 2) :=
    Anti.anti_lift_snd (wngeBase m hV hne b n).e hmm z s
  have h6 := unit_sq ((b • m.par V) s)
  rw [wnge_half_apply, h4, h5]
  rcases (wnge_pair hne h2).2 k k.2 with h | h
  · obtain rfl : k = (wngeTorus m hV hne n).e.i := Subtype.ext h
    refine Eq.trans ?_ (Anti.anti_lift_fst (wngeTorus m hV hne n).e hmm z s).symm
    rw [ite_eq_left h]
    linear_combination (z s / 4) * h6
  · obtain rfl : k = (wngeTorus m hV hne n).e.j := Subtype.ext h
    refine Eq.trans ?_ (Anti.anti_lift_snd (wngeTorus m hV hne n).e hmm z s).symm
    rw [wnge_torus_sign, ite_eq_right (h.trans_ne h3)]
    push_cast
    linear_combination (-(z s / 4)) * h6

include hV in
/-- The contacts of the other half do not change this half. -/
theorem wnge_half_lift_opposite {c : M.Contact} (hi : c.e.i ∈ V) (hj : c.e.j ∈ V)
    (hε : c.e.ε = -(b • m.par V)) (z : EuclideanSpace ℝ (Fin ν)) :
    m.half V hne b (c.e.lift z) = 0 := by
  obtain ⟨h2, -, -, hm⟩ := m.anti_pair V hV
  obtain ⟨h3, h4⟩ := wnge_pair_ends hne h2 hi hj c.lt
  have hmm : M.mass c.e.i = M.mass c.e.j := hm _ hi _ hj
  ext k s
  have h5 : (((c.e.ε s : ℤˣ) : ℤ) : ℝ) = -(((b • m.par V) s : ℤ) : ℝ) := by
    rw [hε, Pi.neg_apply]; push_cast; ring
  have h6 := unit_sq ((b • m.par V) s)
  rw [wnge_half_apply, ← h3, ← h4, Anti.anti_lift_fst c.e hmm, Anti.anti_lift_snd c.e hmm, h5]
  change _ = (0 : ℝ)
  linear_combination (-((if (k : ι) = c.e.i then (1 : ℝ) else -1) * z s / 4)) * h6

theorem wnge_half_lift_other {c : M.Contact} (hi : c.e.i ∉ V) (hj : c.e.j ∉ V)
    (z : EuclideanSpace ℝ (Fin ν)) : m.half V hne b (c.e.lift z) = 0 := by
  have h1 : ∀ k ∈ V, c.e.lift z k = 0 := fun k hk => wnge_lift_of_ne c.e z
    (fun h => hi (by rw [← h]; exact hk)) (fun h => hj (by rw [← h]; exact hk))
  ext k s
  rw [wnge_half_apply, h1 _ (V.min'_mem hne), h1 _ (V.max'_mem hne)]
  simp

theorem wnge_half_hit (n : Fin ν → ℤ) :
    WngeHit (m.half V hne b) (wngeBase m hV hne b n) (wngeTorus m hV hne n) := by
  have hrel : ∀ q, (wngeTorus m hV hne n).rel (m.half V hne b q) = (wngeBase m hV hne b n).rel q :=
    fun q => wnge_half_rel m hV hne b (wngeTorus m hV hne n) q
  have hvel : ∀ w, (wngeTorus m hV hne n).e.relVel (m.half V hne b w) =
      (wngeBase m hV hne b n).e.relVel w :=
    fun w => wnge_half_relVel m hV hne b (wngeTorus m hV hne n) n w
  refine ⟨fun q h => ⟨?_, fun c' hc' => ?_⟩, fun q W => ?_, fun q W => ?_, fun u => ?_⟩
  · rw [hrel]; exact h.1
  · rw [wnge_half_rel m hV hne b c']
    refine h.2 _ fun h1 => hc' ?_
    have h2 : c'.n = n := congrArg Contact.n h1
    obtain ⟨h3, h4⟩ := wnge_pair_ends hne (m.anti_pair V hV).1 c'.e.i.2 c'.e.j.2 c'.lt
    exact Anti.anti_contact_ext (Subtype.ext h3) (Subtype.ext h4)
      (funext fun s => wnge_torus_sign m c'.e s) h2
  · rw [hrel, hvel]
  · rw [Contact.out_eq, Contact.out_eq, map_sub, map_smul, wnge_half_lift m hV hne b n, hrel, hvel]
    rfl
  · rw [hvel]

include hV in
theorem wnge_half_miss {c : M.Contact} (hc : c.e ∈ m.symbols)
    (hn : ¬ (c.e.i ∈ V ∧ c.e.ε = b • m.par V)) :
    WngeMiss (m.torus V) (m.half V hne b) c := by
  have hzero : ∀ z, m.half V hne b (c.e.lift z) = 0 := by
    intro z
    by_cases hi : c.e.i ∈ V
    · obtain ⟨W, hW, hi', hj, -, ha⟩ := hc
      obtain rfl := wnge_part_unique m (m.anti_sub hV) hW hi hi'
      refine wnge_half_lift_opposite m hV hne b hi hj ?_ z
      have h1 : c.e.ε ≠ b • m.par V := fun h => hn ⟨hi, h⟩
      rcases ha hV with h | h <;> rcases Int.units_eq_one_or b with rfl | rfl
      · exact absurd (by rw [h, one_smul]) h1
      · rw [h]; ext s; simp
      · rw [h]; ext s; simp
      · exact absurd (by rw [h]; ext s; simp) h1
    · exact wnge_half_lift_other m hne b hi (wnge_notMem m (m.anti_sub hV) hc hi) z
  refine ⟨fun q h c' => ?_, fun q W => ?_⟩
  · rw [wnge_half_rel m hV hne b c']
    refine h.2 _ fun h1 => hn ?_
    rw [← h1]
    exact ⟨V.min'_mem hne, rfl⟩
  · rw [Contact.out_eq, map_sub, map_smul, hzero, smul_zero, sub_zero]

include hV in
/-- One hit of an antipodal pair with the parities of one half gives a window for this half, and the
neutral vectors are flat there. -/
theorem wnge_half_window {l : List (M.Contact × ℝ)} (hl : ∀ a ∈ l, a.1.e ∈ m.symbols)
    (hP : ∃ a ∈ l, a.1.e.i ∈ V ∧ a.1.e.ε = b • m.par V) {y : Conf ι ν × Conf ι ν} {s : ℝ}
    (hF : Follows y.1 y.2 s l) :
    (m.torus V).HasWindow (m.half V hne b y.1, m.half V hne b y.2) ∧
      ∀ w ∈ Word.neutral (wordOf y.1 y.2 s l) y.2,
        m.half V hne b w ∈ (m.torus V).flatSpace (m.half V hne b y.2) := by
  have hsymL : ∀ c ∈ l.map Prod.fst, c.e ∈ m.symbols := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact hl a ha
  obtain ⟨L', hL', himg⟩ := wnge_image (M' := m.torus V) (m.half V hne b)
    (wnge_half_strict m hV hne b) (fun c => c.e.i ∈ V ∧ c.e.ε = b • m.par V) ⊥ (l.map Prod.fst)
    (fun c hc hi => ⟨by
      obtain ⟨W, hW, hi', hj, -⟩ := hsymL c hc
      obtain rfl := wnge_part_unique m (m.anti_sub hV) hW hi.1 hi'
      rw [wnge_base_eq m hV hne b hi.1 hj hi.2]
      exact ⟨_, wnge_half_hit m hV hne b c.n⟩, fun p u hu => by
      rw [Submodule.mem_bot] at hu ⊢
      rw [hu]; exact map_zero (c.e.refl _)⟩)
    (fun c hc hi => ⟨wnge_half_miss m hV hne b (hsymL c hc) hi, fun u hu => by
      rw [Submodule.mem_bot] at hu
      rw [hu, map_zero]⟩)
  obtain ⟨s', l', f1, f2, -, f4, -⟩ := himg _ _ _ _ rfl hF
  have hl' : l' ≠ [] := by
    rintro rfl
    obtain ⟨a, ha, h1⟩ := hP
    exact hL' ⟨a.1, List.mem_map_of_mem ha, h1⟩ f2.symm
  have h1 := wnge_torus_line (M := m.torus V) (by rw [Fintype.card_coe]; exact (m.anti_pair V hV).1)
    (wnge_torus_box m) (q := m.half V hne b y.1) (V := m.half V hne b y.2) (s := s') hl'
  refine ⟨⟨s', l', f1, h1⟩, fun w hw => wnge_mem_flatSpace.2 ?_⟩
  have h2 := f4 w hw ((m.torus V).internalFun (m.half V hne b w)) (wnge_internal_mem _)
    (Bneu.bneu_internal_sameRel _ _)
  rwa [h1] at h2

end Antipodal

/-! ### Flat vectors are neutral -/

section Flat

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem wnge_mem_flat {m : TailMode M} {w V₀ : Conf ι ν} : w ∈ m.flat V₀ ↔
    (∀ V ∈ m.parts, 2 ≤ V.card → V ∉ m.anti →
      m.proj V w ∈ (m.small V).flatSpace (m.proj V V₀)) ∧
      ∀ V ∈ m.anti, ∀ (hV : V.Nonempty) (b : ℤˣ),
        m.half V hV b w ∈ (m.torus V).flatSpace (m.half V hV b V₀) := by
  simp only [TailMode.flat, Submodule.mem_inf, Submodule.mem_iInf, Submodule.mem_comap, and_imp]

/-- The flat vectors at the initial velocity are neutral, up to a common translation, for every word of
contacts of the type. -/
theorem wnge_flat_neutral {m : TailMode M} {q V₀ w : Conf ι ν} (hw : w ∈ m.flat V₀) (s : ℝ)
    {l : List (M.Contact × ℝ)} (hl : ∀ a ∈ l, a.1.e ∈ m.symbols) :
    M.internalFun w ∈ Word.neutral (wordOf q V₀ s l) V₀ := by
  classical
  obtain ⟨hw1, hw2⟩ := wnge_mem_flat.1 hw
  have h1 : ∀ c : M.Contact, ∃ W : Finset ι, c.e ∈ m.symbols → W ∈ m.parts ∧ c.e.i ∈ W ∧
      c.e.j ∈ W ∧ (W ∈ m.anti → c.e.ε = m.par W ∨ c.e.ε = -m.par W) := by
    intro c
    by_cases hc : c.e ∈ m.symbols
    · obtain ⟨W, hW, hi, hj, -, ha⟩ := id hc
      exact ⟨W, fun _ => ⟨hW, hi, hj, ha⟩⟩
    · exact ⟨∅, fun h => absurd h hc⟩
  choose pt hpt using h1
  have h2 : ∀ W : Finset ι, ∃ k : ℝ, W ∈ m.parts → W ∉ m.anti → ∀ c : M.Contact, c.e ∈ m.symbols →
      c.e.i ∈ W → c.e.relVel (w - k • V₀) = 0 := by
    intro W
    by_cases hW : W ∈ m.parts ∧ 2 ≤ W.card ∧ W ∉ m.anti
    · obtain ⟨k, hk⟩ := wnge_flat_rel (hw1 W hW.1 hW.2.1 hW.2.2)
      refine ⟨k, fun _ _ c hc hi => ?_⟩
      obtain ⟨c', hc'⟩ := wnge_cluster_hit m hW.1 hc hi
      refine (hc'.rel _).1 ?_
      rw [map_sub, map_smul]
      exact hk c'.e
    · refine ⟨0, fun h3 h4 c hc hi => absurd ⟨h3, ?_, h4⟩ hW⟩
      obtain ⟨W', hW', hi', hj, -⟩ := hc
      obtain rfl := wnge_part_unique m h3 hW' hi hi'
      exact Finset.one_lt_card.2 ⟨_, hi, _, hj, c.e.ne⟩
  choose K₁ hK₁ using h2
  have h3 : ∀ (W : Finset ι) (b : ℤˣ), ∃ k : ℝ, W ∈ m.anti → ∀ c : M.Contact, c.e.i ∈ W →
      c.e.j ∈ W → c.e.ε = b • m.par W → c.e.relVel (w - k • V₀) = 0 := by
    intro W b
    by_cases hW : W ∈ m.anti
    · have hne := m.nonempty W (m.anti_sub hW)
      obtain ⟨k, hk⟩ := wnge_flat_rel (hw2 W hW hne b)
      refine ⟨k, fun _ c hi hj hε => ?_⟩
      rw [wnge_base_eq m hW hne b hi hj hε]
      refine ((wnge_half_hit m hW hne b c.n).rel _).1 ?_
      rw [map_sub, map_smul]
      exact hk _
    · exact ⟨0, fun h => absurd h hW⟩
  choose K₂ hK₂ using h3
  let k : M.Contact → ℝ := fun c => if pt c ∈ m.anti then
    K₂ (pt c) (if c.e.ε = m.par (pt c) then 1 else -1) else K₁ (pt c)
  refine wnge_linked_neutral (k := k) (P := fun c => c.e ∈ m.symbols) (fun c c' hc hc' => ?_) l q V₀ s
    (M.internalFun w) hl (wnge_internal_mem _) fun c hc => ?_
  · obtain ⟨g1, g2, g3, g4⟩ := hpt c hc
    obtain ⟨g1', g2', g3', g4'⟩ := hpt c' hc'
    by_cases hpp : pt c = pt c'
    · by_cases ha : pt c ∈ m.anti
      · by_cases hε : c.e.ε = c'.e.ε
        · left
          simp only [k, hpp, hε]
        · right
          intro z
          have h2 := (m.anti_pair _ ha).1
          have hne := m.nonempty _ g1
          obtain ⟨e1, e2⟩ := wnge_pair_ends hne h2 g2 g3 c.lt
          rw [← hpp] at g2' g3' g4'
          obtain ⟨e1', e2'⟩ := wnge_pair_ends hne h2 g2' g3' c'.lt
          have hmm : M.mass c.e.i = M.mass c.e.j := (m.anti_pair _ ha).2.2.2 _ g2 _ g3
          have hopp : c'.e.ε = -c.e.ε := by
            rcases g4 ha with h | h <;> rcases g4' ha with h' | h'
            · exact absurd (h.trans h'.symm) hε
            · rw [h, h']
            · rw [h, h', neg_neg]
            · exact absurd (h.trans h'.symm) hε
          ext s
          have h5 : (((c'.e.ε s : ℤˣ) : ℤ) : ℝ) = -((c.e.ε s : ℤ) : ℝ) := by
            rw [hopp, Pi.neg_apply]; push_cast; ring
          rw [relVel_apply, e1'.trans e1.symm, e2'.trans e2.symm, Anti.anti_lift_fst c.e hmm,
            Anti.anti_lift_snd c.e hmm, h5]
          change _ = (0 : ℝ)
          linear_combination (-(z s / 2)) * unit_sq (c.e.ε s)
      · left
        have ha' : pt c' ∉ m.anti := hpp ▸ ha
        simp only [k, ha', ite_false, hpp]
    · right
      intro z
      have h5 : ∀ i ∈ pt c', c.e.lift z i = 0 := by
        intro i hi
        refine wnge_lift_of_ne c.e z (fun h => hpp ?_) (fun h => hpp ?_)
        · exact wnge_part_unique m g1 g1' g2 (by rw [← h]; exact hi)
        · exact wnge_part_unique m g1 g1' g3 (by rw [← h]; exact hi)
      ext s
      rw [relVel_apply, h5 _ g2', h5 _ g3']
      simp
  · obtain ⟨g1, g2, g3, g4⟩ := hpt c hc
    rw [Bneu.bneu_internal_sameRel M w c.e]
    have h5 : c.e.relVel (w - k c • V₀) = 0 := by
      by_cases ha : pt c ∈ m.anti
      · simp only [k, ha, ite_true]
        refine hK₂ (pt c) _ ha c g2 g3 ?_
        by_cases hε : c.e.ε = m.par (pt c)
        · rw [ite_eq_left hε, one_smul]; exact hε
        · rw [ite_eq_right hε, (g4 ha).resolve_left hε]
          ext s; simp
      · simp only [k, ha, ite_false]
        exact hK₁ (pt c) g1 ha c hc g2
    rw [map_sub, map_smul] at h5
    exact sub_eq_zero.1 h5

end Flat

/-! ### The result -/

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem wnge_windows (hν : 2 ≤ ν)
    (hrich : ∀ (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box), (M.sub V S hS).RichWordsTheorem)
    {m : TailMode M} {q v : ℝ → Conf ι ν} {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1)
    (hq : M.OrbitOf (Ici 0) q v x) (hm : m.Exact q v 0) (hg : M.GenericRanks x) :
    m.HasWindows x ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧
      ∀ᶠ y in 𝓝 x, ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' →
        l'.map Prod.fst = l.map Prod.fst → totalTime s' l' = totalTime s l →
          ∀ w, M.internalFun w ∈ Word.neutral (wordOf y.1 y.2 s' l') y.2 ↔ w ∈ m.flat y.2 := by
  have hA : ∀ᶠ T : ℝ in atTop, ∀ V ∈ m.parts, 2 ≤ V.card → V ∉ m.anti →
      ∀ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l →
      totalTime s l = T → (∀ a ∈ l, a.1.e ∈ m.symbols) →
      (m.small V).HasWindow (m.proj V x.1, m.proj V x.2) ∧
        ∀ᶠ y in 𝓝 x, ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' →
          l'.map Prod.fst = l.map Prod.fst → ∀ w ∈ Word.neutral (wordOf y.1 y.2 s' l') y.2,
            m.proj V w ∈ (m.small V).flatSpace (m.proj V y.2) := by
    refine (Filter.eventually_all_finset m.parts).2 fun V hV => ?_
    by_cases h : 2 ≤ V.card ∧ V ∉ m.anti
    · obtain ⟨T₀, hT₀⟩ := wnge_cluster hν (hrich V (m.bal V) (m.bal_sub V)) hx hq hm hg hV h.1 h.2
      filter_upwards [eventually_ge_atTop T₀] with T hT _ _
      exact hT₀ T hT
    · exact Eventually.of_forall fun T h1 h2 => absurd ⟨h1, h2⟩ h
  have hB : ∀ᶠ T : ℝ in atTop, ∀ V ∈ m.anti, ∀ b : ℤˣ,
      ∃ e ∈ M.symbolsOn (Ioc 0 T) q v, e.i ∈ V ∧ e.ε = b • m.par V := by
    refine (Filter.eventually_all_finset m.anti).2 fun V hV => Filter.eventually_all.2 fun b => ?_
    obtain ⟨e, ⟨t, ht, h1⟩, h2⟩ := hm.2.2 V hV b 0
    filter_upwards [eventually_ge_atTop t] with T hT
    exact ⟨e, ⟨t, ⟨ht, hT⟩, h1⟩, h2⟩
  obtain ⟨T₁, hT₁⟩ := eventually_atTop.1 (hA.and hB)
  obtain ⟨hreg, hq0⟩ := id hq
  obtain ⟨T, hT, hfree⟩ := stab_exists_free_between hreg (a := max T₁ 0) (le_max_right _ _)
    (lt_add_one _)
  have hT0 : 0 < T := (le_max_right T₁ 0).trans_lt hT.1
  obtain ⟨hA', hB'⟩ := hT₁ T ((le_max_left _ _).trans hT.1.le)
  have hx0 : M.UStrict (q 0) := by rw [← hq0] at hx; exact hx
  obtain ⟨s, l, -, hF, hTt, -, hsym⟩ := exists_follows_of_regular hT0 (fun τ hτ => hreg τ hτ.1)
    ((ustrict_iff _).1 hx0).2 hfree
  have hF' : Follows x.1 x.2 s l := by rw [← hq0]; exact hF
  have hl : ∀ a ∈ l, a.1.e ∈ m.symbols := by
    intro a ha
    obtain ⟨τ, hτ, h1⟩ := (hsym a.1.e).2 ⟨a, ha, rfl⟩
    exact hm.1 ⟨τ, hτ.1, h1⟩
  have hcl := fun V hV h2 hna => hA' V hV h2 hna s l hF' hTt hl
  have hhit : ∀ V ∈ m.anti, ∀ b : ℤˣ, ∃ c ∈ l.map Prod.fst, c.e.i ∈ V ∧ c.e.ε = b • m.par V := by
    intro V hV b
    obtain ⟨e, he, h1⟩ := hB' V hV b
    obtain ⟨a, ha, rfl⟩ := (hsym e).1 he
    exact ⟨a.1, List.mem_map_of_mem ha, h1⟩
  -- one hit suffices for both halves of an antipodal pair, for all states with the same contacts
  have hanti : ∀ (y : Conf ι ν × Conf ι ν) (s' : ℝ) (l' : List (M.Contact × ℝ)),
      Follows y.1 y.2 s' l' → l'.map Prod.fst = l.map Prod.fst → (∀ a ∈ l', a.1.e ∈ m.symbols) ∧
      ∀ V ∈ m.anti, ∀ (hV : V.Nonempty) (b : ℤˣ),
      (m.torus V).HasWindow (m.half V hV b y.1, m.half V hV b y.2) ∧
        ∀ w ∈ Word.neutral (wordOf y.1 y.2 s' l') y.2,
          m.half V hV b w ∈ (m.torus V).flatSpace (m.half V hV b y.2) := by
    intro y s' l' hFy hly
    have hl' : ∀ a ∈ l', a.1.e ∈ m.symbols := by
      intro a ha
      have h1 : a.1 ∈ l.map Prod.fst := hly ▸ List.mem_map_of_mem ha
      obtain ⟨a', ha', h2⟩ := List.mem_map.1 h1
      rw [← h2]; exact hl a' ha'
    refine ⟨hl', fun V hV hne b => wnge_half_window m hV hne b hl' ?_ hFy⟩
    obtain ⟨c, hc, h1⟩ := hhit V hV b
    rw [← hly] at hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hc
    exact ⟨a, ha, h1⟩
  refine ⟨⟨fun V hV h2 hna => (hcl V hV h2 hna).1, fun V hV hne b =>
    ((hanti x s l hF' rfl).2 V hV hne b).1⟩, s, l, hF', ?_⟩
  have hnear : ∀ᶠ y in 𝓝 x, ∀ V ∈ m.parts, 2 ≤ V.card → V ∉ m.anti →
      ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' →
          l'.map Prod.fst = l.map Prod.fst → ∀ w ∈ Word.neutral (wordOf y.1 y.2 s' l') y.2,
            m.proj V w ∈ (m.small V).flatSpace (m.proj V y.2) := by
    refine (Filter.eventually_all_finset m.parts).2 fun V hV => ?_
    by_cases h : 2 ≤ V.card ∧ V ∉ m.anti
    · filter_upwards [(hcl V hV h.1 h.2).2] with y hy _ _
      exact hy
    · exact Eventually.of_forall fun y h1 h2 => absurd ⟨h1, h2⟩ h
  filter_upwards [hnear] with y hy s' l' hFy hly _ w
  obtain ⟨hl', hanti'⟩ := hanti y s' l' hFy hly
  refine ⟨fun hw => wnge_mem_flat.2 ⟨fun V hV h2 hna => ?_, fun V hV hne b => ?_⟩, fun hw =>
    wnge_flat_neutral hw s' hl'⟩
  · refine (wnge_flat_congr (by rw [Fintype.card_coe]; exact h2)
      (wnge_proj_sameRel m V _ _ (Bneu.bneu_internal_sameRel M w))).1 ?_
    exact hy V hV h2 hna s' l' hFy hly _ hw
  · rw [← wnge_half_congr m hV hne b (Bneu.bneu_internal_sameRel M w)]
    exact (hanti' V hV hne b).2 _ hw

end Wnge

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- When the ranks of the words of a state are generic and its orbit has exactly the type `m`, then the
state has windows in all smaller systems, and it follows a word whose neutral vectors are flat. -/
theorem windows_of_generic (hν : 2 ≤ ν)
    (hrich : ∀ (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box), (M.sub V S hS).RichWordsTheorem)
    {m : TailMode M} {q v : ℝ → Conf ι ν} {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1)
    (hq : M.OrbitOf (Ici 0) q v x) (hm : m.Exact q v 0) (hg : M.GenericRanks x) :
    m.HasWindows x ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧
      ∀ᶠ y in 𝓝 x, ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' →
        l'.map Prod.fst = l.map Prod.fst → totalTime s' l' = totalTime s l →
          ∀ w, M.internalFun w ∈ Word.neutral (wordOf y.1 y.2 s' l') y.2 ↔ w ∈ m.flat y.2 :=
  Wnge.wnge_windows hν hrich hx hq hm hg

end Model

end HardBallsBox
