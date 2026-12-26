-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.OutgoingRegular
public import HardBallsBox.Proofs.SingularNull

/-!
# States with more than one singularity

An interior state that runs into a singularity is a smooth function of its normalized incoming
singular state, of its speed and of the length of its first free flight. When the incoming singular
state is simple, has a regular past, has a branch and all its branches have regular futures, then the
trajectories of the state have exactly one singularity, for every choice of the branch. The other
incoming singular states are covered by countably many compact null sets of the singular section:
each of the conditions that define them is locally the vanishing of a submersion, or the image of such
a set under a smooth map. Smooth maps carry compact null sets to compact null sets, and two more real
parameters raise the dimension by two; so the states that run into such a singular state are covered
by countably many compact null sets in the dimension of the hypersurfaces. The singularities in the
past are treated by time reversal. A state without any singularity has a regular trajectory, because
its collisions do not accumulate.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Msin

open Outr Ssnu Badi Good Nons

/-! ### Coverings by compact null sets -/

section Sigma

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [NormedAddCommGroup G]
  [NormedSpace ℝ G] [FiniteDimensional ℝ G]

/-- The set is covered by countably many compact sets that are null in the dimension `d`. -/
@[expose] def SigmaNull (d : ℝ) (A : Set E) : Prop :=
  ∃ K : ℕ → Set E, (∀ n, IsCompact (K n) ∧ μH[d] (K n) = 0) ∧ A ⊆ ⋃ n, K n

theorem SigmaNull.mono {d : ℝ} {A B : Set E} (h : SigmaNull d B) (hAB : A ⊆ B) : SigmaNull d A := by
  obtain ⟨K, h1, h2⟩ := h
  exact ⟨K, h1, hAB.trans h2⟩

theorem msin_sigma_of_countable {J : Type*} [Countable J] {d : ℝ} {A : Set E} {K : J → Set E}
    (h : ∀ j, IsCompact (K j) ∧ μH[d] (K j) = 0) (hA : A ⊆ ⋃ j, K j) : SigmaNull d A := by
  rcases isEmpty_or_nonempty J with hJ | hJ
  · refine ⟨fun _ => ∅, fun _ => ⟨isCompact_empty, measure_empty⟩, fun x hx => ?_⟩
    obtain ⟨j, -⟩ := mem_iUnion.1 (hA hx)
    exact hJ.elim j
  · obtain ⟨f, hf⟩ := exists_surjective_nat J
    refine ⟨fun n => K (f n), fun n => h _, fun x hx => ?_⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hA hx)
    obtain ⟨n, rfl⟩ := hf j
    exact mem_iUnion.2 ⟨n, hj⟩

theorem msin_sigma_iUnion {J : Type*} [Countable J] {d : ℝ} {A : J → Set E}
    (h : ∀ j, SigmaNull d (A j)) : SigmaNull d (⋃ j, A j) := by
  choose K h1 h2 using h
  refine msin_sigma_of_countable (J := J × ℕ) (K := fun p => K p.1 p.2) (fun p => h1 _ _)
    (iUnion_subset fun j x hx => ?_)
  obtain ⟨n, hn⟩ := mem_iUnion.1 (h2 j hx)
  exact mem_iUnion.2 ⟨(j, n), hn⟩

theorem SigmaNull.union {d : ℝ} {A B : Set E} (hA : SigmaNull d A) (hB : SigmaNull d B) :
    SigmaNull d (A ∪ B) := by
  rw [union_eq_iUnion]
  exact msin_sigma_iUnion fun b => by cases b <;> assumption

/-- A map that is continuously differentiable at the points of a set preserves its coverings. -/
theorem SigmaNull.image {d : ℝ} (hd : 0 ≤ d) {A : Set E} (hA : SigmaNull d A) {f : E → F}
    (hf : ∀ x ∈ A, ContDiffAt ℝ 1 f x) : SigmaNull d (f '' A) := by
  obtain ⟨K, h1, h2⟩ := hA
  have hU : IsOpen {x | ContDiffAt ℝ 1 f x} :=
    isOpen_iff_mem_nhds.2 fun x hx => ContDiffAt.eventually hx (by simp)
  obtain ⟨C, hC1, hC2, hC3, -⟩ := hU.exists_iUnion_isClosed
  have hC : ∀ m, ∀ x ∈ C m, ContDiffAt ℝ 1 f x := fun m x hx => hC2 m hx
  refine msin_sigma_of_countable (J := ℕ × ℕ) (K := fun p => f '' (K p.1 ∩ C p.2)) (fun p => ⟨?_, ?_⟩)
    ?_
  · exact ((h1 p.1).1.inter_right (hC1 p.2)).image_of_continuousOn fun x hx =>
      (hC p.2 x hx.2).continuousAt.continuousWithinAt
  · exact ssnu_image_null (A := K p.1 ∩ C p.2) (fun x hx =>
      (hC p.2 x hx.2).differentiableAt (by simp)) hd
      (measure_mono_null inter_subset_left (h1 p.1).2)
  · rintro _ ⟨x, hx, rfl⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (h2 hx)
    have h3 : x ∈ ⋃ m, C m := by rw [hC3]; exact hf x hx
    obtain ⟨m, hm⟩ := mem_iUnion.1 h3
    exact mem_iUnion.2 ⟨(n, m), x, ⟨hn, hm⟩, rfl⟩

/-- One more real parameter raises the dimension by one. -/
theorem SigmaNull.prod {d : ℝ} (hd : 0 < d) {A : Set E} (hA : SigmaNull d A) :
    SigmaNull (d + 1) (A ×ˢ (univ : Set ℝ)) := by
  obtain ⟨K, h1, h2⟩ := hA
  refine msin_sigma_of_countable (J := ℕ × ℕ)
    (K := fun p => K p.1 ×ˢ Icc (-(p.2 : ℝ)) p.2) (fun p => ⟨(h1 p.1).1.prod isCompact_Icc, ?_⟩) ?_
  · exact measure_mono_null (prod_mono_right (subset_univ _)) (ssnu_prod_null hd (h1 p.1).2)
  · rintro ⟨x, u⟩ ⟨hx, -⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (h2 hx)
    obtain ⟨m, hm⟩ := exists_nat_ge |u|
    exact mem_iUnion.2 ⟨(n, m), hn, abs_le.1 hm⟩

theorem SigmaNull.preimage {d : ℝ} (hd : 0 ≤ d) {f : E → F} (hf : Isometry f) {A : Set F}
    (hA : SigmaNull d A) : SigmaNull d (f ⁻¹' A) := by
  obtain ⟨K, h1, h2⟩ := hA
  refine ⟨fun n => f ⁻¹' K n, fun n => ⟨hf.isClosedEmbedding.isCompact_preimage (h1 n).1, ?_⟩, ?_⟩
  · rw [← hf.hausdorffMeasure_image (Or.inl hd)]
    exact measure_mono_null (image_preimage_subset _ _) (h1 n).2
  · rw [← preimage_iUnion]
    exact preimage_mono h2

/-- The points at which a function is a submersion form an open set. -/
theorem msin_isOpen_submersion (f : E → G) :
    IsOpen {x | ContDiffAt ℝ 1 f x ∧ Function.Surjective (fderiv ℝ f x)} := by
  refine isOpen_iff_mem_nhds.2 fun x hx => ?_
  obtain ⟨hf, hs⟩ := hx
  obtain ⟨R, hR⟩ := (fderiv ℝ f x).exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.2 hs)
  have := FiniteDimensional.completeSpace ℝ G
  have h1 : ContinuousAt (fun y => (fderiv ℝ f y).comp R) x :=
    (hf.continuousAt_fderiv (by simp)).clm_comp continuousAt_const
  have h2 : {T : G →L[ℝ] G | IsUnit T} ∈ 𝓝 ((fderiv ℝ f x).comp R) := by
    refine Units.isOpen.mem_nhds ?_
    rw [mem_ofPred_eq, hR]
    exact isUnit_one
  filter_upwards [hf.eventually (by simp), h1.eventually h2] with y hy hy'
  refine ⟨hy, fun z => ?_⟩
  obtain ⟨u, hu⟩ := hy'
  refine ⟨R ((↑u⁻¹ : G →L[ℝ] G) z), ?_⟩
  have h3 : ((u : G →L[ℝ] G) * (↑u⁻¹ : G →L[ℝ] G)) z = z := by rw [Units.mul_inv]; rfl
  rw [hu] at h3
  exact h3

/-- The common zeros of functions from a countable list, at which the function is a submersion onto
a space of dimension `k`, are covered by compact null sets in every dimension above `dim E - k`. -/
theorem msin_sigma_of_local {J : Type*} [Countable J] {f : J → E → G} {A : Set E}
    (hA : ∀ x ∈ A, ∃ j, ContDiffAt ℝ 1 (f j) x ∧ f j x = 0 ∧
      Function.Surjective (fderiv ℝ (f j) x)) {d : ℝ}
    (hd : (Module.finrank ℝ E : ℝ) - Module.finrank ℝ G < d) (hd0 : 0 ≤ d) : SigmaNull d A := by
  choose C hC1 hC2 hC3 _ using fun j => (msin_isOpen_submersion (f j)).exists_iUnion_isClosed
  refine msin_sigma_of_countable (J := J × ℕ × ℕ)
    (K := fun p => (C p.1 p.2.1 ∩ Metric.closedBall 0 p.2.2) ∩ f p.1 ⁻¹' {0}) (fun p => ⟨?_, ?_⟩) ?_
  · have h1 : IsCompact (C p.1 p.2.1 ∩ Metric.closedBall (0 : E) p.2.2) :=
      (isCompact_closedBall _ _).inter_left (hC1 _ _)
    refine h1.of_isClosed_subset (ContinuousOn.preimage_isClosed_of_isClosed (fun x hx => ?_)
      h1.isClosed isClosed_singleton) inter_subset_left
    exact (hC2 _ _ hx.1).1.continuousAt.continuousWithinAt
  · refine outr_null_of_local (f := f) (fun x hx => ?_) hd hd0
    exact ⟨p.1, (hC2 _ _ hx.1.1).1, hx.2, (hC2 _ _ hx.1.1).2⟩
  · intro x hx
    obtain ⟨j, h1, h2, h3⟩ := hA x hx
    have h4 : x ∈ ⋃ n, C j n := by rw [hC3]; exact ⟨h1, h3⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 h4
    obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
    exact mem_iUnion.2 ⟨(j, n, m), ⟨hn, by simpa using hm⟩, h2⟩

/-- When the differentials of the functions of a list that vanish at a point span a space of dimension
at least `n`, some `n` of these functions form a submersion. -/
theorem msin_submersion_of_rank {K : Type*} {g : K → E → ℝ} (hg : ∀ k, ContDiff ℝ 1 (g k)) {n : ℕ}
    {x : E} (h : ∃ φ : Fin n → (E →L[ℝ] ℝ),
      (∀ a, φ a ∈ Submodule.span ℝ {ψ | ∃ k, g k x = 0 ∧ ψ = fderiv ℝ (g k) x}) ∧
        LinearIndependent ℝ φ) :
    ∃ j : Fin n → K, ContDiffAt ℝ 1 (fun y a => g (j a) y) x ∧ (fun a => g (j a) x) = 0 ∧
      Function.Surjective (fderiv ℝ (fun y a => g (j a) y) x) := by
  obtain ⟨φ, h1, h2⟩ := h
  set S : Set (E →L[ℝ] ℝ) := {ψ | ∃ k, g k x = 0 ∧ ψ = fderiv ℝ (g k) x} with hS
  have h3 : n ≤ Module.finrank ℝ (Submodule.span ℝ S) := by
    have h4 : LinearIndependent ℝ fun a => (⟨φ a, h1 a⟩ : Submodule.span ℝ S) :=
      LinearIndependent.of_comp (Submodule.span ℝ S).subtype h2
    simpa using h4.fintype_card_le_finrank
  obtain ⟨f, hf1, -, hf2⟩ := Submodule.exists_fun_fin_finrank_span_eq ℝ S
  choose k hk1 hk2 using hf1
  have h5 : LinearIndependent ℝ fun a : Fin n => fderiv ℝ (g (k (Fin.castLE h3 a))) x := by
    have := hf2.comp (Fin.castLE h3) (Fin.castLE_injective h3)
    convert this using 2 with a
    exact (hk2 _).symm
  refine ⟨fun a => k (Fin.castLE h3 a), contDiffAt_pi.2 fun a => (hg _).contDiffAt,
    funext fun a => hk1 _, ?_⟩
  refine outr_surjective (f := fun a => g (k (Fin.castLE h3 a)))
    (fun a => ((hg _).differentiable (by simp)) x) fun c hc => ?_
  refine funext (Fintype.linearIndependent_iff.1 h5 c ?_)
  ext ξ
  have h6 := hc ξ
  simpa using h6

end Sigma

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Time reversal -/

theorem msin_out_neg (c : M.Contact) (q V : Conf ι ν) : c.out q (-V) = -c.out q V := map_neg _ _

theorem msin_out_smul (c : M.Contact) (q V : Conf ι ν) (k : ℝ) :
    c.out q (k • V) = k • c.out q V := map_smul _ _ _

/-- The velocity just before a time is unique. -/
theorem msin_left_unique {v : ℝ → Conf ι ν} {t a b : ℝ} {w w' : Conf ι ν} (ha : a < t) (hb : b < t)
    (h : ∀ u ∈ Ioo a t, v u = w) (h' : ∀ u ∈ Ioo b t, v u = w') : w = w' := by
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt ha hb)
  rw [← h u ⟨(le_max_left _ _).trans_lt hu1, hu2⟩, h' u ⟨(le_max_right _ _).trans_lt hu1, hu2⟩]

/-- The velocity just before a time, wherever it exists. -/
theorem msin_exists_left (v : ℝ → Conf ι ν) : ∃ vl : ℝ → Conf ι ν, ∀ (u a : ℝ) (V : Conf ι ν),
    a < u → (∀ s ∈ Ioo a u, v s = V) → vl u = V := by
  classical
  have h : ∀ u : ℝ, ∃ W : Conf ι ν, ∀ (a : ℝ) (V : Conf ι ν), a < u →
      (∀ s ∈ Ioo a u, v s = V) → W = V := by
    intro u
    by_cases h1 : ∃ (W : Conf ι ν) (b : ℝ), b < u ∧ ∀ s ∈ Ioo b u, v s = W
    · obtain ⟨W, b, hb, hW⟩ := h1
      exact ⟨W, fun a V ha hV => msin_left_unique hb ha hW hV⟩
    · exact ⟨0, fun a V ha hV => (h1 ⟨V, a, ha, hV⟩).elim⟩
  choose vl hvl using h
  exact ⟨vl, fun u a V => hvl u a V⟩

/-- The reversed trajectory is regular at the opposite time. -/
theorem msin_regularAt_rev {q v vl : ℝ → Conf ι ν} (hvl : ∀ (u a : ℝ) (V : Conf ι ν),
    a < u → (∀ s ∈ Ioo a u, v s = V) → vl u = V) {t : ℝ} (h : M.RegularAt q v (-t)) :
    M.RegularAt (fun u => q (-u)) (fun u => -vl (-u)) t := by
  obtain ⟨vm, ε, hε, hl, hr, hc⟩ := h
  have e0 : vl (-t) = vm := hvl _ (-t - ε) _ (by linarith) fun s hs => (hl s hs).1
  have e1 : ∀ u ∈ Ioo (-t) (-t + ε), vl u = v (-t) := fun u hu =>
    hvl u (-t) _ hu.1 fun s hs => (hr s ⟨hs.1.le, hs.2.trans hu.2⟩).1
  have e2 : ∀ u ∈ Ioo (-t - ε) (-t), vl u = vm := fun u hu =>
    hvl u (-t - ε) _ hu.1 fun s hs => (hl s ⟨hs.1, hs.2.trans hu.2⟩).1
  refine ⟨-v (-t), ε, hε, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · have hu' : -u ∈ Ioo (-t) (-t + ε) := ⟨by linarith [hu.2], by linarith [hu.1]⟩
    refine ⟨by simp only [e1 (-u) hu'], ?_⟩
    simp only
    rw [(hr (-u) ⟨hu'.1.le, hu'.2⟩).2]; module
  · rcases hu.1.eq_or_lt with rfl | hu1
    · simp
    have hu' : -u ∈ Ioo (-t - ε) (-t) := ⟨by linarith [hu.2], by linarith⟩
    refine ⟨by simp only [e2 (-u) hu', e0], ?_⟩
    simp only
    rw [(hl (-u) hu').2, e0]; module
  · rcases hc with ⟨h1, h2⟩ | ⟨c, h1, h2, h3⟩
    · exact Or.inl ⟨by simp only [e0, h1], h2⟩
    · refine Or.inr ⟨c, h1, ?_, ?_⟩
      · rw [map_neg, inner_neg_right, h3, c.inner_rel_out _ _ h1.1]
        linarith
      · simp only
        rw [msin_out_neg, h3, out_out c _ _ h1.1, e0]

/-- A branch, read backward in time, is a branch. -/
theorem msin_branch_rev {q V V' : Conf ι ν} (h : M.IsBranch q V V') :
    M.IsBranch q (-V') (-V) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨h2, by rwa [neg_neg], ?_⟩
  rcases h3 with ⟨rfl, hc⟩ | ⟨c, c', m, hne, hc, hc', hm, rfl, hlt⟩
  · exact Or.inl ⟨rfl, hc⟩
  -- the contacts in the opposite order
  obtain ⟨d, d', hdd, hd, hd', hX⟩ : ∃ d d' : M.Contact, d ≠ d' ∧ ‖d.rel q‖ = 2 * M.radius ∧
      ‖d'.rel q‖ = 2 * M.radius ∧ ∀ k < m, badiX d d' k = badiX c c' (m - 1 - k) := by
    by_cases he : Even m
    · refine ⟨c', c, hne.symm, hc', hc, fun k hk => ?_⟩
      have h4 : Even (m - 1 - k) ↔ ¬ Even k := by
        obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 + k := ⟨m - 1 - k, by omega⟩
        have h5 : r + 1 + k - 1 - k = r := by omega
        rw [h5]
        rw [Nat.even_add, Nat.even_add_one] at he
        tauto
      unfold badiX
      by_cases h5 : Even k <;> simp [h4, h5]
    · refine ⟨c, c', hne, hc, hc', fun k hk => ?_⟩
      have h4 : Even (m - 1 - k) ↔ Even k := by
        obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 + k := ⟨m - 1 - k, by omega⟩
        have h5 : r + 1 + k - 1 - k = r := by omega
        rw [h5]
        rw [Nat.even_add, Nat.even_add_one] at he
        tauto
      unfold badiX
      simp [h4]
  have key : ∀ k ≤ m, altOut d d' q (-altOut c c' q V m) k = -altOut c c' q V (m - k) := by
    intro k
    induction k with
    | zero => intro _; rfl
    | succ k ih =>
      intro hk
      have e : m - k = (m - 1 - k) + 1 := by omega
      have e' : m - (k + 1) = m - 1 - k := by omega
      rw [badi_altOut_succ, ih (by omega), hX k hk, msin_out_neg, e, badi_altOut_succ,
        out_out _ _ _ (badiX_active hc hc' _), e']
  refine Or.inr ⟨d, d', m, hdd, hd, hd', hm, ?_, fun k hk => ?_⟩
  · rw [key m le_rfl, Nat.sub_self]; rfl
  · change inner ℝ ((badiX d d' k).rel q)
      ((badiX d d' k).e.relVel (altOut d d' q (-altOut c c' q V m) k)) < 0
    have e : m - k = (m - 1 - k) + 1 := by omega
    rw [key k hk.le, hX k hk, map_neg, inner_neg_right, e, badi_altOut_succ,
      Contact.inner_rel_out _ _ _ (badiX_active hc hc' _), neg_neg]
    exact hlt (m - 1 - k) (by omega)

/-- The velocity `V` just before the time `t`. -/
@[expose] def LeftVel (v : ℝ → Conf ι ν) (t : ℝ) (V : Conf ι ν) : Prop :=
  ∃ ε > (0 : ℝ), ∀ u ∈ Ioo (t - ε) t, v u = V

theorem LeftVel.unique {v : ℝ → Conf ι ν} {t : ℝ} {V W : Conf ι ν} (h : LeftVel v t V)
    (h' : LeftVel v t W) : V = W := by
  obtain ⟨ε, hε, h1⟩ := h
  obtain ⟨ε', hε', h1'⟩ := h'
  exact msin_left_unique (sub_lt_self t hε) (sub_lt_self t hε') h1 h1'

theorem msin_exists_leftVel {q v : ℝ → Conf ι ν} {t₀ : ℝ} (h : M.IsSingularTrajectory q v t₀) :
    ∃ W, LeftVel v t₀ W ∧ M.IsBranch (q t₀) W (v t₀) := by
  obtain ⟨-, -, W, ε, hε, h1, -, h2⟩ := h
  exact ⟨W, ⟨ε, hε, fun u hu => (h1 u hu).1⟩, h2⟩

/-- The reversal of a trajectory with one singularity. -/
theorem msin_singular_rev {q v vl : ℝ → Conf ι ν} (hvl : ∀ (u a : ℝ) (V : Conf ι ν),
    a < u → (∀ s ∈ Ioo a u, v s = V) → vl u = V) {t₀ : ℝ} (h : M.IsSingularTrajectory q v t₀)
    {V : Conf ι ν} (hV : LeftVel v t₀ V) :
    M.IsSingularTrajectory (fun u => q (-u)) (fun u => -vl (-u)) (-t₀) ∧ -vl (- -t₀) = -V ∧
      LeftVel (fun u => -vl (-u)) (-t₀) (-v t₀) := by
  obtain ⟨h1, h2, W, ε, hε, hl, hr, hb⟩ := h
  rw [regularOn_iff] at h1 h2
  obtain rfl : V = W := hV.unique ⟨ε, hε, fun u hu => (hl u hu).1⟩
  have e0 : vl t₀ = V := hvl _ (t₀ - ε) _ (by linarith) fun s hs => (hl s hs).1
  have e1 : ∀ u ∈ Ioo t₀ (t₀ + ε), vl u = v t₀ := fun u hu =>
    hvl u t₀ _ hu.1 fun s hs => (hr s ⟨hs.1.le, hs.2.trans hu.2⟩).1
  have e2 : ∀ u ∈ Ioo (t₀ - ε) t₀, vl u = V := fun u hu =>
    hvl u (t₀ - ε) _ hu.1 fun s hs => (hl s ⟨hs.1, hs.2.trans hu.2⟩).1
  have e3 : ∀ u ∈ Ioo (-t₀ - ε) (-t₀), -vl (-u) = -v t₀ := fun u hu => by
    rw [e1 (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩]
  refine ⟨⟨(regularOn_iff _ _ _).2 fun t ht => ?_, (regularOn_iff _ _ _).2 fun t ht => ?_,
    -v t₀, ε, hε, fun u hu => ⟨e3 u hu, ?_⟩, fun u hu => ?_, ?_⟩, by rw [neg_neg, e0],
    ε, hε, e3⟩
  · exact msin_regularAt_rev hvl (h2 (-t) (by rw [mem_Ioi]; linarith [mem_Iio.1 ht]))
  · exact msin_regularAt_rev hvl (h1 (-t) (by rw [mem_Iio]; linarith [mem_Ioi.1 ht]))
  · simp only [neg_neg]
    rw [(hr (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2]; module
  · simp only [neg_neg, e0]
    rcases hu.1.eq_or_lt with rfl | hu1
    · simp [e0]
    have hu' : -u ∈ Ioo (t₀ - ε) t₀ := ⟨by linarith [hu.2], by linarith⟩
    refine ⟨by rw [e2 (-u) hu'], ?_⟩
    rw [(hl (-u) hu').2]; module
  · simp only [neg_neg, e0]
    exact msin_branch_rev hb

/-- A singular time is not a time at which nothing is touched. -/
theorem msin_ne_zero {q v : ℝ → Conf ι ν} {t₀ : ℝ} (h : M.IsSingularTrajectory q v t₀)
    (h0 : M.UStrict (q 0)) : t₀ ≠ 0 := by
  rintro rfl
  obtain ⟨W, -, hb⟩ := msin_exists_leftVel h
  rcases hb.1 with ⟨c, h1, -⟩ | ⟨c, _, _, h1, -⟩
  · exact (h0 c).ne' h1.1
  · exact (h0 c).ne' h1

/-- At a time when nothing is touched the reversed velocity is the negative one. -/
theorem msin_left_zero {q v vl : ℝ → Conf ι ν} (hvl : ∀ (u a : ℝ) (V : Conf ι ν),
    a < u → (∀ s ∈ Ioo a u, v s = V) → vl u = V) (h : M.RegularAt q v 0) (h0 : M.UStrict (q 0)) :
    vl 0 = v 0 := by
  obtain ⟨vm, ε, hε, hl, -, ⟨h1, -⟩ | ⟨c, h1, -⟩⟩ := h
  · rw [h1]; exact hvl _ (0 - ε) _ (by linarith) fun s hs => (hl s hs).1
  · exact absurd h1.1 (h0 c).ne'

/-- The property of having at most one singularity does not depend on the direction of time. -/
theorem msin_atMostOne_rev {x : M.LState} (hx : M.UStrict x.1)
    (h : M.AtMostOneSingularity (rev x)) : M.AtMostOneSingularity x := by
  have hneg : ∀ {q v vl : ℝ → Conf ι ν}, (∀ (u a : ℝ) (V : Conf ι ν),
      a < u → (∀ s ∈ Ioo a u, v s = V) → vl u = V) → M.RegularAt q v 0 →
      (q 0, v 0) = ((rev x).1, (rev x).2.1) → ((q (-0), -vl (-0)) : Conf ι ν × Conf ι ν) =
        (x.1, x.2.1) := by
    intro q v vl hvl hreg h0
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    have h3 : q 0 = x.1 := h1
    have h4 : v 0 = -x.2.1 := h2
    rw [neg_zero, msin_left_zero hvl hreg (by rw [h3]; exact hx), h3, h4, neg_neg]
  rcases h with ⟨q, v, hreg, h0⟩ | ⟨q, v, t₀, hs, h0, hf, hp, hn, hn'⟩
  · obtain ⟨vl, hvl⟩ := msin_exists_left v
    rw [regularOn_iff] at hreg
    exact Or.inl ⟨fun u => q (-u), fun u => -vl (-u), (regularOn_iff _ _ _).2 fun t _ =>
      msin_regularAt_rev hvl (hreg (-t) trivial), hneg hvl (hreg 0 trivial) h0⟩
  have conv : ∀ q v : ℝ → Conf ι ν, M.IsSingularTrajectory q v t₀ →
      (q 0, v 0) = ((rev x).1, (rev x).2.1) → ∀ V, LeftVel v t₀ V →
      ∃ q' v', M.IsSingularTrajectory q' v' (-t₀) ∧ (q' 0, v' 0) = (x.1, x.2.1) ∧
        q' (-t₀) = q t₀ ∧ v' (-t₀) = -V ∧ LeftVel v' (-t₀) (-v t₀) := by
    intro q v hs h0 V hV
    obtain ⟨vl, hvl⟩ := msin_exists_left v
    obtain ⟨h1, h2, h3⟩ := msin_singular_rev hvl hs hV
    have h4 : q 0 = x.1 := (Prod.mk.inj h0).1
    have h5 : M.RegularAt q v 0 := by
      have h6 := msin_ne_zero hs (by rw [h4]; exact hx)
      rcases lt_or_gt_of_ne h6 with h7 | h7
      · exact (regularOn_iff _ _ _).1 hs.2.1 0 h7
      · exact (regularOn_iff _ _ _).1 hs.1 0 h7
    exact ⟨_, _, h1, hneg hvl h5 h0, by simp only [neg_neg], h2, h3⟩
  obtain ⟨W, hW, hbW⟩ := msin_exists_leftVel hs
  obtain ⟨q', v', a1, a2, a3, a4, a5⟩ := conv q v hs h0 W hW
  refine Or.inr ⟨q', v', -t₀, a1, a2, fun ht V V' hV hb => ?_, fun ht V hb => ?_,
    fun ht V hV => ?_, fun ht => ?_⟩
  · obtain rfl : V = -v t₀ := LeftVel.unique hV a5
    rw [a3] at hb
    have hb' := msin_branch_rev hb
    rw [neg_neg] at hb'
    obtain ⟨q₂, v₂, b1, b2, b3⟩ := hp (by linarith) (-V') hb'
    obtain ⟨q₃, v₃, c1, c2, -, c4, -⟩ := conv q₂ v₂ b1 b2 (-V') b3
    exact ⟨q₃, v₃, c1, c2, by rw [c4, neg_neg]⟩
  · rw [a3, a4] at hb
    have hb' := msin_branch_rev hb
    rw [neg_neg] at hb'
    obtain ⟨q₂, v₂, b1, b2, b3⟩ := hf (by linarith) W (-V) hW hb'
    obtain ⟨W₂, hW₂, -⟩ := msin_exists_leftVel b1
    obtain ⟨q₃, v₃, c1, c2, -, -, c5⟩ := conv q₂ v₂ b1 b2 W₂ hW₂
    rw [b3, neg_neg] at c5
    exact ⟨q₃, v₃, c1, c2, c5⟩
  · obtain rfl : V = -v t₀ := LeftVel.unique hV a5
    rw [a3]
    exact hn' (by linarith)
  · rw [a3, a4, neg_neg]
    exact hn (by linarith) W hW

/-! ### Change of the speed -/

theorem msin_simple_smul {q V : Conf ι ν} {k : ℝ} (hk : 0 < k) (h : M.SimpleSingular q V) :
    M.SimpleSingular q (k • V) := by
  rcases h with ⟨c, h1, h2, h3⟩ | ⟨c₁, c₂, h1, h2, h3, h4, h5, h6, h7⟩
  · refine Or.inl ⟨c, h1, ?_, ?_⟩
    · rw [map_smul, real_inner_smul_right, h2, mul_zero]
    · rw [map_smul]; exact smul_ne_zero hk.ne' h3
  · refine Or.inr ⟨c₁, c₂, h1, h2, h3, h4, h5, ?_, ?_⟩
    · rw [map_smul, real_inner_smul_right]; exact mul_pos hk h6
    · rw [map_smul, real_inner_smul_right]; exact mul_pos hk h7

theorem msin_altOut_smul (c c' : M.Contact) (q V : Conf ι ν) (k : ℝ) (m : ℕ) :
    altOut c c' q (k • V) m = k • altOut c c' q V m := by
  induction m with
  | zero => rfl
  | succ m ih => rw [badi_altOut_succ, badi_altOut_succ, ih, msin_out_smul]

theorem msin_branch_smul {q V V' : Conf ι ν} {k : ℝ} (hk : 0 < k) (h : M.IsBranch q V V') :
    M.IsBranch q (k • V) (k • V') := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨msin_simple_smul hk h1, by rw [← smul_neg]; exact msin_simple_smul hk h2, ?_⟩
  rcases h3 with ⟨rfl, hc⟩ | ⟨c, c', m, hne, hc, hc', hm, rfl, hlt⟩
  · exact Or.inl ⟨rfl, hc⟩
  · refine Or.inr ⟨c, c', m, hne, hc, hc', hm, (msin_altOut_smul _ _ _ _ _ _).symm, fun j hj => ?_⟩
    rw [msin_altOut_smul, map_smul, real_inner_smul_right]
    exact mul_neg_of_pos_of_neg hk (hlt j hj)

theorem msin_noTangency_smul {q V : Conf ι ν} {k : ℝ} (hk : 0 < k) (h : M.NoInternalTangency q V) :
    M.NoInternalTangency q (k • V) := by
  intro c c' hne hc hc'
  obtain ⟨m, hm, h1, h2⟩ := h c c' hne hc hc'
  refine ⟨m, hm, ?_, fun j hj => ?_⟩
  · rw [msin_altOut_smul]
    exact msin_simple_smul hk h1
  · rw [msin_altOut_smul, map_smul, real_inner_smul_right]
    exact mul_neg_of_pos_of_neg hk (h2 j hj)

theorem msin_regularAt_scale {q v : ℝ → Conf ι ν} {k t : ℝ} (hk : 0 < k)
    (h : M.RegularAt q v (k * t)) :
    M.RegularAt (fun s => q (k * s)) (fun s => k • v (k * s)) t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := h
  have hkε : k * (ε / k) = ε := by field_simp
  refine ⟨k • vm, ε / k, div_pos hε hk, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · have a1 : k * (t - ε / k) < k * u := mul_lt_mul_of_pos_left hu.1 hk
    have a2 : k * u < k * t := mul_lt_mul_of_pos_left hu.2 hk
    obtain ⟨h4, h5⟩ := h1 (k * u) ⟨by rw [mul_sub, hkε] at a1; exact a1, a2⟩
    refine ⟨by simp only [h4], ?_⟩
    simp only [h5]
    module
  · have a1 : k * t ≤ k * u := mul_le_mul_of_nonneg_left hu.1 hk.le
    have a2 : k * u < k * (t + ε / k) := mul_lt_mul_of_pos_left hu.2 hk
    obtain ⟨h4, h5⟩ := h2 (k * u) ⟨a1, by rw [mul_add, hkε] at a2; exact a2⟩
    refine ⟨by simp only [h4], ?_⟩
    simp only [h5]
    module
  · rcases h3 with ⟨h4, h5⟩ | ⟨c, h4, h5, h6⟩
    · exact Or.inl ⟨by simp only [h4], h5⟩
    · refine Or.inr ⟨c, h4, ?_, ?_⟩
      · rw [map_smul, real_inner_smul_right]
        exact mul_neg_of_pos_of_neg hk h5
      · simp only [h6, msin_out_smul]

theorem msin_leftVel_scale {v : ℝ → Conf ι ν} {k t : ℝ} (hk : 0 < k) {V : Conf ι ν}
    (h : LeftVel v (k * t) V) : LeftVel (fun s => k • v (k * s)) t (k • V) := by
  obtain ⟨ε, hε, h1⟩ := h
  have hkε : k * (ε / k) = ε := by field_simp
  refine ⟨ε / k, div_pos hε hk, fun u hu => ?_⟩
  have a1 : k * (t - ε / k) < k * u := mul_lt_mul_of_pos_left hu.1 hk
  have a2 : k * u < k * t := mul_lt_mul_of_pos_left hu.2 hk
  simp only [h1 (k * u) ⟨by rw [mul_sub, hkε] at a1; exact a1, a2⟩]

theorem msin_singular_scale {q v : ℝ → Conf ι ν} {k t : ℝ} (hk : 0 < k)
    (h : M.IsSingularTrajectory q v (k * t)) :
    M.IsSingularTrajectory (fun s => q (k * s)) (fun s => k • v (k * s)) t := by
  obtain ⟨h1, h2, V, ε, hε, h3, h4, h5⟩ := h
  rw [regularOn_iff] at h1 h2
  have hkε : k * (ε / k) = ε := by field_simp
  refine ⟨(regularOn_iff _ _ _).2 fun s hs => msin_regularAt_scale hk
      (h1 _ (mul_lt_mul_of_pos_left hs hk)),
    (regularOn_iff _ _ _).2 fun s hs => msin_regularAt_scale hk
      (h2 _ (mul_lt_mul_of_pos_left hs hk)), k • V, ε / k, div_pos hε hk, fun u hu => ?_,
    fun u hu => ?_, msin_branch_smul hk h5⟩
  · have a1 : k * (t - ε / k) < k * u := mul_lt_mul_of_pos_left hu.1 hk
    have a2 : k * u < k * t := mul_lt_mul_of_pos_left hu.2 hk
    obtain ⟨h6, h7⟩ := h3 (k * u) ⟨by rw [mul_sub, hkε] at a1; exact a1, a2⟩
    refine ⟨by simp only [h6], ?_⟩
    simp only [h7]
    module
  · have a1 : k * t ≤ k * u := mul_le_mul_of_nonneg_left hu.1 hk.le
    have a2 : k * u < k * (t + ε / k) := mul_lt_mul_of_pos_left hu.2 hk
    obtain ⟨h6, h7⟩ := h4 (k * u) ⟨a1, by rw [mul_add, hkε] at a2; exact a2⟩
    refine ⟨by simp only [h6], ?_⟩
    simp only [h7]
    module

/-- The property of having at most one singularity does not depend on the speed. -/
theorem msin_atMostOne_smul {x : M.LState} {k : ℝ} (hk : 0 < k) (h : M.AtMostOneSingularity x) :
    M.AtMostOneSingularity ((x.1, k • x.2) : M.LState) := by
  have hz : ∀ {q v : ℝ → Conf ι ν}, (q 0, v 0) = (x.1, x.2.1) →
      ((q (k * 0), k • v (k * 0)) : Conf ι ν × Conf ι ν) = (x.1, k • x.2.1) := by
    intro q v h0
    obtain ⟨h1, h2⟩ := Prod.mk.inj h0
    rw [mul_zero, h1, h2]
  have hinv : ∀ W : Conf ι ν, k • k⁻¹ • W = W := fun W => smul_inv_smul₀ hk.ne' W
  rcases h with ⟨q, v, hreg, h0⟩ | ⟨q, v, t₀, hs, h0, hf, hp, hn, hn'⟩
  · rw [regularOn_iff] at hreg
    exact Or.inl ⟨fun s => q (k * s), fun s => k • v (k * s), (regularOn_iff _ _ _).2 fun t _ =>
      msin_regularAt_scale hk (hreg _ trivial), hz h0⟩
  obtain ⟨t₁, rfl⟩ : ∃ t₁, t₀ = k * t₁ := ⟨t₀ / k, by field_simp⟩
  obtain ⟨W, hW, hbW⟩ := msin_exists_leftVel hs
  refine Or.inr ⟨_, _, t₁, msin_singular_scale hk hs, hz h0, fun ht V V' hV hb => ?_,
    fun ht V hb => ?_, fun ht V hV => ?_, fun ht => ?_⟩
  · obtain rfl : V = k • W := LeftVel.unique hV (msin_leftVel_scale hk hW)
    have hb' := msin_branch_smul (inv_pos.2 hk) hb
    rw [inv_smul_smul₀ hk.ne'] at hb'
    obtain ⟨q₂, v₂, b1, b2, b3⟩ := hf (mul_pos hk ht) W (k⁻¹ • V') hW hb'
    refine ⟨_, _, msin_singular_scale hk b1, hz b2, ?_⟩
    simp only [b3, hinv]
  · have hb' := msin_branch_smul (inv_pos.2 hk) hb
    simp only [inv_smul_smul₀ hk.ne'] at hb'
    obtain ⟨q₂, v₂, b1, b2, b3⟩ := hp (mul_neg_of_pos_of_neg hk ht) (k⁻¹ • V) hb'
    refine ⟨_, _, msin_singular_scale hk b1, hz b2, ?_⟩
    have h1 := msin_leftVel_scale hk b3
    rw [hinv] at h1
    exact h1
  · obtain rfl : V = k • W := LeftVel.unique hV (msin_leftVel_scale hk hW)
    exact msin_noTangency_smul hk (hn (mul_pos hk ht) W hW)
  · simp only [← smul_neg]
    exact msin_noTangency_smul hk (hn' (mul_neg_of_pos_of_neg hk ht))

/-! ### Half-orbits -/

/-- The forward orbit of the reversed state is, read backward, the backward orbit of the state. -/
theorem msin_backward_of_forward {a b : Conf ι ν} (h : ∃ q v, M.IsForwardOrbit q v (a, -b)) :
    ∃ q v, M.IsBackwardOrbit q v (a, b) := by
  obtain ⟨q, v, h1, ⟨ε, hε, h2⟩, h3⟩ := h
  obtain ⟨hq, hv⟩ := Prod.mk.inj h1
  obtain ⟨vl, hvl⟩ := msin_exists_left v
  rw [regularOn_iff] at h3
  have e1 : ∀ u ∈ Ioo 0 ε, vl u = -b := fun u hu => by
    rw [← hv]
    exact hvl u 0 _ hu.1 fun s hs => (h2 s ⟨hs.1.le, hs.2.trans hu.2⟩).1
  refine ⟨fun u => q (-u), fun u => if u = 0 then b else -vl (-u), ?_, ⟨ε, hε, fun u hu => ?_⟩, ?_⟩
  · simp only [neg_zero, ite_true, hq]
  · rcases hu.2.eq_or_lt with rfl | hu1
    · simp
    have hu' : -u ∈ Ioo 0 ε := ⟨by linarith, by linarith [hu.1]⟩
    simp only [ite_true, ite_eq_right hu1.ne, e1 (-u) hu', neg_neg, neg_zero, true_and]
    rw [(h2 (-u) ⟨hu'.1.le, hu'.2⟩).2, hv]; module
  · rw [regularOn_iff]
    intro t ht
    have ht' : 0 < -t := by linarith [mem_Iio.1 ht]
    refine good_congr (msin_regularAt_rev hvl (h3 (-t) ht')) ht' fun u hu => ⟨rfl, ?_⟩
    have hu0 : u ≠ 0 := by have := hu.2; rw [add_neg_cancel] at this; exact this.ne
    simp only [ite_eq_right hu0]

/-- The two half-orbits of a state at which nothing is touched form a regular trajectory. -/
theorem msin_regular_glue {q₁ v₁ q₂ v₂ : ℝ → Conf ι ν} {a b : Conf ι ν} (h0 : M.UStrict a)
    (h₁ : M.IsBackwardOrbit q₁ v₁ (a, b)) (h₂ : M.IsForwardOrbit q₂ v₂ (a, b)) :
    ∃ q v, M.IsURegularTrajectoryOn univ q v ∧ (q 0, v 0) = (a, b) := by
  obtain ⟨e1, ⟨ε, hε, e2⟩, e3⟩ := h₁
  obtain ⟨f1, ⟨ε', hε', f2⟩, f3⟩ := h₂
  obtain ⟨hq1, hv1⟩ := Prod.mk.inj e1
  obtain ⟨hq2, hv2⟩ := Prod.mk.inj f1
  rw [regularOn_iff] at e3 f3
  let q : ℝ → Conf ι ν := fun t => if t < 0 then q₁ t else q₂ t
  let v : ℝ → Conf ι ν := fun t => if t < 0 then v₁ t else v₂ t
  have hl : ∀ t < 0, q t = q₁ t ∧ v t = v₁ t := fun t ht => ⟨ite_eq_left ht, ite_eq_left ht⟩
  have hr : ∀ t, 0 ≤ t → q t = q₂ t ∧ v t = v₂ t := fun t ht =>
    ⟨ite_eq_right (not_lt.2 ht), ite_eq_right (not_lt.2 ht)⟩
  have hq0 : q 0 = a := (hr 0 le_rfl).1.trans hq2
  have hv0 : v 0 = b := (hr 0 le_rfl).2.trans hv2
  refine ⟨q, v, (regularOn_iff _ _ _).2 fun t _ => ?_, by rw [hq0, hv0]⟩
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · exact good_congr (e3 t ht) (neg_pos.2 ht) fun u hu => hl u (by linarith [hu.2])
  · refine ⟨b, min ε ε', lt_min hε hε', fun u hu => ?_, fun u hu => ?_,
      Or.inl ⟨hv0, by rw [hq0]; exact h0⟩⟩
    · obtain ⟨k1, k2⟩ := e2 u ⟨by linarith [hu.1, min_le_left ε ε'], hu.2.le⟩
      rw [(hl u hu.2).1, (hl u hu.2).2, hq0, k1, k2, hq1, hv1, sub_zero]
      exact ⟨rfl, rfl⟩
    · obtain ⟨k1, k2⟩ := f2 u ⟨hu.1, by linarith [hu.2, min_le_right ε ε']⟩
      rw [(hr u hu.1).1, (hr u hu.1).2, hq0, hv0, k1, k2, hq2, hv2, sub_zero]
      exact ⟨rfl, rfl⟩
  · exact good_congr (f3 t ht) ht fun u hu => hr u (by linarith [hu.1])

/-- An interior state has a regular forward orbit or runs into a singular hit. -/
theorem msin_dichotomy {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {q V : Conf ι ν} (hq : M.UStrict q) (hV : V ∈ M.velSpace) (hE : M.kinetic V = 1 / 2) :
    (∃ Q W, M.IsForwardOrbit Q W (q, V)) ∨
      ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular q V s l := by
  by_contra hcon
  push Not at hcon
  obtain ⟨hn, hcon⟩ := hcon
  have hfree : ∃ δ > (0 : ℝ), ∀ u ∈ Ioc 0 δ, M.UStrict (q + u • V) :=
    outr_free_of ∅ (fun c _ => hq c) (fun c hc => absurd hc (notMem_empty c))
  obtain ⟨Q, W, h⟩ := outr_glue hfree fun T => by
    obtain ⟨k, hk⟩ := exists_nat_ge (T / ε₀)
    obtain ⟨s, l, hF, h1 | h1⟩ := outr_long_word T (k * N₀ + 1) q V hfree hcon
    · exact ⟨s, l, hF, h1⟩
    · refine ⟨s, l, hF, le_trans ?_ (outr_word_time hcoll hF hV hE (k := k) (by omega))⟩
      rwa [div_le_iff₀ hε₀] at hk
  exact hn Q W h

/-! ### Regular singular states -/

variable (M) in
/-- A simple incoming singular state with a regular past, with a branch, without internal tangencies, and
such that all branches have a regular future. -/
@[expose] def SingleIncoming (z : Conf ι ν × Conf ι ν) : Prop :=
  z ∈ M.incomingSection ∧ (∃ q v, M.IsBackwardOrbit q v z) ∧ (∃ V', M.IsBranch z.1 z.2 V') ∧
    (∀ V', M.IsBranch z.1 z.2 V' → ∃ q v, M.IsForwardOrbit q v (z.1, V')) ∧
      M.NoInternalTangency z.1 z.2

/-- A state that runs into a singular state with regular past and futures has exactly one
singularity. -/
theorem msin_of_single {x : M.LState} (hx : M.UStrict x.1) {s : ℝ} {l : List (M.Contact × ℝ)}
    (hs : EndsSingular x.1 x.2.1 s l) (hg : SingleIncoming M (endState x.1 x.2.1 s l)) :
    M.AtMostOneSingularity x := by
  obtain ⟨-, hσ⟩ := good_singularHit l _ _ _ hs
  obtain ⟨-, ⟨q₁, v₁, h₁⟩, ⟨V', hV'⟩, hfut, hnit⟩ := hg
  have hback := good_backward hx hs h₁
  set z := endState x.1 x.2.1 s l with hz
  set σ := totalTime s l with hσ'
  have hglue : ∀ W, M.IsBranch z.1 z.2 W → ∃ q v, M.IsSingularTrajectory q v σ ∧
      (q 0, v 0) = (x.1, x.2.1) ∧ q σ = z.1 ∧ v σ = W ∧ LeftVel v σ z.2 := by
    intro W hW
    obtain ⟨q₂, v₂, h₂⟩ := hfut W hW
    obtain ⟨q, v, g1, g2, g3, g4, g5⟩ := good_glue (σ := σ) h₁ h₂ hW
    refine ⟨q, v, g1, ?_, g3, g4, g5⟩
    obtain ⟨k1, k2⟩ := g2 0 hσ
    rw [k1, k2, zero_sub, hback.1, hback.2]
  obtain ⟨q, v, g1, g2, g3, g4, g5⟩ := hglue V' hV'
  refine Or.inr ⟨q, v, σ, g1, g2, fun _ V W hV hW => ?_, fun h => absurd h (not_lt.2 hσ.le),
    fun _ V hV => ?_, fun h => absurd h (not_lt.2 hσ.le)⟩
  swap
  · obtain rfl : V = z.2 := LeftVel.unique hV g5
    rw [g3]
    exact hnit
  obtain rfl : V = z.2 := LeftVel.unique hV g5
  rw [g3] at hW
  obtain ⟨q', v', k1, k2, -, k3, -⟩ := hglue W hW
  exact ⟨q', v', k1, k2, k3⟩

/-! ### The exceptional singular states -/

variable (M) in
/-- The dimension of the singular sections. -/
@[expose] noncomputable def secDim : ℝ :=
  (Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3

theorem msin_secDim_pos (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) : 0 < (secDim M) := by
  have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
    rw [Module.finrank_pi_fintype]; simp
  have h2 : 2 * 2 ≤ Fintype.card ι * ν := Nat.mul_le_mul hN hν
  have h3 : (4 : ℝ) ≤ Module.finrank ℝ (Conf ι ν) := by rw [h1]; exact_mod_cast h2
  have h4 : (0 : ℝ) ≤ Module.finrank ℝ M.velSpace := Nat.cast_nonneg _
  unfold secDim
  linarith

theorem msin_finrank : (Module.finrank ℝ M.LState : ℝ) = (secDim M) + 3 := by
  rw [secDim, Module.finrank_prod]; push_cast; ring

theorem msin_contDiff_incl : ContDiff ℝ 1 (inclL M) := (inclL M).contDiff

theorem msin_isometry_incl : Isometry (inclL M) := isometry_id.prodMap isometry_subtypeVal

/-- The simple outgoing singular states without a regular forward orbit. -/
theorem msin_sigma_outgoing (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀)
    (hcoll : M.CollisionBound N₀ ε₀) :
    SigmaNull (secDim M) {x ∈ M.outgoingSection | ¬ ∃ q v, M.IsForwardOrbit q v x} := by
  have hC := outr_countable_contact M
  have hd := msin_secDim_pos (M := M) hν hN
  have h1 : SigmaNull (secDim M) {x : M.LState | (x.1, x.2.1) ∈ M.outgoingSection ∧
      ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular x.1 x.2.1 s l} := by
    refine msin_sigma_of_local (G := Fin 4 → ℝ)
      (f := fun (j : StartType M × List M.Contact × EndType M) (y : M.LState) i =>
        testFun j i (inclL M y)) ?_ ?_ hd.le
    · rintro x ⟨hx, s, l, hE⟩
      exact outr_submersion hx hE
    · rw [msin_finrank, Module.finrank_fin_fun]
      push_cast
      linarith
  refine (h1.image hd.le (f := inclL M) fun x _ => msin_contDiff_incl.contDiffAt).mono ?_
  rintro x ⟨hx, hn⟩
  obtain ⟨s, l, hE⟩ := outr_dichotomy hε₀ hcoll hx hn
  exact ⟨(x.1, ⟨x.2, hx.1⟩), ⟨hx, s, l, hE⟩, rfl⟩

/-- The incoming singular states that are not simple. -/
theorem msin_sigma_nonsimple (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate) :
    SigmaNull (secDim M) (M.incomingSingular \ M.incomingSection) := by
  have hC := outr_countable_contact M
  have hd := msin_secDim_pos (M := M) hν hN
  have h1 : SigmaNull (secDim M)
      {x : M.LState | (x.1, x.2.1) ∈ M.incomingSingular \ M.incomingSection} := by
    refine msin_sigma_of_local (G := Fin 4 → ℝ)
      (f := fun (j : Fin 4 → NonsLabel M) (y : M.LState) a => nonsFun M (j a) y) ?_ ?_ hd.le
    · intro x hx
      exact msin_submersion_of_rank nons_contDiff (nons_rank_four hν hM hx.1 hx.2)
    · rw [msin_finrank, Module.finrank_fin_fun]
      push_cast
      linarith
  refine (h1.image hd.le (f := inclL M) fun x _ => msin_contDiff_incl.contDiffAt).mono ?_
  rintro ⟨q, V⟩ hz
  exact ⟨(q, ⟨V, hz.1.1⟩), hz, rfl⟩

/-- The double contacts at which some velocity of the alternating reflections is tangent. -/
theorem msin_sigma_tangent (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    SigmaNull (secDim M) (badiTangent M) := by
  have hC := outr_countable_contact M
  have hd := msin_secDim_pos (M := M) hν hN
  have h1 : SigmaNull (secDim M) {x : M.LState | (x.1, x.2.1) ∈ badiTangent M} := by
    refine msin_sigma_of_local (f := badiF M) ?_ ?_ hd.le
    · rintro ⟨q, V⟩ ⟨_, hE, c, c', m, hc, hc', hli, hg⟩
      refine ⟨(c, c', m), (badi_contDiff_F _).contDiffAt, ?_, badi_surjective hc hc' hli hE hg⟩
      simp only at hE hc hc' hg
      simp only [badiF, hE, hc, hc', hg, sub_self]
      rfl
    · rw [msin_finrank]
      simp only [Module.finrank_prod, Module.finrank_self]
      push_cast
      linarith
  refine (h1.image hd.le (f := inclL M) fun x _ => msin_contDiff_incl.contDiffAt).mono ?_
  rintro ⟨q, V⟩ hz
  exact ⟨(q, ⟨V, hz.1⟩), hz, rfl⟩

/-- The incoming singular states without regular past or futures are covered by countably many compact
null sets. -/
theorem msin_sigma_incoming (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate) {N₀ : ℕ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) :
    SigmaNull (secDim M) {z ∈ M.incomingSingular | ¬ SingleIncoming M z} := by
  have hC := outr_countable_contact M
  have hd := msin_secDim_pos (M := M) hν hN
  have hA := msin_sigma_outgoing hν hN hε₀ hcoll
  set A : Set (Conf ι ν × Conf ι ν) :=
    {x ∈ M.outgoingSection | ¬ ∃ q v, M.IsForwardOrbit q v x} with hAdef
  have hneg : SigmaNull (secDim M) ((fun x : Conf ι ν × Conf ι ν => (x.1, -x.2)) '' A) :=
    hA.image hd.le fun x _ => (contDiff_fst.prodMk contDiff_snd.neg).contDiffAt
  have hback : SigmaNull (secDim M)
      (⋃ j : M.Contact × M.Contact × ℕ, badiBack j.1 j.2.1 j.2.2 '' A) :=
    msin_sigma_iUnion fun j => hA.image hd.le fun x _ => (badi_contDiff_back _ _ _).contDiffAt
  refine ((msin_sigma_nonsimple hν hN hM).union (hneg.union ((msin_sigma_tangent hν hN).union
    (hA.union hback)))).mono ?_
  rintro z ⟨hz, hbad⟩
  by_cases hin : z ∈ M.incomingSection
  swap
  · exact Or.inl ⟨hz, hin⟩
  by_cases hB : ∃ q v, M.IsBackwardOrbit q v z
  swap
  · refine Or.inr (Or.inl ⟨(z.1, -z.2), ⟨hin, fun h => hB (msin_backward_of_forward h)⟩, ?_⟩)
    simp only [neg_neg]
  by_cases hT : z ∈ badiTangent M
  · exact Or.inr (Or.inr (Or.inl hT))
  refine Or.inr (Or.inr (Or.inr ?_))
  obtain ⟨hV, hK, hadm, -, -⟩ := hz
  have hE : M.massInner z.2 z.2 = 1 := by unfold kinetic at hK; linarith
  have hex := badi_exists_branch hM hadm hV hE hin.2.2 hT
  have hbr : ∃ V', M.IsBranch z.1 z.2 V' ∧ ¬ ∃ q v, M.IsForwardOrbit q v (z.1, V') := by
    by_contra hcon
    exact hbad ⟨hin, hB, hex, fun V' h1 => by_contra fun h2 => hcon ⟨V', h1, h2⟩,
      badi_noTangency hM hadm hV hE hin.2.2 hT⟩
  obtain ⟨V', ⟨hS, -, hV'⟩, hF⟩ := hbr
  rcases hV' with ⟨rfl, -⟩ | ⟨c, c', m, -, hc, hc', -, rfl, -⟩
  · exact Or.inl ⟨⟨hV, hK, hS⟩, hF⟩
  · refine Or.inr (mem_iUnion.2 ⟨(c, c', m), (z.1, altOut c c' z.1 z.2 m), ⟨⟨?_, ?_, hS⟩, hF⟩,
      badiBack_altOut hc hc' z.2 m⟩)
    · exact badi_altOut_mem c c' z.1 hV m
    · unfold kinetic at hK ⊢
      rw [badi_altOut_mInner hc hc', hK]

/-! ### The states that run into an exceptional singular state -/

theorem msin_step_contDiffAt {c : M.Contact} {p V : Conf ι ν} (h : ‖c.rel p‖ = 2 * M.radius)
    (h' : inner ℝ (c.rel p) (c.e.relVel V) < 0) (t : ℝ) :
    ContDiffAt ℝ 1 (ssnuStep c) (p + t • c.out p V, c.out p V) := by
  set W := c.out p V with hW
  have hp : p + t • W + t • -W = p := by module
  have h1 : ‖c.rel (p + t • W + t • -W)‖ = 2 * M.radius := by rw [hp, h]
  have h2 : inner ℝ (c.rel (p + t • W + t • -W)) (c.e.relVel (-W)) < 0 := by
    rw [hp, map_neg, inner_neg_right, hW, c.inner_rel_out _ _ h, neg_neg]
    exact h'
  have h5 : ContDiffAt ℝ 1 c.hitState (p + t • W, -W) := by
    refine (Phys.contDiffAt_hitState c ?_ ?_).of_le (by simp)
    · rw [c.hitTime_eq h1 h2]; exact h1
    · rw [c.hitTime_eq h1 h2]; exact h2
  have h6 : ContDiffAt ℝ 1 (fun z : Conf ι ν × Conf ι ν => c.hitState (z.1, -z.2))
      (p + t • W, W) :=
    ContDiffAt.comp (g := c.hitState) (f := fun z : Conf ι ν × Conf ι ν => (z.1, -z.2))
      (p + t • W, W) h5 (contDiff_fst.prodMk contDiff_snd.neg).contDiffAt
  exact h6.fst.prodMk h6.snd.neg

theorem msin_back_contDiffAt (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    EndsSingular q V s l → ContDiffAt ℝ 1 (ssnuBack (l.map Prod.fst)) (endState q V s l) := by
  induction l with
  | nil => intro q V s _; exact contDiffAt_id
  | cons a l ih =>
    intro q V s h
    obtain ⟨-, -, h3, h4, h5⟩ := h
    have h7 := ih _ _ _ h5
    have h6 := (ssnu_back_eq l _ _ _ h5).1
    change ContDiffAt ℝ 1 (fun z => ssnuStep a.1 (ssnuBack (l.map Prod.fst) z))
      (endState (q + s • V) (a.1.out (q + s • V) V) a.2 l)
    refine ContDiffAt.comp (g := ssnuStep a.1) _ ?_ h7
    rw [h6]
    exact msin_step_contDiffAt h3.1 h4 a.2

theorem msin_map_contDiffAt {l : List (M.Contact × ℝ)} {q V : Conf ι ν} {s : ℝ}
    (h : EndsSingular q V s l) {z : Conf ι ν × Conf ι ν} {β : ℝ}
    (hz : (z.1, β • z.2) = endState q V s l) :
    ContDiffAt ℝ 1 (ssnuMap (l.map Prod.fst)) ((z, β), s) := by
  have h2 := msin_back_contDiffAt l q V s h
  have h3 : ContDiffAt ℝ 1
      (fun p : ((Conf ι ν × Conf ι ν) × ℝ) × ℝ => ((p.1.1.1, p.1.2 • p.1.1.2) : Conf ι ν × Conf ι ν))
      ((z, β), s) := by fun_prop
  have h4 : ContDiffAt ℝ 1 (fun p : ((Conf ι ν × Conf ι ν) × ℝ) × ℝ =>
      ssnuBack (l.map Prod.fst) (p.1.1.1, p.1.2 • p.1.1.2)) ((z, β), s) := by
    refine ContDiffAt.comp (g := ssnuBack (l.map Prod.fst)) _ ?_ h3
    change ContDiffAt ℝ 1 _ (z.1, β • z.2)
    rw [hz]; exact h2
  exact (h4.fst.sub (contDiffAt_snd.smul h4.snd)).prodMk h4.snd

variable (M) in
/-- The interior states that run into an exceptional singular state. -/
@[expose] def badStates : Set M.LState :=
  {x | x ∈ M.interiorStates ∧ ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular x.1 x.2.1 s l ∧
    ∃ z ∈ {z ∈ M.incomingSingular | ¬ SingleIncoming M z}, ∃ β : ℝ,
      (z.1, β • z.2) = endState x.1 x.2.1 s l}

theorem msin_sigma_badStates (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate) {N₀ : ℕ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) :
    SigmaNull ((Module.finrank ℝ M.LState : ℝ) - 1) (badStates M) := by
  have hC := outr_countable_contact M
  have hd := msin_secDim_pos (M := M) hν hN
  have hdim : (Module.finrank ℝ M.LState : ℝ) - 1 = (secDim M) + 1 + 1 := by
    rw [msin_finrank]; ring
  rw [hdim]
  set B := {z ∈ M.incomingSingular | ¬ SingleIncoming M z} with hB
  have hprod : SigmaNull ((secDim M) + 1 + 1) ((B ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) :=
    ((msin_sigma_incoming hν hN hM hε₀ hcoll).prod hd).prod (by linarith)
  have hcs : SigmaNull ((secDim M) + 1 + 1) (⋃ cs : List M.Contact, ssnuMap cs ''
      {p ∈ (B ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ) | ContDiffAt ℝ 1 (ssnuMap cs) p}) :=
    msin_sigma_iUnion fun cs =>
      (hprod.mono (sep_subset _ _)).image (by linarith) fun p hp => hp.2
  refine (hcs.preimage (by linarith) msin_isometry_incl).mono ?_
  rintro x ⟨-, s, l, h, z, hz, β, hβ⟩
  exact mem_iUnion.2 ⟨l.map Prod.fst, ((z, β), s),
    ⟨⟨⟨hz, mem_univ _⟩, mem_univ _⟩, msin_map_contDiffAt h hβ⟩, (ssnu_map_eq h hβ).1⟩

/-- A state that runs into a singularity, but not into an exceptional one, has exactly one
singularity. -/
theorem msin_forward {x : M.LState} (hx : x ∈ M.interiorStates) (hb : x ∉ (badStates M)) {s : ℝ}
    {l : List (M.Contact × ℝ)} (h : EndsSingular x.1 x.2.1 s l) : M.AtMostOneSingularity x := by
  have hV : x.2.1 ≠ 0 := fun h0 => hx.2 (Subtype.ext h0)
  obtain ⟨μ, hμ, hE⟩ : ∃ μ > (0 : ℝ), M.kinetic (μ • x.2.1) = 1 / 2 :=
    ⟨_, inv_pos.2 (Comp.comp_massNorm_pos hV), ssnu_kinetic_unit hV⟩
  obtain ⟨h1, h2⟩ := ssnu_scale hμ l _ _ _ h
  have hz := ssnu_endState_mem _ _ _ _ h1 (M.velSpace.smul_mem _ x.2.2) hE
  have hg : SingleIncoming M (endState x.1 (μ • x.2.1) (s / μ) (l.map fun a => (a.1, a.2 / μ))) := by
    by_contra hg
    refine hb ⟨hx, s, l, h, _, ⟨hz, hg⟩, μ⁻¹, ?_⟩
    rw [h2, smul_smul, inv_mul_cancel₀ hμ.ne', one_smul]
  have h3 : M.AtMostOneSingularity ((x.1, μ • x.2) : M.LState) :=
    msin_of_single (x := (x.1, μ • x.2)) hx.1 h1 hg
  have h4 := msin_atMostOne_smul (inv_pos.2 hμ) h3
  simp only [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul] at h4
  exact h4

theorem msin_rev_rev (x : M.LState) : rev (rev x) = x := Prod.ext rfl (neg_neg _)

/-- An interior state that does not run into an exceptional singular state in either direction of time
has at most one singularity. -/
theorem msin_atMostOne {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    {x : M.LState} (hx : x ∈ M.interiorStates) (hb : x ∉ (badStates M)) (hb' : rev x ∉ (badStates M)) :
    M.AtMostOneSingularity x := by
  have hx' : rev x ∈ M.interiorStates := ⟨hx.1, neg_ne_zero.2 hx.2⟩
  by_cases h1 : ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular x.1 x.2.1 s l
  · obtain ⟨s, l, h⟩ := h1
    exact msin_forward hx hb h
  by_cases h2 : ∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular (rev x).1 (rev x).2.1 s l
  · obtain ⟨s, l, h⟩ := h2
    exact msin_atMostOne_rev hx.1 (msin_forward hx' hb' h)
  -- both half-orbits are regular
  have hV : x.2.1 ≠ 0 := fun h0 => hx.2 (Subtype.ext h0)
  obtain ⟨μ, hμ, hE⟩ : ∃ μ > (0 : ℝ), M.kinetic (μ • x.2.1) = 1 / 2 :=
    ⟨_, inv_pos.2 (Comp.comp_massNorm_pos hV), ssnu_kinetic_unit hV⟩
  have hinv : ∀ W : Conf ι ν, μ⁻¹ • μ • W = W := fun W => inv_smul_smul₀ hμ.ne' W
  have hE' : M.kinetic (-(μ • x.2.1)) = 1 / 2 := by
    rw [← hE, kinetic, kinetic, stab_neg_left, stab_neg_right, neg_neg]
  have hVm : μ • x.2.1 ∈ M.velSpace := M.velSpace.smul_mem _ x.2.2
  rcases msin_dichotomy hε₀ hcoll hx.1 hVm hE with ⟨q₂, v₂, h₂⟩ | ⟨s, l, h⟩
  swap
  · refine (h1 ?_).elim
    have h3 := (ssnu_scale (inv_pos.2 hμ) l _ _ _ h).1
    rw [hinv] at h3
    exact ⟨_, _, h3⟩
  rcases msin_dichotomy hε₀ hcoll hx.1 (M.velSpace.neg_mem hVm) hE' with h₁ | ⟨s, l, h⟩
  swap
  · refine (h2 ?_).elim
    have h3 := (ssnu_scale (inv_pos.2 hμ) l _ _ _ h).1
    rw [smul_neg, hinv] at h3
    exact ⟨_, _, h3⟩
  obtain ⟨q₁, v₁, h₁⟩ := msin_backward_of_forward h₁
  obtain ⟨q, v, h3, h4⟩ := msin_regular_glue hx.1 h₁ h₂
  have h5 : M.AtMostOneSingularity ((x.1, μ • x.2) : M.LState) := Or.inl ⟨q, v, h3, h4⟩
  have h6 := msin_atMostOne_smul (inv_pos.2 hμ) h5
  simp only [smul_smul, inv_mul_cancel₀ hμ.ne', one_smul] at h6
  exact h6

/-! ### The theorem -/

/-- The states with more than one singularity, or with one that is not simple, are covered by countably
many closed null sets of topological codimension at least two. -/
theorem exists_multiple_singularity_cover (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hM : M.Nondegenerate) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) :
    ∃ C : ℕ → Set M.LState, (∀ k, IsClosed (C k) ∧
      μH[(Module.finrank ℝ M.LState : ℝ) - 1] (C k) = 0) ∧
      ∀ x ∈ M.interiorStates, (∀ k, x ∉ C k) → M.AtMostOneSingularity x := by
  have hd := msin_secDim_pos (M := M) hν hN
  have h1 := msin_sigma_badStates hν hN hM hε₀ hcoll
  have hrev : ContDiff ℝ 1 (rev : M.LState → M.LState) := contDiff_fst.prodMk contDiff_snd.neg
  have h2 : SigmaNull ((Module.finrank ℝ M.LState : ℝ) - 1) (rev '' (badStates M)) :=
    h1.image (by rw [msin_finrank]; linarith) fun x _ => hrev.contDiffAt
  obtain ⟨K, hK, hcov⟩ := h1.union h2
  refine ⟨K, fun k => ⟨(hK k).1.isClosed, (hK k).2⟩, fun x hx hxK => ?_⟩
  have h3 : x ∉ (badStates M) ∪ rev '' (badStates M) := fun h =>
    let ⟨k, hk⟩ := mem_iUnion.1 (hcov h)
    hxK k hk
  exact msin_atMostOne hε₀ hcoll hx (fun h => h3 (Or.inl h))
    fun h => h3 (Or.inr ⟨rev x, h, msin_rev_rev x⟩)

end Msin

alias exists_multiple_singularity_cover := Msin.exists_multiple_singularity_cover

end Model

end HardBallsBox
