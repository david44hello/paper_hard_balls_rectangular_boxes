-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.RankFamily
public import HardBallsBox.Proofs.Facets
public import HardBallsBox.Proofs.FreeRays
public import HardBallsBox.Proofs.SingularChart

/-!
# The exceptional family, local ergodicity and the conclusion of the induction step

A regular trajectory can be reversed in time, so outside finitely many velocity subspaces every
regular trajectory has infinitely many collisions in both directions of time. Hence an interior
state outside the slim sets is either locally ergodic, or it lies in one of countably many zero sets
of analytic functions: the singular flow-outs and the rank loci. No wall coincides with such a zero
set, so Baire's theorem gives local ergodicity outside finitely many velocity subspaces, and
crossing the facets of the velocity chambers gives ergodicity.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Model

namespace Efam

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Time reversal of regular trajectories -/

theorem efam_out_neg (c : M.Contact) (q V : Conf ι ν) : c.out q (-V) = -c.out q V := by
  unfold Contact.out; rw [map_neg]

/-- The time reversal of a regular trajectory that starts in the interior. The reversed velocity is
the negative of the left limit of the velocity. -/
theorem efam_exists_reverse {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v)
    (h0 : M.UStrict (q 0)) :
    ∃ v' : ℝ → Conf ι ν, M.IsURegularTrajectoryOn univ (fun t => q (-t)) v' ∧ v' 0 = -v 0 := by
  have H := (regularOn_iff _ _ _).1 hreg
  choose vm ε hε hl hr h using fun t => H t (mem_univ t)
  -- the left limit is determined by the values on a left neighbourhood
  have huniq : ∀ (u a : ℝ) (w : Conf ι ν), a < u → (∀ s ∈ Ioo a u, v s = w) → vm u = w := by
    intro u a w ha hw
    obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt ha (sub_lt_self u (hε u)))
    rw [← (hl u s ⟨(le_max_right _ _).trans_lt hs1, hs2⟩).1]
    exact hw s ⟨(le_max_left _ _).trans_lt hs1, hs2⟩
  refine ⟨fun t => -vm (-t), (regularOn_iff _ _ _).2 fun t _ =>
    ⟨-v (-t), ε (-t), hε _, fun u hu => ⟨?_, ?_⟩, fun u hu => ?_, ?_⟩, ?_⟩
  · have h1 : vm (-u) = v (-t) := huniq (-u) (-t) _ (by linarith [hu.2]) fun s hs =>
      (hr (-t) s ⟨hs.1.le, by linarith [hs.2, hu.1]⟩).1
    simp only [h1]
  · simp only
    rw [(hr (-t) (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2]
    module
  · rcases hu.1.eq_or_lt with rfl | hlt
    · exact ⟨rfl, by simp⟩
    have h1 : vm (-u) = vm (-t) := huniq (-u) (-t - ε (-t)) _ (by linarith [hu.2]) fun s hs =>
      (hl (-t) s ⟨hs.1, by linarith [hs.2]⟩).1
    simp only [h1]
    refine ⟨trivial, ?_⟩
    rw [(hl (-t) (-u) ⟨by linarith [hu.2], by linarith⟩).2]
    module
  · rcases h (-t) with ⟨h1, h2⟩ | ⟨c, h1, h2, h3⟩
    · exact Or.inl ⟨by simp only [h1], h2⟩
    · refine Or.inr ⟨c, h1, ?_, ?_⟩
      · rw [map_neg, inner_neg_right, h3, c.inner_rel_out _ _ h1.1]
        linarith
      · simp only
        rw [efam_out_neg, h3, out_out c _ _ h1.1]
  · simp only [neg_zero]
    rcases h 0 with ⟨h1, -⟩ | ⟨c, h1, -⟩
    · rw [h1]
    · exact absurd h1.1 (h0 c).ne'

/-! ### Infinitely many collisions -/

/-- When the velocity is in none of the subspaces of the free half-orbits, there are collisions at
arbitrarily late times. -/
theorem efam_exists_hit_gt {𝓗 : Set (Submodule ℝ (Conf ι ν))}
    (h𝓗 : ∀ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Ici 0) q v → v 0 ∈ M.velSpace →
      ∀ T : ℝ, M.symbolsOn (Ioi T) q v = ∅ → ∃ H ∈ 𝓗, v 0 ∈ H)
    {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v) (hv : v 0 ∈ M.velSpace)
    (hP : ∀ H ∈ 𝓗, v 0 ∉ H) (a : ℝ) : ∃ t > a, M.IsHit q t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨H, hH, h1⟩ := h𝓗 q v (fun t _ => hreg t (mem_univ t)) hv a (by
    rw [Set.eq_empty_iff_forall_notMem]
    rintro e ⟨t, ht, vm, -, n, h1, -⟩
    exact hcon t ht ⟨e, n, (h1 e n).2 ⟨rfl, rfl⟩⟩)
  exact hP H hH h1

/-- The same in the past. -/
theorem efam_exists_hit_lt {𝓗 : Set (Submodule ℝ (Conf ι ν))}
    (h𝓗 : ∀ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Ici 0) q v → v 0 ∈ M.velSpace →
      ∀ T : ℝ, M.symbolsOn (Ioi T) q v = ∅ → ∃ H ∈ 𝓗, v 0 ∈ H)
    {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v) (h0 : M.UStrict (q 0))
    (hv : v 0 ∈ M.velSpace) (hP : ∀ H ∈ 𝓗, v 0 ∉ H) (a : ℝ) : ∃ t < a, M.IsHit q t := by
  obtain ⟨v', hreg', hv'⟩ := efam_exists_reverse hreg h0
  obtain ⟨t, ht, h1⟩ := efam_exists_hit_gt h𝓗 hreg' (by rw [hv']; exact M.velSpace.neg_mem hv)
    (fun H hH h1 => hP H hH (by rw [hv'] at h1; exact neg_mem_iff.1 h1)) (-a)
  exact ⟨-t, by linarith, h1⟩

/-! ### The exceptional family -/

/-- Outside finitely many proper velocity subspaces and countably many closed null sets of codimension
two, the states that are not locally ergodic lie in countably many exceptional zero sets. -/
theorem exists_exceptional_family (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {T : ℝ → M.UPhase → M.UPhase} (hslim : M.LiftedSlimness) (hrich : M.RichWordsTheorem)
    (hloc : LocalErgodicity T) :
    ∃ (P : Set (Submodule ℝ (Conf ι ν))) (C : ℕ → Set M.LState) (O : ℕ → Set M.LState)
      (g : ℕ → M.LState → ℝ), P.Finite ∧ (∀ H ∈ P, H < M.velSpace) ∧
      (∀ k, M.CodimTwo (C k) ∧ (Measure.addHaar : Measure M.LState) (C k) = 0) ∧
      (∀ j, IsExceptional (O j) (g j)) ∧
      ∀ x ∈ M.interiorStates, (∀ H ∈ P, x.2.1 ∉ H) → ¬ LocallyErgodic T x →
        (∃ k, x ∈ C k) ∨ ∃ j, x ∈ O j ∧ g j x = 0 := by
  obtain ⟨P, C, hPfin, hPlt, hC, hslim⟩ := hslim
  obtain ⟨𝓗, h𝓗fin, h𝓗lt, h𝓗⟩ := M.exists_free_ray_hyperplanes hν hN
  obtain ⟨O₁, g₁, hex₁, hcov₁⟩ := exists_singular_family (M := M)
  obtain ⟨O₂, g₂, hex₂, hcov₂⟩ := exists_rank_family (M := M) hν hN hrich
  obtain ⟨e⟩ : Nonempty (ℕ ≃ ℕ ⊕ ℕ) := ⟨Equiv.natSumNatEquivNat.symm⟩
  refine ⟨P ∪ 𝓗, C, fun j => Sum.elim O₁ O₂ (e j), fun j => Sum.elim g₁ g₂ (e j),
    hPfin.union h𝓗fin, fun H hH => hH.elim (fun h => (hPlt H h).1) fun h => (h𝓗lt H h).1, hC, fun j => ?_, ?_⟩
  · rcases h : e j with i | i
    · simpa only [h, Sum.elim_inl] using hex₁ i
    · simpa only [h, Sum.elim_inr] using hex₂ i
  intro x hx hxP hnot
  by_contra hcon
  push Not at hcon
  obtain ⟨hxC, hxO⟩ := hcon
  -- the state is in none of the two families
  have hno₁ : ¬ ∃ q v t₀, M.IsSingularTrajectory q v t₀ ∧ (q 0, v 0) = (x.1, x.2.1) := by
    intro h
    obtain ⟨i, hi, hi0⟩ := hcov₁ x hx h
    exact hxO (e.symm (Sum.inl i)) (by simpa using hi) (by simpa using hi0)
  have hno₂ : ∀ q v, M.IsURegularTrajectoryOn univ q v → (q 0, v 0) = (x.1, x.2.1) →
      (M.RichForward q v ∨ M.RichBackward q v) → ∃ a b, M.SufficientOn q v a b := by
    intro q v hreg h0 hr
    by_contra h
    obtain ⟨i, hi, hi0⟩ := hcov₂ x hx q v hreg h0 hr h
    exact hxO (e.symm (Sum.inr i)) (by simpa using hi) (by simpa using hi0)
  obtain ⟨hexi, hrichx⟩ := hslim x hx (fun H hH => hxP H (Or.inl hH)) hxC
  refine hnot (hloc x hx hexi ?_)
  · intro q v h0 hqv
    have hreg : M.IsURegularTrajectoryOn univ q v := by
      rcases hqv with h | ⟨t₀, h⟩
      · exact h
      · exact absurd ⟨q, v, t₀, h, h0⟩ hno₁
    have hq0 : q 0 = x.1 := congrArg Prod.fst h0
    have hv0 : v 0 = x.2.1 := congrArg Prod.snd h0
    have hv : v 0 ∈ M.velSpace := by rw [hv0]; exact x.2.2
    have hP : ∀ H ∈ 𝓗, v 0 ∉ H := fun H hH => by rw [hv0]; exact hxP H (Or.inr hH)
    obtain ⟨a, b, hab⟩ := hno₂ q v hreg h0 (hrichx q v h0 hqv)
    exact ⟨hqv, efam_exists_hit_gt h𝓗 hreg hv hP,
      efam_exists_hit_lt h𝓗 hreg (by rw [hq0]; exact hx.1) hv hP,
      a, b, fun t _ => hreg t (mem_univ t), hab⟩

/-! ### Conclusion -/

/-- The interior states whose velocity avoids finitely many subspaces form an open set. -/
theorem efam_isOpen {P : Set (Submodule ℝ (Conf ι ν))} (hP : P.Finite) :
    IsOpen {x : M.LState | x ∈ M.interiorStates ∧ ∀ H ∈ P, x.2.1 ∉ H} := by
  have h1 : IsOpen {x : M.LState | M.UStrict x.1} := by
    have h := (isOpen_avoid (M := M) ∅).preimage (continuous_fst (X := Conf ι ν) (Y := M.velSpace))
    simpa [Set.preimage, UStrict] using h
  have h2 : IsOpen {x : M.LState | x.2 ≠ 0} := isOpen_ne_fun continuous_snd continuous_const
  have h3 : IsOpen {x : M.LState | ∀ H ∈ P, x.2.1 ∉ H} := by
    have h : {x : M.LState | ∀ H ∈ P, x.2.1 ∉ H} = ⋂ H ∈ P, {x : M.LState | x.2.1 ∉ H} := by
      ext x; simp
    rw [h]
    refine hP.isOpen_biInter fun H _ => ?_
    have hc : IsClosed (H : Set (Conf ι ν)) := H.isClosed_of_finiteDimensional
    exact hc.isOpen_compl.preimage (continuous_subtypeVal.comp continuous_snd)
  exact (h1.inter h2).inter h3

/-- A functional of the form `ξ ↦ ⟨z, ξ₁⟩ + ⟨w, ξ₂⟩` determines `z` and `w` in `𝒵`. -/
theorem efam_conormal_ext {z w z' w' : Conf ι ν} (hw : w ∈ M.velSpace) (hw' : w' ∈ M.velSpace)
    (h : ∀ ξ : M.LState, M.massInner z ξ.1 + M.massInner w ξ.2.1 =
      M.massInner z' ξ.1 + M.massInner w' ξ.2.1) : z = z' ∧ w = w' := by
  constructor
  · have h1 := h (z - z', 0)
    simp only [ZeroMemClass.coe_zero, mInner_zero_right, add_zero] at h1
    exact sub_eq_zero.1 (mInner_self_eq_zero.1 (by rw [mInner_sub_left, h1, sub_self]))
  · have h1 := h (0, ⟨w - w', M.velSpace.sub_mem hw hw'⟩)
    simp only [mInner_zero_right, zero_add] at h1
    exact sub_eq_zero.1 (mInner_self_eq_zero.1 (by rw [mInner_sub_left, h1, sub_self]))

/-- When `Q` vanishes on the conormals of a wall, the wall is not contained in the zeros of a function
whose conormals have a nonzero quadratic form. -/
theorem efam_conormal_not_wall {T : ℝ → M.UPhase → M.UPhase} {W : Set M.LState}
    {φ g : M.LState → ℝ} {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n)
    (hQ : ∀ x ∈ W, φ x = 0 → M.massInner (n x).1 (n x).2 = 0) (hg : ∀ x ∈ W, AnalyticAt ℝ g x)
    (hz : ∀ x ∈ W, φ x = 0 → g x = 0)
    (hc : ∀ x ∈ W, g x = 0 → ∃ z ∈ M.velSpace, ∃ w ∈ M.velSpace, M.massInner z w ≠ 0 ∧
      ∀ ξ : M.LState, fderiv ℝ g x ξ = M.massInner z ξ.1 + M.massInner w ξ.2.1) : False := by
  obtain ⟨x, hx, h0⟩ := hw.nonempty
  obtain ⟨hn, hn1, hn2, -, -, hd⟩ := hw.conormal x hx h0
  have hφ : ContDiffAt ℝ 1 φ x :=
    (hw.smooth.contDiffAt (hw.isOpen.mem_nhds hx)).of_le (by exact_mod_cast le_top)
  have hd0 : fderiv ℝ φ x ≠ 0 := by
    intro h
    refine hn ?_
    obtain ⟨h1, h2⟩ := efam_conormal_ext (z := (n x).1) (w := (n x).2) (z' := 0) (w' := 0) hn2
      M.velSpace.zero_mem (fun ξ => by rw [← hd ξ, h]; simp [mInner_zero_left])
    exact Prod.ext h1 h2
  obtain ⟨c, hcφ⟩ := fderiv_proportional hφ h0 hd0 (hg x hx).contDiffAt
    (by filter_upwards [hw.isOpen.mem_nhds hx] with y hy using hz y hy)
  obtain ⟨z, hzv, w, hwv, hzw, hgd⟩ := hc x hx (hz x hx h0)
  obtain ⟨h1, h2⟩ := efam_conormal_ext (z := z) (w := w) (z' := c • (n x).1) (w' := c • (n x).2) hwv
    (M.velSpace.smul_mem c hn2) (fun ξ => by
      rw [← hgd ξ, hcφ, mInner_smul_left, mInner_smul_left, ← mul_add, ← hd ξ]
      rfl)
  exact hzw (by rw [h1, h2, mInner_smul_left, mInner_smul_right, hQ x hx h0, mul_zero, mul_zero])

/-- No wall coincides with the zero set of an exceptional function. -/
theorem efam_exceptional_not_wall (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hex : WallExclusion T)
    {O : Set M.LState} {g : M.LState → ℝ} (hO : IsExceptional O g) {W : Set M.LState}
    {φ : M.LState → ℝ} {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) (hWO : W ⊆ O)
    (hz : ∀ x ∈ W, φ x = 0 ↔ g x = 0) : False := by
  obtain ⟨-, -, hg, -, ⟨m, cs, h⟩ | ⟨m, cs, h⟩ | h⟩ := hO
  · exact rank_locus_not_wall hT hν hN hex hw cs (fun x hx => (h x (hWO hx)).1)
      fun x hx => (hz x hx).trans (h x (hWO hx)).2
  · have hr : ∀ x : M.LState, ((rev x).1, -(rev x).2.1) = (x.1, x.2.1) := fun x => by simp [rev]
    refine rank_locus_not_wall hT hν hN hex (hw.reverse hT hν hN) cs (fun x hx => ?_)
      fun x hx => ?_
    · rw [← hr x]; exact (h (rev x) (hWO hx)).1
    · rw [← hr x]; exact (hz (rev x) hx).trans (h (rev x) (hWO hx)).2
  · exact efam_conormal_not_wall hw (fun x hx h0 => wall_quadQ_eq_zero hT hν hN hex hw hx h0)
      (fun x hx => hg x (hWO hx)) (fun x hx => (hz x hx).1) fun x hx => h x (hWO hx)

/-- All states outside finitely many velocity subspaces are locally ergodic. -/
theorem locallyErgodic_of_exclusion (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hslim : M.LiftedSlimness)
    (hrich : M.RichWordsTheorem) (hloc : LocalErgodicity T) (hex : WallExclusion T) :
    ∃ P : Set (Submodule ℝ (Conf ι ν)), P.Finite ∧ (∀ H ∈ P, H < M.velSpace) ∧
      ∀ x ∈ M.interiorStates, (∀ H ∈ P, x.2.1 ∉ H) → LocallyErgodic T x := by
  have hν' : 1 ≤ ν := by omega
  obtain ⟨P, C, O, g, hPfin, hPlt, hC, hO, hcov⟩ :=
    exists_exceptional_family hν hN hslim hrich hloc
  refine ⟨P, hPfin, hPlt, ?_⟩
  rcases exists_wall hT hν' hN (efam_isOpen hPfin) (fun x hx => hx.1) hC (fun j => (hO j).1)
    (fun j => (hO j).2.2.1) (fun j => (hO j).2.2.2.1) (fun x hx => hcov x hx.1 hx.2) with
    h | ⟨j, W, φ, n, hw, hWU, hz⟩
  · exact fun x hx hxP => h x ⟨hx, hxP⟩
  · exact (efam_exceptional_not_wall hν' hN hT hex (hO j) hw (hWU.trans inter_subset_right)
      hz).elim

/-- The ergodicity part of Theorem 7.5. -/
theorem ergodic_of_induction (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (hslim : M.LiftedSlimness)
    (hrich : M.RichWordsTheorem) (hloc : LocalErgodicity T) (hex : WallExclusion T) :
    ErgodicFlow M.uliouville T := by
  obtain ⟨P, hPfin, hPlt, h⟩ := locallyErgodic_of_exclusion hν hN hT hslim hrich hloc hex
  exact (ergodicFlow_iff (by omega) hN hT).2 (oneComponent_of_chambers hν hN hH hT hPfin hPlt h)

end Efam

alias exists_exceptional_family := Efam.exists_exceptional_family
alias locallyErgodic_of_exclusion := Efam.locallyErgodic_of_exclusion
alias ergodic_of_induction := Efam.ergodic_of_induction

end Model

end HardBallsBox
