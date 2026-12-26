-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Definitions
public import HardBallsBox.Unfolded
public import HardBallsBox.Proofs.Mass

/-!
# Box relative-velocity coercivity

Conservation of the semi-barycentric kinetic energy of an isolated cluster, the bound of the
semi-barycentric velocities by the relative speeds at the collisions, and a lower bound for the
largest relative speed at a collision of a connected, unbalanced orbit segment.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

variable {M}

/-! ### Signs and norms -/

theorem unit_sq (u : ℤˣ) : ((u : ℤ) : ℝ) * ((u : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

theorem unit_abs (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with h | h <;> simp [h]

/-- Coordinatewise domination by four vectors gives domination of the norms. -/
theorem norm_le_four {x y₁ y₂ y₃ y₄ : EuclideanSpace ℝ (Fin ν)}
    (h : ∀ s, |x s| ≤ |y₁ s| + |y₂ s| + |y₃ s| + |y₄ s|) :
    ‖x‖ ≤ ‖y₁‖ + ‖y₂‖ + ‖y₃‖ + ‖y₄‖ := by
  let A : EuclideanSpace ℝ (Fin ν) → EuclideanSpace ℝ (Fin ν) := fun y => WithLp.toLp 2 fun s => |y s|
  have hA : ∀ y, ‖A y‖ = ‖y‖ := fun y => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    simp [A]
  have h1 : ‖x‖ ≤ ‖A y₁ + A y₂ + A y₃ + A y₄‖ := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun s _ => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs]
    refine pow_le_pow_left₀ (abs_nonneg _) ((h s).trans (le_trans (le_of_eq ?_) (le_abs_self _))) 2
    simp [A]
  calc ‖x‖ ≤ ‖A y₁ + A y₂ + A y₃ + A y₄‖ := h1
    _ ≤ ‖A y₁‖ + ‖A y₂‖ + ‖A y₃‖ + ‖A y₄‖ := norm_add₄_le
    _ = _ := by rw [hA, hA, hA, hA]

/-! ### The change of the velocity in a collision -/

/-- The change of the velocity in one collision: only the two balls of the symbol are touched, the
signed momentum of the pair is conserved along every axis, and so is the energy. -/
structure IsKick (e : M.Symbol) (vm w : Conf ι ν) : Prop where
  other : ∀ p, p ≠ e.i → p ≠ e.j → w p = vm p
  momentum : ∀ s, M.mass e.i * (w e.i s - vm e.i s)
    + ((e.ε s : ℤ) : ℝ) * (M.mass e.j * (w e.j s - vm e.j s)) = 0
  energy : M.massInner w w = M.massInner vm vm

theorem normalSpace_props (e : M.Symbol) {x : Conf ι ν} (hx : x ∈ e.normalSpace) :
    (∀ p, p ≠ e.i → p ≠ e.j → x p = 0) ∧
      ∀ s, M.mass e.i * x e.i s + ((e.ε s : ℤ) : ℝ) * (M.mass e.j * x e.j s) = 0 := by
  have hi := (M.mass_pos e.i).ne'
  have hj := (M.mass_pos e.j).ne'
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨s, rfl⟩ := hx
    refine ⟨fun p h1 h2 => by simp [Model.Symbol.gen, h1, h2], fun t => ?_⟩
    have h1 : e.gen s e.i = (M.mass e.i)⁻¹ • EuclideanSpace.single s (1 : ℝ) := by
      simp [Model.Symbol.gen, Pi.single_eq_of_ne e.ne]
    have h2 : e.gen s e.j =
        -((((e.ε s : ℤ) : ℝ) * (M.mass e.j)⁻¹) • EuclideanSpace.single s (1 : ℝ)) := by
      simp [Model.Symbol.gen, Pi.single_eq_of_ne e.ne.symm]
    rw [h1, h2]
    by_cases h : t = s
    · subst h
      have := unit_sq (e.ε t)
      simp only [PiLp.smul_apply, PiLp.neg_apply, PiLp.single_apply, ite_true, smul_eq_mul, mul_one]
      field_simp
      linear_combination -this
    · simp [h]
  | zero => simp
  | add x y _ _ hx hy =>
    refine ⟨fun p h1 h2 => by simp [hx.1 p h1 h2, hy.1 p h1 h2], fun s => ?_⟩
    have h1 := hx.2 s
    have h2 := hy.2 s
    simp only [Pi.add_apply, PiLp.add_apply]
    linear_combination h1 + h2
  | smul c x _ hx =>
    refine ⟨fun p h1 h2 => by simp [hx.1 p h1 h2], fun s => ?_⟩
    have h1 := hx.2 s
    simp only [Pi.smul_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination c * h1

theorem unormal_mem (q : Conf ι ν) (e : M.Symbol) (n : Fin ν → ℤ) :
    M.unormal q e n ∈ e.normalSpace :=
  Submodule.smul_mem _ _ (Submodule.sum_mem _ fun s _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨s, rfl⟩))

theorem mInner_unormal (q : Conf ι ν) (e : M.Symbol) (n : Fin ν → ℤ) :
    M.unormal q e n = 0 ∨ M.massInner (M.unormal q e n) (M.unormal q e n) = 1 := by
  set g : Conf ι ν := ∑ s, M.urel q e.i e.j e.ε n s • e.gen s with hg
  have h1 : M.unormal q e n = (M.massNorm g)⁻¹ • g := rfl
  rw [h1]
  by_cases h : g = 0
  · left; rw [h, smul_zero]
  · right
    have hpos := Model.mInner_self_pos (M := M) h
    have h2 : M.massNorm g * M.massNorm g = M.massInner g g := Real.mul_self_sqrt hpos.le
    have h3 : M.massNorm g ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
    rw [Model.mInner_smul_left, Model.mInner_smul_right, ← h2]
    field_simp

theorem isKick_of_collision {q v : ℝ → Conf ι ν} {t : ℝ} {e : M.Symbol} {vm : Conf ι ν}
    (h : M.UCollision q v t e vm) : IsKick e vm (v t) := by
  obtain ⟨n, -, -, h3⟩ := h
  set x := M.unormal (q t) e n with hx
  obtain ⟨hp, hs⟩ := normalSpace_props e (unormal_mem (q t) e n)
  rw [← hx] at hp hs
  have h4 : v t = vm - (2 * M.massInner vm x) • x := h3
  refine ⟨fun p h1 h2 => ?_, fun s => ?_, ?_⟩
  · rw [h4]; simp [hp p h1 h2]
  · rw [h4]
    simp only [Pi.sub_apply, Pi.smul_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination (-(2 * M.massInner vm x)) * hs s
  · rw [h4]
    simp only [Model.mInner_sub_left, Model.mInner_sub_right, Model.mInner_smul_left,
      Model.mInner_smul_right]
    rw [Model.mInner_comm x vm]
    rcases mInner_unormal (q t) e n with h5 | h5
    · rw [← hx] at h5; rw [h5]; simp
    · rw [← hx] at h5; rw [h5]; ring

theorem collision_ne {q v : ℝ → Conf ι ν} {t : ℝ} {e : M.Symbol} {vm : Conf ι ν}
    (h : M.UCollision q v t e vm) : v t ≠ vm := by
  obtain ⟨n, -, h2, h3⟩ := h
  intro h4
  have h5 : vm - (2 * M.massInner vm (M.unormal (q t) e n)) • M.unormal (q t) e n = vm :=
    h3.symm.trans h4
  rw [sub_eq_self, smul_eq_zero] at h5
  rcases h5 with h5 | h5
  · linarith
  · rw [h5, Model.mInner_zero_right] at h2; exact lt_irrefl _ h2

theorem collision_unique {q v : ℝ → Conf ι ν} {t : ℝ} {e e' : M.Symbol} {vm vm' : Conf ι ν}
    (h : M.UCollision q v t e vm) (h' : M.UCollision q v t e' vm') : e = e' := by
  obtain ⟨n, h1, -⟩ := h
  obtain ⟨n', h1', -⟩ := h'
  exact ((h1' e n).1 ((h1 e n).2 ⟨rfl, rfl⟩)).1

/-! ### Induction along a regular trajectory -/

/-- Induction in time along a regular trajectory over a compact interval: a property passes from
`s` to `t` if the velocity is constant on `[s, t)` and at `t` there is no change or one
collision. -/
theorem trajectory_induction {t₀ t₁ : ℝ} {q v : ℝ → Conf ι ν}
    (h : M.IsURegularTrajectoryOn (Icc t₀ t₁) q v) {P : ℝ → Prop} (h0 : P t₀)
    (hstep : ∀ s t, t₀ ≤ s → s < t → t ≤ t₁ → (∀ u ∈ Ico s t, v u = v s) →
      (v t = v s ∨ ∃ e, M.UCollision q v t e (v s)) → P s → P t) :
    ∀ t ∈ Icc t₀ t₁, P t := by
  by_cases ht : t₀ ≤ t₁
  swap
  · intro t ht'; exact absurd (ht'.1.trans ht'.2) ht
  set S : Set ℝ := {t | t ∈ Icc t₀ t₁ ∧ ∀ u ∈ Icc t₀ t, P u} with hS
  have hS0 : t₀ ∈ S := ⟨⟨le_rfl, ht⟩, fun u hu => by rwa [le_antisymm hu.2 hu.1]⟩
  have hbdd : BddAbove S := ⟨t₁, fun t ht => ht.1.2⟩
  set c := sSup S with hc
  have hc0 : t₀ ≤ c := le_csSup hbdd hS0
  have hc1 : c ≤ t₁ := csSup_le ⟨t₀, hS0⟩ fun t ht => ht.1.2
  have hlt : ∀ u, t₀ ≤ u → u < c → P u := fun u h1 h2 => by
    obtain ⟨s, hs, hus⟩ := exists_lt_of_lt_csSup ⟨t₀, hS0⟩ h2
    exact hs.2 u ⟨h1, hus.le⟩
  obtain ⟨-, vm, δ, hδ, hl, hr, hcol⟩ := h c ⟨hc0, hc1⟩
  have hPc : P c := by
    rcases hc0.eq_or_lt with h1 | h1
    · rw [← h1]; exact h0
    · obtain ⟨s, hs1, hs2⟩ := exists_between (max_lt h1 (sub_lt_self c hδ))
      have hs3 : t₀ < s := (le_max_left _ _).trans_lt hs1
      have hs4 : c - δ < s := (le_max_right _ _).trans_lt hs1
      have hvs : v s = vm := (hl s ⟨hs4, hs2⟩).1
      refine hstep s c hs3.le hs2 hc1 (fun u hu => ?_) ?_ (hlt s hs3.le hs2)
      · rw [hvs]; exact (hl u ⟨hs4.trans_le hu.1, hu.2⟩).1
      · rw [hvs]; exact hcol.imp (fun h => h.1) id
  have hcS : ∀ u ∈ Icc t₀ c, P u := fun u hu => by
    rcases hu.2.eq_or_lt with h1 | h1
    · rw [h1]; exact hPc
    · exact hlt u hu.1 h1
  rcases hc1.eq_or_lt with h1 | h1
  · rw [← h1]; exact hcS
  · exfalso
    set d := min (c + δ / 2) t₁ with hd
    have hcd : c < d := lt_min (by linarith) h1
    have hdδ : d < c + δ := (min_le_left _ _).trans_lt (by linarith)
    have hdS : d ∈ S := by
      refine ⟨⟨hc0.trans hcd.le, min_le_right _ _⟩, fun u hu => ?_⟩
      rcases le_or_gt u c with h2 | h2
      · exact hcS u ⟨hu.1, h2⟩
      · have h3 : ∀ x ∈ Icc c u, v x = v c := fun x hx =>
          (hr x ⟨hx.1, (hx.2.trans hu.2).trans_lt hdδ⟩).1
        exact hstep c u hc0 h2 (hu.2.trans (min_le_right _ _))
          (fun x hx => h3 x ⟨hx.1, hx.2.le⟩) (Or.inl (h3 u ⟨h2.le, le_rfl⟩)) hPc
    exact absurd (le_csSup hbdd hdS) (not_le.2 hcd)

/-- If the velocity is constant on `[s, t)`, then the only possible collision in `(s, t]` takes
place at `t`. -/
theorem collision_step {q v : ℝ → Conf ι ν} {s t u : ℝ} (hc : ∀ u ∈ Ico s t, v u = v s)
    (hu : u ∈ Ioc s t) {e : M.Symbol} {vm : Conf ι ν} (hl : ∃ ε > 0, ∀ x ∈ Ioo (u - ε) u, v x = vm)
    (h : M.UCollision q v u e vm) : u = t ∧ vm = v s := by
  obtain ⟨δ, hδ, hl⟩ := hl
  obtain ⟨x, hx1, hx2⟩ := exists_between (max_lt hu.1 (sub_lt_self u hδ))
  have hx3 : s < x := (le_max_left _ _).trans_lt hx1
  have hx4 : u - δ < x := (le_max_right _ _).trans_lt hx1
  have h1 : vm = v s := by
    rw [← hl x ⟨hx4, hx2⟩, hc x ⟨hx3.le, hx2.trans_le hu.2⟩]
  refine ⟨?_, h1⟩
  rcases hu.2.eq_or_lt with h2 | h2
  · exact h2
  · exact absurd ((hc u ⟨hu.1.le, h2⟩).trans h1.symm) (collision_ne h)

theorem left_of_const {v : ℝ → Conf ι ν} {s t : ℝ} (hst : s < t)
    (hc : ∀ u ∈ Ico s t, v u = v s) : ∃ ε > 0, ∀ x ∈ Ioo (t - ε) t, v x = v s :=
  ⟨t - s, sub_pos.2 hst, fun x hx => hc x ⟨by linarith [hx.1], hx.2⟩⟩

theorem symbolsOn_mono {q v : ℝ → Conf ι ν} {I J : Set ℝ} (h : I ⊆ J) :
    M.symbolsOn I q v ⊆ M.symbolsOn J q v := by
  rintro e ⟨t, ht, h'⟩; exact ⟨t, h ht, h'⟩

theorem symbolsOn_free {q v : ℝ → Conf ι ν} {t₀ s t : ℝ} (hst : s < t)
    (hc : ∀ u ∈ Ico s t, v u = v s) (hv : v t = v s) :
    M.symbolsOn (Ioc t₀ t) q v = M.symbolsOn (Ioc t₀ s) q v := by
  apply Subset.antisymm _ (symbolsOn_mono (Ioc_subset_Ioc_right hst.le))
  rintro e ⟨u, hu, vm, hl, h⟩
  rcases le_or_gt u s with h1 | h1
  · exact ⟨u, ⟨hu.1, h1⟩, vm, hl, h⟩
  · obtain ⟨rfl, rfl⟩ := collision_step hc ⟨h1, hu.2⟩ hl h
    exact absurd hv (collision_ne h)

theorem symbolsOn_collision {q v : ℝ → Conf ι ν} {t₀ s t : ℝ} (hs : t₀ ≤ s) (hst : s < t)
    (hc : ∀ u ∈ Ico s t, v u = v s) {e : M.Symbol} (he : M.UCollision q v t e (v s)) :
    M.symbolsOn (Ioc t₀ t) q v = insert e (M.symbolsOn (Ioc t₀ s) q v) := by
  apply Subset.antisymm
  · rintro e' ⟨u, hu, vm, hl, h⟩
    rcases le_or_gt u s with h1 | h1
    · exact Or.inr ⟨u, ⟨hu.1, h1⟩, vm, hl, h⟩
    · obtain ⟨rfl, rfl⟩ := collision_step hc ⟨h1, hu.2⟩ hl h
      exact Or.inl (collision_unique h he)
  · rintro e' (rfl | h)
    · exact ⟨t, ⟨hs.trans_lt hst, le_rfl⟩, v s, left_of_const hst hc, he⟩
    · exact symbolsOn_mono (Ioc_subset_Ioc_right hst.le) h

/-! ### Conservation laws of a cluster -/

theorem clusterMass_pos {C : Finset ι} (hC : C.Nonempty) : 0 < clusterMass M C :=
  Finset.sum_pos (fun i _ => M.mass_pos i) hC

theorem sum_pair_eq_zero {C : Finset ι} {i j : ι} (hij : i ≠ j) (hC : i ∈ C ↔ j ∈ C) {f : ι → ℝ}
    (hf : ∀ p, p ≠ i → p ≠ j → f p = 0) (hs : i ∈ C → f i + f j = 0) : ∑ p ∈ C, f p = 0 := by
  by_cases hi : i ∈ C
  · rw [Finset.sum_eq_add_of_mem i j hi (hC.1 hi) hij fun p _ hp => hf p hp.1 hp.2]
    exact hs hi
  · refine Finset.sum_eq_zero fun p hp => hf p ?_ ?_
    · rintro rfl; exact hi hp
    · rintro rfl; exact hi (hC.2 hp)

theorem kick_baryVel {e : M.Symbol} {vm w : Conf ι ν} (h : IsKick e vm w) {C : Finset ι}
    (hC : e.i ∈ C ↔ e.j ∈ C) {τ : Fin ν → ι → ℤˣ} {s : Fin ν}
    (hs : e.i ∈ C → e.ε s = τ s e.i * τ s e.j) : baryVel M C τ w s = baryVel M C τ vm s := by
  unfold baryVel
  congr 1
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine sum_pair_eq_zero e.ne hC (fun p h1 h2 => by rw [h.other p h1 h2, sub_self]) fun hi => ?_
  have h1 := h.momentum s
  have h2 := unit_sq (τ s e.i)
  rw [hs hi] at h1
  push_cast at h1
  linear_combination ((τ s e.i : ℤ) : ℝ) * h1
    - ((τ s e.j : ℤ) : ℝ) * (M.mass e.j * (w e.j s - vm e.j s)) * h2

theorem kick_energy {e : M.Symbol} {vm w : Conf ι ν} (h : IsKick e vm w) {C : Finset ι}
    (hC : e.i ∈ C ↔ e.j ∈ C) :
    ∑ p ∈ C, M.mass p * ‖w p‖ ^ 2 = ∑ p ∈ C, M.mass p * ‖vm p‖ ^ 2 := by
  have h0 : ∀ p, p ≠ e.i → p ≠ e.j → M.mass p * ‖w p‖ ^ 2 - M.mass p * ‖vm p‖ ^ 2 = 0 :=
    fun p h1 h2 => by rw [h.other p h1 h2, sub_self]
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  refine sum_pair_eq_zero e.ne hC h0 fun _ => ?_
  have h1 := h.energy
  unfold Model.massInner at h1
  simp only [real_inner_self_eq_norm_sq] at h1
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at h1
  rwa [Finset.sum_eq_add_of_mem e.i e.j (Finset.mem_univ _) (Finset.mem_univ _) e.ne
    fun p _ hp => h0 p hp.1 hp.2] at h1

theorem semiBaryVel_apply (C : Finset ι) (U : Finset (Fin ν)) (τ : Fin ν → ι → ℤˣ)
    (v : Conf ι ν) (p : ι) (s : Fin ν) : semiBaryVel M C U τ v p s =
      if s ∈ U then v p s else ((τ s p : ℤ) : ℝ) * v p s - baryVel M C τ v s := by
  unfold semiBaryVel; rfl

theorem mass_mul_baryVel {C : Finset ι} (hC : C.Nonempty) (τ : Fin ν → ι → ℤˣ) (v : Conf ι ν)
    (s : Fin ν) :
    clusterMass M C * baryVel M C τ v s = ∑ p ∈ C, M.mass p * (((τ s p : ℤ) : ℝ) * v p s) :=
  mul_inv_cancel_left₀ (clusterMass_pos hC).ne' _

/-- The Pythagorean identity for the semi-barycentric energy. -/
theorem semiEnergy_eq {C : Finset ι} (hC : C.Nonempty) (U : Finset (Fin ν)) (τ : Fin ν → ι → ℤˣ)
    (v : Conf ι ν) : ∑ p ∈ C, M.mass p * ‖semiBaryVel M C U τ v p‖ ^ 2 =
      ∑ p ∈ C, M.mass p * ‖v p‖ ^ 2 - clusterMass M C * ∑ s ∈ Uᶜ, baryVel M C τ v s ^ 2 := by
  have h1 : ∀ s, ∑ p ∈ C, M.mass p * semiBaryVel M C U τ v p s ^ 2 =
      ∑ p ∈ C, M.mass p * v p s ^ 2 -
        if s ∈ Uᶜ then clusterMass M C * baryVel M C τ v s ^ 2 else 0 := by
    intro s
    simp only [semiBaryVel_apply, Finset.mem_compl]
    by_cases hs : s ∈ U
    · simp [hs]
    · simp only [hs, ite_false, not_false_iff, ite_true]
      have h2 := mass_mul_baryVel (M := M) hC τ v s
      have h3 : ∀ p, M.mass p * (((τ s p : ℤ) : ℝ) * v p s - baryVel M C τ v s) ^ 2 =
          M.mass p * v p s ^ 2 - 2 * baryVel M C τ v s * (M.mass p * (((τ s p : ℤ) : ℝ) * v p s))
            + M.mass p * baryVel M C τ v s ^ 2 := fun p => by
        linear_combination M.mass p * v p s ^ 2 * unit_sq (τ s p)
      rw [Finset.sum_congr rfl fun p _ => h3 p, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← h2, ← Finset.sum_mul]
      unfold clusterMass
      ring
  have h4 : ∀ x : ι → EuclideanSpace ℝ (Fin ν), ∑ p ∈ C, M.mass p * ‖x p‖ ^ 2 =
      ∑ s, ∑ p ∈ C, M.mass p * x p s ^ 2 := fun x => by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  rw [h4, h4, Finset.sum_congr rfl fun s _ => h1 s, Finset.sum_sub_distrib, Finset.mul_sum,
    Finset.sum_ite_mem, Finset.univ_inter]

theorem kick_semiEnergy {e : M.Symbol} {vm w : Conf ι ν} (h : IsKick e vm w) {C : Finset ι}
    (hC : C.Nonempty) (hCe : e.i ∈ C ↔ e.j ∈ C) {U : Finset (Fin ν)} {τ : Fin ν → ι → ℤˣ}
    (hs : ∀ s ∉ U, e.i ∈ C → e.ε s = τ s e.i * τ s e.j) :
    ∑ p ∈ C, M.mass p * ‖semiBaryVel M C U τ w p‖ ^ 2 =
      ∑ p ∈ C, M.mass p * ‖semiBaryVel M C U τ vm p‖ ^ 2 := by
  rw [semiEnergy_eq hC, semiEnergy_eq hC, kick_energy h hCe]
  congr 2
  exact Finset.sum_congr rfl fun s hs' => by rw [kick_baryVel h hCe (hs s (Finset.mem_compl.1 hs'))]

/-- Equal semi-barycentric energies turn a bound at one time into a bound at another time. -/
theorem semiBaryVel_le_of_energy {C : Finset ι} {U : Finset (Fin ν)} {τ : Fin ν → ι → ℤˣ}
    {v v' : Conf ι ν} {m₀ Λ A : ℝ} (hm : 0 < m₀) (hm₀ : ∀ p ∈ C, m₀ ≤ M.mass p)
    (hA : clusterMass M C ≤ A)
    (hE : ∑ p ∈ C, M.mass p * ‖semiBaryVel M C U τ v p‖ ^ 2 =
      ∑ p ∈ C, M.mass p * ‖semiBaryVel M C U τ v' p‖ ^ 2)
    (hΛ : ∀ p ∈ C, ‖semiBaryVel M C U τ v' p‖ ≤ Λ) {p : ι} (hp : p ∈ C) :
    ‖semiBaryVel M C U τ v p‖ ≤ √(A / m₀) * Λ := by
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ p hp)
  have h1 : m₀ * ‖semiBaryVel M C U τ v p‖ ^ 2 ≤ A * Λ ^ 2 := by
    calc m₀ * ‖semiBaryVel M C U τ v p‖ ^ 2
        ≤ M.mass p * ‖semiBaryVel M C U τ v p‖ ^ 2 :=
          mul_le_mul_of_nonneg_right (hm₀ p hp) (sq_nonneg _)
      _ ≤ ∑ p ∈ C, M.mass p * ‖semiBaryVel M C U τ v p‖ ^ 2 :=
          Finset.single_le_sum (f := fun p => M.mass p * ‖semiBaryVel M C U τ v p‖ ^ 2)
            (fun i _ => mul_nonneg (M.mass_pos i).le (sq_nonneg _)) hp
      _ = ∑ p ∈ C, M.mass p * ‖semiBaryVel M C U τ v' p‖ ^ 2 := hE
      _ ≤ ∑ p ∈ C, M.mass p * Λ ^ 2 := Finset.sum_le_sum fun i hi =>
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hΛ i hi) 2)
            (M.mass_pos i).le
      _ = clusterMass M C * Λ ^ 2 := by rw [← Finset.sum_mul]; rfl
      _ ≤ A * Λ ^ 2 := mul_le_mul_of_nonneg_right hA (sq_nonneg _)
  have hA0 : 0 ≤ A := (clusterMass_pos ⟨p, hp⟩).le.trans hA
  refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
  rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div, le_div_iff₀ hm]
  linarith

/-! ### The two cases in which a new cluster forms -/

theorem baryVel_congr {C : Finset ι} {τ τ' : Fin ν → ι → ℤˣ} {s : Fin ν} (h : τ s = τ' s)
    (v : Conf ι ν) : baryVel M C τ v s = baryVel M C τ' v s := by
  unfold baryVel; rw [h]

theorem abs_le_sub_add (x y : ℝ) : |x| ≤ |x - y| + |y| := by
  simpa using abs_add_le (x - y) y

theorem unit_mul_abs (u : ℤˣ) (x : ℝ) : |((u : ℤ) : ℝ) * x| = |x| := by
  rw [abs_mul, unit_abs, one_mul]

/-- The barycentric velocity of a union is a weighted mean. -/
theorem baryVel_union {C₁ C₂ : Finset ι} (hd : Disjoint C₁ C₂) (h1 : C₁.Nonempty)
    (h2 : C₂.Nonempty) (τ : Fin ν → ι → ℤˣ) (v : Conf ι ν) (s : Fin ν) (x : ℝ) :
    |x - baryVel M (C₁ ∪ C₂) τ v s| ≤
      |x - baryVel M C₁ τ v s| + |baryVel M C₁ τ v s - baryVel M C₂ τ v s| := by
  have p1 := clusterMass_pos (M := M) h1
  have p2 := clusterMass_pos (M := M) h2
  have h3 : clusterMass M (C₁ ∪ C₂) = clusterMass M C₁ + clusterMass M C₂ :=
    Finset.sum_union hd
  have h4 := mass_mul_baryVel (M := M) (h1.mono Finset.subset_union_left) τ v s (C := C₁ ∪ C₂)
  rw [Finset.sum_union hd, ← mass_mul_baryVel h1, ← mass_mul_baryVel h2, h3] at h4
  set B := baryVel M (C₁ ∪ C₂) τ v s
  set b₁ := baryVel M C₁ τ v s
  set b₂ := baryVel M C₂ τ v s
  set m₁ := clusterMass M C₁
  set m₂ := clusterMass M C₂
  have h5 : x - B = (x - b₁) + m₂ / (m₁ + m₂) * (b₁ - b₂) := by
    field_simp
    linear_combination -h4
  have h6 : |m₂ / (m₁ + m₂)| ≤ 1 := by
    rw [abs_of_nonneg (by positivity), div_le_one (by positivity)]; linarith
  rw [h5]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) h6

/-- Two clusters are joined by a collision of `i` and `j`: one coordinate. -/
theorem join_coord {C₁ C₂ : Finset ι} (hd : Disjoint C₁ C₂) {U₁ U₂ U : Finset (Fin ν)}
    {τ₁ τ₂ τ : Fin ν → ι → ℤˣ} {v : Conf ι ν} {i j : ι} (hi : i ∈ C₁) (hj : j ∈ C₂) {ε : ℤˣ}
    {s : Fin ν} (hU : s ∈ U ↔ s ∈ U₁ ∨ s ∈ U₂) (h1 : s ∉ U → τ₁ s = τ s)
    (h2 : s ∉ U → τ₂ s = τ s) (hbal : s ∉ U → ε = τ s i * τ s j) (p : ι) :
    |semiBaryVel M (C₁ ∪ C₂) U τ v p s| ≤ |semiBaryVel M C₁ U₁ τ₁ v p s|
      + |semiBaryVel M C₁ U₁ τ₁ v i s| + |semiBaryVel M C₂ U₂ τ₂ v j s|
      + |v i s - ((ε : ℤ) : ℝ) * v j s| := by
  simp only [semiBaryVel_apply]
  by_cases hsU : s ∈ U
  · simp only [hsU, ite_true]
    by_cases hs1 : s ∈ U₁
    · simp only [hs1, ite_true]
      have := abs_nonneg (v i s)
      have := abs_nonneg (v i s - ((ε : ℤ) : ℝ) * v j s)
      have := abs_nonneg (if s ∈ U₂ then v j s else
        ((τ₂ s j : ℤ) : ℝ) * v j s - baryVel M C₂ τ₂ v s)
      linarith
    · have hs2 : s ∈ U₂ := (hU.1 hsU).resolve_left hs1
      simp only [hs1, hs2, ite_true, ite_false]
      set b := baryVel M C₁ τ₁ v s
      have h3 := abs_le_sub_add (((τ₁ s p : ℤ) : ℝ) * v p s) b
      have h4 := abs_le_sub_add b (((τ₁ s i : ℤ) : ℝ) * v i s)
      have h5 := abs_le_sub_add (v i s) (((ε : ℤ) : ℝ) * v j s)
      rw [abs_sub_comm b] at h4
      rw [unit_mul_abs] at h3 h4 h5
      linarith
  · have hs1 : s ∉ U₁ := fun h => hsU (hU.2 (Or.inl h))
    have hs2 : s ∉ U₂ := fun h => hsU (hU.2 (Or.inr h))
    simp only [hsU, hs1, hs2, ite_false]
    rw [baryVel_congr (h1 hsU), baryVel_congr (h2 hsU), h1 hsU, h2 hsU]
    have h3 := baryVel_union (M := M) hd ⟨i, hi⟩ ⟨j, hj⟩ τ v s (((τ s p : ℤ) : ℝ) * v p s)
    set b₁ := baryVel M C₁ τ v s
    set b₂ := baryVel M C₂ τ v s
    have h4 : v i s - ((ε : ℤ) : ℝ) * v j s =
        ((τ s i : ℤ) : ℝ) * (((τ s i : ℤ) : ℝ) * v i s - ((τ s j : ℤ) : ℝ) * v j s) := by
      rw [hbal hsU]; push_cast
      linear_combination -(v i s) * unit_sq (τ s i)
    rw [h4, unit_mul_abs]
    set x := ((τ s i : ℤ) : ℝ) * v i s
    set y := ((τ s j : ℤ) : ℝ) * v j s
    have h5 : |b₁ - b₂| ≤ |x - b₁| + |y - b₂| + |x - y| := by
      rw [abs_le]
      constructor <;>
        linarith [neg_abs_le (x - b₁), neg_abs_le (y - b₂), neg_abs_le (x - y),
          le_abs_self (x - b₁), le_abs_self (y - b₂), le_abs_self (x - y)]
    linarith

/-- A cluster acquires a new unbalanced axis by a collision of `i` and `j`: one coordinate. -/
theorem unbalance_coord {C : Finset ι} {U' U : Finset (Fin ν)} {τ' τ : Fin ν → ι → ℤˣ}
    {v : Conf ι ν} {i j : ι} {ε : ℤˣ} {s : Fin ν} (hU : s ∈ U' → s ∈ U)
    (h1 : s ∉ U → τ' s = τ s) (hbal : s ∈ U → s ∉ U' → ε ≠ τ' s i * τ' s j) (p : ι) :
    |semiBaryVel M C U τ v p s| ≤ |semiBaryVel M C U' τ' v p s|
      + |semiBaryVel M C U' τ' v i s| + |semiBaryVel M C U' τ' v j s|
      + |v i s - ((ε : ℤ) : ℝ) * v j s| := by
  have key : |semiBaryVel M C U τ v p s| = |semiBaryVel M C U' τ' v p s| ∨ (s ∈ U ∧ s ∉ U') := by
    by_cases hsU : s ∈ U
    · by_cases hs' : s ∈ U'
      · left; simp only [semiBaryVel_apply, hsU, hs', ite_true]
      · exact Or.inr ⟨hsU, hs'⟩
    · left
      have hs' : s ∉ U' := fun h => hsU (hU h)
      simp only [semiBaryVel_apply, hsU, hs', ite_false]
      rw [baryVel_congr (h1 hsU), h1 hsU]
  rcases key with h | ⟨hsU, hs'⟩
  · rw [h]
    linarith [abs_nonneg (semiBaryVel M C U' τ' v i s), abs_nonneg (semiBaryVel M C U' τ' v j s),
      abs_nonneg (v i s - ((ε : ℤ) : ℝ) * v j s)]
  · have hε : ε = -(τ' s i * τ' s j) := by
      have : ∀ x y : ℤˣ, x ≠ y → x = -y := by decide
      exact this _ _ (hbal hsU hs')
    simp only [semiBaryVel_apply, hsU, hs', ite_true, ite_false]
    set b := baryVel M C τ' v s
    have h3 := abs_le_sub_add (((τ' s p : ℤ) : ℝ) * v p s) b
    rw [unit_mul_abs] at h3
    have h4 : v i s - ((ε : ℤ) : ℝ) * v j s =
        ((τ' s i : ℤ) : ℝ) * (((τ' s i : ℤ) : ℝ) * v i s + ((τ' s j : ℤ) : ℝ) * v j s) := by
      rw [hε]; push_cast
      linear_combination -(v i s) * unit_sq (τ' s i)
    rw [h4, unit_mul_abs]
    set x := ((τ' s i : ℤ) : ℝ) * v i s
    set y := ((τ' s j : ℤ) : ℝ) * v j s
    have h5 : |b| ≤ |x - b| + |y - b| + |x + y| := by
      rw [abs_le]
      constructor <;>
        linarith [neg_abs_le (x - b), neg_abs_le (y - b), neg_abs_le (x + y),
          le_abs_self (x - b), le_abs_self (y - b), le_abs_self (x + y)]
    linarith

/-! ### Constants -/

theorem kConst_nonneg {μ : ℝ} (hμ : 0 ≤ μ) : ∀ n, 0 ≤ kConst μ n
  | 0 => le_rfl
  | 1 => le_rfl
  | n + 2 => by
    have := kConst_nonneg hμ (n + 1)
    unfold kConst; positivity

theorem kConst_mono {μ : ℝ} (hμ : 1 ≤ μ) : Monotone (kConst μ) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rcases n with _ | n
  · exact le_rfl
  · have h1 := kConst_nonneg (zero_le_one.trans hμ) (n + 1)
    change _ ≤ μ * (3 * kConst μ (n + 1) + 1)
    nlinarith

theorem kConst_eq (μ : ℝ) {n : ℕ} (hn : 2 ≤ n) :
    kConst μ n = μ * (3 * kConst μ (n - 1) + 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rfl

/-! ### Signed clusters of a set of symbols -/

/-- Two balls are neighbours in the collision graph of `T`. -/
def Adj (T : Set M.Symbol) (u w : ι) : Prop :=
  ∃ e ∈ T, (e.i = u ∧ e.j = w) ∨ (e.i = w ∧ e.j = u)

/-- `C` is a connected component of the collision graph of `T`, `U` is the set of the axes that are
unbalanced on `C`, and `τ` are vertex signs that balance the other axes. -/
structure IsSignedCluster (T : Set M.Symbol) (C : Finset ι) (U : Finset (Fin ν))
    (τ : Fin ν → ι → ℤˣ) : Prop where
  nonempty : C.Nonempty
  closed : ∀ e ∈ T, (e.i ∈ C ↔ e.j ∈ C)
  conn : ∀ a ∈ C, ∀ b ∈ C, Relation.ReflTransGen (Adj T) a b
  balanced : ∀ s ∉ U, ∀ e ∈ T, e.i ∈ C → e.ε s = τ s e.i * τ s e.j
  unbalanced : ∀ s ∈ U, ¬ ∃ σ : ι → ℤˣ, ∀ e ∈ T, e.i ∈ C → e.ε s = σ e.i * σ e.j

theorem adj_symm {T : Set M.Symbol} {u w : ι} (h : Adj T u w) : Adj T w u := by
  obtain ⟨e, he, h⟩ := h; exact ⟨e, he, h.symm⟩

theorem reach_symm {T : Set M.Symbol} {u w : ι} (h : Relation.ReflTransGen (Adj T) u w) :
    Relation.ReflTransGen (Adj T) w u := by
  induction h with
  | refl => exact .refl
  | tail _ h' ih => exact .head (adj_symm h') ih

/-- A ball that reaches `e.i` or `e.j` with the help of `e` reaches one of them without `e`. -/
theorem reach_insert {T : Set M.Symbol} {e : M.Symbol} {p : ι}
    (h : Relation.ReflTransGen (Adj (insert e T)) p e.i) :
    Relation.ReflTransGen (Adj T) p e.i ∨ Relation.ReflTransGen (Adj T) p e.j := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl .refl
  | head h _ ih =>
    obtain ⟨e', he', h'⟩ := h
    rcases he' with rfl | he'
    · rcases h' with ⟨h1, -⟩ | ⟨-, h1⟩
      · left; rw [h1]
      · right; rw [h1]
    · exact ih.imp (.head ⟨e', he', h'⟩) (.head ⟨e', he', h'⟩)

/-- An edge whose ends are already connected does not change the components. -/
theorem reach_of_insert {T : Set M.Symbol} {e : M.Symbol}
    (h : Relation.ReflTransGen (Adj T) e.i e.j) {a b : ι}
    (hab : Relation.ReflTransGen (Adj (insert e T)) a b) : Relation.ReflTransGen (Adj T) a b := by
  induction hab with
  | refl => exact .refl
  | tail _ h' ih =>
    refine ih.trans ?_
    obtain ⟨e', he', h'⟩ := h'
    rcases he' with rfl | he'
    · rcases h' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact h
      · exact reach_symm h
    · exact .single ⟨e', he', h'⟩

/-- The unbalanced axes and the vertex signs of a component. -/
theorem exists_signedCluster {T : Set M.Symbol} {C : Finset ι} (hne : C.Nonempty)
    (hcl : ∀ e ∈ T, (e.i ∈ C ↔ e.j ∈ C))
    (hconn : ∀ a ∈ C, ∀ b ∈ C, Relation.ReflTransGen (Adj T) a b) {U : Finset (Fin ν)}
    {τ : Fin ν → ι → ℤˣ} (hbal : ∀ s ∉ U, ∀ e ∈ T, e.i ∈ C → e.ε s = τ s e.i * τ s e.j) :
    ∃ U' ⊆ U, ∃ τ', IsSignedCluster T C U' τ' ∧ ∀ s ∉ U, τ' s = τ s := by
  classical
  let B : Fin ν → Prop := fun s => ∃ σ : ι → ℤˣ, ∀ e ∈ T, e.i ∈ C → e.ε s = σ e.i * σ e.j
  refine ⟨U.filter fun s => ¬ B s, Finset.filter_subset _ _,
    fun s => if h : s ∈ U ∧ B s then h.2.choose else τ s, ⟨hne, hcl, hconn, ?_, ?_⟩, ?_⟩
  · intro s hs e he hi
    by_cases h : s ∈ U ∧ B s
    · simp only [h, and_self, dite_true]
      exact h.2.choose_spec e he hi
    · simp only [h, dite_false]
      refine hbal s (fun hsU => ?_) e he hi
      exact hs (Finset.mem_filter.2 ⟨hsU, fun hB => h ⟨hsU, hB⟩⟩)
  · intro s hs; exact (Finset.mem_filter.1 hs).2
  · intro s hs; simp [hs]

/-- When the symbol `e` is added, a cluster that contains `e.i` either existed before, or its
semi-barycentric velocities just before the collision are bounded. -/
theorem new_cluster {μ a : ℝ} (hμ : 1 ≤ μ) {T : Set M.Symbol} {e : M.Symbol} {vm : Conf ι ν}
    {C : Finset ι} {U : Finset (Fin ν)} {τ : Fin ν → ι → ℤˣ}
    (hprev : ∀ C' ⊆ C, ∀ U' τ', IsSignedCluster T C' U' τ' → ∀ p ∈ C',
      ‖semiBaryVel M C' U' τ' vm p‖ ≤ kConst μ (C'.card + U'.card) * a)
    (hc : IsSignedCluster (insert e T) C U τ) (hi : e.i ∈ C) (hrel : ‖e.relVel vm‖ ≤ a) :
    IsSignedCluster T C U τ ∨ ∀ p ∈ C, ‖semiBaryVel M C U τ vm p‖ ≤
      (3 * kConst μ (C.card + U.card - 1) + 1) * a := by
  classical
  have hj : e.j ∈ C := (hc.closed e (mem_insert _ _)).1 hi
  have ha : 0 ≤ a := (norm_nonneg _).trans hrel
  have hbalT : ∀ s ∉ U, ∀ e' ∈ T, e'.i ∈ C → e'.ε s = τ s e'.i * τ s e'.j :=
    fun s hs e' he' => hc.balanced s hs e' (Or.inr he')
  have hclT : ∀ e' ∈ T, (e'.i ∈ C ↔ e'.j ∈ C) := fun e' he' => hc.closed e' (Or.inr he')
  have hK : ∀ n, n ≤ C.card + U.card - 1 →
      kConst μ n * a ≤ kConst μ (C.card + U.card - 1) * a := fun n hn =>
    mul_le_mul_of_nonneg_right (kConst_mono hμ hn) ha
  have hfin : ∀ {x y₁ y₂ y₃ : EuclideanSpace ℝ (Fin ν)},
      ‖y₁‖ ≤ kConst μ (C.card + U.card - 1) * a → ‖y₂‖ ≤ kConst μ (C.card + U.card - 1) * a →
      ‖y₃‖ ≤ kConst μ (C.card + U.card - 1) * a →
      (∀ s, |x s| ≤ |y₁ s| + |y₂ s| + |y₃ s| + |vm e.i s - ((e.ε s : ℤ) : ℝ) * vm e.j s|) →
      ‖x‖ ≤ (3 * kConst μ (C.card + U.card - 1) + 1) * a := by
    intro x y₁ y₂ y₃ h1 h2 h3 h
    have := norm_le_four (y₄ := e.relVel vm) h
    linarith
  by_cases hT : ∀ a ∈ C, ∀ b ∈ C, Relation.ReflTransGen (Adj T) a b
  · obtain ⟨U', hU', τ', hc', hτ⟩ := exists_signedCluster hc.nonempty hclT hT hbalT
    by_cases hUU : U' = U
    · left; subst hUU; exact ⟨hc.nonempty, hclT, hT, hbalT, hc'.unbalanced⟩
    · right
      intro p hp
      have hcard : U'.card < U.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hU', hUU⟩)
      have hb : ∀ p ∈ C, ‖semiBaryVel M C U' τ' vm p‖ ≤ kConst μ (C.card + U.card - 1) * a :=
        fun p hp => (hprev C subset_rfl U' τ' hc' p hp).trans (hK _ (by omega))
      refine hfin (hb p hp) (hb _ hi) (hb _ hj) fun s =>
        unbalance_coord (fun h => hU' h) (hτ s) (fun hsU hsU' heq => ?_) p
      refine hc.unbalanced s hsU ⟨τ' s, ?_⟩
      rintro e' (rfl | he') hi'
      · exact heq
      · exact hc'.balanced s hsU' e' he' hi'
  · right
    have hij : ¬ Relation.ReflTransGen (Adj T) e.i e.j := fun h =>
      hT fun a ha b hb => reach_of_insert h (hc.conn a ha b hb)
    set C₁ := C.filter fun p => Relation.ReflTransGen (Adj T) e.i p with hC₁
    set C₂ := C.filter fun p => ¬ Relation.ReflTransGen (Adj T) e.i p with hC₂
    have m₁ : ∀ p, p ∈ C₁ ↔ p ∈ C ∧ Relation.ReflTransGen (Adj T) e.i p := fun p => by
      rw [hC₁, Finset.mem_filter]
    have m₂ : ∀ p, p ∈ C₂ ↔ p ∈ C ∧ ¬ Relation.ReflTransGen (Adj T) e.i p := fun p => by
      rw [hC₂, Finset.mem_filter]
    have hi₁ : e.i ∈ C₁ := (m₁ _).2 ⟨hi, .refl⟩
    have hj₂ : e.j ∈ C₂ := (m₂ _).2 ⟨hj, hij⟩
    have hd : Disjoint C₁ C₂ := by
      rw [Finset.disjoint_left]
      intro p h1 h2; exact ((m₂ p).1 h2).2 ((m₁ p).1 h1).2
    have hun : C₁ ∪ C₂ = C := by
      ext p; rw [Finset.mem_union, m₁, m₂]; tauto
    have hcard : C₁.card + C₂.card = C.card := by rw [← hun, Finset.card_union_of_disjoint hd]
    have hpos₁ : 0 < C₁.card := Finset.card_pos.2 ⟨_, hi₁⟩
    have hpos₂ : 0 < C₂.card := Finset.card_pos.2 ⟨_, hj₂⟩
    have hsub₁ : C₁ ⊆ C := Finset.filter_subset _ _
    have hsub₂ : C₂ ⊆ C := Finset.filter_subset _ _
    have hstep : ∀ e' ∈ T, (Relation.ReflTransGen (Adj T) e.i e'.i ↔
        Relation.ReflTransGen (Adj T) e.i e'.j) := fun e' he' =>
      ⟨fun h => h.tail ⟨e', he', Or.inl ⟨rfl, rfl⟩⟩, fun h => h.tail ⟨e', he', Or.inr ⟨rfl, rfl⟩⟩⟩
    have hto : ∀ p ∈ C₂, Relation.ReflTransGen (Adj T) p e.j := fun p hp =>
      (reach_insert (hc.conn p (hsub₂ hp) e.i hi)).resolve_left
        fun h => ((m₂ p).1 hp).2 (reach_symm h)
    obtain ⟨U₁, hU₁, τ₁, hc₁, hτ₁⟩ := exists_signedCluster (T := T) (C := C₁) ⟨_, hi₁⟩
      (fun e' he' => by rw [m₁, m₁, hclT e' he', hstep e' he'])
      (fun a ha b hb => (reach_symm ((m₁ a).1 ha).2).trans ((m₁ b).1 hb).2)
      (fun s hs e' he' h => hbalT s hs e' he' (hsub₁ h))
    obtain ⟨U₂, hU₂, τ₂, hc₂, hτ₂⟩ := exists_signedCluster (T := T) (C := C₂) ⟨_, hj₂⟩
      (fun e' he' => by rw [m₂, m₂, hclT e' he', hstep e' he'])
      (fun a ha b hb => (hto a ha).trans (reach_symm (hto b hb)))
      (fun s hs e' he' h => hbalT s hs e' he' (hsub₂ h))
    have hUU : ∀ s, s ∈ U ↔ s ∈ U₁ ∨ s ∈ U₂ := by
      intro s
      refine ⟨fun hs => ?_, fun h => h.elim (fun h => hU₁ h) fun h => hU₂ h⟩
      by_contra hcon
      rw [not_or] at hcon
      refine hc.unbalanced s hs ⟨fun p => if p ∈ C₁ then τ₁ s p else
        e.ε s * τ₁ s e.i * τ₂ s e.j * τ₂ s p, ?_⟩
      have hj₁ : e.j ∉ C₁ := fun h => Finset.disjoint_left.1 hd h hj₂
      rintro e' (rfl | he') hi'
      · simp only [hi₁, hj₁, ite_true, ite_false]
        generalize e'.ε s = x; generalize τ₁ s e'.i = y; generalize τ₂ s e'.j = z
        revert x y z; decide
      · by_cases h1 : e'.i ∈ C₁
        · have h2 := (hc₁.closed e' he').1 h1
          simp only [h1, h2, ite_true]
          exact hc₁.balanced s hcon.1 e' he' h1
        · have h2 : e'.j ∉ C₁ := fun h => h1 ((hc₁.closed e' he').2 h)
          have h3 : e'.i ∈ C₂ := by
            rw [← hun] at hi'; exact (Finset.mem_union.1 hi').resolve_left h1
          simp only [h1, h2, ite_false]
          rw [hc₂.balanced s hcon.2 e' he' h3]
          generalize e.ε s = x; generalize τ₁ s e.i = y; generalize τ₂ s e.j = z
          generalize τ₂ s e'.i = x'; generalize τ₂ s e'.j = y'
          revert x y z x' y'; decide
    have hcU₁ := Finset.card_le_card hU₁
    have hcU₂ := Finset.card_le_card hU₂
    have hb₁ : ∀ p ∈ C₁, ‖semiBaryVel M C₁ U₁ τ₁ vm p‖ ≤ kConst μ (C.card + U.card - 1) * a :=
      fun p hp => (hprev C₁ hsub₁ U₁ τ₁ hc₁ p hp).trans (hK _ (by omega))
    have hb₂ : ∀ p ∈ C₂, ‖semiBaryVel M C₂ U₂ τ₂ vm p‖ ≤ kConst μ (C.card + U.card - 1) * a :=
      fun p hp => (hprev C₂ hsub₂ U₂ τ₂ hc₂ p hp).trans (hK _ (by omega))
    have hbale : ∀ s, s ∉ U → e.ε s = τ s e.i * τ s e.j := fun s hs =>
      hc.balanced s hs e (mem_insert _ _) hi
    intro p hp
    rw [← hun] at hp
    rcases Finset.mem_union.1 hp with hp | hp
    · refine hfin (hb₁ p hp) (hb₁ _ hi₁) (hb₂ _ hj₂) fun s => ?_
      rw [← hun]
      exact join_coord hd hi₁ hj₂ (hUU s) (hτ₁ s) (hτ₂ s) (hbale s) p
    · refine hfin (hb₂ p hp) (hb₂ _ hj₂) (hb₁ _ hi₁) fun s => ?_
      rw [← hun, Finset.union_comm]
      have h1 := join_coord (M := M) (v := vm) hd.symm hj₂ hi₁ ((hUU s).trans or_comm) (hτ₂ s)
        (hτ₁ s) (fun hs => (hbale s hs).trans (mul_comm _ _)) p
      have h2 : |vm e.j s - ((e.ε s : ℤ) : ℝ) * vm e.i s| =
          |vm e.i s - ((e.ε s : ℤ) : ℝ) * vm e.j s| := by
        rw [← unit_mul_abs (e.ε s), ← abs_neg]
        congr 1
        linear_combination vm e.i s * unit_sq (e.ε s)
      rwa [h2] at h1

theorem semiBaryVel_eq_zero {C : Finset ι} {U : Finset (Fin ν)}
    {τ : Fin ν → ι → ℤˣ} (hc : C.Nonempty) (hD : C.card + U.card < 2) (v : Conf ι ν) {p : ι}
    (hp : p ∈ C) : semiBaryVel M C U τ v p = 0 := by
  have h1 := Finset.card_pos.2 hc
  have hU : U = ∅ := Finset.card_eq_zero.1 (by omega)
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.1 (show C.card = 1 by omega)
  obtain rfl := Finset.mem_singleton.1 hp
  ext s
  rw [semiBaryVel_apply, hU]
  have := (M.mass_pos p).ne'
  simp [baryVel, clusterMass, this]

/-- Without collisions the clusters are single balls. -/
theorem card_lt_two_of_empty {C : Finset ι} {U : Finset (Fin ν)} {τ : Fin ν → ι → ℤˣ}
    (hc : IsSignedCluster (∅ : Set M.Symbol) C U τ) : C.card + U.card < 2 := by
  have hU : U = ∅ := Finset.eq_empty_of_forall_notMem fun s hs =>
    hc.unbalanced s hs ⟨1, fun e he => absurd he (notMem_empty e)⟩
  have hC : C.card ≤ 1 := Finset.card_le_one.2 fun x hx y hy => by
    have h := hc.conn x hx y hy
    induction h with
    | refl => rfl
    | tail _ h' _ => obtain ⟨e, he, -⟩ := h'; exact absurd he (notMem_empty e)
  rw [hU, Finset.card_empty]; omega

/-- A new symbol outside a cluster does not touch the cluster. -/
theorem old_cluster {T : Set M.Symbol} {e : M.Symbol} {C : Finset ι} {U : Finset (Fin ν)}
    {τ : Fin ν → ι → ℤˣ} (hc : IsSignedCluster (insert e T) C U τ) (hi : e.i ∉ C) :
    IsSignedCluster T C U τ := by
  have hj : e.j ∉ C := fun h => hi ((hc.closed e (mem_insert _ _)).2 h)
  refine ⟨hc.nonempty, fun e' he' => hc.closed e' (Or.inr he'), fun x hx y hy => ?_,
    fun s hs e' he' => hc.balanced s hs e' (Or.inr he'), fun s hs => ?_⟩
  · have h := hc.conn x hx y hy
    clear hy
    have : Relation.ReflTransGen (Adj T) x y ∧ y ∈ C := by
      induction h with
      | refl => exact ⟨.refl, hx⟩
      | tail _ h' ih =>
        obtain ⟨e', he', h'⟩ := h'
        have h1 := hc.closed e' he'
        rcases he' with rfl | he'
        · rcases h' with ⟨h2, -⟩ | ⟨-, h2⟩
          · exact absurd (h2 ▸ ih.2) hi
          · exact absurd (h2 ▸ ih.2) hj
        · refine ⟨ih.1.tail ⟨e', he', h'⟩, ?_⟩
          rcases h' with ⟨h2, h3⟩ | ⟨h2, h3⟩
          · rw [← h3, ← h1, h2]; exact ih.2
          · rw [← h2, h1, h3]; exact ih.2
    exact this.1
  · rintro ⟨σ, hσ⟩
    refine hc.unbalanced s hs ⟨σ, ?_⟩
    rintro e' (rfl | he') hi'
    · exact absurd hi' hi
    · exact hσ e' he' hi'

/-- Lemma 5.1. -/
theorem semiBary_conservation {C : Finset ι} (hC : C.Nonempty) {U : Finset (Fin ν)}
    {τ : Fin ν → ι → ℤˣ} {t₀ t₁ : ℝ} {q v : ℝ → Conf ι ν}
    (h : IsIsolatedCluster M C U τ t₀ t₁ q v) :
    (∀ s ∉ U, ∀ t ∈ Icc t₀ t₁, baryVel M C τ (v t) s = baryVel M C τ (v t₀) s) ∧
    (∀ t ∈ Icc t₀ t₁, (1 / 2) * ∑ p ∈ C, M.mass p * ‖semiBaryVel M C U τ (v t) p‖ ^ 2 =
      (1 / 2) * ∑ p ∈ C, M.mass p * ‖v t p‖ ^ 2
        - (1 / 2) * clusterMass M C * ∑ s ∈ Uᶜ, baryVel M C τ (v t) s ^ 2) ∧
    (∀ t ∈ Icc t₀ t₁, ∑ p ∈ C, M.mass p * ‖semiBaryVel M C U τ (v t) p‖ ^ 2 =
      ∑ p ∈ C, M.mass p * ‖semiBaryVel M C U τ (v t₀) p‖ ^ 2) ∧
    ∀ (m₀ : ℝ), IsLeast (M.mass '' C) m₀ → ∀ Λ, ∀ t' ∈ Icc t₀ t₁,
      (∀ p ∈ C, ‖semiBaryVel M C U τ (v t') p‖ ≤ Λ) → ∀ t ∈ Icc t₀ t₁, ∀ p ∈ C,
        ‖semiBaryVel M C U τ (v t) p‖ ≤ √(clusterMass M C / m₀) * Λ := by
  have hsym : ∀ {s t : ℝ}, t₀ ≤ s → s < t → t ≤ t₁ → (∀ u ∈ Ico s t, v u = v s) →
      ∀ {e : M.Symbol}, M.UCollision q v t e (v s) → e ∈ M.symbolsOn (Ioc t₀ t₁) q v :=
    fun hs hst ht hcst _ he =>
      ⟨_, ⟨hs.trans_lt hst, ht⟩, _, left_of_const hst hcst, he⟩
  have hB : ∀ t ∈ Icc t₀ t₁, ∀ s ∉ U, baryVel M C τ (v t) s = baryVel M C τ (v t₀) s := by
    refine trajectory_induction h.regular (fun _ _ => rfl) fun s t hs hst ht hcst hor ih x hx => ?_
    rw [← ih x hx]
    rcases hor with h1 | ⟨e, he⟩
    · rw [h1]
    · have hmem := hsym hs hst ht hcst he
      exact kick_baryVel (isKick_of_collision he) (h.isolated e hmem) (h.balanced x hx e hmem)
  have hE : ∀ t ∈ Icc t₀ t₁, ∑ p ∈ C, M.mass p * ‖semiBaryVel M C U τ (v t) p‖ ^ 2 =
      ∑ p ∈ C, M.mass p * ‖semiBaryVel M C U τ (v t₀) p‖ ^ 2 := by
    refine trajectory_induction h.regular rfl fun s t hs hst ht hcst hor ih => ?_
    rw [← ih]
    rcases hor with h1 | ⟨e, he⟩
    · rw [h1]
    · have hmem := hsym hs hst ht hcst he
      exact kick_semiEnergy (isKick_of_collision he) hC (h.isolated e hmem)
        fun x hx => h.balanced x hx e hmem
  refine ⟨fun s hs t ht => hB t ht s hs, fun t _ => ?_, hE, fun m₀ hm₀ Λ t' ht' hΛ t ht p hp => ?_⟩
  · rw [semiEnergy_eq hC]; ring
  · obtain ⟨p₀, -, hp₀⟩ := hm₀.1
    exact semiBaryVel_le_of_energy (hp₀ ▸ M.mass_pos p₀) (fun p hp => hm₀.2 ⟨p, hp, rfl⟩) le_rfl
      ((hE t ht).trans (hE t' ht').symm) hΛ hp

/-- Every cluster inside `C` that the collisions up to the time `t` form was controlled at the time when it
formed, and its semi-barycentric energy has not changed since. -/
def Controlled (M : Model ι ν) (C : Finset ι) (μ a t₀ : ℝ) (q v : ℝ → Conf ι ν) (t : ℝ) : Prop :=
  ∀ C' ⊆ C, ∀ U' τ', IsSignedCluster (M.symbolsOn (Ioc t₀ t) q v) C' U' τ' → 2 ≤ C'.card + U'.card →
    ∃ t' ∈ Icc t₀ t, (∀ p ∈ C', ‖semiBaryVel M C' U' τ' (v t') p‖ ≤
        (3 * kConst μ (C'.card + U'.card - 1) + 1) * a) ∧
      ∑ p ∈ C', M.mass p * ‖semiBaryVel M C' U' τ' (v t) p‖ ^ 2 =
        ∑ p ∈ C', M.mass p * ‖semiBaryVel M C' U' τ' (v t') p‖ ^ 2

/-- A cluster that contains a ball of a new collision either was there before, or its semi-barycentric
velocities just before the collision are bounded. -/
theorem Controlled.new_cluster {C : Finset ι} {m₀ a t₀ s : ℝ} (hm : 0 < m₀) (hmle : ∀ p, m₀ ≤ M.mass p)
    (hμ : 1 ≤ √((∑ i, M.mass i) / m₀)) {q v : ℝ → Conf ι ν}
    (ih : Controlled M C (√((∑ i, M.mass i) / m₀)) a t₀ q v s) {e : M.Symbol} (hrel : ‖e.relVel (v s)‖ ≤ a)
    {C' : Finset ι} (hC' : C' ⊆ C) {U' : Finset (Fin ν)} {τ' : Fin ν → ι → ℤˣ}
    (hc : IsSignedCluster (insert e (M.symbolsOn (Ioc t₀ s) q v)) C' U' τ') (hi : e.i ∈ C') :
    IsSignedCluster (M.symbolsOn (Ioc t₀ s) q v) C' U' τ' ∨
      ∀ p ∈ C', ‖semiBaryVel M C' U' τ' (v s) p‖ ≤
        (3 * kConst (√((∑ i, M.mass i) / m₀)) (C'.card + U'.card - 1) + 1) * a := by
  refine HardBallsBox.new_cluster hμ (fun C'' hC'' U'' τ'' hc'' p hp => ?_) hc hi hrel
  rcases lt_or_ge (C''.card + U''.card) 2 with hD'' | hD''
  · rw [semiBaryVel_eq_zero hc''.nonempty hD'' (v s) hp, norm_zero]
    exact mul_nonneg (kConst_nonneg (zero_le_one.trans hμ) _) ((norm_nonneg _).trans hrel)
  · obtain ⟨t', -, h2, h3⟩ := ih C'' (hC''.trans hC') U'' τ'' hc'' hD''
    rw [kConst_eq _ hD'', mul_assoc]
    exact semiBaryVel_le_of_energy hm (fun p _ => hmle p)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (M.mass_pos i).le)
      h3 h2 hp

/-- The control of all clusters is kept along an orbit segment. -/
theorem controlled {C : Finset ι} {t₀ t₁ : ℝ} {q v : ℝ → Conf ι ν}
    (hreg : M.IsURegularTrajectoryOn (Icc t₀ t₁) q v) {m₀ : ℝ} (hm : 0 < m₀)
    (hmle : ∀ p, m₀ ≤ M.mass p) (hμ : 1 ≤ √((∑ i, M.mass i) / m₀)) {a : ℝ}
    (ha : ∀ t ∈ Ioc t₀ t₁, ∀ e vm, (∃ ε > 0, ∀ u ∈ Ioo (t - ε) t, v u = vm) →
      M.UCollision q v t e vm → e.i ∈ C → ‖e.relVel vm‖ ≤ a) :
    ∀ t ∈ Icc t₀ t₁, Controlled M C (√((∑ i, M.mass i) / m₀)) a t₀ q v t := by
  refine trajectory_induction hreg ?_ ?_
  · intro C' _ U' τ' hc hD
    have h1 : M.symbolsOn (Ioc t₀ t₀) q v = ∅ := by
      rw [Ioc_self]
      refine eq_empty_of_forall_notMem ?_
      rintro e ⟨t, ht, -⟩
      exact notMem_empty t ht
    rw [h1] at hc
    exact absurd (card_lt_two_of_empty hc) (not_lt.2 hD)
  · intro s t hs hst ht' hcst hor ih C' hC' U' τ' hc hD
    rcases hor with h1 | ⟨e, he⟩
    · rw [symbolsOn_free hst hcst h1] at hc
      obtain ⟨t', ht1, h2, h3⟩ := ih C' hC' U' τ' hc hD
      exact ⟨t', ⟨ht1.1, ht1.2.trans hst.le⟩, h2, by rw [h1]; exact h3⟩
    · rw [symbolsOn_collision hs hst hcst he] at hc
      have hkick := kick_semiEnergy (isKick_of_collision he) hc.nonempty
        (hc.closed e (mem_insert _ _)) fun x hx => hc.balanced x hx e (mem_insert _ _)
      have hold : IsSignedCluster (M.symbolsOn (Ioc t₀ s) q v) C' U' τ' ∨
          ∀ p ∈ C', ‖semiBaryVel M C' U' τ' (v s) p‖ ≤
            (3 * kConst (√((∑ i, M.mass i) / m₀)) (C'.card + U'.card - 1) + 1) * a := by
        by_cases hi : e.i ∈ C'
        · exact ih.new_cluster hm hmle hμ
            (ha t ⟨hs.trans_lt hst, ht'⟩ e (v s) (left_of_const hst hcst) he (hC' hi)) hC' hc hi
        · exact Or.inl (old_cluster hc hi)
      rcases hold with hold | hnew
      · obtain ⟨t', ht1, h2, h3⟩ := ih C' hC' U' τ' hold hD
        exact ⟨t', ⟨ht1.1, ht1.2.trans hst.le⟩, h2, hkick.trans h3⟩
      · exact ⟨s, ⟨hs, hst.le⟩, hnew, hkick⟩

/-- Theorem 5.2. The set `U` is exactly the set of unbalanced axes of the collisions of `C`. -/
theorem semiBaryVel_le {C : Finset ι} (hC : C.Nonempty) {U : Finset (Fin ν)}
    {τ : Fin ν → ι → ℤˣ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {q v : ℝ → Conf ι ν}
    (h : IsIsolatedCluster M C U τ t₀ t₁ q v) {m₀ : ℝ} (hm₀ : IsLeast (range M.mass) m₀)
    (hconn : ∀ a ∈ C, ∀ b ∈ C, Relation.ReflTransGen (fun u w =>
      ∃ e ∈ M.symbolsOn (Ioc t₀ t₁) q v, (e.i = u ∧ e.j = w) ∨ (e.i = w ∧ e.j = u)) a b)
    (hU : ∀ s ∈ U, ¬ ∃ σ : ι → ℤˣ, ∀ e ∈ M.symbolsOn (Ioc t₀ t₁) q v, e.i ∈ C →
      e.ε s = σ e.i * σ e.j) {a : ℝ}
    (ha : ∀ t ∈ Ioc t₀ t₁, ∀ e vm, (∃ ε > 0, ∀ u ∈ Ioo (t - ε) t, v u = vm) →
      M.UCollision q v t e vm → e.i ∈ C → ‖e.relVel vm‖ ≤ a) :
    (∀ t ∈ Icc t₀ t₁, ∀ p ∈ C, ‖semiBaryVel M C U τ (v t) p‖ ≤
      kConst (√((∑ i, M.mass i) / m₀)) (C.card + U.card) * a) ∧
    (2 ≤ C.card + U.card → ∃ t ∈ Icc t₀ t₁, ∀ p ∈ C, ‖semiBaryVel M C U τ (v t) p‖ ≤
      (3 * kConst (√((∑ i, M.mass i) / m₀)) (C.card + U.card - 1) + 1) * a) := by
  obtain ⟨p₀, hp₀⟩ := hm₀.1
  have hm : 0 < m₀ := hp₀ ▸ M.mass_pos p₀
  have hmle : ∀ p, m₀ ≤ M.mass p := fun p => hm₀.2 ⟨p, rfl⟩
  set A := ∑ i, M.mass i with hA
  have hAC : ∀ C' : Finset ι, clusterMass M C' ≤ A := fun C' =>
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => (M.mass_pos i).le
  have hμ : 1 ≤ √(A / m₀) := by
    rw [Real.one_le_sqrt, one_le_div hm, ← hp₀]
    exact Finset.single_le_sum (fun i _ => (M.mass_pos i).le) (Finset.mem_univ p₀)
  set μ := √(A / m₀) with hμdef
  have inv := controlled (C := C) h.regular hm hmle hμ ha
  have hc : IsSignedCluster (M.symbolsOn (Ioc t₀ t₁) q v) C U τ :=
    ⟨hC, h.isolated, hconn, h.balanced, hU⟩
  have hinv := inv t₁ ⟨ht, le_rfl⟩ C subset_rfl U τ hc
  have hcons := (semiBary_conservation hC h).2.2.1
  refine ⟨fun t ht' p hp => ?_, fun hD => ?_⟩
  · rcases lt_or_ge (C.card + U.card) 2 with hD | hD
    · have h1 : kConst μ (C.card + U.card) = 0 := by
        generalize C.card + U.card = n at hD
        interval_cases n <;> rfl
      rw [semiBaryVel_eq_zero hC hD (v t) hp, norm_zero, h1, zero_mul]
    · obtain ⟨t', ht1, h2, -⟩ := hinv hD
      rw [kConst_eq μ hD, mul_assoc]
      exact semiBaryVel_le_of_energy hm (fun p _ => hmle p) (hAC _)
        ((hcons t ht').trans (hcons t' ht1).symm) h2 hp
  · obtain ⟨t', ht1, h2, -⟩ := hinv hD
    exact ⟨t', ht1, h2⟩

theorem ClusterFormed.mono {C : Finset ι} {U : Finset (Fin ν)} {q v : ℝ → Conf ι ν} {t₀ s t : ℝ}
    (h : ClusterFormed M C U q v t₀ s) (hst : s ≤ t) : ClusterFormed M C U q v t₀ t := by
  have h1 : M.symbolsOn (Ioc t₀ s) q v ⊆ M.symbolsOn (Ioc t₀ t) q v :=
    symbolsOn_mono (Ioc_subset_Ioc_right hst)
  refine ⟨fun a ha b hb => Relation.ReflTransGen.mono (fun u w hw => ?_) a b (h.1 a ha b hb),
    fun s hs => ?_⟩
  · obtain ⟨e, he, h2⟩ := hw
    exact ⟨e, h1 he, h2⟩
  · rintro ⟨σ, hσ⟩
    exact h.2 s hs ⟨σ, fun e he => hσ e (h1 he)⟩

/-- Theorem 5.2 at the critical time. There is a first time at which the collisions form the cluster `C`
with the set `U` of unbalanced axes, it is the time of a collision in `C`, and the velocity just
before this collision satisfies the sharper bound. -/
theorem semiBaryVel_critical {C : Finset ι} (hC : C.Nonempty) {U : Finset (Fin ν)}
    {τ : Fin ν → ι → ℤˣ} {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) {q v : ℝ → Conf ι ν}
    (h : IsIsolatedCluster M C U τ t₀ t₁ q v) {m₀ : ℝ} (hm₀ : IsLeast (range M.mass) m₀)
    (hform : ClusterFormed M C U q v t₀ t₁) {a : ℝ}
    (ha : ∀ t ∈ Ioc t₀ t₁, ∀ e vm, (∃ ε > 0, ∀ u ∈ Ioo (t - ε) t, v u = vm) →
      M.UCollision q v t e vm → e.i ∈ C → ‖e.relVel vm‖ ≤ a) (hD : 2 ≤ C.card + U.card) :
    ∃ (t : ℝ) (e : M.Symbol) (vm : Conf ι ν),
      IsLeast {t ∈ Icc t₀ t₁ | ClusterFormed M C U q v t₀ t} t ∧ e.i ∈ C ∧ e.j ∈ C ∧
      (∃ ε > 0, ∀ u ∈ Ioo (t - ε) t, v u = vm) ∧ M.UCollision q v t e vm ∧
      ∀ p ∈ C, ‖semiBaryVel M C U τ vm p‖ ≤
        (3 * kConst (√((∑ i, M.mass i) / m₀)) (C.card + U.card - 1) + 1) * a := by
  obtain ⟨p₀, hp₀⟩ := hm₀.1
  have hm : 0 < m₀ := hp₀ ▸ M.mass_pos p₀
  have hmle : ∀ p, m₀ ≤ M.mass p := fun p => hm₀.2 ⟨p, rfl⟩
  have hμ : 1 ≤ √((∑ i, M.mass i) / m₀) := by
    rw [Real.one_le_sqrt, one_le_div hm, ← hp₀]
    exact Finset.single_le_sum (fun i _ => (M.mass_pos i).le) (Finset.mem_univ p₀)
  have inv := controlled (C := C) h.regular hm hmle hμ ha
  have hsigned : ∀ t ≤ t₁, ClusterFormed M C U q v t₀ t →
      IsSignedCluster (M.symbolsOn (Ioc t₀ t) q v) C U τ := fun t ht hf =>
    have h1 : M.symbolsOn (Ioc t₀ t) q v ⊆ M.symbolsOn (Ioc t₀ t₁) q v :=
      symbolsOn_mono (Ioc_subset_Ioc_right ht)
    ⟨hC, fun e he => h.isolated e (h1 he), hf.1, fun s hs e he => h.balanced s hs e (h1 he), hf.2⟩
  have hformed : ∀ {t : ℝ}, IsSignedCluster (M.symbolsOn (Ioc t₀ t) q v) C U τ →
      ClusterFormed M C U q v t₀ t := fun hc => ⟨hc.conn, hc.unbalanced⟩
  have key : ∀ t ∈ Icc t₀ t₁, ClusterFormed M C U q v t₀ t →
      ∃ (t : ℝ) (e : M.Symbol) (vm : Conf ι ν),
        IsLeast {t ∈ Icc t₀ t₁ | ClusterFormed M C U q v t₀ t} t ∧ e.i ∈ C ∧ e.j ∈ C ∧
        (∃ ε > 0, ∀ u ∈ Ioo (t - ε) t, v u = vm) ∧ M.UCollision q v t e vm ∧
        ∀ p ∈ C, ‖semiBaryVel M C U τ vm p‖ ≤
          (3 * kConst (√((∑ i, M.mass i) / m₀)) (C.card + U.card - 1) + 1) * a := by
    refine trajectory_induction h.regular ?_ ?_
    · intro hf
      have hc := hsigned t₀ ht hf
      have h1 : M.symbolsOn (Ioc t₀ t₀) q v = ∅ := by
        rw [Ioc_self]
        refine eq_empty_of_forall_notMem ?_
        rintro e ⟨t, ht, -⟩
        exact notMem_empty t ht
      rw [h1] at hc
      exact absurd (card_lt_two_of_empty hc) (not_lt.2 hD)
    · intro s t hs hst ht' hcst hor ih hf
      by_cases hfs : ClusterFormed M C U q v t₀ s
      · exact ih hfs
      have hc := hsigned t ht' hf
      rcases hor with h1 | ⟨e, he⟩
      · rw [symbolsOn_free hst hcst h1] at hc
        exact absurd (hformed hc) hfs
      · rw [symbolsOn_collision hs hst hcst he] at hc
        have hi : e.i ∈ C := by
          by_contra hi
          exact hfs (hformed (old_cluster hc hi))
        refine ⟨t, e, v s, ⟨⟨⟨hs.trans hst.le, ht'⟩, hf⟩, ?_⟩, hi, (hc.closed e (mem_insert _ _)).1 hi,
          left_of_const hst hcst, he, ?_⟩
        · rintro t' ⟨ht1, hf'⟩
          by_contra hlt
          rw [not_le] at hlt
          rcases le_or_gt t' s with h2 | h2
          · exact hfs (hf'.mono h2)
          · have h3 := hsigned t' ht1.2 hf'
            rw [symbolsOn_free h2 (fun u hu => hcst u ⟨hu.1, hu.2.trans hlt⟩)
              (hcst t' ⟨h2.le, hlt⟩)] at h3
            exact hfs (hformed h3)
        · exact ((inv s ⟨hs, hst.le.trans ht'⟩).new_cluster hm hmle hμ
            (ha t ⟨hs.trans_lt hst, ht'⟩ e (v s) (left_of_const hst hcst) he hi) subset_rfl hc
            hi).resolve_left fun h1 => hfs (hformed h1)
  exact key t₁ ⟨ht, le_rfl⟩ hform

/-- The closed formula for the constants of Theorem 5.2, and their exponential bound. -/
theorem kConst_formula {μ : ℝ} (hμ : 1 ≤ μ) (n : ℕ) :
    kConst μ (n + 1) = μ * (((3 * μ) ^ n - 1) / (3 * μ - 1)) ∧ kConst μ (n + 1) ≤ (3 * μ) ^ n := by
  have h1 : 0 < 3 * μ - 1 := by linarith
  have h2 : ∀ n, kConst μ (n + 1) = μ * (((3 * μ) ^ n - 1) / (3 * μ - 1)) := by
    intro n
    induction n with
    | zero => simp [kConst]
    | succ n ih =>
      have h3 : kConst μ (n + 1 + 1) = μ * (3 * kConst μ (n + 1) + 1) := rfl
      have h4 := h1.ne'
      have h5 : ((3 * μ) ^ (n + 1) - 1) / (3 * μ - 1) = 3 * μ * (((3 * μ) ^ n - 1) / (3 * μ - 1)) + 1 := by
        rw [mul_div_assoc', div_add_one h4]
        congr 1
        rw [pow_succ]
        ring
      rw [h3, ih, h5]
      ring
  refine ⟨h2 n, ?_⟩
  have h4 : 1 ≤ (3 * μ) ^ n := one_le_pow₀ (by linarith)
  rw [h2, mul_div_assoc', div_le_iff₀ h1]
  nlinarith

/-- Corollary 5.3. -/
theorem exists_fast_collision (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {m₀ : ℝ}
    (hm₀ : IsLeast (range M.mass) m₀) {t₀ t₁ : ℝ} (ht : t₀ ≤ t₁) (q v : ℝ → Conf ι ν)
    (hreg : M.IsURegularTrajectoryOn (Icc t₀ t₁) q v)
    (hZ : v t₀ ∈ M.velSpace) (hE : M.kinetic (v t₀) = 1 / 2)
    (hconn : M.SymbolsConnected (M.symbolsOn (Ioc t₀ t₁) q v))
    (hbal : ∀ s ∈ M.box, ¬ M.ParityBalanced (M.symbolsOn (Ioc t₀ t₁) q v) s) :
    ∃ t ∈ Ioc t₀ t₁, ∃ e vm, (∃ ε > 0, ∀ u ∈ Ioo (t - ε) t, v u = vm) ∧ M.UCollision q v t e vm ∧
      (√(∑ i, M.mass i) *
        (3 * kConst (√((∑ i, M.mass i) / m₀)) (Fintype.card ι + M.box.card - 1) + 1))⁻¹
        ≤ ‖e.relVel vm‖ := by
  obtain ⟨p₀, hp₀⟩ := hm₀.1
  set A := ∑ i, M.mass i with hA
  have hApos : 0 < A := Finset.sum_pos (fun i _ => M.mass_pos i) ⟨p₀, Finset.mem_univ _⟩
  set κ := 3 * kConst (√(A / m₀)) (Fintype.card ι + M.box.card - 1) + 1 with hκ
  have hκpos : 0 < κ := by
    have := kConst_nonneg (Real.sqrt_nonneg (A / m₀)) (Fintype.card ι + M.box.card - 1)
    linarith
  have hsA : 0 < √A := Real.sqrt_pos.2 hApos
  by_contra hcon
  push Not at hcon
  -- the relative speeds stay below one number that is smaller than the bound
  have hmax : ∀ t ∈ Icc t₀ t₁, ∃ a < (√A * κ)⁻¹, ∀ u ∈ Ioc t₀ t, ∀ e vm,
      (∃ ε > 0, ∀ x ∈ Ioo (u - ε) u, v x = vm) → M.UCollision q v u e vm →
      ‖e.relVel vm‖ ≤ a := by
    refine trajectory_induction hreg ?_ ?_
    · exact ⟨(√A * κ)⁻¹ - 1, by linarith, fun u hu => absurd (hu.1.trans_le hu.2) (lt_irrefl _)⟩
    · rintro s t hs hst ht' hcst hor ⟨a, ha, ih⟩
      rcases hor with h1 | ⟨e, he⟩
      · refine ⟨a, ha, fun u hu e vm hl h => ?_⟩
        rcases le_or_gt u s with h2 | h2
        · exact ih u ⟨hu.1, h2⟩ e vm hl h
        · obtain ⟨rfl, rfl⟩ := collision_step hcst ⟨h2, hu.2⟩ hl h
          exact absurd h1 (collision_ne h)
      · refine ⟨max a ‖e.relVel (v s)‖, max_lt ha (hcon t ⟨hs.trans_lt hst, ht'⟩ e (v s)
          (left_of_const hst hcst) he), fun u hu e' vm hl h => ?_⟩
        rcases le_or_gt u s with h2 | h2
        · exact (ih u ⟨hu.1, h2⟩ e' vm hl h).trans (le_max_left _ _)
        · obtain ⟨rfl, rfl⟩ := collision_step hcst ⟨h2, hu.2⟩ hl h
          rw [collision_unique h he]
          exact le_max_right _ _
  obtain ⟨a, ha, hmax⟩ := hmax t₁ ⟨ht, le_rfl⟩
  have hne : (Finset.univ : Finset ι).Nonempty := ⟨p₀, Finset.mem_univ _⟩
  have h : IsIsolatedCluster M Finset.univ M.box (fun _ _ => 1) t₀ t₁ q v :=
    ⟨hreg, fun e _ => by simp, subset_rfl, fun s hs e _ _ => by rw [e.parity s hs]; rfl,
      fun _ _ _ => rfl⟩
  have hD : 2 ≤ (Finset.univ : Finset ι).card + M.box.card := by
    rw [Finset.card_univ]; omega
  obtain ⟨t, htI, hb⟩ := (semiBaryVel_le hne ht h hm₀ (fun a _ b _ => hconn a b)
    (fun s hs ⟨σ, hσ⟩ => hbal s hs ⟨σ, fun e he => hσ e he (Finset.mem_univ _)⟩)
    fun t ht e vm hl h _ => hmax t ht e vm hl h).2 hD
  rw [Finset.card_univ] at hb
  have hE0 : ∑ p, M.mass p * ‖semiBaryVel M Finset.univ M.box (fun _ _ => 1) (v t) p‖ ^ 2 = 1 := by
    rw [(semiBary_conservation hne h).2.2.1 t htI, semiEnergy_eq hne]
    have h1 : ∀ s ∈ M.boxᶜ, baryVel M Finset.univ (fun _ _ => 1) (v t₀) s ^ 2 = 0 := by
      intro s hs
      have h2 : ∑ i, M.mass i * v t₀ i s = 0 := hZ s (Finset.mem_compl.1 hs)
      simp [baryVel, h2]
    rw [Finset.sum_eq_zero h1, mul_zero, sub_zero]
    unfold Model.kinetic Model.massInner at hE
    simp only [real_inner_self_eq_norm_sq] at hE
    linarith
  set Λ := κ * a with hΛ
  have hb' : ∀ p, ‖semiBaryVel M Finset.univ M.box (fun _ _ => 1) (v t) p‖ ≤ Λ :=
    fun p => hb p (Finset.mem_univ p)
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hb' p₀)
  have h1 : √A * Λ < 1 := by
    have h2 := mul_lt_mul_of_pos_left ha (mul_pos hsA hκpos)
    rw [mul_inv_cancel₀ (mul_pos hsA hκpos).ne'] at h2
    rw [hΛ, ← mul_assoc]; exact h2
  have h2 : A * Λ ^ 2 < 1 := by
    have h3 : (√A * Λ) ^ 2 < 1 := pow_lt_one₀ (by positivity) h1 two_ne_zero
    rwa [mul_pow, Real.sq_sqrt hApos.le] at h3
  have h3 : ∑ p, M.mass p * ‖semiBaryVel M Finset.univ M.box (fun _ _ => 1) (v t) p‖ ^ 2 ≤
      A * Λ ^ 2 := by
    rw [hA, Finset.sum_mul]
    exact Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (norm_nonneg _) (hb' p) 2) (M.mass_pos p).le
  linarith

end HardBallsBox
