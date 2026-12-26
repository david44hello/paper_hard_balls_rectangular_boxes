-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.FreeFactor
public import HardBallsBox.Proofs.WithinBase
public import HardBallsBox.Proofs.AvoidPoints
public import HardBallsBox.Proofs.TailKinds
public import HardBallsBox.Proofs.Stable
public import HardBallsBox.Proofs.PhaseNull

/-!
# Orbits that split into two clusters

An orbit whose collisions take place only inside a set `V` of balls and inside its complement is a
pair of independent orbits of the two smaller systems. The balls of one cluster avoid the balls of the
other one at all times. For a fixed orbit of the second cluster, a ball of the first cluster avoids
given points at given times, hence the states of the first cluster form a thin set outside a fixed null
set, and a null set. The same holds with the clusters exchanged. The conormal of a hypersurface with a
negative quadratic form has a negative part in one of the two clusters, so the theorem on independent
factors applies.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Clus

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The representing vectors of a linear form -/

/-- The mass inner product with a unit coordinate vector. -/
theorem clus_massInner_single (z : Conf ι ν) (i : ι) (s : Fin ν) :
    M.massInner z (Pi.single i (EuclideanSpace.single s (1 : ℝ))) = M.mass i * z i s := by
  unfold massInner
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, EuclideanSpace.inner_single_right]
    simp
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, inner_zero_right, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i) h

/-- A configuration is the sum of its coordinates times the unit coordinate vectors. -/
theorem clus_sum_single (p : Conf ι ν) :
    p = ∑ i, ∑ s, p i s • (Pi.single i (EuclideanSpace.single s (1 : ℝ)) : Conf ι ν) := by
  ext l t
  rw [Finset.sum_apply, Finset.sum_eq_single l]
  · rw [Finset.sum_apply]
    simp [Finset.sum_apply, Pi.single_apply]
  · intro b _ hb
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [Pi.smul_apply, Pi.single_eq_of_ne hb.symm, smul_zero]
  · intro h
    exact absurd (Finset.mem_univ l) h

variable (M) in
/-- The vector that represents a linear form on the configurations in the mass inner product. -/
@[expose] noncomputable def clusVec (L : Conf ι ν →L[ℝ] ℝ) : Conf ι ν := fun i =>
  WithLp.toLp 2 fun s => (M.mass i)⁻¹ * L (Pi.single i (EuclideanSpace.single s (1 : ℝ)))

theorem clus_massInner_clusVec (L : Conf ι ν →L[ℝ] ℝ) (p : Conf ι ν) :
    M.massInner (clusVec M L) p = L p := by
  conv_rhs => rw [clus_sum_single p]
  rw [map_sum]
  unfold massInner
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hm := (M.mass_pos i).ne'
  rw [map_smul]
  simp only [clusVec, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  field_simp

theorem clus_clusVec_unique {L : Conf ι ν →L[ℝ] ℝ} {z : Conf ι ν}
    (h : ∀ p, L p = M.massInner z p) : clusVec M L = z := by
  ext i s
  have hm := (M.mass_pos i).ne'
  change (M.mass i)⁻¹ * L (Pi.single i (EuclideanSpace.single s (1 : ℝ))) = z i s
  rw [h, clus_massInner_single]
  field_simp

theorem clus_continuous_clusVec : Continuous (clusVec M (ι := ι) (ν := ν)) := by
  refine continuous_pi fun i => ?_
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
  exact continuous_const.mul (ContinuousLinearMap.apply ℝ ℝ _).continuous

theorem clus_negForm_iff (L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ) :
    M.NegForm L ↔ M.massInner (clusVec M (L.comp (ContinuousLinearMap.inl ℝ _ _)))
      (clusVec M (L.comp (ContinuousLinearMap.inr ℝ _ _))) < 0 := by
  constructor
  · rintro ⟨z, w, h, hL⟩
    have h1 : clusVec M (L.comp (ContinuousLinearMap.inl ℝ _ _)) = z :=
      clus_clusVec_unique fun p => by
        have := hL (p, 0)
        simpa [massInner] using this
    have h2 : clusVec M (L.comp (ContinuousLinearMap.inr ℝ _ _)) = w :=
      clus_clusVec_unique fun p => by
        have := hL (0, p)
        simpa [massInner] using this
    rwa [h1, h2]
  · intro h
    refine ⟨_, _, h, fun ξ => ?_⟩
    rw [clus_massInner_clusVec, clus_massInner_clusVec, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.comp_apply, ← map_add]
    simp

/-- The linear forms with a negative quadratic form form an open set. -/
theorem clus_isOpen_negForm :
    IsOpen {L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ | M.NegForm L} := by
  simp only [clus_negForm_iff]
  refine isOpen_lt ?_ continuous_const
  have h1 : Continuous fun L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ =>
      clusVec M (L.comp (ContinuousLinearMap.inl ℝ (Conf ι ν) (Conf ι ν))) :=
    clus_continuous_clusVec.comp (continuous_id.clm_comp continuous_const)
  have h2 : Continuous fun L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ =>
      clusVec M (L.comp (ContinuousLinearMap.inr ℝ (Conf ι ν) (Conf ι ν))) :=
    clus_continuous_clusVec.comp (continuous_id.clm_comp continuous_const)
  unfold massInner
  exact continuous_finsetSum _ fun i _ => continuous_const.mul
    (((continuous_apply i).comp h1).inner ((continuous_apply i).comp h2))

theorem clus_not_negForm_zero : ¬ M.NegForm (0 : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ) := by
  rw [clus_negForm_iff]
  have h : clusVec M (0 : Conf ι ν →L[ℝ] ℝ) = 0 :=
    clus_clusVec_unique fun p => by simp [massInner]
  rw [ContinuousLinearMap.zero_comp, h]
  simp [massInner]

/-! ### Strict configurations -/

theorem clus_strict_urel {q : Conf ι ν} (h : M.UStrict q) {i j : ι} (hij : i ≠ j)
    {ε : Fin ν → ℤˣ} (hε : M.IsParity ε) (n : Fin ν → ℤ) :
    2 * M.radius < ‖M.urel q i j ε n‖ := by
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · have := h ⟨⟨i, j, ε, hij, hε⟩, n, hlt⟩
    rwa [Contact.rel_eq_urel] at this
  · have := h ⟨⟨j, i, ε, hij.symm, hε⟩, fun s => -((ε s : ℤ) * n s), hlt⟩
    rw [Contact.rel_eq_urel] at this
    rwa [← norm_urel_exchange]

/-- A strict configuration remains strict in the smaller system, when its balls are placed, in any
order, at different balls of the configuration. -/
theorem clus_strict_comp {V : Finset ι} {q : Conf ι ν} (h : M.UStrict q) {f : V → ι}
    (hf : Function.Injective f) :
    (M.sub V ∅ (Finset.empty_subset _)).UStrict fun l => q (f l) := by
  intro c
  have hε : M.IsParity c.e.ε := fun s hs =>
    c.e.parity s fun h1 => hs (Finset.sdiff_subset h1)
  have h1 := clus_strict_urel h (hf.ne c.e.ne) hε c.n
  have h2 : c.rel (fun l => q (f l)) = M.urel q (f c.e.i) (f c.e.j) c.e.ε c.n := by
    rw [Contact.rel_eq_urel]
    ext s
    change q (f c.e.i) s - ((c.e.ε s : ℤ) : ℝ) * q (f c.e.j) s -
        c.n s * (M.sub V ∅ (Finset.empty_subset _)).period s =
      q (f c.e.i) s - ((c.e.ε s : ℤ) : ℝ) * q (f c.e.j) s - c.n s * M.period s
    rw [Kind.kind_period_sub]
  rw [h2]
  exact h1

/-- The ball `i` of the cluster can be put at the place of a ball outside the cluster. -/
theorem clus_strict_swap {V : Finset ι} {q : Conf ι ν} (h : M.UStrict q) (i : V) {j : ι}
    (hj : j ∉ V) :
    ∃ p, (M.sub V ∅ (Finset.empty_subset _)).UStrict p ∧ p i = q j := by
  have hf : Function.Injective fun l : V => if l = i then j else (l : ι) := by
    intro a b hab
    simp only at hab
    split_ifs at hab with h1 h2 h2
    · rw [h1, h2]
    · exact absurd (hab ▸ b.2) hj
    · exact absurd (hab ▸ a.2) hj
    · exact Subtype.ext hab
  exact ⟨_, clus_strict_comp h hf, by simp⟩

/-! ### The orbits of the clusters -/

/-- The balls of a cluster without collisions with the other balls follow a regular trajectory of the
smaller system. -/
theorem clus_trajectory {I : Set ℝ} {q v : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn I q v)
    {V : Finset ι} (hV : M.symbolsOn I q v ⊆ M.clusterSymbols V) :
    (M.sub V ∅ (Finset.empty_subset _)).IsURegularTrajectoryOn I
      (fun t i => q t i) (fun t i => v t i) := by
  set E := Kind.embedSub (M := M) V ∅ (Finset.empty_subset _) (fun _ _ => 1) fun _ _ _ => rfl
    with hE
  have hmap : ∀ p : Conf ι ν, E.map p = fun i : V => p i := by
    intro p
    ext k s
    rw [E.map_apply]
    simp [hE, Kind.embedSub]
  have h1 := E.trajectory h fun c hc => ?_
  · simpa only [hmap] using h1
  have h0 : c.e.i ∈ V ↔ c.e.j ∈ V := hV hc
  by_cases hi : c.e.i ∈ V
  · left
    refine E.exists_contact c (k := ⟨c.e.i, hi⟩) (l := ⟨c.e.j, h0.1 hi⟩) rfl rfl
      fun s hs => ?_
    have h2 : s ∉ M.box := fun h3 => hs (Finset.mem_sdiff.2 ⟨h3, Finset.notMem_empty s⟩)
    change 1 * c.e.ε s * 1 = 1
    rw [c.e.parity s h2, one_mul, one_mul]
  · right
    intro k
    exact ⟨fun h2 => hi (h2 ▸ k.2), fun h2 => hi (h0.2 (h2 ▸ k.2))⟩

/-- An interior state has no collision at the time zero. -/
theorem clus_symbols {q v : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.UStrict (q 0)) {P : Set M.Symbol} (hP : M.symbolsOn (Ioi 0) q v ⊆ P) :
    M.symbolsOn (Ici 0) q v ⊆ P := by
  intro e he
  obtain ⟨τ, hτ, c, hc, hr⟩ := (mem_symbolsOn_iff h subset_rfl e).1 he
  rcases (mem_Ici.1 hτ).eq_or_lt with h1 | h1
  · subst h1
    exact absurd hr (h0 c).ne'
  · exact hP ((mem_symbolsOn_iff h Ioi_subset_Ici_self e).2 ⟨τ, h1, c, hc, hr⟩)

/-- The state of the balls in `V`. -/
@[expose] def clusRes (V : Finset ι) (x : Conf ι ν × Conf ι ν) : Conf V ν × Conf V ν :=
  (fun i => x.1 i, fun i => x.2 i)

theorem clus_orbit {V : Finset ι} {q v : ℝ → Conf ι ν} {x : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x.1) (h : M.OrbitOf (Ici 0) q v x)
    (hP : M.symbolsOn (Ioi 0) q v ⊆ M.clusterSymbols V) :
    (M.sub V ∅ (Finset.empty_subset _)).OrbitOf (Ici 0) (fun t i => q t i) (fun t i => v t i)
      (clusRes V x) := by
  obtain ⟨h1, rfl⟩ := h
  exact ⟨clus_trajectory h1 (clus_symbols h1 hx hP), rfl⟩

/-- The regular forward orbit of a state is unique. -/
theorem clus_orbit_unique {q v q' v' : ℝ → Conf ι ν} {x : Conf ι ν × Conf ι ν}
    (h : M.OrbitOf (Ici 0) q v x) (h' : M.OrbitOf (Ici 0) q' v' x) {u : ℝ} (hu : 0 ≤ u) :
    q u = q' u := by
  have h0 : (q 0, v 0) = (q' 0, v' 0) := h.2.trans h'.2.symm
  exact (stab_regular_unique (T := u) (fun τ hτ => (regularOn_iff _ _ _).1 h.1 τ hτ.1)
    (fun τ hτ => (regularOn_iff _ _ _).1 h'.1 τ hτ.1) (congrArg Prod.fst h0)
    (congrArg Prod.snd h0) u ⟨hu, le_rfl⟩).1

/-- Arbitrarily near a position on a regular forward orbit there is a strict position. -/
theorem clus_strict_near {q v : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn (Ici 0) q v) {u : ℝ}
    (hu : 0 ≤ u) {δ : ℝ} (hδ : 0 < δ) (j : ι) : ∃ p, M.UStrict p ∧ ‖p j - q u j‖ ≤ δ := by
  obtain ⟨vm, ε, hε, -, h1, -⟩ := (regularOn_iff _ _ _).1 h u hu
  obtain ⟨ε', hε', h2⟩ := stab_free_right h hu
  set η := min (min (ε / 2) (ε' / 2)) (δ / (‖v u j‖ + 1)) with hη
  have hpos : 0 < ‖v u j‖ + 1 := by positivity
  have hη0 : 0 < η := lt_min (lt_min (half_pos hε) (half_pos hε')) (div_pos hδ hpos)
  have h3 : η < ε := ((min_le_left _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hε)
  have h4 : η < ε' := ((min_le_left _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hε')
  have h5 : η * (‖v u j‖ + 1) ≤ δ := (le_div_iff₀ hpos).1 (min_le_right _ _)
  refine ⟨q (u + η), (h2 (u + η) ⟨by linarith, by linarith⟩).stab_strict h (by linarith), ?_⟩
  rw [(h1 (u + η) ⟨by linarith, by linarith⟩).2]
  have h6 : (q u + (u + η - u) • v u) j - q u j = η • v u j := by
    rw [Pi.add_apply, Pi.smul_apply, add_sub_cancel_left, add_sub_cancel_left]
  rw [h6, norm_smul, Real.norm_of_nonneg hη0.le]
  nlinarith [norm_nonneg (v u j)]

/-! ### The slices -/

theorem clus_symbols_compl {V V' : Finset ι} (hc : ∀ l, l ∈ V' ↔ l ∉ V) :
    M.clusterSymbols V' = M.clusterSymbols V := by
  ext e
  change (e.i ∈ V' ↔ e.j ∈ V') ↔ (e.i ∈ V ↔ e.j ∈ V)
  rw [hc, hc, not_iff_not]

/-- For every state of the second cluster, the states of the first cluster that avoid it at all times form
a null set, and a thin set outside a null set that does not depend on the second cluster. -/
theorem clus_slice (hν : 2 ≤ ν) (hin : SemialgebraicGraphs) (hs : M.SmallerSettled)
    {V V' : Finset ι} (hV : V.Nonempty) (hV' : V'.Nonempty) (hc : ∀ l, l ∈ V' ↔ l ∉ V) :
    ∃ N : Set (Conf V ν × Conf V ν),
      (Measure.addHaar : Measure (Conf V ν × Conf V ν)) N = 0 ∧
      ∀ y : Conf V' ν × Conf V' ν,
        (M.sub V ∅ (Finset.empty_subset _)).Thin
          ({x₁ | ∃ x ∈ M.Within (M.clusterSymbols V), clusRes V x = x₁ ∧ clusRes V' x = y} \ N) ∧
        (Measure.addHaar : Measure (Conf V ν × Conf V ν))
          {x₁ | ∃ x ∈ M.Within (M.clusterSymbols V), clusRes V x = x₁ ∧ clusRes V' x = y} = 0 := by
  obtain ⟨i, hi⟩ := hV
  obtain ⟨j, hj⟩ := hV'
  have hjV : j ∉ V := (hc j).1 hj
  have : Nonempty V := ⟨⟨i, hi⟩⟩
  have hM : (M.sub V ∅ (Finset.empty_subset _)).Settled ∧ 2 ≤ Fintype.card V ∨
      Fintype.card V = 1 := by
    rw [Fintype.card_coe]
    rcases Nat.lt_or_ge V.card 2 with h | h
    · right
      have := Finset.card_pos.2 ⟨i, hi⟩
      omega
    · exact Or.inl ⟨hs V ∅ (Finset.empty_subset _) h
        (Or.inl fun h1 => hjV (h1 ▸ Finset.mem_univ j)), h⟩
  obtain ⟨N, hN, h⟩ := avoid_points (M := M.sub V ∅ (Finset.empty_subset _)) hν hin hM
  refine ⟨N, hN, fun y => ?_⟩
  set B : Set (Conf V ν × Conf V ν) :=
    {x₁ | ∃ x ∈ M.Within (M.clusterSymbols V), clusRes V x = x₁ ∧ clusRes V' x = y} with hB
  rcases B.eq_empty_or_nonempty with h0 | ⟨_, x₀, ⟨hx₀, q₀, v₀, hq₀, hP₀⟩, -, hy₀⟩
  · rw [h0]
    refine ⟨fun W φ _ _ _ _ => ?_, measure_empty⟩
    simp
  have hO₀ := clus_orbit (V := V') hx₀ hq₀ (by rwa [clus_symbols_compl hc])
  rw [hy₀] at hO₀
  refine h ⟨i, hi⟩ (fun k => (k : ℝ)) (fun k => q₀ k j) tendsto_natCast_atTop_atTop
    (fun k => ?_) B ?_
  · obtain ⟨p, hp, hpj⟩ := clus_strict_near hq₀.1 (Nat.cast_nonneg k) (half_pos M.radius_pos) j
    obtain ⟨p', hp', hpi⟩ := clus_strict_swap hp ⟨i, hi⟩ hjV
    exact ⟨p', hp', by rw [hpi]; exact hpj⟩
  · rintro _ ⟨x, ⟨hx, q, v, hq, hP⟩, rfl, hy⟩
    refine ⟨clus_strict_comp hx Subtype.val_injective, _, _, clus_orbit hx hq hP,
      fun k hk n => ?_⟩
    have hO := clus_orbit (V := V') hx hq (by rwa [clus_symbols_compl hc])
    rw [hy] at hO
    have h1 : q k j = q₀ k j := congrFun (clus_orbit_unique hO hO₀ hk) ⟨j, hj⟩
    have hij : i ≠ j := fun h2 => hjV (h2 ▸ hi)
    have h2 := (hq.1 (k : ℝ) hk).1 i j hij 1 (fun _ _ => rfl) n
    have h3 : M.urel (q k) i j 1 n =
        q k i - q₀ k j - (M.sub V ∅ (Finset.empty_subset _)).shiftVec n := by
      rw [← h1]
      ext s
      change q k i s - (((1 : ℤˣ) : ℤ) : ℝ) * q k j s - n s * M.period s =
        q k i s - q k j s - n s * (M.sub V ∅ (Finset.empty_subset _)).period s
      rw [Kind.kind_period_sub]
      simp
    rw [h3] at h2
    exact (by linarith [M.radius_pos] : M.radius ≤ 2 * M.radius).trans h2

/-! ### The decomposition of the states -/

/-- The states are the pairs of a state of the balls in `V` and a state of the other balls. -/
@[expose] noncomputable def clusLin (ν : ℕ) (V : Finset ι) : (Conf ι ν × Conf ι ν) ≃ₗ[ℝ]
    (Conf V ν × Conf V ν) × (Conf (Vᶜ : Finset ι) ν × Conf (Vᶜ : Finset ι) ν) where
  toFun x := (clusRes V x, clusRes Vᶜ x)
  invFun y := (fun i => if h : i ∈ V then y.1.1 ⟨i, h⟩ else y.2.1 ⟨i, Finset.mem_compl.2 h⟩,
    fun i => if h : i ∈ V then y.1.2 ⟨i, h⟩ else y.2.2 ⟨i, Finset.mem_compl.2 h⟩)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv x := by
    refine Prod.ext (funext fun i => ?_) (funext fun i => ?_) <;>
      by_cases h : i ∈ V <;> simp [h, clusRes]
  right_inv y := by
    refine Prod.ext (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
      (Prod.ext (funext fun i => ?_) (funext fun i => ?_))
    · simp [clusRes]
    · simp [clusRes]
    · have h := Finset.mem_compl.1 i.2
      simp [clusRes, h]
    · have h := Finset.mem_compl.1 i.2
      simp [clusRes, h]

theorem clus_massInner_split (V : Finset ι) (z w : Conf ι ν) :
    M.massInner z w =
      (M.sub V ∅ (Finset.empty_subset _)).massInner (fun i => z i) (fun i => w i) +
      (M.sub Vᶜ ∅ (Finset.empty_subset _)).massInner (fun i => z i) (fun i => w i) := by
  have h1 := Finset.sum_coe_sort V fun i => M.mass i * inner ℝ (z i) (w i)
  have h2 := Finset.sum_coe_sort Vᶜ fun i => M.mass i * inner ℝ (z i) (w i)
  have h3 := Finset.sum_add_sum_compl V fun i => M.mass i * inner ℝ (z i) (w i)
  rw [← h1, ← h2] at h3
  exact h3.symm

/-- A negative form on the states has a negative part in one of the two clusters. -/
theorem clus_negForm_split {V : Finset ι} {L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ} (h : M.NegForm L)
    {L₁ : (Conf V ν × Conf V ν) →L[ℝ] ℝ}
    {L₂ : (Conf (Vᶜ : Finset ι) ν × Conf (Vᶜ : Finset ι) ν) →L[ℝ] ℝ}
    (h₁ : ∀ y, L₁ y = L ((clusLin ν V).symm (y, 0)))
    (h₂ : ∀ y, L₂ y = L ((clusLin ν V).symm (0, y))) :
    (M.sub V ∅ (Finset.empty_subset _)).NegForm L₁ ∨
      (M.sub Vᶜ ∅ (Finset.empty_subset _)).NegForm L₂ := by
  obtain ⟨z, w, hzw, hL⟩ := h
  have hz : ∀ (U : Finset ι) (u : Conf ι ν),
      (M.sub U ∅ (Finset.empty_subset _)).massInner (fun i => u i) 0 = 0 := by
    intro U u
    simp [massInner]
  rw [clus_massInner_split V] at hzw
  rcases lt_or_ge ((M.sub V ∅ (Finset.empty_subset _)).massInner (fun i => z i) (fun i => w i)) 0
    with h3 | h3
  · refine Or.inl ⟨_, _, h3, fun y => ?_⟩
    have h4 := (clusLin ν V).apply_symm_apply (y, 0)
    set ξ := (clusLin ν V).symm (y, 0) with hξ
    have h5 : clusRes V ξ = y := congrArg Prod.fst h4
    have h6 : clusRes Vᶜ ξ = 0 := congrArg Prod.snd h4
    rw [h₁, ← hξ, hL, clus_massInner_split V z, clus_massInner_split V w]
    have h7 : (fun i : (Vᶜ : Finset ι) => ξ.1 i) = 0 := congrArg Prod.fst h6
    have h8 : (fun i : (Vᶜ : Finset ι) => ξ.2 i) = 0 := congrArg Prod.snd h6
    rw [h7, h8, hz, hz, add_zero, add_zero, ← h5]
    rfl
  · refine Or.inr ⟨_, _, by linarith, fun y => ?_⟩
    have h4 := (clusLin ν V).apply_symm_apply (0, y)
    set ξ := (clusLin ν V).symm (0, y) with hξ
    have h5 : clusRes V ξ = 0 := congrArg Prod.fst h4
    have h6 : clusRes Vᶜ ξ = y := congrArg Prod.snd h4
    rw [h₂, ← hξ, hL, clus_massInner_split V z, clus_massInner_split V w]
    have h7 : (fun i : V => ξ.1 i) = 0 := congrArg Prod.fst h5
    have h8 : (fun i : V => ξ.2 i) = 0 := congrArg Prod.snd h5
    rw [h7, h8, hz, hz, zero_add, zero_add, ← h6]
    rfl

/-- A thin set is null on every hypersurface with negative conormals, also when the hypersurface is not
contained in the interior states, provided that the set consists of interior states. -/
theorem clus_thin_null {B : Set (Conf ι ν × Conf ι ν)} (hB : M.Thin B)
    (hB' : ∀ x ∈ B, M.UStrict x.1) (hopen : IsOpen {x : Conf ι ν × Conf ι ν | M.UStrict x.1})
    {W : Set (Conf ι ν × Conf ι ν)} {φ : Conf ι ν × Conf ι ν → ℝ} (hW : IsOpen W)
    (hφ : AnalyticOnNhd ℝ φ W) (hn : ∀ x ∈ W, φ x = 0 → M.NegForm (fderiv ℝ φ x)) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1] {x ∈ W | φ x = 0 ∧ x ∈ B} = 0 := by
  refine measure_mono_null ?_ (hB (W ∩ {x | M.UStrict x.1}) φ (hW.inter hopen) (fun x hx => hx.2)
    (hφ.mono inter_subset_left) fun x hx => hn x hx.1)
  exact fun x hx => ⟨⟨hx.1, hB' x hx.2.2⟩, hx.2⟩

/-- The interior states form an open set. -/
theorem clus_isOpen_strict : IsOpen {x : Conf ι ν × Conf ι ν | M.UStrict x.1} :=
  (Brid.isOpen_uStrict M).preimage continuous_fst

/-- The preimage of a measurable set under a linear isomorphism is measurable. -/
theorem clus_measurable {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] (e : (E₁ × E₂) ≃L[ℝ] E) {A : Set E}
    (hA : MeasurableSet A) : MeasurableSet (e ⁻¹' A) := by
  have : ProperSpace E₁ := FiniteDimensional.proper_real E₁
  exact hA.preimage e.continuous.measurable

/-- A set is null in a given dimension when its preimage under a linear isomorphism is null. -/
theorem clus_null_of_preimage {E E₁ E₂ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [FiniteDimensional ℝ E₁] [MeasurableSpace E₁] [BorelSpace E₁] [NormedAddCommGroup E₂]
    [NormedSpace ℝ E₂] [MeasurableSpace E₂] [BorelSpace E₂] (e : (E₁ × E₂) ≃L[ℝ] E) {S : Set E}
    {d : ℝ} (hd : 0 ≤ d) (h : μH[d] (e ⁻¹' S) = 0) : μH[d] S = 0 := by
  have : ProperSpace E₁ := FiniteDimensional.proper_real E₁
  have h1 := (ContinuousLinearMap.lipschitzWith e.toContinuousLinearMap).hausdorffMeasure_image_le
    hd (e ⁻¹' S)
  rw [h, mul_zero] at h1
  refine measure_mono_null ?_ (le_antisymm h1 zero_le)
  exact fun x hx => ⟨e.symm x, by simpa using hx, e.apply_symm_apply x⟩

/-! ### The result -/

/-- The orbits that split into two clusters without mutual collisions form a thin set. -/
theorem thin_cluster (hν : 2 ≤ ν) (hin : SemialgebraicGraphs) (hs : M.SmallerSettled)
    {V : Finset ι} (hV : V.Nonempty) (hV' : Vᶜ.Nonempty) :
    M.Thin (M.Within (M.clusterSymbols V)) := by
  intro W φ hW hWs hφ hneg
  obtain ⟨N₁, hN₁, h₁⟩ := clus_slice hν hin hs hV hV' fun l => Finset.mem_compl
  obtain ⟨N₂, hN₂, h₂⟩ := clus_slice hν hin hs hV' hV fun l => by
    rw [Finset.mem_compl, not_not]
  rw [clus_symbols_compl fun l => Finset.mem_compl] at h₂
  set e := (clusLin ν V).toContinuousLinearEquiv with he
  set A := M.Within (M.clusterSymbols V) with hA
  have hstrict : ∀ (U : Finset ι) (x : Conf ι ν × Conf ι ν), x ∈ A →
      (M.sub U ∅ (Finset.empty_subset _)).UStrict (clusRes U x).1 := fun U x hx =>
    clus_strict_comp hx.1 Subtype.val_injective
  have hfst : ∀ z, clusRes V (e.symm z) = z.1 := fun z =>
    congrArg Prod.fst ((clusLin ν V).apply_symm_apply z)
  have hsnd : ∀ z, clusRes Vᶜ (e.symm z) = z.2 := fun z =>
    congrArg Prod.snd ((clusLin ν V).apply_symm_apply z)
  have hmain := null_of_factors (Measure.addHaar : Measure (Conf V ν × Conf V ν))
    (Measure.addHaar : Measure (Conf (Vᶜ : Finset ι) ν × Conf (Vᶜ : Finset ι) ν)) hN₁ hN₂
    (P₁ := {L | (M.sub V ∅ (Finset.empty_subset _)).NegForm L}) clus_isOpen_negForm
    clus_not_negForm_zero
    (P₂ := {L | (M.sub Vᶜ ∅ (Finset.empty_subset _)).NegForm L}) clus_isOpen_negForm
    clus_not_negForm_zero (W := e.symm ⁻¹' W) (hW.preimage e.symm.continuous) (φ := φ ∘ e.symm)
    (hφ.comp (e.symm.analyticOnNhd _) fun x hx => hx) ?_
    (A := e.symm ⁻¹' A) (clus_measurable e.symm (measurableSet_within _))
    ?_ ?_ ?_ ?_
  · have hfin : (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) = Module.finrank ℝ
        ((Conf V ν × Conf V ν) × (Conf (Vᶜ : Finset ι) ν × Conf (Vᶜ : Finset ι) ν)) := by
      rw [e.toLinearEquiv.finrank_eq]
    have hd : (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
      obtain ⟨i, -⟩ := hV
      have : Nonempty ι := ⟨i⟩
      have : Nonempty (Fin ν) := ⟨⟨0, by omega⟩⟩
      have h1 : 0 < Module.finrank ℝ (Conf ι ν × Conf ι ν) := Module.finrank_pos
      have h2 : (1 : ℝ) ≤ Module.finrank ℝ (Conf ι ν × Conf ι ν) := by exact_mod_cast h1
      linarith
    rw [← hfin] at hmain
    exact clus_null_of_preimage e.symm hd hmain
  · intro z hz hz0
    have h1 := hneg _ hz hz0
    refine clus_negForm_split h1 (fun y => ?_) (fun y => ?_) <;>
    · rw [e.symm.comp_right_fderiv]
      rfl
  · refine Eventually.of_forall fun y W₁ φ₁ hW₁ hφ₁ hn => ?_
    refine measure_mono_null ?_ (clus_thin_null (h₁ y).1 ?_ clus_isOpen_strict hW₁ hφ₁ hn)
    · rintro x ⟨hx, hx0, hxN, hxA⟩
      exact ⟨hx, hx0, ⟨_, hxA, hfst _, hsnd _⟩, hxN⟩
    · rintro _ ⟨⟨x, hx, rfl, -⟩, -⟩
      exact hstrict V x hx
  · intro W₁ φ₁ _ _ _
    refine measure_mono_null ?_ measure_empty
    rintro x ⟨-, -, hx⟩
    refine hx (measure_mono_null ?_ (h₂ x).2)
    exact fun y hy => ⟨_, hy, hsnd _, hfst _⟩
  · refine Eventually.of_forall fun x W₂ φ₂ hW₂ hφ₂ hn => ?_
    refine measure_mono_null ?_ (clus_thin_null (h₂ x).1 ?_ clus_isOpen_strict hW₂ hφ₂ hn)
    · rintro y ⟨hy, hy0, hyN, hyA⟩
      exact ⟨hy, hy0, ⟨_, hyA, hsnd _, hfst _⟩, hyN⟩
    · rintro _ ⟨⟨x, hx, rfl, -⟩, -⟩
      exact hstrict Vᶜ x hx
  · intro W₂ φ₂ _ _ _
    refine measure_mono_null ?_ measure_empty
    rintro y ⟨-, -, hy⟩
    refine hy (measure_mono_null ?_ (h₁ y).2)
    exact fun x hx => ⟨_, hx, hfst _, hsnd _⟩

end Clus

alias thin_cluster := Clus.thin_cluster

end Model

end HardBallsBox
