-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.DistBase
public import HardBallsBox.Proofs.FreeInterval
public import HardBallsBox.Proofs.WallReturn
public import HardBallsBox.Proofs.Components
public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.FlowMeasure
public import HardBallsBox.Proofs.PhaseCompare

/-!
# Grazing hits are rare

The states with a hit of normal speed at most `ε` during a time interval of length `h` have a measure
of at most a multiple of `ε²`. The time interval is divided into short steps of length `τ`; at the
beginning of the step that contains the hit the relative position lies in a shell of thickness of
order `τ β`, and its product with the relative velocity is at most `β`, where `β = ε + O(τ)`. The
volume of these states is of order `τ β²`, and there are `h / τ` steps. Summation over the dyadic
sizes of the normal speed gives an integrable majorant for the sum of the powers `-3/2`.

The volumes of slabs and shells are bounded by packing: many disjoint copies of the set, moved by
translations or by homotheties, lie in one ball.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Graz

/-! ### Volumes of slabs and shells -/

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- When `n` disjoint sets, each at least as large as `S`, lie in `B`, and `1 ≤ n t`, the measure of
`S` is at most `t` times that of `B`. -/
theorem graz_packing {X : Type*} [MeasurableSpace X] (μ : Measure X) {S B : Set X} {n : ℕ}
    (P : ℕ → Set X) (hm : ∀ k, MeasurableSet (P k)) (hμ : ∀ k, μ S ≤ μ (P k))
    (hd : ∀ j k, j < k → Disjoint (P j) (P k)) (hB : ∀ k < n, P k ⊆ B) {t : ℝ} (ht : 0 < t)
    (hn : 1 ≤ n * t) : μ S ≤ ENNReal.ofReal t * μ B := by
  have h1 : (n : ℝ≥0∞) * μ S ≤ μ B := by
    calc (n : ℝ≥0∞) * μ S = ∑ _k ∈ Finset.range n, μ S := by simp
      _ ≤ ∑ k ∈ Finset.range n, μ (P k) := Finset.sum_le_sum fun k _ => hμ k
      _ = μ (⋃ k ∈ Finset.range n, P k) := by
        refine (measure_biUnion_finset (fun i _ j _ hij => ?_) fun k _ => hm k).symm
        rcases lt_or_gt_of_ne hij with h | h
        · exact hd _ _ h
        · exact (hd _ _ h).symm
      _ ≤ μ B := measure_mono (iUnion₂_subset fun k hk => hB k (Finset.mem_range.1 hk))
  have h2 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal t * n := by
    rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul ht.le, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  calc μ S = 1 * μ S := (one_mul _).symm
    _ ≤ ENNReal.ofReal t * n * μ S := by gcongr
    _ = ENNReal.ofReal t * (n * μ S) := mul_assoc _ _ _
    _ ≤ ENNReal.ofReal t * μ B := by gcongr

/-- The volume of a slab in a ball is at most a multiple of its width, uniformly for the functionals
that take the value `1` at a vector of bounded length. -/
theorem graz_slab (μ : Measure E) [μ.IsAddHaarMeasure] (R K : ℝ) :
    ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ (f : E →ₗ[ℝ] ℝ) (w : E), ‖w‖ ≤ K → f w = 1 → ∀ s > (0 : ℝ),
      μ {x | ‖x‖ < R ∧ |f x| < s} ≤ ENNReal.ofReal s * C := by
  refine ⟨μ (Metric.closedBall 0 (R + 2 * K)), measure_closedBall_lt_top.ne,
    fun f w hw hf s hs => ?_⟩
  have hK : 0 ≤ K := (norm_nonneg w).trans hw
  have hcont : Continuous f := f.continuous_of_finiteDimensional
  set S : Set E := {x | ‖x‖ < R ∧ |f x| < s} with hS
  have hSo : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    (isOpen_lt hcont.abs continuous_const)
  refine graz_packing μ (n := ⌈1 / s⌉₊) (fun k => (fun x => x + -((2 * k * s) • w)) ⁻¹' S)
    (fun k => (hSo.preimage (continuous_id.add continuous_const)).measurableSet)
    (fun k => (measure_preimage_add_right μ _ _).ge) ?_ ?_ hs ?_
  · intro j k hjk
    rw [Set.disjoint_left]
    rintro x ⟨-, h1⟩ ⟨-, h2⟩
    simp only [map_add, map_neg, map_smul, hf, smul_eq_mul, mul_one, abs_lt] at h1 h2
    have h3 : (j : ℝ) + 1 ≤ k := by exact_mod_cast hjk
    nlinarith
  · rintro k hk x ⟨h1, -⟩
    have h2 : (k : ℝ) < 1 / s := Nat.lt_ceil.1 hk
    have h3 : (k : ℝ) * s < 1 := (lt_div_iff₀ hs).1 h2
    have h4 : ‖(2 * k * s) • w‖ ≤ 2 * K := by
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have : (k : ℝ) * s * ‖w‖ ≤ 1 * K := mul_le_mul h3.le hw (norm_nonneg _) zero_le_one
      linarith
    rw [mem_closedBall_zero_iff]
    have h5 : ‖x‖ ≤ ‖x + -((2 * k * s) • w)‖ + ‖(2 * k * s) • w‖ := by
      simpa using norm_add_le (x + -((2 * k * s) • w)) ((2 * k * s) • w)
    have h6 : ‖x + -((2 * k * s) • w)‖ < R := h1
    linarith
  · have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (1 / s)) hs.le
    rwa [div_mul_cancel₀ _ hs.ne'] at h1

/-- The volume of the points in a ball that a surjective affine map sends to a thin shell is at most a
multiple of the thickness of the shell. -/
theorem graz_shell {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (μ : Measure E)
    [μ.IsAddHaarMeasure] (L : E →ₗ[ℝ] F) (hL : Function.Surjective L) (b : F) {a : ℝ} (ha : 0 < a)
    (R : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ > (0 : ℝ),
      μ {x | ‖x‖ < R ∧ a < ‖L x - b‖ ^ 2 ∧ ‖L x - b‖ ^ 2 < a + δ} ≤ ENNReal.ofReal δ * C := by
  obtain ⟨p, hp⟩ := hL b
  refine ⟨ENNReal.ofReal (1 / a) * μ (Metric.closedBall 0 (‖p‖ + 3 * (R + ‖p‖))),
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top measure_closedBall_lt_top.ne, fun δ hδ => ?_⟩
  have hcont : Continuous fun x => ‖L x - b‖ ^ 2 := by
    have : Continuous L := L.continuous_of_finiteDimensional
    fun_prop
  set S : Set E := {x | ‖x‖ < R ∧ a < ‖L x - b‖ ^ 2 ∧ ‖L x - b‖ ^ 2 < a + δ} with hS
  have hSo : IsOpen S := (isOpen_lt continuous_norm continuous_const).inter
    ((isOpen_lt continuous_const hcont).inter (isOpen_lt hcont continuous_const))
  set r : ℝ := 1 + δ / a with hr
  have hda : 0 < δ / a := div_pos hδ ha
  have hr1 : 1 ≤ r := by linarith
  have hr0 : 0 < r := by linarith
  have har : a * r = a + δ := by rw [hr]; field_simp
  have hval : ∀ (k : ℕ) (x : E), L (AffineMap.homothety p (r ^ k) x) - b = r ^ k • (L x - b) := by
    intro k x
    rw [AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, map_add, map_smul, map_sub, hp]
    abel
  have key : μ S ≤ ENNReal.ofReal (δ / a) *
      μ (Metric.closedBall 0 (‖p‖ + 3 * (R + ‖p‖))) := by
    refine graz_packing μ (n := ⌈a / δ⌉₊) (fun k => AffineMap.homothety p (r ^ k) '' S)
      (fun k => (AffineMap.homothety_isOpenMap p _ (pow_pos hr0 k).ne' _ hSo).measurableSet)
      (fun k => ?_) ?_ ?_ hda ?_
    · rw [Measure.addHaar_image_homothety]
      have h1 : (1 : ℝ) ≤ |(r ^ k) ^ Module.finrank ℝ E| := by
        rw [← pow_mul]
        exact (one_le_pow₀ hr1).trans (le_abs_self _)
      calc μ S = 1 * μ S := (one_mul _).symm
        _ ≤ _ := by
          gcongr
          rw [← ENNReal.ofReal_one]
          exact ENNReal.ofReal_le_ofReal h1
    · intro j k hjk
      rw [Set.disjoint_left]
      rintro _ ⟨x, ⟨-, h1, h2⟩, rfl⟩ ⟨y, ⟨-, h3, h4⟩, h5⟩
      have h6 := congrArg (fun z => ‖L z - b‖ ^ 2) h5
      simp only [hval, norm_smul, mul_pow, norm_pow, Real.norm_of_nonneg hr0.le] at h6
      have h7 : r ^ (j + 1) ≤ r ^ k := pow_le_pow_right₀ hr1 hjk
      have h8 : r ^ j * r ≤ r ^ k := by rwa [pow_succ] at h7
      have hj : 0 < r ^ j := pow_pos hr0 j
      have hk : 0 < r ^ k := pow_pos hr0 k
      have h9 : (r ^ j) ^ 2 * ‖L x - b‖ ^ 2 < (r ^ j) ^ 2 * (a * r) := by
        rw [har]; exact mul_lt_mul_of_pos_left h2 (by positivity)
      have h10 : (r ^ k) ^ 2 * a < (r ^ k) ^ 2 * ‖L y - b‖ ^ 2 :=
        mul_lt_mul_of_pos_left h3 (by positivity)
      have h11 : (r ^ j * r) ^ 2 ≤ (r ^ k) ^ 2 := pow_le_pow_left₀ (by positivity) h8 2
      have h12 : (r ^ j) ^ 2 * (a * r) ≤ (r ^ j * r) ^ 2 * a := by
        have : (r ^ j) ^ 2 * a * r * 1 ≤ (r ^ j) ^ 2 * a * r * r :=
          mul_le_mul_of_nonneg_left hr1 (by positivity)
        nlinarith
      have h13 := mul_le_mul_of_nonneg_right h11 ha.le
      linarith
    · rintro k hk _ ⟨x, ⟨h1, -⟩, rfl⟩
      have h2 : (k : ℝ) < a / δ := Nat.lt_ceil.1 hk
      have h3 : (k : ℝ) * (δ / a) ≤ 1 := by
        have := (lt_div_iff₀ hδ).1 h2
        rw [← mul_div_assoc, div_le_one ha]; exact this.le
      have h4 : r ^ k ≤ 3 := by
        calc r ^ k ≤ Real.exp (δ / a) ^ k :=
              pow_le_pow_left₀ hr0.le (by rw [hr, add_comm]; exact Real.add_one_le_exp _) k
          _ = Real.exp (k * (δ / a)) := (Real.exp_natCast_mul _ _).symm
          _ ≤ Real.exp 1 := Real.exp_le_exp.2 h3
          _ ≤ 3 := by linarith [Real.exp_one_lt_d9]
      rw [mem_closedBall_zero_iff, AffineMap.homothety_apply, vsub_eq_sub, vadd_eq_add, add_comm]
      refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have h5 : ‖x - p‖ ≤ R + ‖p‖ := (norm_sub_le _ _).trans (by linarith)
      exact mul_le_mul h4 h5 (norm_nonneg _) (by norm_num)
    · have h1 := mul_le_mul_of_nonneg_right (Nat.le_ceil (a / δ)) hda.le
      have h2 : a / δ * (δ / a) = 1 := by field_simp
      rwa [h2] at h1
  refine key.trans (le_of_eq ?_)
  rw [← mul_assoc, ← ENNReal.ofReal_mul hδ.le, mul_one_div]

end Volume

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### The volume of the states near a grazing contact -/

variable (M) in
/-- In a bounded region only finitely many contacts have a bounded relative position. -/
theorem graz_finite_contacts (R B₀ : ℝ) : ∃ K : Finset M.Contact, ∀ q : Conf ι ν, ‖q‖ ≤ R →
    ∀ c : M.Contact, ‖c.rel q‖ ≤ B₀ → c ∈ K := by
  classical
  set B : ℝ := 2 * R + B₀ with hB
  set K : Set M.Contact := {c | ∀ s, |(c.n s : ℝ)| * M.period s ≤ B} with hK
  have hP : ∀ s, 0 < M.period s := fun s => Brid.period_pos M s
  have hKfin : K.Finite := by
    have hfin : (Set.univ.pi fun s : Fin ν =>
        Set.Icc (-⌈B / M.period s⌉) ⌈B / M.period s⌉).Finite :=
      Set.Finite.pi fun s => Set.finite_Icc _ _
    have h1 : (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ.pi fun s : Fin ν =>
        Set.Icc (-⌈B / M.period s⌉) ⌈B / M.period s⌉))) :
          Set (ι × ι × (Fin ν → ℤˣ) × (Fin ν → ℤ))).Finite :=
      Set.finite_univ.prod (Set.finite_univ.prod (Set.finite_univ.prod hfin))
    refine Set.Finite.of_finite_image (f := fun c : M.Contact => (c.e.i, c.e.j, c.e.ε, c.n))
      (h1.subset ?_) ?_
    · rintro _ ⟨c, hc, rfl⟩
      refine ⟨trivial, trivial, trivial, fun s _ => ?_⟩
      have h3 : |(c.n s : ℝ)| ≤ B / M.period s := (le_div_iff₀ (hP s)).2 (hc s)
      have h4 := abs_le.1 (h3.trans (Int.le_ceil _))
      exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
    · rintro ⟨⟨i, j, ε, _, _⟩, n, _⟩ _ ⟨⟨i', j', ε', _, _⟩, n', _⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
  refine ⟨hKfin.toFinset, fun p hp c hc => ?_⟩
  rw [Set.Finite.mem_toFinset]
  intro s
  have h5 : ∀ i, |p i s| ≤ ‖p‖ := fun i =>
    (PiLp.norm_apply_le (p i) s).trans (norm_le_pi_norm p i)
  have h6 : |((c.e.ε s : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (c.e.ε s) with h | h <;> simp [h]
  have h7 : c.rel p s = p c.e.i s - ((c.e.ε s : ℤ) : ℝ) * p c.e.j s - c.n s * M.period s := rfl
  have h8 : |(c.n s : ℝ) * M.period s| ≤ |c.rel p s| + |p c.e.i s| + |p c.e.j s| := by
    have h9 : (c.n s : ℝ) * M.period s =
        -c.rel p s + p c.e.i s + -(((c.e.ε s : ℤ) : ℝ) * p c.e.j s) := by rw [h7]; ring
    rw [h9]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, h6, one_mul]
  rw [abs_mul, abs_of_pos (hP s)] at h8
  have h10 := h5 c.e.i
  have h11 := h5 c.e.j
  have h12 : |c.rel p s| ≤ ‖c.rel p‖ := PiLp.norm_apply_le (c.rel p) s
  linarith

theorem graz_continuous_relVel (e : M.Symbol) : Continuous fun V : Conf ι ν => e.relVel V :=
  e.relVel.continuous_of_finiteDimensional

theorem graz_continuous_rel (c : M.Contact) : Continuous fun q : Conf ι ν => c.rel q :=
  (graz_continuous_relVel c.e).sub continuous_const

/-- The relative position at the contact `c` lies in a shell of thickness `δ`, and its product with
the relative velocity is smaller than `s`. -/
@[expose] def GrazNear (c : M.Contact) (δ s : ℝ) (y : M.LState) : Prop :=
  (2 * M.radius) ^ 2 < ‖c.rel y.1‖ ^ 2 ∧ ‖c.rel y.1‖ ^ 2 < (2 * M.radius) ^ 2 + δ ∧
    |inner ℝ (c.rel y.1) (c.e.relVel y.2.1)| < s

theorem graz_isOpen_near (c : M.Contact) (δ s : ℝ) : IsOpen {y : M.LState | GrazNear c δ s y} := by
  have h1 : Continuous fun y : M.LState => c.rel y.1 := (graz_continuous_rel c).comp continuous_fst
  have h2 : Continuous fun y : M.LState => c.e.relVel y.2.1 :=
    (graz_continuous_relVel c.e).comp (continuous_subtypeVal.comp continuous_snd)
  exact (isOpen_lt continuous_const (h1.norm.pow 2)).inter
    ((isOpen_lt (h1.norm.pow 2) continuous_const).inter
      (isOpen_lt (Continuous.inner (𝕜 := ℝ) h1 h2).abs continuous_const))

/-- The volume of the states of a bounded region that are near a grazing hit of the contact `c`. -/
theorem graz_contact_volume (c : M.Contact) (R : ℝ) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧ ∀ δ > (0 : ℝ),
    ∀ s > (0 : ℝ), (Measure.addHaar : Measure M.LState)
      {y | (‖y.1‖ < R ∧ ‖y.2‖ < R) ∧ GrazNear c δ s y} ≤
        ENNReal.ofReal δ * ENNReal.ofReal s * C := by
  have hr := M.radius_pos
  obtain ⟨Kl, hKl⟩ : ∃ Kl : ℝ, ∀ z, ‖c.e.lift z‖ ≤ Kl * ‖z‖ :=
    ⟨_, (LinearMap.toContinuousLinearMap c.e.lift).le_opNorm⟩
  have hKl0 : 0 ≤ |Kl| := abs_nonneg _
  obtain ⟨C₁, hC₁, h1⟩ := graz_slab (Measure.addHaar : Measure M.velSpace) R (|Kl| / (2 * M.radius))
  obtain ⟨C₂, hC₂, h2⟩ := graz_shell (Measure.addHaar : Measure (Conf ι ν)) c.e.relVel
    (fun z => ⟨c.e.lift z, relVel_lift' c.e z⟩) (M.shiftVec c.n) (a := (2 * M.radius) ^ 2)
    (by positivity) R
  set k := Measure.addHaarScalarFactor (Measure.addHaar : Measure M.LState)
    ((Measure.addHaar : Measure (Conf ι ν)).prod (Measure.addHaar : Measure M.velSpace)) with hk
  have h3 : (Measure.addHaar : Measure M.LState) =
      k • (Measure.addHaar : Measure (Conf ι ν)).prod (Measure.addHaar : Measure M.velSpace) :=
    Measure.isAddLeftInvariant_eq_smul _ _
  refine ⟨k * (C₁ * C₂), ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top hC₁ hC₂),
    fun δ hδ s hs => ?_⟩
  set S : Set M.LState := {y | (‖y.1‖ < R ∧ ‖y.2‖ < R) ∧ GrazNear c δ s y} with hS
  have hSm : MeasurableSet S := by
    have h4 : IsOpen {y : M.LState | ‖y.1‖ < R} := isOpen_lt continuous_fst.norm continuous_const
    have h5 : IsOpen {y : M.LState | ‖y.2‖ < R} := isOpen_lt continuous_snd.norm continuous_const
    exact ((h4.inter h5).inter (graz_isOpen_near c δ s)).measurableSet
  set Sh : Set (Conf ι ν) := {q | ‖q‖ < R ∧ (2 * M.radius) ^ 2 < ‖c.e.relVel q - M.shiftVec c.n‖ ^ 2 ∧
    ‖c.e.relVel q - M.shiftVec c.n‖ ^ 2 < (2 * M.radius) ^ 2 + δ} with hSh
  have hShm : MeasurableSet Sh := by
    have h4 : Continuous fun q : Conf ι ν => ‖c.e.relVel q - M.shiftVec c.n‖ ^ 2 :=
      (graz_continuous_rel c).norm.pow 2
    exact ((isOpen_lt continuous_norm continuous_const).inter ((isOpen_lt continuous_const h4).inter
      (isOpen_lt h4 continuous_const))).measurableSet
  have h4 : ((Measure.addHaar : Measure (Conf ι ν)).prod (Measure.addHaar : Measure M.velSpace)) S ≤
      ENNReal.ofReal s * C₁ * (ENNReal.ofReal δ * C₂) := by
    rw [Measure.prod_apply hSm]
    calc ∫⁻ q, (Measure.addHaar : Measure M.velSpace) (Prod.mk q ⁻¹' S) ∂Measure.addHaar
        ≤ ∫⁻ q, Sh.indicator (fun _ => ENNReal.ofReal s * C₁) q ∂Measure.addHaar := by
          refine lintegral_mono fun q => ?_
          by_cases hq : q ∈ Sh
          · rw [indicator_of_mem hq]
            have hY : 2 * M.radius < ‖c.rel q‖ :=
              lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hq.2.1
            have hY0 : 0 < ‖c.rel q‖ := by linarith
            set f : M.velSpace →ₗ[ℝ] ℝ :=
              ((innerₛₗ ℝ (c.rel q)).comp c.e.relVel).comp M.velSpace.subtype with hf
            set w : M.velSpace := (‖c.rel q‖ ^ 2)⁻¹ • ⟨c.e.lift (c.rel q),
              normalSpace_le c.e (lift_mem c.e (c.rel q))⟩ with hw
            refine (measure_mono ?_).trans (h1 f w ?_ ?_ s hs)
            · rintro V ⟨⟨-, h5⟩, -, -, h6⟩
              exact ⟨h5, h6⟩
            · have h5 : ‖w‖ = (‖c.rel q‖ ^ 2)⁻¹ * ‖c.e.lift (c.rel q)‖ := by
                rw [hw, norm_smul, Real.norm_of_nonneg (by positivity)]; rfl
              have h6 : ‖c.e.lift (c.rel q)‖ ≤ |Kl| * ‖c.rel q‖ :=
                (hKl _).trans (mul_le_mul_of_nonneg_right (le_abs_self _) hY0.le)
              rw [h5, inv_mul_le_iff₀ (by positivity)]
              refine h6.trans ?_
              rw [mul_div_assoc', le_div_iff₀ (by positivity)]
              have := mul_le_mul_of_nonneg_left hY.le (mul_nonneg hKl0 hY0.le)
              nlinarith
            · have h5 : f w = (‖c.rel q‖ ^ 2)⁻¹ *
                  inner ℝ (c.rel q) (c.e.relVel (c.e.lift (c.rel q))) := by
                rw [hw, map_smul]; rfl
              rw [h5, relVel_lift', real_inner_self_eq_norm_sq]
              exact inv_mul_cancel₀ (by positivity)
          · have h5 : Prod.mk q ⁻¹' S = ∅ := by
              ext V
              simp only [mem_preimage, mem_empty_iff_false, iff_false]
              rintro ⟨⟨h6, -⟩, h7, h8, -⟩
              exact hq ⟨h6, h7, h8⟩
            rw [h5, measure_empty]
            exact bot_le
      _ = ENNReal.ofReal s * C₁ * (Measure.addHaar : Measure (Conf ι ν)) Sh := by
          rw [lintegral_indicator_const hShm]
      _ ≤ ENNReal.ofReal s * C₁ * (ENNReal.ofReal δ * C₂) := by gcongr; exact h2 δ hδ
  rw [h3, smul_apply, ENNReal.smul_def, smul_eq_mul]
  calc (k : ℝ≥0∞) * _ ≤ k * (ENNReal.ofReal s * C₁ * (ENNReal.ofReal δ * C₂)) := by gcongr
    _ = _ := by ring

variable (M) in
/-- The phase points with a state near a grazing hit of some contact. -/
@[expose] def grazLayer (δ s : ℝ) : Set M.UPhase :=
  Prod.map M.uproj (id : M.velSpace → M.velSpace) '' {y : M.LState | ∃ c : M.Contact, GrazNear c δ s y}

theorem graz_measurable_layer (δ s : ℝ) : MeasurableSet (grazLayer M δ s) := by
  have hP : IsOpenMap (Prod.map M.uproj (id : M.velSpace → M.velSpace)) :=
    (QuotientAddGroup.isOpenMap_coe : IsOpenMap M.uproj).prodMap IsOpenMap.id
  have hO : IsOpen {y : M.LState | ∃ c : M.Contact, GrazNear c δ s y} := by
    rw [ofPred_exists]
    exact isOpen_iUnion fun c => graz_isOpen_near c δ s
  exact (hP _ hO).measurableSet

/-- The measure of the phase points near a grazing hit. -/
theorem graz_phase_volume (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
    ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ s > (0 : ℝ),
      M.uliouville (grazLayer M δ s) ≤ ENNReal.ofReal δ * ENNReal.ofReal s * C := by
  obtain ⟨⟨D, hDm, hDb, hDi, c₀, hc₀, hc₀', hD⟩, -⟩ := Phco.phase_compare (M := M) hν hN
  obtain ⟨R₀, hR₀⟩ := hDb.subset_closedBall 0
  obtain ⟨R₁, hR₁⟩ : ∃ R₁ : ℝ, ∀ y ∈ D, M.massNorm y.2.1 ≤ R₁ := by
    have hcont : Continuous fun y : M.LState => M.massNorm y.2.1 :=
      Real.continuous_sqrt.comp ((continuous_mInner_self M).comp
        (continuous_subtypeVal.comp continuous_snd))
    obtain ⟨R₁, h⟩ := hDb.isCompact_closure.bddAbove_image hcont.continuousOn
    exact ⟨R₁, fun y hy => h ⟨y, subset_closure hy, rfl⟩⟩
  set R₂ : ℝ := |R₁| + 1 with hR₂
  have hR₂0 : 0 < R₂ := by positivity
  obtain ⟨K, hK⟩ := graz_finite_contacts M (R₀ + 1) (2 * M.radius + 1)
  choose C hC hCv using fun c : M.Contact => graz_contact_volume c (R₀ + 1)
  refine ⟨c₀ * (ENNReal.ofReal R₂ * ∑ c ∈ K, C c), ENNReal.mul_ne_top hc₀'
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.sum_ne_top.2 fun c _ => hC c)),
    fun δ hδ s hs => ?_⟩
  have hr := M.radius_pos
  rw [hD _ (graz_measurable_layer δ s)]
  have hsub : D ∩ M.toPhase ⁻¹' grazLayer M δ s ⊆ ⋃ c ∈ K,
      {y : M.LState | (‖y.1‖ < R₀ + 1 ∧ ‖y.2‖ < R₀ + 1) ∧ GrazNear c δ (R₂ * s) y} := by
    rintro y ⟨hyD, y', ⟨c', h1, h2, h3⟩, h4⟩
    have h5 := mem_closedBall_zero_iff.1 (hR₀ hyD)
    have h6 : ‖y.1‖ < R₀ + 1 := by linarith [_root_.norm_fst_le y]
    have h7 : ‖y.2‖ < R₀ + 1 := by linarith [_root_.norm_snd_le y]
    have h8 : M.uproj y'.1 = M.uproj y.1 := congrArg Prod.fst h4
    have h9 : y'.2 = (M.massNorm y.2.1)⁻¹ • y.2 := congrArg Prod.snd h4
    obtain ⟨φ, hφ⟩ := Letr.letr_contact_perm (M := M) (QuotientAddGroup.eq.1 h8)
    have hpos : 0 < M.massNorm y.2.1 :=
      Comp.comp_massNorm_pos fun h => (hDi hyD).2 (Subtype.ext h)
    -- the contact at the lift `y`
    set c := φ.symm c' with hc
    have hce : c.e = c'.e := by
      have := (hφ c 0).1
      rw [hc, Equiv.apply_symm_apply] at this
      exact this.symm
    have hcr : c.rel y.1 = c'.rel y'.1 := by
      have := (hφ c y'.1).2
      rw [hc, Equiv.apply_symm_apply] at this
      rw [← this]
      congr 1
      abel
    have hvel : c.e.relVel y.2.1 = M.massNorm y.2.1 • c'.e.relVel y'.2.1 := by
      have : y.2.1 = M.massNorm y.2.1 • y'.2.1 := by
        rw [h9]
        exact (smul_inv_smul₀ hpos.ne' _).symm
      rw [hce, ← map_smul, ← this]
    have hnear : GrazNear c δ (R₂ * s) y := by
      refine ⟨by rw [hcr]; exact h1, by rw [hcr]; exact h2, ?_⟩
      rw [hcr, hvel, real_inner_smul_right, abs_mul, abs_of_pos hpos]
      have h10 : M.massNorm y.2.1 < R₂ := by linarith [hR₁ y hyD, le_abs_self R₁]
      exact mul_lt_mul'' h10 h3 hpos.le (abs_nonneg _)
    refine mem_iUnion₂.2 ⟨c, hK y.1 h6.le c ?_, ⟨h6, h7⟩, hnear⟩
    refine le_of_lt (lt_of_pow_lt_pow_left₀ 2 (by positivity) (hnear.2.1.trans_le ?_))
    nlinarith [hδ.2]
  calc c₀ * (Measure.addHaar : Measure M.LState) (D ∩ M.toPhase ⁻¹' grazLayer M δ s)
      ≤ c₀ * ∑ c ∈ K, ENNReal.ofReal δ * ENNReal.ofReal (R₂ * s) * C c := by
        gcongr
        exact (measure_mono hsub).trans ((measure_biUnion_finset_le _ _).trans
          (Finset.sum_le_sum fun c _ => hCv c δ hδ.1 _ (mul_pos hR₂0 hs)))
    _ = _ := by
        rw [← Finset.mul_sum, ENNReal.ofReal_mul hR₂0.le]
        ring

/-! ### The states with a grazing hit -/

variable (M) in
/-- The relative velocities of the states of energy `1/2` are bounded. -/
theorem graz_relVel_bound : ∃ K > (0 : ℝ), ∀ (e : M.Symbol) (V : Conf ι ν), M.kinetic V = 1 / 2 →
    ‖e.relVel V‖ ≤ K := by
  have hfin : Finite M.Symbol := by
    refine Finite.of_injective (fun e : M.Symbol => (e.i, e.j, e.ε)) ?_
    rintro ⟨i, j, ε, _, _⟩ ⟨i', j', ε', _, _⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    rfl
  obtain ⟨C, hC, hCx⟩ := stab_norm_sq_le M
  choose K hK using fun e : M.Symbol =>
    (⟨_, (LinearMap.toContinuousLinearMap e.relVel).le_opNorm⟩ :
      ∃ K : ℝ, ∀ V, ‖e.relVel V‖ ≤ K * ‖V‖)
  obtain ⟨K₀, hK₀⟩ := Finite.exists_le K
  refine ⟨|K₀| * √C + 1, by positivity, fun e V hV => ?_⟩
  have h1 : ‖V‖ ≤ √C := by
    refine Real.le_sqrt_of_sq_le ((hCx V).trans ?_)
    have h2 : M.massInner V V = 1 := by unfold kinetic at hV; linarith
    rw [h2, mul_one]
  have h2 : ‖e.relVel V‖ ≤ |K₀| * ‖V‖ :=
    (hK e V).trans (mul_le_mul_of_nonneg_right ((hK₀ e).trans (le_abs_self _)) (norm_nonneg _))
  have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg K₀)
  linarith

/-- The relative position and the normal speed shortly before a hit. -/
theorem graz_before_hit {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] {Y U : F}
    {D u τ ε K : ℝ} (hY : ‖Y‖ = D) (hu : 0 < u) (huτ : u < τ) (h1 : -ε ≤ inner ℝ Y U)
    (h2 : inner ℝ Y U < 0) (hU : ‖U‖ ≤ K) (hK : 0 < K) :
    ‖Y - u • U‖ ^ 2 < D ^ 2 + 2 * τ * (ε + K ^ 2 * τ) ∧ |inner ℝ (Y - u • U) U| < ε + K ^ 2 * τ := by
  have hε : 0 < ε := by linarith
  have hτ : 0 < τ := hu.trans huτ
  have hU2 : ‖U‖ ^ 2 ≤ K ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hU 2
  have hK2 : 0 < K ^ 2 := by positivity
  have h3 : u * ‖U‖ ^ 2 ≤ u * K ^ 2 := mul_le_mul_of_nonneg_left hU2 hu.le
  have h4 : u * K ^ 2 < τ * K ^ 2 := mul_lt_mul_of_pos_right huτ hK2
  constructor
  · rw [norm_sub_sq_real, hY, real_inner_smul_right, norm_smul, Real.norm_of_nonneg hu.le, mul_pow]
    have h5 : u * -inner ℝ Y U ≤ u * ε := mul_le_mul_of_nonneg_left (by linarith) hu.le
    have h6 : u * ε < τ * ε := mul_lt_mul_of_pos_right huτ hε
    have h7 : u * (u * ‖U‖ ^ 2) ≤ τ * (τ * K ^ 2) :=
      mul_le_mul huτ.le (h3.trans h4.le) (by positivity) hτ.le
    nlinarith [mul_pos hτ (mul_pos hτ hK2)]
  · rw [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, abs_lt]
    have h5 : 0 ≤ u * ‖U‖ ^ 2 := by positivity
    constructor <;> nlinarith

variable (M) in
/-- The phase points with a hit of normal speed at most `ε` during the time interval `[0, h)`. -/
@[expose] def grazBad (h ε : ℝ) : Set M.UPhase :=
  {x | ∃ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn univ q v ∧ M.uproj (q 0) = x.1 ∧
    v 0 = x.2.1 ∧ ∃ a ∈ Ico 0 h, ∃ c : M.Contact, c.Only (q a) ∧
      inner ℝ (c.rel (q a)) (c.e.relVel (v a)) ≤ ε}

/-- Every regular trajectory through a good phase point is followed by the flow. -/
theorem graz_follow {T : ℝ → M.UPhase → M.UPhase} {x : M.UPhase} {q₁ v₁ q v : ℝ → Conf ι ν}
    (h0 : T 0 x = x) (hr₁ : M.IsURegularTrajectoryOn univ q₁ v₁)
    (h₁ : ∀ t, M.uproj (q₁ t) = (T t x).1 ∧ v₁ t = (T t x).2.1)
    (hr : M.IsURegularTrajectoryOn univ q v) (hq : M.uproj (q 0) = x.1) (hv : v 0 = x.2.1) (t : ℝ) :
    M.uproj (q t) = (T t x).1 ∧ v t = (T t x).2.1 := by
  have h2 : M.uproj (q₁ 0) = M.uproj (q 0) := by rw [(h₁ 0).1, h0, hq]
  have hh : -q₁ 0 + q 0 ∈ M.utranslations := QuotientAddGroup.eq.1 h2
  obtain ⟨h3, h4⟩ := Liou.flo_unique (fun τ => (regularOn_iff _ _ _).1 hr τ trivial)
    (fun τ => Letr.letr_regularAt_translation hh ((regularOn_iff _ _ _).1 hr₁ τ trivial))
    (by simp) (by rw [hv, (h₁ 0).2, h0]) t
  exact ⟨by rw [h3, Comp.comp_uproj_add hh, (h₁ t).1], by rw [h4, (h₁ t).2]⟩

/-- Almost every phase point has energy `1/2`. -/
theorem graz_ae_kinetic : ∀ᵐ x ∂M.uliouville, M.kinetic x.2.1 = 1 / 2 := by
  rw [ae_iff]
  refine Brid.uliouville_eq_zero_iff.2 ?_
  have h1 : {x : M.UPhase | ¬ M.kinetic x.2.1 = 1 / 2} =
      (univ : Set M.UReduced) ×ˢ {v : M.velSpace | M.kinetic v.1 ≠ 1 / 2} := by
    ext x; simp
  rw [h1, uliouville₀, Measure.prod_prod, M.sphereMeasure_kinetic_ne, mul_zero]

/-- Almost no phase point is in contact. -/
theorem graz_ae_strict (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    ∀ᵐ x ∂M.uliouville, x.1 ∈ interior M.uconfSpace := by
  rw [ae_iff]
  have hm : MeasurableSet {x : M.UPhase | ¬ x.1 ∈ interior M.uconfSpace} :=
    (measurable_fst isOpen_interior.measurableSet).compl
  refine (Brid.uliouville_null_iff hν hN hm).2 ?_
  have h1 : M.interiorStates ∩ M.toPhase ⁻¹' {x : M.UPhase | ¬ x.1 ∈ interior M.uconfSpace} = ∅ := by
    refine eq_empty_of_forall_notMem fun y hy => ?_
    have h2 : ¬ M.uproj y.1 ∈ interior M.uconfSpace := hy.2
    exact h2 ((Comp.comp_strict_iff_mem y.1).1 hy.1.1)
  rw [h1, measure_empty]

/-- A hit with a small normal speed is seen at the beginning of its time step, when the steps are
short. -/
theorem graz_step {T : ℝ → M.UPhase → M.UPhase} {h ε K : ℝ} (hh : 0 < h) (hK : 0 < K)
    (hKb : ∀ (e : M.Symbol) (V : Conf ι ν), M.kinetic V = 1 / 2 → ‖e.relVel V‖ ≤ K)
    {x : M.UPhase} (h0 : T 0 x = x) (hkin : ∀ m j : ℕ, M.kinetic (T (j * (h / m)) x).2.1 = 1 / 2)
    (hstr : ∀ m j : ℕ, (T (j * (h / m)) x).1 ∈ interior M.uconfSpace) {q₁ v₁ : ℝ → Conf ι ν}
    (hr₁ : M.IsURegularTrajectoryOn univ q₁ v₁)
    (h₁ : ∀ t, M.uproj (q₁ t) = (T t x).1 ∧ v₁ t = (T t x).2.1) (hx : x ∈ grazBad M h ε) :
    ∃ m₀ : ℕ, ∀ m ≥ m₀, 0 < m → ∃ j < m, T (j * (h / m)) x ∈
      grazLayer M (2 * (h / m) * (ε + K ^ 2 * (h / m))) (ε + K ^ 2 * (h / m)) := by
  obtain ⟨q, v, hr, hq, hv, a, ha, c, hc, hσ⟩ := hx
  have hf := graz_follow h0 hr₁ h₁ hr hq hv
  have hstr' : ∀ m j : ℕ, M.UStrict (q (j * (h / m))) := fun m j => by
    rw [Comp.comp_strict_iff_mem, (hf _).1]; exact hstr m j
  obtain ⟨vm, η, hη, hl, -, h2⟩ := (regularOn_iff _ _ _).1 hr a trivial
  obtain ⟨h3, h4⟩ : inner ℝ (c.rel (q a)) (c.e.relVel vm) < 0 ∧
      inner ℝ (c.rel (q a)) (c.e.relVel (v a)) = -inner ℝ (c.rel (q a)) (c.e.relVel vm) := by
    rcases h2 with ⟨-, h5⟩ | ⟨c', h5, h6, h7⟩
    · exact absurd h5 (stab_not_strict hc)
    · have hcc : c' = c := by
        by_contra hne
        exact (hc.2 c' hne).ne' h5.1
      subst hcc
      exact ⟨h6, by rw [h7, Contact.inner_rel_out c' _ _ hc.1]⟩
  obtain ⟨m₀, hm₀⟩ := exists_nat_gt (h / η)
  refine ⟨m₀, fun m hm hm0 => ?_⟩
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm0
  set τ : ℝ := h / m with hτ
  have hτ0 : 0 < τ := div_pos hh hmR
  have hτη : τ < η := by
    rw [hτ, div_lt_iff₀ hmR]
    have h5 : h / η < m := hm₀.trans_le (by exact_mod_cast hm)
    rwa [div_lt_iff₀ hη, mul_comm] at h5
  have hmτ : m * τ = h := by rw [hτ]; field_simp
  set j : ℕ := ⌊a / τ⌋₊ with hj
  have h5 : (j : ℝ) * τ ≤ a := by
    have := Nat.floor_le (div_nonneg ha.1 hτ0.le)
    rwa [le_div_iff₀ hτ0] at this
  have h6 : a < (j + 1) * τ := by
    have := Nat.lt_floor_add_one (a / τ)
    rwa [div_lt_iff₀ hτ0] at this
  have hjm : j < m := by
    have : (j : ℝ) * τ < m * τ := by rw [hmτ]; exact h5.trans_lt ha.2
    exact_mod_cast lt_of_mul_lt_mul_right this hτ0.le
  have hne : (j : ℝ) * τ ≠ a := fun h7 => stab_not_strict hc (by rw [← h7]; exact hstr' m j)
  have hlt : (j : ℝ) * τ < a := lt_of_le_of_ne h5 hne
  obtain ⟨h7, h8⟩ := hl (j * τ) ⟨by linarith, hlt⟩
  refine ⟨j, hjm, (q (j * τ), (T (j * τ) x).2), ⟨c, ?_⟩, Prod.ext (hf _).1 rfl⟩
  have hvm : vm = (T (j * τ) x).2.1 := by rw [← h7, (hf _).2]
  have hrel : c.rel (q (j * τ)) = c.rel (q a) - (a - j * τ) • c.e.relVel vm := by
    rw [h8]
    unfold Contact.rel
    rw [map_add, map_smul]
    module
  obtain ⟨h9, h10⟩ := graz_before_hit (u := a - j * τ) (τ := τ) (ε := ε) hc.1 (by linarith)
    (by linarith) (by linarith) h3 (hKb c.e vm (by rw [hvm]; exact hkin m j)) hK
  refine ⟨?_, ?_, ?_⟩
  · exact pow_lt_pow_left₀ (hstr' m j c) (by have := M.radius_pos; positivity) two_ne_zero
  · change ‖c.rel (q (j * τ))‖ ^ 2 < _
    rw [hrel]; exact h9
  · change |inner ℝ (c.rel (q (j * τ))) (c.e.relVel (T (j * τ) x).2.1)| < _
    rw [hrel, ← hvm]; exact h10

/-- The phase points with a hit of normal speed at most `ε` have a measure of order `ε²`. -/
theorem graz_bad_measure (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) {h : ℝ} (hh : 0 < h) : ∃ C : ℝ≥0∞, C ≠ ⊤ ∧
      ∀ ε ∈ Ioc (0 : ℝ) 1, M.uliouville (grazBad M h ε) ≤ ENNReal.ofReal (ε ^ 2) * C := by
  obtain ⟨K, hK, hKb⟩ := graz_relVel_bound M
  obtain ⟨C, hC, hCv⟩ := graz_phase_volume (M := M) hν hN
  refine ⟨ENNReal.ofReal (8 * h) * C, ENNReal.mul_ne_top ENNReal.ofReal_ne_top hC, fun ε hε => ?_⟩
  set A : ℕ → Set M.UPhase := fun m =>
    grazLayer M (2 * (h / m) * (ε + K ^ 2 * (h / m))) (ε + K ^ 2 * (h / m)) with hA
  set E : ℕ → Set M.UPhase := fun m => ⋃ j ∈ Finset.range m, T (j * (h / m)) ⁻¹' A m with hE
  set F : ℕ → Set M.UPhase := fun n => ⋂ m ≥ n, E m with hF
  have hmono : Monotone F := fun n n' hn x hx =>
    mem_iInter₂.2 fun m hm => mem_iInter₂.1 hx m (le_trans hn hm)
  obtain ⟨m₁, hm₁⟩ := exists_nat_gt (max (4 * h) (K ^ 2 * h / ε))
  -- the measure of one set
  have hEm : ∀ m ≥ m₁, M.uliouville (E m) ≤ ENNReal.ofReal (ε ^ 2) * (ENNReal.ofReal (8 * h) * C) := by
    intro m hm
    have hmR : max (4 * h) (K ^ 2 * h / ε) < m := hm₁.trans_le (by exact_mod_cast hm)
    have hm4 : 4 * h < m := (le_max_left _ _).trans_lt hmR
    have hmK : K ^ 2 * h / ε < m := (le_max_right _ _).trans_lt hmR
    have hm0 : (0 : ℝ) < m := by linarith
    have hτ0 : 0 < h / m := div_pos hh hm0
    have hτ4 : h / m ≤ 1 / 4 := by rw [div_le_iff₀ hm0]; linarith
    have hKτ : K ^ 2 * (h / m) ≤ ε := by
      rw [div_lt_iff₀ hε.1] at hmK
      rw [← mul_div_assoc, div_le_iff₀ hm0]
      linarith
    set β : ℝ := ε + K ^ 2 * (h / m) with hβ
    have hβ0 : 0 < β := by have := hε.1; positivity
    have hβ2 : β ≤ 2 * ε := by linarith
    have hδ : 2 * (h / m) * β ∈ Ioc (0 : ℝ) 1 := by
      refine ⟨by positivity, ?_⟩
      have := mul_le_mul hτ4 (hβ2.trans (by linarith [hε.2] : 2 * ε ≤ 2)) hβ0.le (by norm_num)
      linarith
    have hm : ∀ t, M.uliouville (T t ⁻¹' A m) = M.uliouville (A m) := fun t =>
      (Liou.flow_measurePreserving hν hN hT t).measure_preimage
        (graz_measurable_layer _ _).nullMeasurableSet
    calc M.uliouville (E m) ≤ ∑ j ∈ Finset.range m, M.uliouville (T (j * (h / m)) ⁻¹' A m) :=
          measure_biUnion_finset_le _ _
      _ = m * M.uliouville (A m) := by simp [hm]
      _ ≤ m * (ENNReal.ofReal (2 * (h / m) * β) * ENNReal.ofReal β * C) := by
          gcongr
          exact hCv _ hδ _ hβ0
      _ = ENNReal.ofReal (2 * h * β ^ 2) * C := by
          rw [← ENNReal.ofReal_natCast m, ← mul_assoc, ← ENNReal.ofReal_mul hδ.1.le,
            ← ENNReal.ofReal_mul hm0.le]
          congr 2
          field_simp
      _ ≤ ENNReal.ofReal (ε ^ 2 * (8 * h)) * C := by
          refine mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) C
          have h7 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hβ0.le hβ2 2)
            (by positivity : 0 ≤ 2 * h)
          linarith
      _ = _ := by rw [ENNReal.ofReal_mul (by positivity), mul_assoc]
  -- almost every bad point lies in all late sets
  have hsub : ∀ᵐ x ∂M.uliouville, x ∈ grazBad M h ε → x ∈ ⋃ n, F n := by
    have h1 : ∀ᵐ x ∂M.uliouville, ∀ m j : ℕ, (T (j * (h / m)) x).1 ∈ interior M.uconfSpace := by
      rw [ae_all_iff]; intro m
      rw [ae_all_iff]; intro j
      exact (Liou.flow_measurePreserving hν hN hT _).quasiMeasurePreserving.ae (graz_ae_strict hν hN)
    have h3 : ∀ᵐ x ∂M.uliouville, ∀ m j : ℕ, M.kinetic (T (j * (h / m)) x).2.1 = 1 / 2 := by
      rw [ae_all_iff]; intro m
      rw [ae_all_iff]; intro j
      exact (Liou.flow_measurePreserving hν hN hT _).quasiMeasurePreserving.ae graz_ae_kinetic
    filter_upwards [hT.trajectory, h1, h3] with x hx hx1 hkin hbad
    obtain ⟨h0, q₁, v₁, hr₁, h₁⟩ := hx
    obtain ⟨m₀, hm₀⟩ := graz_step hh hK hKb h0 hkin hx1 hr₁ h₁ hbad
    refine mem_iUnion.2 ⟨m₀ + 1, mem_iInter₂.2 fun m hm => ?_⟩
    obtain ⟨j, hj, h2⟩ := hm₀ m (by omega) (by omega)
    exact mem_iUnion₂.2 ⟨j, Finset.mem_range.2 hj, h2⟩
  calc M.uliouville (grazBad M h ε) ≤ M.uliouville (⋃ n, F n) := measure_mono_ae hsub
    _ = ⨆ n, M.uliouville (F n) := hmono.measure_iUnion
    _ ≤ _ := iSup_le fun n => (measure_mono (iInter₂_subset (max n m₁) (le_max_left _ _))).trans
        (hEm _ (le_max_right _ _))

/-! ### The number of the hits and the sum over the dyadic sizes -/

/-- The number of the hits of an orbit of energy `1/2` during `[0, h)` is bounded. -/
theorem graz_count {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) (h : ℝ) :
    ∃ N₁ : ℕ, ∀ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn univ q v → v 0 ∈ M.velSpace →
      M.kinetic (v 0) = 1 / 2 →
        ∃ F : Finset ℝ, F.card ≤ N₁ ∧ ∀ a ∈ Ico 0 h, M.IsHit q a → a ∈ F := by
  classical
  set w : ℝ := ε₀ / 4 with hw
  have hw0 : 0 < w := by positivity
  set n : ℕ := ⌈h / w⌉₊ with hn
  refine ⟨n * N₀ + 1, fun q v hr hv hk => ?_⟩
  have h1 : M.massNorm (v 0) = 1 := by
    have h2 : M.massInner (v 0) (v 0) = 1 := by unfold kinetic at hk; linarith
    rw [massNorm, h2, Real.sqrt_one]
  choose F hF hF' using fun k : ℕ => Comi.comi_few_hits (c := k * w) (d := k * w + 2 * w) hε₀ hcoll
    one_pos (fun u _ => (regularOn_iff _ _ _).1 hr u trivial) hv (by rw [h1]; norm_num)
    (by rw [h1]; norm_num) (by positivity) (by linarith) (by rw [hw]; linarith)
  refine ⟨insert 0 ((Finset.range n).biUnion F), ?_, fun a ha hH => ?_⟩
  · refine (Finset.card_insert_le _ _).trans (Nat.add_le_add_right ?_ 1)
    refine (Finset.card_biUnion_le_card_mul _ _ N₀ fun k _ => hF k).trans ?_
    rw [Finset.card_range]
  · rcases ha.1.eq_or_lt with h2 | h2
    · rw [← h2]; exact Finset.mem_insert_self _ _
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ?_)
    have h3 : 0 < ⌈a / w⌉₊ := Nat.ceil_pos.2 (div_pos h2 hw0)
    obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero h3.ne'
    have h4 : a / w ≤ (k : ℝ) + 1 := by
      have := Nat.le_ceil (a / w)
      rw [hk'] at this; exact_mod_cast this
    have h5 : (k : ℝ) < a / w := Nat.lt_ceil.1 (by omega)
    rw [div_le_iff₀ hw0] at h4
    rw [lt_div_iff₀ hw0] at h5
    refine ⟨k, Finset.mem_range.2 ?_, hF' k a hH h5 (by linarith)⟩
    have h6 : ⌈a / w⌉₊ ≤ n := Nat.ceil_mono (div_le_div_of_nonneg_right ha.2.le hw0.le)
    omega

/-- The power `-3/2` is bounded by the dyadic size. -/
theorem graz_rpow_le {σ : ℝ} {k : ℕ} (h : (1 / 4 : ℝ) ^ (k + 1) < σ) :
    σ ^ (-(3 / 2) : ℝ) ≤ 8 ^ (k + 1) := by
  have h1 : (0 : ℝ) < (1 / 4 : ℝ) ^ (k + 1) := by positivity
  refine (Real.rpow_le_rpow_of_nonpos h1 h.le (by norm_num)).trans (le_of_eq ?_)
  have h2 : ((1 / 4 : ℝ)) = 2 ^ (-2 : ℝ) := by
    rw [Real.rpow_neg (by norm_num)]; norm_num
  have h3 : (8 : ℝ) = 2 ^ (3 : ℝ) := by norm_num
  rw [h2, h3, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
    ← Real.rpow_mul (by norm_num), ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- Grazing hits are rare: the sum over the hits during a time interval of the power `-3/2` of the
normal speed has an integrable majorant. -/
theorem exists_grazing_majorant (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) {N₀ : ℕ} {ε₀ : ℝ}
    (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (h : ℝ) :
    ∃ G : M.UPhase → ℝ≥0∞, Measurable G ∧ ∫⁻ x, G x ∂M.uliouville ≠ ⊤ ∧
      ∀ᵐ x ∂M.uliouville, ∀ (q v : ℝ → Conf ι ν) (σ : ℝ → ℝ), M.IsURegularTrajectoryOn univ q v →
        M.uproj (q 0) = x.1 → v 0 = x.2.1 → IsHitSpeed M q v σ →
        ENNReal.ofReal (∑ᶠ a ∈ {a ∈ Ico 0 h | M.IsHit q a}, σ a ^ (-(3 / 2) : ℝ)) ≤ G x := by
  classical
  rcases le_or_gt h 0 with hh | hh
  · refine ⟨fun _ => 0, measurable_const, by simp, Eventually.of_forall ?_⟩
    intro x q v σ _ _ _ _
    have h1 : {a ∈ Ico 0 h | M.IsHit q a} = ∅ := by
      ext a; simp only [mem_ofPred_eq, mem_Ico, mem_empty_iff_false, iff_false]
      rintro ⟨⟨h2, h3⟩, -⟩; linarith
    rw [h1]; simp
  obtain ⟨C, hC, hbad⟩ := graz_bad_measure (by omega) hN hT hh
  obtain ⟨N₁, hN₁⟩ := graz_count hε₀ hcoll h
  have hfin : IsFiniteMeasure M.uliouville := by
    constructor
    rw [uliouville, smul_apply, smul_eq_mul]
    exact (ENNReal.inv_mul_le_one _).trans_lt ENNReal.one_lt_top
  set B : ℕ → Set M.UPhase := fun k => toMeasurable M.uliouville (grazBad M h ((1 / 4) ^ k)) with hB
  have hBm : ∀ k, MeasurableSet (B k) := fun k => measurableSet_toMeasurable _ _
  have hBμ : ∀ k, M.uliouville (B k) ≤ ENNReal.ofReal (((1 / 4) ^ k) ^ 2) * C := fun k => by
    rw [hB, measure_toMeasurable]
    exact hbad _ ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  set g : M.UPhase → ℝ≥0∞ := fun x =>
    1 + ∑' k : ℕ, (B k).indicator (fun _ => ENNReal.ofReal (8 ^ (k + 1))) x with hg
  have hterm : ∀ k : ℕ, Measurable ((B k).indicator fun _ => ENNReal.ofReal (8 ^ (k + 1))) :=
    fun k => measurable_const.indicator (hBm k)
  have hgm : Measurable g := by
    have h1 : Measurable fun x =>
        ∑' k : ℕ, (B k).indicator (fun _ => ENNReal.ofReal (8 ^ (k + 1))) x := by
      simp only [ENNReal.tsum_eq_iSup_nat]
      exact Measurable.iSup fun n => Finset.measurable_fun_sum _ fun k _ => hterm k
    exact Measurable.add measurable_const h1
  refine ⟨fun x => N₁ * g x, hgm.const_mul _, ?_, ?_⟩
  · rw [lintegral_const_mul _ hgm]
    refine ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ?_
    rw [hg, lintegral_add_left measurable_const, lintegral_tsum fun k => (hterm k).aemeasurable]
    refine ENNReal.add_ne_top.2 ⟨by simp, ?_⟩
    have h1 : ∀ k : ℕ, ∫⁻ x, (B k).indicator (fun _ => ENNReal.ofReal (8 ^ (k + 1))) x ∂M.uliouville ≤
        ENNReal.ofReal (8 * (1 / 2) ^ k) * C := by
      intro k
      rw [lintegral_indicator_const (hBm k)]
      calc _ ≤ ENNReal.ofReal (8 ^ (k + 1)) * (ENNReal.ofReal (((1 / 4) ^ k) ^ 2) * C) := by
            gcongr; exact hBμ k
        _ = _ := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
            congr 2
            have h2 : ((1 / 4 : ℝ) ^ k) ^ 2 = (1 / 16) ^ k := by
              rw [← pow_mul, mul_comm, pow_mul]; norm_num
            rw [h2, pow_succ, mul_right_comm, ← mul_pow, mul_comm]
            norm_num
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum h1)
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top ?_ hC
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 8)]
    exact ENNReal.ofReal_ne_top
  · filter_upwards [graz_ae_kinetic] with x hx q v σ hr hq hv hσ
    obtain ⟨F, hF, hF'⟩ := hN₁ q v hr (by rw [hv]; exact x.2.2) (by rw [hv]; exact hx)
    set S : Set ℝ := {a ∈ Ico 0 h | M.IsHit q a} with hS
    have hSF : S ⊆ F := fun a ha => hF' a ha.1 ha.2
    have hSfin : S.Finite := F.finite_toSet.subset hSF
    have hone : ∀ a ∈ S, 0 ≤ σ a ^ (-(3 / 2) : ℝ) ∧ ENNReal.ofReal (σ a ^ (-(3 / 2) : ℝ)) ≤ g x := by
      rintro a ⟨ha, hH⟩
      obtain ⟨c, hc, hpos⟩ : ∃ c : M.Contact, c.Only (q a) ∧
          0 < inner ℝ (c.rel (q a)) (c.e.relVel (v a)) := by
        obtain ⟨vm, η, hη, -, -, ⟨-, h2⟩ | ⟨c, h2, h3, h4⟩⟩ := (regularOn_iff _ _ _).1 hr a trivial
        · exact absurd hH (Comi.comi_not_hit_of_strict h2)
        · refine ⟨c, h2, ?_⟩
          rw [h4, Contact.inner_rel_out c _ _ h2.1]; linarith
      have hσa := hσ a c hc
      rw [← hσa] at hpos
      refine ⟨(Real.rpow_pos_of_pos hpos _).le, ?_⟩
      rcases le_or_gt (σ a) 1 with h5 | h5
      · obtain ⟨k, hk, hk'⟩ := exists_nat_pow_near_of_lt_one hpos h5 (by norm_num : (0 : ℝ) < 1 / 4)
          (by norm_num)
        have hxB : x ∈ B k := subset_toMeasurable _ _
          ⟨q, v, hr, hq, hv, a, ha, c, hc, by rw [← hσa]; exact hk'⟩
        calc _ ≤ ENNReal.ofReal (8 ^ (k + 1)) := ENNReal.ofReal_le_ofReal (graz_rpow_le hk)
          _ = (B k).indicator (fun _ => ENNReal.ofReal (8 ^ (k + 1))) x := by
              rw [indicator_of_mem hxB]
          _ ≤ ∑' k : ℕ, (B k).indicator (fun _ => ENNReal.ofReal (8 ^ (k + 1))) x :=
              ENNReal.le_tsum (f := fun k : ℕ =>
                (B k).indicator (fun _ => ENNReal.ofReal (8 ^ (k + 1))) x) k
          _ ≤ g x := le_add_self
      · calc _ ≤ ENNReal.ofReal 1 := ENNReal.ofReal_le_ofReal
              (Real.rpow_le_one_of_one_le_of_nonpos h5.le (by norm_num))
          _ = 1 := ENNReal.ofReal_one
          _ ≤ g x := le_self_add
    change ENNReal.ofReal (∑ᶠ a ∈ S, σ a ^ (-(3 / 2) : ℝ)) ≤ N₁ * g x
    rw [finsum_mem_eq_finite_toFinset_sum _ hSfin, ENNReal.ofReal_sum_of_nonneg fun a ha =>
      (hone a (hSfin.mem_toFinset.1 ha)).1]
    calc _ ≤ ∑ _a ∈ hSfin.toFinset, g x :=
          Finset.sum_le_sum fun a ha => (hone a (hSfin.mem_toFinset.1 ha)).2
      _ = hSfin.toFinset.card * g x := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ N₁ * g x := by
          gcongr
          refine (Finset.card_le_card fun a ha => ?_).trans hF
          exact hSF (hSfin.mem_toFinset.1 ha)

end Graz

alias exists_grazing_majorant := Graz.exists_grazing_majorant

end Model

end HardBallsBox
