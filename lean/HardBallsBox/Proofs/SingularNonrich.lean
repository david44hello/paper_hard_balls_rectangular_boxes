-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.MultipleSingularities
public import HardBallsBox.Proofs.SingularNull
public import HardBallsBox.Proofs.WallTransport

/-!
# States on a singular trajectory that is not rich

A state whose past contains a simple singularity is an analytic function of the outgoing singular
state, the elapsed time and the speed, for each of the countably many lists of contacts. Hence the
states with a non-rich forward orbit after such a singularity form a null set in the dimension of the
hypersurfaces, when the non-rich forward orbits are a null set of the outgoing section.

Let `Z` be the set of the interior states that left a simple singularity at most `m` time units ago and
have no box-rich block after the time `a`. A state in the closure of `Z` with at most one singularity
belongs to `Z`: a regular past over the last `m` time units would persist for all nearby states, and so
would a box-rich block. Hence the closure of `Z` is null as well, up to the closed null sets that
cover the states with more than one singularity. Time reversal gives the states whose singularity lies
in the future.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal ContDiff

namespace Model

namespace Srch

open Tran

/-! ### Hausdorff measures of products with a line and of locally Lipschitz images -/

section Measure

variable {X Y : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
  [SecondCountableTopology X] [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/-- A null set has countable covers with a small sum of the powers of the diameters. -/
theorem srch_exists_cover {d : ℝ} (hd : 0 < d) {A : Set X} (h : μH[d] A = 0) {ε : ℝ≥0∞}
    (hε : 0 < ε) :
    ∃ t : ℕ → Set X, A ⊆ ⋃ n, t n ∧ ∑' n, Metric.ediam (t n) ^ d < ε := by
  have h1 := Measure.hausdorffMeasure_apply d A
  rw [h] at h1
  have h2 := (le_iSup₂ (f := fun (r : ℝ≥0∞) (_ : 0 < r) => ⨅ (t : ℕ → Set X) (_ : A ⊆ ⋃ n, t n)
    (_ : ∀ n, Metric.ediam (t n) ≤ r), ∑' n, ⨆ _ : (t n).Nonempty, Metric.ediam (t n) ^ d) 1
    one_pos).trans h1.ge
  have h3 := h2.trans_lt hε
  simp only [iInf_lt_iff] at h3
  obtain ⟨t, h4, -, h5⟩ := h3
  refine ⟨t, h4, (_root_.tsum_le_tsum fun n => ?_).trans_lt h5⟩
  rcases (t n).eq_empty_or_nonempty with h6 | h6
  · rw [h6, Metric.ediam_empty, ENNReal.zero_rpow_of_pos hd]; exact zero_le
  · exact le_iSup (fun _ : (t n).Nonempty => Metric.ediam (t n) ^ d) h6

/-- A cover of the product with an interval of length one by small sets. -/
theorem srch_exists_cover_prod {d : ℝ} (hd : 0 < d) {A : Set X} (h : μH[d] A = 0) (a : ℝ) {r : ℝ}
    (hr : 0 < r) (hr1 : r ≤ 1) :
    ∃ (κ : Type) (_ : Countable κ) (S : κ → Set (X × ℝ)), A ×ˢ Icc a (a + 1) ⊆ ⋃ i, S i ∧
      (∀ i, Metric.ediam (S i) ≤ ENNReal.ofReal r) ∧
      ∑' i, Metric.ediam (S i) ^ (d + 1) ≤ 2 * ENNReal.ofReal r ^ d := by
  have hR0 : (0 : ℝ≥0∞) < ENNReal.ofReal r ^ d :=
    ENNReal.rpow_pos (ENNReal.ofReal_pos.2 hr) ENNReal.ofReal_ne_top
  have hRt : ENNReal.ofReal r ^ d ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg hd.le ENNReal.ofReal_ne_top
  set R := ENNReal.ofReal r ^ d with hR
  have hhalf : 0 < R / 2 := ENNReal.half_pos hR0.ne'
  obtain ⟨t, ht, hsum⟩ := srch_exists_cover hd h hhalf
  obtain ⟨e, he, hes⟩ := ENNReal.exists_pos_sum_of_countable' hhalf.ne' ℕ
  -- slightly larger sizes `ρ n > 0` with a small sum of the powers
  set b : ℕ → ℝ≥0∞ := fun n => Metric.ediam (t n) ^ d + e n with hb
  have hbsum : ∑' n, b n ≤ R := by
    rw [hb, _root_.tsum_add]
    exact (add_le_add hsum.le hes.le).trans (ENNReal.add_halves R).le
  have hbR : ∀ n, b n ≤ R := fun n => (_root_.le_tsum b n).trans hbsum
  have hb0 : ∀ n, 0 < b n := fun n => (he n).trans_le le_add_self
  set ρ : ℕ → ℝ≥0∞ := fun n => b n ^ (1 / d) with hρ
  have hρd : ∀ n, ρ n ^ d = b n := fun n => by
    rw [hρ]; simp only
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hd.ne', ENNReal.rpow_one]
  have hρr : ∀ n, ρ n ≤ ENNReal.ofReal r := fun n => by
    rw [← ENNReal.rpow_le_rpow_iff hd, hρd]; exact hbR n
  have hρt : ∀ n, ρ n ≠ ⊤ := fun n => ((hρr n).trans_lt ENNReal.ofReal_lt_top).ne
  have hρ0 : ∀ n, 0 < ρ n := fun n =>
    ENNReal.rpow_pos (hb0 n) ((hbR n).trans_lt hRt.lt_top).ne
  have hdiam : ∀ n, Metric.ediam (t n) ≤ ρ n := fun n => by
    rw [← ENNReal.rpow_le_rpow_iff hd, hρd]; exact le_self_add
  set p : ℕ → ℝ := fun n => (ρ n).toReal with hp
  have hp0 : ∀ n, 0 < p n := fun n => ENNReal.toReal_pos (hρ0 n).ne' (hρt n)
  have hpρ : ∀ n, ENNReal.ofReal (p n) = ρ n := fun n => ENNReal.ofReal_toReal (hρt n)
  have hp1 : ∀ n, p n ≤ 1 := fun n => by
    refine le_trans ?_ hr1
    rw [← ENNReal.ofReal_le_ofReal_iff hr.le, hpρ]; exact hρr n
  set N : ℕ → ℕ := fun n => ⌊(p n)⁻¹⌋₊ + 1 with hN
  have hNp : ∀ n, (N n : ℝ) * p n ≤ 2 := fun n => by
    have h1 : (⌊(p n)⁻¹⌋₊ : ℝ) ≤ (p n)⁻¹ := Nat.floor_le (inv_pos.2 (hp0 n)).le
    have h2 := mul_le_mul_of_nonneg_right h1 (hp0 n).le
    rw [inv_mul_cancel₀ (hp0 n).ne'] at h2
    have h3 : (N n : ℝ) = (⌊(p n)⁻¹⌋₊ : ℝ) + 1 := by simp [hN]
    rw [h3, add_mul, one_mul]
    linarith [hp1 n]
  have hS : ∀ i : (Σ n : ℕ, Fin (N n)), Metric.ediam (t i.1 ×ˢ
      Icc (a + (i.2 : ℕ) * p i.1) (a + ((i.2 : ℕ) + 1) * p i.1)) ≤ ρ i.1 := by
    rintro ⟨n, k⟩
    refine Metric.ediam_le ?_
    rintro ⟨x, u⟩ ⟨hx, hu⟩ ⟨y, w⟩ ⟨hy, hw⟩
    rw [Prod.edist_eq]
    refine max_le ((Metric.edist_le_ediam_of_mem hx hy).trans (hdiam n)) ?_
    rw [edist_dist, ← hpρ n]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [mem_Icc] at hu hw
    rw [Real.dist_eq, abs_le]
    constructor <;> nlinarith [hu.1, hu.2, hw.1, hw.2]
  refine ⟨Σ n : ℕ, Fin (N n), inferInstance, fun i => t i.1 ×ˢ
      Icc (a + (i.2 : ℕ) * p i.1) (a + ((i.2 : ℕ) + 1) * p i.1), ?_,
    fun i => (hS i).trans (hρr _), ?_⟩
  · rintro ⟨x, u⟩ ⟨hx, hu⟩
    obtain ⟨n, hn⟩ := mem_iUnion.1 (ht hx)
    simp only [mem_Icc] at hu
    have h0 : 0 ≤ (u - a) / p n := div_nonneg (by linarith [hu.1]) (hp0 n).le
    have h1 := Nat.floor_le h0
    have h2 := Nat.lt_floor_add_one ((u - a) / p n)
    rw [le_div_iff₀ (hp0 n)] at h1
    rw [div_lt_iff₀ (hp0 n)] at h2
    have h3 : ⌊(u - a) / p n⌋₊ < N n := by
      refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
      rw [div_le_iff₀ (hp0 n), inv_mul_cancel₀ (hp0 n).ne']
      linarith [hu.2]
    refine mem_iUnion.2 ⟨⟨n, ⟨_, h3⟩⟩, hn, ?_⟩
    simp only [mem_Icc]
    constructor <;> linarith
  · rw [_root_.tsum_sigma']
    have h1 : ∀ n, ∑' k : Fin (N n), Metric.ediam (t n ×ˢ
        Icc (a + (k : ℕ) * p n) (a + ((k : ℕ) + 1) * p n)) ^ (d + 1) ≤ 2 * b n := by
      intro n
      calc _ ≤ ∑' _ : Fin (N n), ρ n ^ (d + 1) := _root_.tsum_le_tsum fun k =>
            ENNReal.rpow_le_rpow (hS ⟨n, k⟩) (by linarith)
        _ = (N n * ρ n) * b n := by
            rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
              ENNReal.rpow_add _ _ (hρ0 n).ne' (hρt n), ENNReal.rpow_one, hρd]
            ring
        _ ≤ 2 * b n := by
            refine mul_le_mul_left ?_ _
            rw [← hpρ n, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
            exact (ENNReal.ofReal_le_ofReal (hNp n)).trans (by simp)
    refine (_root_.tsum_le_tsum h1).trans ?_
    rw [ENNReal.tsum_mul_left]
    exact mul_le_mul_right hbsum _

/-- The product of a null set with a line is null in the dimension that is larger by one. -/
theorem srch_null_prod{d : ℝ} (hd : 0 < d) {A : Set X} (h : μH[d] A = 0) :
    μH[d + 1] (A ×ˢ (univ : Set ℝ)) = 0 := by
  have h1 : ∀ a : ℝ, μH[d + 1] (A ×ˢ Icc a (a + 1)) = 0 := by
    intro a
    have hr : ∀ m : ℕ, (0 : ℝ) < 1 / ((m : ℝ) + 1) ∧ 1 / ((m : ℝ) + 1) ≤ 1 := fun m =>
      ⟨by positivity, by
        rw [div_le_one (by positivity)]
        linarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]⟩
    choose κ hκ S h2 h3 h4 using fun m : ℕ =>
      srch_exists_cover_prod hd h a (hr m).1 (hr m).2
    have h5 : Tendsto (fun m : ℕ => ENNReal.ofReal (1 / ((m : ℝ) + 1))) atTop (𝓝 0) := by
      have := ENNReal.tendsto_ofReal (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      rwa [ENNReal.ofReal_zero] at this
    have h6 : Tendsto (fun m : ℕ => 2 * ENNReal.ofReal (1 / ((m : ℝ) + 1)) ^ d) atTop (𝓝 0) := by
      have := ENNReal.Tendsto.const_mul (a := 2) (h5.ennrpow_const d) (Or.inr (by simp))
      rwa [ENNReal.zero_rpow_of_pos hd, mul_zero] at this
    refine le_antisymm ?_ zero_le
    refine (Measure.hausdorffMeasure_le_liminf_tsum (d + 1) _ _ h5 S
      (Eventually.of_forall h3) (Eventually.of_forall h2)).trans ?_
    rw [← h6.liminf_eq]
    exact liminf_le_liminf (Eventually.of_forall h4)
  have h2 : A ×ˢ (univ : Set ℝ) ⊆ ⋃ k : ℤ, A ×ˢ Icc (k : ℝ) (k + 1) := by
    rintro ⟨x, u⟩ ⟨hx, -⟩
    exact mem_iUnion.2 ⟨⌊u⌋, hx, Int.floor_le u, (Int.lt_floor_add_one u).le⟩
  exact measure_mono_null h2 (measure_iUnion_null fun k => h1 k)

/-- The image of a null set under a map that is Lipschitz near each of its points is null. -/
theorem srch_null_image{d : ℝ} (hd : 0 ≤ d) {f : X → Y} {S : Set X}
    (hf : ∀ x ∈ S, ∃ K, ∃ U ∈ 𝓝 x, LipschitzOnWith K f U) (h : μH[d] S = 0) :
    μH[d] (f '' S) = 0 := by
  choose! K U hU hL using hf
  obtain ⟨t, hts, htc, hcov⟩ := TopologicalSpace.countable_cover_nhdsWithin (f := U)
    fun x hx => mem_nhdsWithin_of_mem_nhds (hU x hx)
  have h1 : f '' S ⊆ ⋃ x ∈ t, f '' (S ∩ U x) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, hxy⟩ := mem_iUnion₂.1 (hcov hx)
    exact mem_iUnion₂.2 ⟨y, hy, x, ⟨hx, hxy⟩, rfl⟩
  refine measure_mono_null h1 ((measure_biUnion_null_iff htc).2 fun x hx => ?_)
  refine le_antisymm ((((hL x (hts hx)).mono inter_subset_right).hausdorffMeasure_image_le
    hd).trans ?_) zero_le
  rw [measure_mono_null inter_subset_left h, mul_zero]

/-- The image of a null set, times a plane, under a map that is continuously differentiable at the
points of the set. -/
theorem srch_null_flow {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] (f : (E × ℝ) × ℝ → F) {d : ℝ} (hd : 0 < d) {A : Set E}
    (h : μH[d] A = 0) :
    μH[d + 1 + 1] (f '' {p | p.1.1 ∈ A ∧ ContDiffAt ℝ 1 f p}) = 0 := by
  have h1 : μH[d + 1 + 1] ((A ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) = 0 :=
    srch_null_prod (by linarith) (srch_null_prod hd h)
  have h2 : μH[d + 1 + 1] {p : (E × ℝ) × ℝ | p.1.1 ∈ A ∧ ContDiffAt ℝ 1 f p} = 0 :=
    measure_mono_null (t := (A ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ))
      (fun p hp => ⟨⟨hp.1, mem_univ _⟩, mem_univ _⟩) h1
  have h3 : ∀ p ∈ {p : (E × ℝ) × ℝ | p.1.1 ∈ A ∧ ContDiffAt ℝ 1 f p},
      ∃ K, ∃ U ∈ 𝓝 p, LipschitzOnWith K f U := by
    rintro p ⟨-, hp⟩
    exact hp.exists_lipschitzOnWith
  have h4 : (0 : ℝ) ≤ d + 1 + 1 := by linarith
  exact srch_null_image h4 h3 h2

end Measure

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Sets of symbols -/

/-- A larger set of symbols is box-rich when a smaller one is. -/
theorem srch_boxRich_mono{T T' : Set M.Symbol} (h : T ⊆ T') (hT : M.BoxRich T) : M.BoxRich T' := by
  obtain ⟨h1, h2, h3⟩ := hT
  refine ⟨fun a b => Relation.ReflTransGen.mono (fun u w ⟨e, he, h4⟩ => ⟨e, h he, h4⟩) _ _ (h1 a b),
    ?_, ?_⟩
  · rintro s hs ⟨σ, hσ⟩
    exact h2 s hs ⟨σ, fun e he => hσ e (h he)⟩
  · rintro ⟨h4, h5, h6, ε₀, h7⟩
    exact h3 ⟨h4, h5, h6, ε₀, fun e he => h7 e (h he)⟩

theorem srch_symbolsOn_mono {I J : Set ℝ} (h : I ⊆ J) (q v : ℝ → Conf ι ν) :
    M.symbolsOn I q v ⊆ M.symbolsOn J q v := by
  rintro e ⟨t, ht, h1⟩
  exact ⟨t, h ht, h1⟩

/-! ### Segments of regular trajectories -/

/-- The word of a regular trajectory between two times, the second of which is free. -/
theorem srch_word {q v : ℝ → Conf ι ν} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, M.RegularAt q v t) (hb : M.UStrict (q b)) :
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows (q a) (v a) s l ∧ totalTime s l = b - a ∧
      endState (q a) (v a) s l = (q b, v b) ∧
      ∀ e, (∃ τ ∈ Ioc a b, ∃ c : M.Contact, c.e = e ∧ ‖c.rel (q τ)‖ = 2 * M.radius) ↔
        ∃ x ∈ l, x.1.e = e := by
  have h1 : ∀ t ∈ Icc 0 (b - a), M.RegularAt (fun u => q (u + a)) (fun u => v (u + a)) t := by
    intro t ht
    have h2 := regularAt_affine (x := 1) (a := a) (t := t) one_pos
      (by rw [one_mul]; exact h (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    simpa only [one_mul, one_smul] using h2
  obtain ⟨s, l, hF, hT, hE, hS⟩ := hasWord_zero (sub_pos.2 hab) h1 (by simpa using hb)
  simp only [zero_add, sub_add_cancel, sub_zero] at hF hT hE
  refine ⟨s, l, hF, hT, hE, fun e => ?_⟩
  rw [← hS e]
  constructor
  · rintro ⟨τ, hτ, c, hc, h3⟩
    exact ⟨τ - a, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, c, hc, by simpa using h3⟩
  · rintro ⟨τ, hτ, c, hc, h3⟩
    exact ⟨τ + a, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, c, hc, h3⟩

/-- A word that is followed by a state of a regular trajectory is the word of the trajectory. -/
theorem srch_word_eq {q v : ℝ → Conf ι ν} {a b : ℝ} (hab : a < b)
    (h : ∀ t ∈ Icc a b, M.RegularAt q v t) (ha : M.UStrict (q a)) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows (q a) (v a) s l) (hT : totalTime s l = b - a) :
    endState (q a) (v a) s l = (q b, v b) ∧ M.UStrict (q b) ∧
      ∀ e, (∃ τ ∈ Ioc a b, ∃ c : M.Contact, c.e = e ∧ ‖c.rel (q τ)‖ = 2 * M.radius) ↔
        ∃ x ∈ l, x.1.e = e := by
  have h1 : ∀ t ∈ Icc 0 (totalTime s l),
      M.RegularAt (fun u => q (u + a)) (fun u => v (u + a)) t := by
    intro t ht
    rw [hT] at ht
    have h2 := regularAt_affine (x := 1) (a := a) (t := t) one_pos
      (by rw [one_mul]; exact h (t + a) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    simpa only [one_mul, one_smul] using h2
  have h2 := Follows.stab_endState_eq ((regularOn_iff _ _ _).2 h1) (by simpa using ha)
    (s := s) (l := l) (by simpa using hF)
  simp only [zero_add, hT, sub_add_cancel] at h2
  have h3 : M.UStrict (q b) := by
    have := hF.stab_strict_end
    rwa [h2] at this
  obtain ⟨s', l', hF', hT', -, hS'⟩ := srch_word hab h h3
  obtain ⟨rfl, rfl⟩ := hF.stab_unique _ _ _ _ _ _ hF' (hT.trans hT'.symm)
  exact ⟨h2, h3, hS'⟩

/-- After every regular time a trajectory is free for a short time. -/
theorem srch_free_right {q v : ℝ → Conf ι ν} {t b : ℝ} (htb : t < b)
    (h : ∀ u ∈ Ioo t b, M.RegularAt q v u) {ε : ℝ} (hε : 0 < ε)
    (hr : ∀ u ∈ Ico t (t + ε), v u = v t) :
    ∃ δ > 0, t + δ ≤ b ∧ ∀ u ∈ Ioo t (t + δ), M.UStrict (q u) := by
  refine ⟨min ε (b - t), lt_min hε (sub_pos.2 htb), by linarith [min_le_right ε (b - t)],
    fun u hu => ?_⟩
  have h1 : u < t + ε := by linarith [hu.2, min_le_left ε (b - t)]
  have h2 : u < b := by linarith [hu.2, min_le_right ε (b - t)]
  refine (h u ⟨hu.1, h2⟩).strict hu.1 fun w hw => ?_
  rw [hr w ⟨hw.1.le, hw.2.trans h1⟩, hr u ⟨hu.1.le, h1⟩]

/-- Regular trajectories are determined by one state also in the past. -/
theorem srch_past_unique {q v q' v' : ℝ → Conf ι ν} {t₀ b : ℝ}
    (h : ∀ t ∈ Ioc t₀ b, M.RegularAt q v t) (h' : ∀ t ∈ Ioc t₀ b, M.RegularAt q' v' t)
    (hq : q b = q' b) (hv : v b = v' b) : ∀ t ∈ Ioc t₀ b, q t = q' t ∧ v t = v' t := by
  by_contra hcon
  push Not at hcon
  obtain ⟨τ₀, hτ₀, hne⟩ := hcon
  set S : Set ℝ := {τ | τ ∈ Ioc t₀ b ∧ ¬ (q τ = q' τ ∧ v τ = v' τ)} with hS
  have hbdd : BddAbove S := ⟨b, fun a ha => ha.1.2⟩
  have hmem : τ₀ ∈ S := ⟨hτ₀, fun h1 => hne h1.1 h1.2⟩
  have hneS : S.Nonempty := ⟨τ₀, hmem⟩
  set m := sSup S with hm
  have hmb : m ≤ b := csSup_le hneS fun a ha => ha.1.2
  have htm : t₀ < m := hτ₀.1.trans_le (le_csSup hbdd hmem)
  have hafter : ∀ u ∈ Ioc m b, q u = q' u ∧ v u = v' u := by
    intro u hu
    by_contra h1
    exact absurd (le_csSup hbdd ⟨⟨htm.trans hu.1, hu.2⟩, h1⟩) (not_le.2 hu.1)
  obtain ⟨vm, ε, hε, hl, hr, hc⟩ := h m ⟨htm, hmb⟩
  obtain ⟨vm', ε', hε', hl', hr', hc'⟩ := h' m ⟨htm, hmb⟩
  have hat : q m = q' m ∧ v m = v' m := by
    rcases hmb.eq_or_lt with h1 | h1
    · rw [h1]; exact ⟨hq, hv⟩
    · obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min h1 (lt_min (lt_add_of_pos_right m hε)
        (lt_add_of_pos_right m hε')))
      obtain ⟨g1, g2⟩ := hafter u ⟨hu1, (hu2.trans_le (min_le_left _ _)).le⟩
      have hu3 := hu2.trans_le (min_le_right _ _)
      obtain ⟨g3, g4⟩ := hr u ⟨hu1.le, hu3.trans_le (min_le_left _ _)⟩
      obtain ⟨g3', g4'⟩ := hr' u ⟨hu1.le, hu3.trans_le (min_le_right _ _)⟩
      have g5 : v m = v' m := by rw [← g3, ← g3', g2]
      refine ⟨?_, g5⟩
      rw [g4, g4', g5] at g1
      exact add_right_cancel g1
  have hvm : vm = vm' := by
    rw [← hat.1, ← hat.2] at hc'
    rcases hc with ⟨h7, h8⟩ | ⟨c, h7, h8, h9⟩ <;> rcases hc' with ⟨h7', h8'⟩ | ⟨c', h7', h8', h9'⟩
    · rw [← h7, ← h7']
    · exact absurd h8 (stab_not_strict h7')
    · exact absurd h8' (stab_not_strict h7)
    · have hcc : c = c' := by
        by_contra hne
        exact (h7'.2 c hne).ne' h7.1
      subst hcc
      rw [← out_out c (q m) vm h7.1, ← h9, h9', out_out c _ _ h7.1]
  obtain ⟨u, hu, hu1⟩ := exists_lt_of_lt_csSup hneS
    (max_lt (sub_lt_self m hε) (sub_lt_self m hε'))
  rcases (le_csSup hbdd hu).eq_or_lt with h1 | h1
  · have h2 : u = m := h1
    rw [h2] at hu
    exact hu.2 hat
  · obtain ⟨g3, g4⟩ := hl u ⟨(le_max_left _ _).trans_lt hu1, h1⟩
    obtain ⟨g3', g4'⟩ := hl' u ⟨(le_max_right _ _).trans_lt hu1, h1⟩
    exact hu.2 ⟨by rw [g4, g4', hat.1, hvm], by rw [g3, g3', hvm]⟩

/-- A regular time is not a simple singularity. -/
theorem srch_not_singular {q v : ℝ → Conf ι ν} {t : ℝ} (h : M.RegularAt q v t) :
    ¬ M.SimpleSingular (q t) (v t) := by
  obtain ⟨vm, ε, -, -, -, h1⟩ := h
  have h2 : ∀ c : M.Contact, ‖c.rel (q t)‖ = 2 * M.radius →
      c.Only (q t) ∧ 0 < inner ℝ (c.rel (q t)) (c.e.relVel (v t)) := by
    intro c hc
    rcases h1 with ⟨-, h1⟩ | ⟨c', h3, h4, h5⟩
    · exact absurd hc (h1 c).ne'
    have hcc : c = c' := by
      by_contra hne
      exact (h3.2 c hne).ne' hc
    subst hcc
    refine ⟨h3, ?_⟩
    rw [h5, c.inner_rel_out _ _ hc]
    linarith
  rintro (⟨c, h3, h4, -⟩ | ⟨c₁, c₂, h3, h4, h5, -⟩)
  · exact (h2 c h3.1).2.ne' h4
  · exact ((h2 c₁ h4).1.2 c₂ h3.symm).ne' h5

/-- At a simple singularity something is touched. -/
theorem srch_singular_not_strict {q V : Conf ι ν} (h : M.SimpleSingular q V) : ¬ M.UStrict q := by
  intro h1
  rcases h with ⟨c, h2, -⟩ | ⟨c, -, -, h2, -⟩
  · exact stab_not_strict h2 h1
  · exact (h1 c).ne' h2

/-- The initial velocity of a word belongs to `𝒵` when the final one does. -/
theorem srch_mem_back (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ), Follows q V s l →
    (endState q V s l).2 ∈ M.velSpace → V ∈ M.velSpace := by
  induction l with
  | nil => intro q V s _ h; exact h
  | cons a l ih =>
    rintro q V s ⟨-, -, h1, -, h2⟩ h
    rw [← out_out a.1 (q + s • V) V h1.1]
    exact out_mem _ _ (ih _ _ _ h2 h)

theorem srch_simpleSingular_smul {q V : Conf ι ν} {x : ℝ} (hx : 0 < x) (h : M.SimpleSingular q V) :
    M.SimpleSingular q (x • V) := by
  have h1 : ∀ c : M.Contact, inner ℝ (c.rel q) (c.e.relVel (x • V)) =
      x * inner ℝ (c.rel q) (c.e.relVel V) := fun c => by rw [map_smul, real_inner_smul_right]
  rcases h with ⟨c, h2, h3, h4⟩ | ⟨c₁, c₂, h2, h3, h4, h5, h6, h7, h8⟩
  · exact Or.inl ⟨c, h2, by rw [h1, h3, mul_zero], by
      rw [map_smul]; exact smul_ne_zero hx.ne' h4⟩
  · exact Or.inr ⟨c₁, c₂, h2, h3, h4, h5, h6, by rw [h1]; exact mul_pos hx h7,
      by rw [h1]; exact mul_pos hx h8⟩

/-- Time reversal on an open set of times; the velocity at the other times is a given one. -/
theorem srch_exists_reversed {q v : ℝ → Conf ι ν} {I : Set ℝ} (hI : IsOpen I)
    (H : ∀ t ∈ I, M.RegularAt q v t) (W : Conf ι ν) :
    ∃ w : ℝ → Conf ι ν, (∀ t, -t ∈ I → M.RegularAt (fun u => q (-u)) w t) ∧
      (∀ t, -t ∈ I → M.UStrict (q (-t)) → w t = -v (-t)) ∧ ∀ t, -t ∉ I → w t = W := by
  classical
  choose! vl ε₀ hε₀ hl₀ hr₀ hc using H
  have hsmall : ∀ t ∈ I, ∃ δ > 0, δ ≤ ε₀ t ∧ Ioo (t - δ) (t + δ) ⊆ I := by
    intro t ht
    obtain ⟨δ, hδ, h1⟩ := Metric.isOpen_iff.1 hI t ht
    refine ⟨min δ (ε₀ t), lt_min hδ (hε₀ t ht), min_le_right _ _, fun u hu => h1 ?_⟩
    rw [Real.ball_eq_Ioo]
    exact ⟨by linarith [hu.1, min_le_left δ (ε₀ t)], by linarith [hu.2, min_le_left δ (ε₀ t)]⟩
  choose! ε hε hεle hεI using hsmall
  have hl : ∀ t ∈ I, ∀ u ∈ Ioo (t - ε t) t, v u = vl t ∧ q u = q t + (u - t) • vl t :=
    fun t ht u hu => hl₀ t ht u ⟨by linarith [hu.1, hεle t ht], hu.2⟩
  have hr : ∀ t ∈ I, ∀ u ∈ Ico t (t + ε t), v u = v t ∧ q u = q t + (u - t) • v t :=
    fun t ht u hu => hr₀ t ht u ⟨hu.1, by linarith [hu.2, hεle t ht]⟩
  -- the left velocity on the two sides of a time
  have hL : ∀ t ∈ I, ∀ u ∈ Ioo (t - ε t) t, u ∈ I ∧ vl u = vl t := by
    intro t ht u hu
    have huI : u ∈ I := hεI t ht ⟨hu.1, by linarith [hu.2, hε t ht]⟩
    obtain ⟨w, hw1, hw2⟩ := exists_between (max_lt hu.1 (sub_lt_self u (hε u huI)))
    exact ⟨huI, by rw [← (hl u huI w ⟨(le_max_right _ _).trans_lt hw1, hw2⟩).1,
      (hl t ht w ⟨(le_max_left _ _).trans_lt hw1, hw2.trans hu.2⟩).1]⟩
  have hR : ∀ t ∈ I, ∀ u ∈ Ioo t (t + ε t), u ∈ I ∧ vl u = v t := by
    intro t ht u hu
    have huI : u ∈ I := hεI t ht ⟨by linarith [hu.1, hε t ht], hu.2⟩
    obtain ⟨w, hw1, hw2⟩ := exists_between (max_lt hu.1 (sub_lt_self u (hε u huI)))
    exact ⟨huI, by rw [← (hl u huI w ⟨(le_max_right _ _).trans_lt hw1, hw2⟩).1,
      (hr t ht w ⟨((le_max_left _ _).trans_lt hw1).le, hw2.trans hu.2⟩).1]⟩
  set w : ℝ → Conf ι ν := fun u => if -u ∈ I then -vl (-u) else W with hw
  have hwI : ∀ u, -u ∈ I → w u = -vl (-u) := fun u hu => by simp only [hw, hu, ite_true]
  refine ⟨w, fun t ht => ⟨-v (-t), ε (-t), hε _ ht, fun u hu => ⟨?_, ?_⟩,
    fun u hu => ⟨?_, ?_⟩, ?_⟩, fun t ht hs => ?_, fun t ht => by simp only [hw, ht, ite_false]⟩
  · obtain ⟨g1, g2⟩ := hR (-t) ht (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    rw [hwI u g1, g2]
  · simp only [(hr (-t) ht (-u) ⟨by linarith [hu.2], by linarith [hu.1]⟩).2]; module
  · rcases hu.1.eq_or_lt with rfl | h
    · rfl
    · obtain ⟨g1, g2⟩ := hL (-t) ht (-u) ⟨by linarith [hu.2], by linarith⟩
      rw [hwI u g1, hwI t ht, g2]
  · rcases hu.1.eq_or_lt with rfl | h
    · simp
    · rw [hwI t ht]
      simp only [(hl (-t) ht (-u) ⟨by linarith [hu.2], by linarith⟩).2]; module
  · rw [hwI t ht]
    rcases hc (-t) ht with ⟨h3, h4⟩ | ⟨c, h3, h4, h5⟩
    · exact Or.inl ⟨by rw [h3], h4⟩
    · refine Or.inr ⟨c, h3, ?_, ?_⟩
      · rw [map_neg, inner_neg_right, h5, c.inner_rel_out _ _ h3.1]
        simpa using h4
      · rw [h5, out_neg, out_out c _ _ h3.1]
  · rw [hwI t ht]
    rcases hc (-t) ht with ⟨h3, -⟩ | ⟨c, h3, -, -⟩
    · rw [h3]
    · exact absurd hs (stab_not_strict h3)

/-! ### States after a singularity with a poor future -/

variable (M) in
/-- The interior states that left a simple singularity at most `m` time units ago, have a regular
trajectory since then, and have no box-rich block after the time `a`. -/
@[expose] def SrchPoor (m a : ℕ) : Set M.LState :=
  {x | x ∈ M.interiorStates ∧ ∃ (q v : ℝ → Conf ι ν) (t₀ : ℝ), -(m : ℝ) ≤ t₀ ∧ t₀ < 0 ∧
    q 0 = x.1 ∧ v 0 = x.2.1 ∧ (∀ t > t₀, M.RegularAt q v t) ∧
    (∃ ε > 0, ∀ u ∈ Ico t₀ (t₀ + ε), v u = v t₀ ∧ q u = q t₀ + (u - t₀) • v t₀) ∧
    M.SimpleSingular (q t₀) (v t₀) ∧ ∀ b > (a : ℝ), ¬ M.BoxRich (M.symbolsOn (Ioc (a : ℝ) b) q v)}

/-- The outgoing singular state, normalized to energy `1/2`, belongs to the non-rich ones, and the
state is its image after some time, for some speed. -/
theorem srch_poor_source {m a : ℕ} {x : M.LState} (hx : x ∈ SrchPoor M m a) :
    ∃ (ζ : Conf ι ν × Conf ι ν) (τ c : ℝ) (cs : List M.Contact), ζ ∈ M.nonrichOutgoing ∧
      endMap cs ((ζ.1, c • ζ.2), τ) = (x.1, x.2.1) ∧
      ContDiffAt ℝ ω (endMap cs) ((ζ.1, c • ζ.2), τ) := by
  obtain ⟨⟨hx1, hx2⟩, q, v, t₀, -, ht₀, hq, hv, hreg, ⟨ε, hε, hfl⟩, hsing, hpoor⟩ := hx
  have hV : 0 < M.massNorm x.2.1 := massNorm_pos fun h => hx2 (Subtype.ext h)
  have hVsq : M.massNorm x.2.1 ^ 2 = M.massInner x.2.1 x.2.1 := Real.sq_sqrt (mInner_self_nonneg _)
  set c := M.massNorm x.2.1 with hc
  obtain ⟨δ, hδ, hδ0, hδs⟩ := srch_free_right ht₀ (fun u hu => hreg u hu.1) hε
    fun u hu => (hfl u hu).1
  -- a free time shortly after the singularity
  obtain ⟨κ, hκ, hκ1⟩ := exists_between (lt_min hδ hε)
  have hκδ : κ < δ := hκ1.trans_le (min_le_left _ _)
  have hκε : κ < ε := hκ1.trans_le (min_le_right _ _)
  obtain ⟨g1, g2⟩ := hfl (t₀ + κ) ⟨by linarith, by linarith⟩
  rw [add_sub_cancel_left] at g2
  obtain ⟨s, l, hF, hT, hE, -⟩ := srch_word (a := t₀ + κ) (b := 0) (by linarith)
    (fun t ht => hreg t (by linarith [ht.1])) (by rw [hq]; exact hx1)
  rw [g1, g2] at hF hE
  obtain ⟨hF', hE'⟩ := hF.prolong hκ fun u hu => by
    have h1 := (hfl (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩).2
    rw [add_sub_cancel_left] at h1
    rw [← h1]
    exact hδs _ ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have hT' : totalTime (κ + s) l = -t₀ := by
    have : totalTime (κ + s) l = κ + totalTime s l := by simp only [totalTime]; ring
    rw [this, hT]; ring
  obtain ⟨k1, k2⟩ := endMap_follows l _ _ _ hF'
  have hend : endState (q t₀) (v t₀) (κ + s) l = (x.1, x.2.1) := by rw [hE', hE, hq, hv]
  rw [hT'] at k1 k2
  have hcv : c • c⁻¹ • v t₀ = v t₀ := by rw [smul_smul, mul_inv_cancel₀ hV.ne', one_smul]
  have hmem : v t₀ ∈ M.velSpace :=
    srch_mem_back l _ _ _ hF' (by rw [hend]; exact x.2.2)
  have hreg' : M.IsURegularTrajectoryOn (Ioi 0) (fun u => q (c⁻¹ * u + t₀))
      (fun u => c⁻¹ • v (c⁻¹ * u + t₀)) := by
    refine (regularOn_iff _ _ _).2 fun t ht => regularAt_affine (inv_pos.2 hV) (hreg _ ?_)
    have := mul_pos (inv_pos.2 hV) ht
    linarith
  refine ⟨(q t₀, c⁻¹ • v t₀), -t₀, c, l.map Prod.fst, ⟨⟨M.velSpace.smul_mem _ hmem, ?_,
    srch_simpleSingular_smul (inv_pos.2 hV) hsing⟩, fun u => q (c⁻¹ * u + t₀),
    fun u => c⁻¹ • v (c⁻¹ * u + t₀), ⟨by simp, ⟨c * ε, mul_pos hV hε, fun u hu => ?_⟩, hreg'⟩, ?_⟩,
    ?_, ?_⟩
  · have h1 := endState_massInner l _ _ _ hF'
    rw [hend] at h1
    simp only at h1
    simp only [kinetic]
    rw [mInner_smul_left, mInner_smul_right, ← h1, ← hVsq]
    field_simp
  · have h1 : c⁻¹ * u + t₀ ∈ Ico t₀ (t₀ + ε) := by
      have h2 := mul_nonneg (inv_pos.2 hV).le hu.1
      have h3 : c⁻¹ * u < ε := (inv_mul_lt_iff₀ hV).2 hu.2
      exact ⟨by linarith, by linarith⟩
    obtain ⟨h2, h3⟩ := hfl _ h1
    refine ⟨by simp only [h2, mul_zero, zero_add], ?_⟩
    simp only [h3, mul_zero, zero_add]
    module
  · intro hR
    obtain ⟨b, hb, hb'⟩ := hR (c * (a - t₀))
    have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
    have h0 : 0 ≤ c * (a - t₀) := mul_nonneg hV.le (by linarith)
    refine hpoor (c⁻¹ * b + t₀) ?_ (srch_boxRich_mono ?_ hb')
    · have := (lt_inv_mul_iff₀ hV).2 hb
      linarith
    · intro e he
      rw [mem_symbolsOn_iff (J := Ioc (c * (a - t₀)) b) hreg' (fun τ hτ => h0.trans_lt hτ.1)] at he
      obtain ⟨τ, hτ, c', hc', h1⟩ := he
      refine (mem_symbolsOn_iff (J := Ioc (a : ℝ) (c⁻¹ * b + t₀))
        ((regularOn_iff (Ioi t₀) q v).2 hreg)
        (fun τ hτ => ht₀.trans_le (ha.trans hτ.1.le)) e).2 ⟨_, ⟨?_, ?_⟩, c', hc', h1⟩
      · have := (lt_inv_mul_iff₀ hV).2 hτ.1
        linarith
      · have := mul_le_mul_of_nonneg_left hτ.2 (inv_pos.2 hV).le
        linarith
  · simp only [hcv]; rw [k1, hend]
  · simp only [hcv]; exact k2

/-- The dimension of the singular section is positive. -/
theorem srch_dim_pos (M : Model ι ν) (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) :
    (0 : ℝ) < (Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3 := by
  have h1 : Module.finrank ℝ (Conf ι ν) = Fintype.card ι * ν := by
    rw [Module.finrank_pi_fintype]; simp
  have h2 : 4 ≤ Fintype.card ι * ν := by nlinarith
  have h3 : (4 : ℝ) ≤ Module.finrank ℝ (Conf ι ν) := by rw [h1]; exact_mod_cast h2
  have h4 : (0 : ℝ) ≤ Module.finrank ℝ M.velSpace := Nat.cast_nonneg _
  linarith

/-- The inclusion of the lifted states is an isometry. -/
theorem srch_isometry (M : Model ι ν) :
    Isometry fun x : M.LState => ((x.1, x.2.1) : Conf ι ν × Conf ι ν) := by
  intro x y
  rw [Prod.edist_eq, Prod.edist_eq, Subtype.edist_eq]

variable (M) in
/-- The state after the hits of the contacts of a list, as a function of the normalized initial state,
the time and the speed. -/
@[expose] noncomputable def srchFlow (cs : List M.Contact)
    (p : ((Conf ι ν × Conf ι ν) × ℝ) × ℝ) : Conf ι ν × Conf ι ν :=
  endMap cs ((p.1.1.1, p.2 • p.1.1.2), p.1.2)

theorem srchFlow_contDiffAt {cs : List M.Contact} {ζ : Conf ι ν × Conf ι ν} {τ c : ℝ}
    (h : ContDiffAt ℝ ω (endMap cs) ((ζ.1, c • ζ.2), τ)) :
    ContDiffAt ℝ 1 (srchFlow M cs) ((ζ, τ), c) := by
  have h5 : ContDiff ℝ 1 fun p : ((Conf ι ν × Conf ι ν) × ℝ) × ℝ =>
      ((p.1.1.1, p.2 • p.1.1.2), p.1.2) := by fun_prop
  exact ContDiffAt.comp (g := endMap cs) ((ζ, τ), c) (h.of_le le_top) h5.contDiffAt

/-- The states with a poor future are null in the dimension of the hypersurfaces. -/
theorem srch_poor_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (h : M.SectionNull M.nonrichOutgoing)
    (m a : ℕ) : μH[(Module.finrank ℝ M.LState : ℝ) - 1] (SrchPoor M m a) = 0 := by
  have hcount := Brid.countable_contact M
  unfold SectionNull at h
  have hdim := srch_dim_pos M hν hN
  have hd : (Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3 + 1 + 1 =
      (Module.finrank ℝ M.LState : ℝ) - 1 := by
    rw [Module.finrank_prod]; push_cast; ring
  rw [← hd]
  generalize (Module.finrank ℝ (Conf ι ν) + Module.finrank ℝ M.velSpace : ℝ) - 3 = d
    at hdim h
  rw [← (srch_isometry M).hausdorffMeasure_image (Or.inl (by linarith))]
  refine measure_mono_null (t := ⋃ cs, srchFlow M cs ''
    {p | p.1.1 ∈ M.nonrichOutgoing ∧ ContDiffAt ℝ 1 (srchFlow M cs) p}) ?_
    (measure_iUnion_null fun cs => srch_null_flow (srchFlow M cs) hdim h)
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨ζ, τ, c, cs, h2, h3, h4⟩ := srch_poor_source hx
  exact mem_iUnion.2 ⟨cs, ((ζ, τ), c), ⟨h2, srchFlow_contDiffAt h4⟩, h3⟩

/-- A regular past persists: it excludes singularities of the nearby states. -/
theorem srch_past_persist {x : M.LState} (hx : x ∈ M.interiorStates) {m : ℕ} (a : ℕ)
    {q v : ℝ → Conf ι ν} (hq : q 0 = x.1) (hv : v 0 = x.2.1) {t₀ : ℝ} (ht₀ : t₀ < -(m : ℝ))
    (h : ∀ t ∈ Ioc t₀ 0, M.RegularAt q v t) : ∀ᶠ y in 𝓝 x, y ∉ SrchPoor M m a := by
  -- a free time before `-m`
  obtain ⟨t₁, ht₁, ht₁'⟩ := exists_between ht₀
  have hm0 : -(m : ℝ) ≤ 0 := by simp
  obtain ⟨-, ε, hε, -, hr, -⟩ := h t₁ ⟨ht₁, by linarith⟩
  obtain ⟨δ, hδ, hδ1, hδs⟩ := srch_free_right ht₁'
    (fun u hu => h u ⟨ht₁.trans hu.1, by linarith [hu.2]⟩) hε fun u hu => (hr u hu).1
  obtain ⟨a₁, ha₁, ha₁'⟩ := exists_between (lt_add_of_pos_right t₁ hδ)
  have hz := hδs a₁ ⟨ha₁, ha₁'⟩
  have ha₁m : a₁ < -(m : ℝ) := ha₁'.trans_le hδ1
  have ha₁0 : a₁ < 0 := ha₁m.trans_le hm0
  obtain ⟨s, l, hF, hT, hE, -⟩ := srch_word (q := q) (v := v) ha₁0
    (fun t ht => h t ⟨(ht₁.trans ha₁).trans_le ht.1, ht.2⟩) (by rw [hq]; exact hx.1)
  have hmem : v a₁ ∈ M.velSpace := srch_mem_back l _ _ _ hF (by rw [hE, hv]; exact x.2.2)
  -- the states near `x` come from states near the state at that time
  obtain ⟨Φ, hΦ⟩ := exists_transportMap (M := M) (l.map Prod.fst) (0 - a₁)
  let z : M.LState := (q a₁, ⟨v a₁, hmem⟩)
  obtain ⟨g1, g2, ⟨f, g3, -⟩, -⟩ := hΦ z s l hz rfl hF hT
  have hΦz : Φ z = x := by
    have h1 : endState z.1 z.2.1 s l = (x.1, x.2.1) := by rw [← hq, ← hv]; exact hE
    rw [h1] at g1
    exact Prod.ext (Prod.ext_iff.1 g1).1 (Subtype.ext (Prod.ext_iff.1 g1).2)
  have hmap : Filter.map Φ (𝓝 z) = 𝓝 x := by
    rw [← hΦz]; exact (g2.hasStrictFDerivAt g3 (by simp)).map_nhds_eq_of_equiv
  rw [← hmap, eventually_map]
  have hj : Continuous fun y : M.LState => ((y.1, y.2.1) : Conf ι ν × Conf ι ν) := by fun_prop
  filter_upwards [(hj.tendsto z).eventually (eventually_follows hF hz)] with y hy
  obtain ⟨hy0, s', l', k1, k2, k3⟩ := hy
  obtain ⟨e1, -⟩ := hΦ y s' l' hy0 k1 k2 (k3.trans hT)
  rintro ⟨-, qy, vy, t₂, p1, p2, p3, p4, p5, ⟨ε', hε', p6⟩, p7, -⟩
  obtain ⟨q', v', r1, r2, r3, r4⟩ := exists_trajectory_of_follows hy0 k2
  rw [k3, hT] at r1 r4
  rw [regularOn_iff] at r1
  have r5 : ∀ t ∈ Icc a₁ 0, M.RegularAt (fun u => q' (u + -a₁)) (fun u => v' (u + -a₁)) t := by
    intro t ht
    have h2 := regularAt_affine (x := 1) (a := -a₁) (t := t) one_pos
      (by rw [one_mul]; exact r1 (t + -a₁) ⟨by linarith [ht.1], by linarith [ht.2]⟩)
    simpa only [one_mul, one_smul] using h2
  have r6 := e1.trans (r4.symm)
  have r7 : qy 0 = q' (0 + -a₁) := by
    rw [p3, ← sub_eq_add_neg]; exact (Prod.ext_iff.1 r6).1
  have r8 : vy 0 = v' (0 + -a₁) := by
    rw [p4, ← sub_eq_add_neg]; exact (Prod.ext_iff.1 r6).2
  have hagree := srch_past_unique (t₀ := t₂) (b := 0) (fun t ht => p5 t ht.1)
    (fun t ht => r5 t ⟨by linarith [ht.1], ht.2⟩) r7 r8
  have r9 := r5 t₂ ⟨by linarith, p2.le⟩
  obtain ⟨-, ε₂, hε₂, -, w1, -⟩ := r9
  obtain ⟨u, hu1, hu2⟩ := exists_between (lt_min p2 (lt_min (lt_add_of_pos_right t₂ hε')
    (lt_add_of_pos_right t₂ hε₂)))
  obtain ⟨c1, c2⟩ := hagree u ⟨hu1, (hu2.trans_le (min_le_left _ _)).le⟩
  have hu3 := hu2.trans_le (min_le_right _ _)
  obtain ⟨d1, d2⟩ := p6 u ⟨hu1.le, hu3.trans_le (min_le_left _ _)⟩
  obtain ⟨d1', d2'⟩ := w1 u ⟨hu1.le, hu3.trans_le (min_le_right _ _)⟩
  have c3 : vy t₂ = v' (t₂ + -a₁) := by rw [← d1, c2]; exact d1'
  have c4 : qy t₂ = q' (t₂ + -a₁) := by
    rw [d2] at c1
    simp only at d2'
    rw [d2', c3] at c1
    exact add_right_cancel c1
  rw [c3, c4] at p7
  exact srch_not_singular (r5 t₂ ⟨by linarith, p2.le⟩) p7

/-- A box-rich block persists. -/
theorem srch_rich_persist {x : M.LState} (hx : x ∈ M.interiorStates) (m a : ℕ)
    {q v : ℝ → Conf ι ν} (hq : q 0 = x.1) (hv : v 0 = x.2.1) (h : ∀ t ≥ 0, M.RegularAt q v t)
    {b : ℝ} (hb : (a : ℝ) < b) (hrich : M.BoxRich (M.symbolsOn (Ioc (a : ℝ) b) q v)) :
    ∀ᶠ y in 𝓝 x, y ∉ SrchPoor M m a := by
  have ha : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  -- free times shortly after `a` and shortly after `b`
  obtain ⟨-, ε, hε, -, hr, -⟩ := h a ha
  obtain ⟨δ, hδ, hδ1, hδs⟩ := srch_free_right hb (fun u hu => h u (ha.trans hu.1.le)) hε
    fun u hu => (hr u hu).1
  obtain ⟨a', ha1, ha2⟩ := exists_between (lt_add_of_pos_right (a : ℝ) hδ)
  obtain ⟨-, ε', hε', -, hr', -⟩ := h b (ha.trans hb.le)
  obtain ⟨δ', hδ', -, hδs'⟩ := srch_free_right (lt_add_one b)
    (fun u hu => h u ((ha.trans hb.le).trans hu.1.le)) hε' fun u hu => (hr' u hu).1
  obtain ⟨b', hb1, hb2⟩ := exists_between (lt_add_of_pos_right b hδ')
  have ha0 : 0 < a' := ha.trans_lt ha1
  have hab : a' < b' := (ha2.trans_le hδ1).trans hb1
  have hs0 : M.UStrict (q 0) := by rw [hq]; exact hx.1
  have hsa : M.UStrict (q a') := hδs a' ⟨ha1, ha2⟩
  obtain ⟨s, l, hF, hT, hE, -⟩ := srch_word (q := q) (v := v) ha0 (fun t ht => h t ht.1) hsa
  obtain ⟨s₂, l₂, hF₂, hT₂, -, hS₂⟩ := srch_word (q := q) (v := v) hab
    (fun t ht => h t (ha0.le.trans ht.1)) (hδs' b' ⟨hb1, hb2⟩)
  obtain ⟨G, hG, hGe, hGn⟩ := follows_persist_strict hF hs0
  have hG2 : ∀ᶠ z in 𝓝 (q 0, v 0), M.UStrict (G z).1 ∧ ∃ s' l',
      l'.map Prod.fst = l₂.map Prod.fst ∧ Follows (G z).1 (G z).2 s' l' ∧
      totalTime s' l' = totalTime s₂ l₂ := by
    have h1 := eventually_follows hF₂ hsa
    rw [← hE, ← hGe] at h1
    exact hG.continuousAt.eventually h1
  have hj : Continuous fun y : M.LState => ((y.1, y.2.1) : Conf ι ν × Conf ι ν) := by fun_prop
  have hjx : ((x.1, x.2.1) : Conf ι ν × Conf ι ν) = (q 0, v 0) := by rw [hq, hv]
  have hj' := hj.tendsto x
  rw [hjx] at hj'
  filter_upwards [hj'.eventually hG2, hj'.eventually hGn] with y hy1 hy2
  obtain ⟨-, s₃, l₃, k1, k2, k3⟩ := hy1
  obtain ⟨m0, s₄, l₄, -, m2, m3, m4⟩ := hy2
  rintro ⟨-, qy, vy, t₁, p1, p2, p3, p4, p5, -, -, p8⟩
  refine p8 b' (ha1.trans hab) (srch_boxRich_mono ?_ hrich)
  rw [← p3, ← p4] at m2 m4 k2
  obtain ⟨n1, n2, -⟩ := srch_word_eq (q := qy) (v := vy) ha0 (fun t ht => p5 t (p2.trans_le ht.1))
    (by rw [p3]; exact m0) m2 (m3.trans hT)
  rw [← m4, n1] at k2
  obtain ⟨-, -, n3⟩ := srch_word_eq (q := qy) (v := vy) hab
    (fun t ht => p5 t (p2.trans (ha0.trans_le ht.1))) n2 k2 (k3.trans hT₂)
  intro e he
  rw [mem_symbolsOn_iff (J := Ioc (a : ℝ) b) ((regularOn_iff (Ici 0) q v).2 h)
    (fun τ hτ => ha.trans hτ.1.le)] at he
  obtain ⟨τ, hτ, c, hc, hcr⟩ := he
  have hτa : a' < τ := by
    by_contra h1
    exact (hδs τ ⟨hτ.1, (not_lt.1 h1).trans_lt ha2⟩ c).ne' hcr
  obtain ⟨w, hw, hwe⟩ := (hS₂ e).1 ⟨τ, ⟨hτa, hτ.2.trans hb1.le⟩, c, hc, hcr⟩
  have hw' : w.1 ∈ l₃.map Prod.fst := by rw [k1]; exact List.mem_map_of_mem hw
  obtain ⟨w₃, hw₃, hw₃'⟩ := List.mem_map.1 hw'
  obtain ⟨τ', hτ', c', hc', hcr'⟩ := (n3 e).2 ⟨w₃, hw₃, by rw [hw₃', hwe]⟩
  exact (mem_symbolsOn_iff (J := Ioc (a : ℝ) b') ((regularOn_iff (Ioi t₁) qy vy).2 p5)
    (fun τ hτ => p2.trans (ha.trans_lt hτ.1)) e).2
      ⟨τ', ⟨ha1.trans hτ'.1, hτ'.2⟩, c', hc', hcr'⟩

/-- The set is closed among the interior states with at most one singularity. -/
theorem srch_poor_closed {x : M.LState} (hx : x ∈ M.interiorStates) (h1 : M.AtMostOneSingularity x)
    {m a : ℕ} (hcl : x ∈ closure (SrchPoor M m a)) : x ∈ SrchPoor M m a := by
  rw [mem_closure_iff_frequently] at hcl
  have hno : ∀ (q v : ℝ → Conf ι ν) (t₁ : ℝ), q 0 = x.1 → v 0 = x.2.1 → t₁ < -(m : ℝ) →
      ¬ ∀ t ∈ Ioc t₁ 0, M.RegularAt q v t := fun q v t₁ h2 h3 h4 h5 =>
    hcl (srch_past_persist hx a h2 h3 h4 h5)
  rcases h1 with ⟨q, v, hreg, h0⟩ | ⟨q, v, t₀, ⟨hl, hr, V, ε, hε, hV1, hV2, hb⟩, h0, -⟩
  · obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h0
    exact absurd (fun t _ => (regularOn_iff _ _ _).1 hreg t (mem_univ t))
      (hno q v (-(m : ℝ) - 1) h2 h3 (by linarith))
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h0
  rw [regularOn_iff] at hl hr
  rcases lt_trichotomy t₀ 0 with ht | ht | ht
  · have ht' : -(m : ℝ) ≤ t₀ := by
      by_contra hc
      exact hno q v t₀ h2 h3 (not_le.1 hc) fun t ht => hr t ht.1
    exact ⟨hx, q, v, t₀, ht', ht, h2, h3, fun t h => hr t h, ⟨ε, hε, hV2⟩, hb.1,
      fun b hb' hrich => hcl (srch_rich_persist hx m a h2 h3 (fun t h => hr t (ht.trans_le h))
        hb' hrich)⟩
  · subst ht
    exact absurd (by rw [show q 0 = x.1 from h2]; exact hx.1) (srch_singular_not_strict hb.1)
  · exact absurd (fun t h => hl t (h.2.trans_lt ht))
      (hno q v (-(m : ℝ) - 1) h2 h3 (by linarith))

/-- A state before a singularity with a poor past belongs, after time reversal, to one of the
sets. -/
theorem srch_poor_rev {x : M.LState} (hx : x ∈ M.interiorStates) {q v : ℝ → Conf ι ν} {t₀ : ℝ}
    (ht₀ : 0 < t₀) (h : M.IsSingularTrajectory q v t₀) (h0 : (q 0, v 0) = (x.1, x.2.1))
    (hr : ¬ M.RichBackward q v) : ∃ m a : ℕ, rev x ∈ SrchPoor M m a := by
  obtain ⟨hl, -, V, ε, hε, hV1, -, hb⟩ := h
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h0
  simp only at h2 h3
  rw [regularOn_iff] at hl
  obtain ⟨w, hw1, hw2, hw3⟩ := srch_exists_reversed isOpen_Iio hl (-V)
  simp only [RichBackward, not_forall, not_exists, not_and] at hr
  obtain ⟨b₀, hb₀⟩ := hr
  obtain ⟨m, hm⟩ := exists_nat_ge t₀
  obtain ⟨a, ha⟩ := exists_nat_ge (-b₀)
  have ha0 : (0 : ℝ) ≤ a := Nat.cast_nonneg a
  have hreg : ∀ t > -t₀, M.RegularAt (fun u => q (-u)) w t := fun t ht =>
    hw1 t (mem_Iio.2 (by linarith))
  have hwt : w (-t₀) = -V := hw3 (-t₀) (by simp)
  refine ⟨m, a, rev_mem.2 hx, fun u => q (-u), w, -t₀, by linarith, by linarith,
    by simpa [rev] using h2, ?_, hreg, ⟨ε, hε, fun u hu => ?_⟩, ?_, fun b hb' hrich => ?_⟩
  · rw [hw2 0 (mem_Iio.2 (by linarith)) (by rw [neg_zero, h2]; exact hx.1), neg_zero, h3]; rfl
  · rw [hwt]
    rcases hu.1.eq_or_lt with hu1 | hu1
    · rw [← hu1]; exact ⟨hwt, by simp⟩
    · have h4 : -u ∈ Ioo (t₀ - ε) t₀ := ⟨by linarith [hu.2], by linarith⟩
      obtain ⟨g1, g2⟩ := hV1 (-u) h4
      have g3 : M.UStrict (q (-u)) := (hl (-u) h4.2).strict h4.1 fun w' hw' => by
        rw [(hV1 w' ⟨hw'.1, hw'.2.trans h4.2⟩).1, g1]
      refine ⟨by rw [hw2 u h4.2 g3, g1], ?_⟩
      simp only [g2, neg_neg]; module
  · simp only [neg_neg, hwt]; exact hb.2.1
  · refine hb₀ (min (-b) b₀ - 1) (by linarith [min_le_right (-b) b₀])
      (srch_boxRich_mono (fun e he => ?_) hrich)
    rw [mem_symbolsOn_iff (J := Ioc (a : ℝ) b) ((regularOn_iff (Ioi (-t₀)) _ w).2 hreg)
      (fun τ hτ => mem_Ioi.2 (by linarith [hτ.1]))] at he
    obtain ⟨τ, hτ, c, hc, hcr⟩ := he
    refine srch_symbolsOn_mono (I := Ioc (min (-b) b₀ - 1) b₀ ∩ Iio t₀) inter_subset_left q v
      ((mem_symbolsOn_iff ((regularOn_iff (Iio t₀) q v).2 hl) inter_subset_right e).2
        ⟨-τ, ⟨⟨?_, ?_⟩, mem_Iio.2 ?_⟩, c, hc, hcr⟩)
    · linarith [min_le_left (-b) b₀, hτ.2]
    · linarith [hτ.1]
    · linarith [hτ.1]

/-- A state after a singularity with a poor future belongs to one of the sets. -/
theorem srch_poor_fwd {x : M.LState} (hx : x ∈ M.interiorStates) {q v : ℝ → Conf ι ν} {t₀ : ℝ}
    (ht₀ : t₀ < 0) (h : M.IsSingularTrajectory q v t₀) (h0 : (q 0, v 0) = (x.1, x.2.1))
    (hr : ¬ M.RichForward q v) : ∃ m a : ℕ, x ∈ SrchPoor M m a := by
  obtain ⟨-, hr', V, ε, hε, -, hV2, hb⟩ := h
  obtain ⟨h2, h3⟩ := Prod.ext_iff.1 h0
  simp only at h2 h3
  rw [regularOn_iff] at hr'
  simp only [RichForward, not_forall, not_exists, not_and] at hr
  obtain ⟨a₀, ha₀⟩ := hr
  obtain ⟨m, hm⟩ := exists_nat_ge (-t₀)
  obtain ⟨a, ha⟩ := exists_nat_ge a₀
  refine ⟨m, a, hx, q, v, t₀, by linarith, ht₀, h2, h3, fun t h => hr' t h, ⟨ε, hε, hV2⟩, hb.1,
    fun b hb' hrich => ha₀ b (by linarith) (srch_boxRich_mono (srch_symbolsOn_mono
      (Ioc_subset_Ioc_left ha) q v) hrich)⟩

/-- The states on a singular trajectory that is not rich in at least one direction are covered by
countably many closed null sets of topological codimension at least two, when the non-rich forward
orbits form a null set of the outgoing section. -/
theorem exists_singular_nonrich_cover (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hM : M.Nondegenerate) {N₀ : ℕ} {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀)
    (h : M.SectionNull M.nonrichOutgoing) :
    ∃ C : ℕ → Set M.LState, (∀ k, IsClosed (C k) ∧
      μH[(Module.finrank ℝ M.LState : ℝ) - 1] (C k) = 0) ∧
      ∀ x ∈ M.interiorStates, (∀ k, x ∉ C k) → ∀ q v t₀, M.IsSingularTrajectory q v t₀ →
        (q 0, v 0) = (x.1, x.2.1) → M.RichForward q v ∨ M.RichBackward q v := by
  obtain ⟨C₀, hC₀, hC₀'⟩ := exists_multiple_singularity_cover hν hN hM hε₀ hcoll
  obtain ⟨F, hF1, hF2, hF3, -⟩ := (isOpen_interiorStates (M := M)).exists_iUnion_isClosed
  let D : ℕ × ℕ × ℕ → Set M.LState := fun i => closure (SrchPoor M i.1 i.2.1 ∩ F i.2.2)
  have hD : ∀ i, D i ⊆ SrchPoor M i.1 i.2.1 ∪ ⋃ k, C₀ k := by
    intro i x hx
    have h1 : x ∈ F i.2.2 := closure_minimal inter_subset_right (hF1 _) hx
    by_cases h2 : ∃ k, x ∈ C₀ k
    · exact Or.inr (mem_iUnion.2 h2)
    · exact Or.inl (srch_poor_closed (hF2 _ h1) (hC₀' x (hF2 _ h1) (not_exists.1 h2))
        (closure_mono inter_subset_left hx))
  have hD0 : ∀ i, μH[(Module.finrank ℝ M.LState : ℝ) - 1] (D i) = 0 := fun i =>
    measure_mono_null (hD i) (measure_union_null (srch_poor_null hν hN h _ _)
      (measure_iUnion_null fun k => (hC₀ k).2))
  have hri : Isometry (rev : M.LState → M.LState) := fun x y => by
    simp only [rev, Prod.edist_eq, edist_neg_neg]
  have hrs : Function.Surjective (rev : M.LState → M.LState) := fun x => ⟨rev x, rev_rev x⟩
  let E : ℕ ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ) → Set M.LState :=
    Sum.elim C₀ (Sum.elim D fun i => rev ⁻¹' D i)
  have hE : ∀ i, IsClosed (E i) ∧ μH[(Module.finrank ℝ M.LState : ℝ) - 1] (E i) = 0 := by
    rintro (k | i | i)
    · exact hC₀ k
    · exact ⟨isClosed_closure, hD0 i⟩
    · refine ⟨isClosed_closure.preimage hri.continuous, ?_⟩
      change μH[_] (rev ⁻¹' D i) = 0
      rw [hri.hausdorffMeasure_preimage (Or.inr hrs)]
      exact measure_mono_null inter_subset_left (hD0 i)
  obtain ⟨g, hg⟩ := exists_surjective_nat (ℕ ⊕ (ℕ × ℕ × ℕ) ⊕ (ℕ × ℕ × ℕ))
  refine ⟨fun k => E (g k), fun k => hE _, fun x hx hxC q v t₀ hs h0 => ?_⟩
  have hxE : ∀ i, x ∉ E i := fun i => by
    obtain ⟨k, rfl⟩ := hg i
    exact hxC k
  -- a state of one of the sets lies in one of the closed pieces
  have hpiece : ∀ y ∈ M.interiorStates, ∀ m a, y ∈ SrchPoor M m a → ∃ i, y ∈ D i := by
    intro y hy m a hym
    rw [← hF3] at hy
    obtain ⟨n, hn⟩ := mem_iUnion.1 hy
    exact ⟨(m, a, n), subset_closure ⟨hym, hn⟩⟩
  by_contra hcon
  rw [not_or] at hcon
  rcases lt_trichotomy t₀ 0 with ht | ht | ht
  · obtain ⟨m, a, h1⟩ := srch_poor_fwd hx ht hs h0 hcon.1
    obtain ⟨i, hi⟩ := hpiece x hx m a h1
    exact hxE (Sum.inr (Sum.inl i)) hi
  · subst ht
    obtain ⟨-, -, V, ε, -, -, -, hb⟩ := hs
    exact srch_singular_not_strict hb.1 (by
      rw [show q 0 = x.1 from (Prod.ext_iff.1 h0).1]; exact hx.1)
  · obtain ⟨m, a, h1⟩ := srch_poor_rev hx ht hs h0 hcon.2
    obtain ⟨i, hi⟩ := hpiece (rev x) (rev_mem.2 hx) m a h1
    exact hxE (Sum.inr (Sum.inr i)) hi

end Srch

alias exists_singular_nonrich_cover := Srch.exists_singular_nonrich_cover

end Model

end HardBallsBox
