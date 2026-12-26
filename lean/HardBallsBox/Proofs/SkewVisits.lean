-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.DistortionDefs
public import HardBallsBox.Proofs.Characters
import all HardBallsBox.Proofs.Characters

/-!
# Visits for a fixed drift

A mixing flow with a reversal and a displacement on a compact abelian group, together with a constant
drift, visits every open set at arbitrarily late times, when finitely many characters of the group
are not trivial on the drift. The bad set of the points without visits is invariant, so its
projections to these characters vanish. A trigonometric polynomial that is close to a bump function
then shows that the bad set is null.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

universe u

/-! ### Eigenfunctions of a mixing flow -/

section Mixing

variable {Y : Type*} [MeasurableSpace Y] {μ : Measure Y} [IsProbabilityMeasure μ] {φ : ℝ → Y → Y}

/-- An invariant set of a mixing flow is null or has full measure. -/
theorem skvi_zero_or_one (hmix : MixingFlow μ φ) {A : Set Y} (hA : MeasurableSet A)
    (h : ∀ t, ∀ᵐ y ∂μ, φ t y ∈ A ↔ y ∈ A) : μ A = 0 ∨ μ A = 1 := by
  have h1 := hmix A A hA hA
  have h2 : ∀ t, μ (A ∩ φ t ⁻¹' A) = μ A := fun t => measure_congr (by
    filter_upwards [h t] with y hy
    exact ⟨fun hh => hh.1, fun hh => ⟨hh, hy.2 hh⟩⟩)
  simp only [h2] at h1
  have h3 : μ A = μ A * μ A := tendsto_nhds_unique tendsto_const_nhds h1
  by_cases h0 : μ A = 0
  · exact Or.inl h0
  · refine Or.inr ((ENNReal.mul_right_inj h0 (measure_ne_top μ A)).1 ?_)
    rw [← h3, mul_one]

/-- An invariant function of a mixing flow is constant almost everywhere. -/
theorem skvi_mixing_const (hmix : MixingFlow μ φ) {h : Y → ℂ} (hh : Measurable h)
    (hi : ∀ t, ∀ᵐ y ∂μ, h (φ t y) = h y) : ∃ c : ℂ, ∀ᵐ y ∂μ, h y = c := by
  refine Filter.exists_eventuallyEq_const_of_forall_separating MeasurableSet fun U hU => ?_
  rcases skvi_zero_or_one hmix (hh hU) (fun t => by
    filter_upwards [hi t] with y hy
    simp only [mem_preimage, hy]) with h0 | h1
  · exact Or.inr (measure_eq_zero_iff_ae_notMem.1 h0)
  · exact Or.inl ((prob_compl_eq_zero_iff (hh hU)).2 h1)

/-- The eigenvalues of an eigenfunction of modulus one are multiplicative. -/
theorem skvi_eigen_add (hφμ : ∀ t, MeasurePreserving (φ t) μ μ)
    (hφa : ∀ s t, ∀ᵐ y ∂μ, φ (s + t) y = φ t (φ s y)) {h : Y → ℂ}
    (h1 : ∀ᵐ y ∂μ, ‖h y‖ = 1) {c : ℝ → ℂ} (hc : ∀ t, ∀ᵐ y ∂μ, h (φ t y) = c t * h y) (s t : ℝ) :
    c (s + t) = c s * c t := by
  obtain ⟨y, h2, h3, h4, h5, h6⟩ := ((hφa s t).and ((hc (s + t)).and ((hc s).and
    (((hφμ s).quasiMeasurePreserving.ae (hc t)).and h1)))).exists
  have h0 : h y ≠ 0 := norm_ne_zero_iff.1 (by rw [h6]; exact one_ne_zero)
  refine mul_right_cancel₀ h0 ?_
  rw [← h3, h2, h5, h4]
  ring

/-- A mixing flow is weakly mixing: an eigenfunction of modulus one has the eigenvalues one. -/
theorem skvi_mixing_trivial (hφμ : ∀ t, MeasurePreserving (φ t) μ μ)
    (hφa : ∀ s t, ∀ᵐ y ∂μ, φ (s + t) y = φ t (φ s y)) (hmix : MixingFlow μ φ) {h : Y → ℂ}
    (hh : Measurable h) (h1 : ∀ᵐ y ∂μ, ‖h y‖ = 1) {c : ℝ → ℂ}
    (hc : ∀ t, ∀ᵐ y ∂μ, h (φ t y) = c t * h y) : ∀ t, c t = 1 := by
  have hadd := skvi_eigen_add hφμ hφa h1 hc
  have hn : ∀ t, ‖c t‖ = 1 := fun t => by
    obtain ⟨y, h2, h3, h4⟩ := (h1.and ((hc t).and ((hφμ t).quasiMeasurePreserving.ae h1))).exists
    rw [h3, norm_mul, h2, mul_one] at h4
    exact h4
  have hpos : ∀ s, 0 < s → c s = 1 := by
    intro s hs
    by_contra hne
    set δ : ℝ := ‖c s - 1‖ / 2 with hδ
    have hδ0 : 0 < δ := by
      have := norm_pos_iff.2 (sub_ne_zero.2 hne)
      positivity
    -- infinitely many multiples of `s` have an eigenvalue far from one
    have hfr : ∃ᶠ j : ℕ in atTop, δ ≤ ‖c (j * s) - 1‖ := by
      refine frequently_atTop.2 fun j => ?_
      by_contra hcon
      push Not at hcon
      have h2 := hcon j le_rfl
      have h3 := hcon (j + 1) (Nat.le_succ j)
      have h4 : c ((j + 1 : ℕ) * s) - c (j * s) = c (j * s) * (c s - 1) := by
        rw [show ((j + 1 : ℕ) : ℝ) * s = j * s + s by push_cast; ring, hadd]
        ring
      have h5 : ‖c ((j + 1 : ℕ) * s) - c (j * s)‖ = 2 * δ := by
        rw [h4, norm_mul, hn, one_mul, hδ]; ring
      have h6 := norm_sub_le (c ((j + 1 : ℕ) * s) - 1) (c (j * s) - 1)
      rw [sub_sub_sub_cancel_right, h5] at h6
      linarith
    -- a small ball of values with positive measure
    obtain ⟨z, hz⟩ : ∃ z : ℂ, μ (h ⁻¹' Metric.ball z (δ / 2)) ≠ 0 := by
      have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hh.aemeasurable).2 inferInstance
      obtain ⟨z, -, hz⟩ := exists_mem_forall_mem_nhdsWithin_pos_measure (μ := μ.map h) (s := univ)
        (by rw [measure_univ]; exact one_ne_zero)
      refine ⟨z, ?_⟩
      rw [← Measure.map_apply hh measurableSet_ball]
      exact (hz _ (by rw [nhdsWithin_univ]; exact Metric.ball_mem_nhds z (by positivity))).ne'
    have hA : MeasurableSet (h ⁻¹' Metric.ball z (δ / 2)) := hh measurableSet_ball
    have hlim := (hmix _ _ hA hA).comp
      ((tendsto_natCast_atTop_atTop (R := ℝ)).atTop_mul_const hs)
    obtain ⟨j, hj1, hj2⟩ := (hfr.and_eventually (hlim.eventually_ne (mul_ne_zero hz hz))).exists
    refine hj2 (measure_eq_zero_iff_ae_notMem.2 ?_)
    filter_upwards [h1, hc (j * s)] with y h2 h3 h4
    have h5 : dist (h y) z < δ / 2 := h4.1
    have h6 : dist (h (φ (j * s) y)) z < δ / 2 := h4.2
    have h7 : dist (h (φ (j * s) y)) (h y) = ‖c (j * s) - 1‖ := by
      rw [dist_eq_norm, h3, ← sub_one_mul, norm_mul, h2, mul_one]
    have h8 := dist_triangle_right (h (φ (j * s) y)) (h y) z
    linarith
  have h0 : c 0 = 1 := by
    have h2 := hadd 0 0
    rw [add_zero] at h2
    have h3 : c 0 ≠ 0 := norm_ne_zero_iff.1 (by rw [hn]; exact one_ne_zero)
    exact (mul_eq_left₀ h3).1 h2.symm
  intro t
  rcases lt_trichotomy t 0 with ht | rfl | ht
  · have h2 := hadd t (-t)
    rw [add_neg_cancel, h0, hpos (-t) (by linarith), mul_one] at h2
    exact h2.symm
  · exact h0
  · exact hpos t ht

end Mixing

/-! ### Skew products with a compact group -/

/-- The projection to a character as an integral. -/
theorem skvi_charProj_eq {X G : Type*} [AddCommGroup G] [MeasurableSpace G] (haar : Measure G)
    (τ : G → X → X) (χ : AddChar G Circle) (f : X → ℂ) (x : X) :
    charProj haar τ χ f x = ∫ a, (starRingEnd ℂ) (χ a : ℂ) * f (τ a x) ∂haar := by rfl

section Skew

variable {Y G : Type*} [MeasurableSpace Y] [AddCommGroup G] [TopologicalSpace G]
  [IsTopologicalAddGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

/-- A translation-invariant function on a product with a compact group is a function of the first
coordinate. -/
theorem skvi_descend {μ : Measure Y} [SFinite μ] (haar : Measure G) [haar.IsAddHaarMeasure]
    [IsProbabilityMeasure haar] {h : Y × G → ℂ} (hh : Measurable h)
    (ht : ∀ a, ∀ᵐ p ∂μ.prod haar, h (p.1, p.2 + a) = h p) :
    ∃ h' : Y → ℂ, Measurable h' ∧ ∀ᵐ p ∂μ.prod haar, h p = h' p.1 := by
  refine ⟨fun y => ∫ g, h (y, g) ∂haar,
    (hh.stronglyMeasurable.integral_prod_right' (ν := haar)).measurable, ?_⟩
  have hms : MeasurableSet {q : G × (Y × G) | h (q.2.1, q.2.2 + q.1) = h q.2} :=
    measurableSet_eq_fun (hh.comp (by fun_prop)) (hh.comp measurable_snd)
  have h4 := (Measure.ae_ae_comm (μ := haar) (ν := μ.prod haar)
    (p := fun a p => h (p.1, p.2 + a) = h p) hms).1 (Eventually.of_forall ht)
  filter_upwards [h4] with p hp
  have h5 : ∫ a, h (p.1, p.2 + a) ∂haar = h p := by
    rw [integral_congr_ae hp]; simp
  rw [← h5]
  exact integral_add_left_eq_self (fun g => h (p.1, g)) p.2

omit [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
  [SecondCountableTopology G] [BorelSpace G] in
/-- A property of the first coordinate that holds almost everywhere on the product holds almost
everywhere on the first factor. -/
theorem skvi_ae_fst {μ : Measure Y} [SFinite μ] {haar : Measure G} [IsProbabilityMeasure haar]
    {P : Y → Prop} (h : ∀ᵐ p ∂μ.prod haar, P p.1) : ∀ᵐ y ∂μ, P y := by
  filter_upwards [Measure.ae_ae_of_ae_prod h] with y hy
  exact hy.exists.choose_spec

/-- A set that is mapped into itself by a measure preserving map is invariant. -/
theorem skvi_ae_iff {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsFiniteMeasure ν] {T : X → X}
    (hT : MeasurePreserving T ν ν) {E : Set X} (hE : MeasurableSet E)
    (h : ∀ᵐ x ∂ν, x ∈ E → T x ∈ E) : ∀ᵐ x ∂ν, T x ∈ E ↔ x ∈ E := by
  have h1 : E =ᵐ[ν] T ⁻¹' E := ae_eq_of_ae_subset_of_measure_ge h
    (hT.measure_preimage hE.nullMeasurableSet).le hE.nullMeasurableSet (measure_ne_top ν _)
  filter_upwards [h1] with x hx
  exact hx.symm

end Skew

/-- The set of the points without visits to `W` after the time `T₀` is invariant, and it does not
meet `W` up to a null set. -/
theorem skvi_bad_set {X : Type*} [MeasurableSpace X] {ν : Measure X} [IsProbabilityMeasure ν]
    {S : ℝ → X → X} (hS : Measurable fun p : ℝ × X => S p.1 p.2)
    (hSμ : ∀ t, MeasurePreserving (S t) ν ν) (hS0 : ∀ᵐ x ∂ν, S 0 x = x)
    (hSa : ∀ s t, ∀ᵐ x ∂ν, S (s + t) x = S s (S t x)) {W : Set X} (hW : MeasurableSet W) (T₀ : ℝ) :
    MeasurableSet {x | volume {t : ℝ | T₀ ≤ t ∧ S t x ∈ W} = 0} ∧
      (∀ t, ∀ᵐ x ∂ν, S t x ∈ {x | volume {t : ℝ | T₀ ≤ t ∧ S t x ∈ W} = 0} ↔
        x ∈ {x | volume {t : ℝ | T₀ ≤ t ∧ S t x ∈ W} = 0}) ∧
      ∀ᵐ x ∂ν, x ∈ {x | volume {t : ℝ | T₀ ≤ t ∧ S t x ∈ W} = 0} → x ∉ W := by
  have hZ : MeasurableSet {q : X × ℝ | T₀ ≤ q.2 ∧ S q.2 q.1 ∈ W} :=
    (measurableSet_le measurable_const measurable_snd).inter (hS.comp measurable_swap hW)
  set E : Set X := {x | volume {t : ℝ | T₀ ≤ t ∧ S t x ∈ W} = 0} with hEdef
  have hE : MeasurableSet E := measurable_measure_prodMk_left hZ (measurableSet_singleton 0)
  have hEmem : ∀ x, x ∈ E ↔ ∀ᵐ t : ℝ, ¬(T₀ ≤ t ∧ S t x ∈ W) := fun x =>
    measure_eq_zero_iff_ae_notMem
  -- the forward invariance
  have hfwd : ∀ s, 0 ≤ s → ∀ᵐ x ∂ν, S s x ∈ E ↔ x ∈ E := by
    intro s hs
    refine skvi_ae_iff (hSμ s) hE ?_
    have hm1 : Measurable fun q : ℝ × X => S (q.1 + s) q.2 :=
      hS.comp ((measurable_fst.add_const s).prodMk measurable_snd)
    have hm2 : Measurable fun q : ℝ × X => S q.1 (S s q.2) :=
      hS.comp (measurable_fst.prodMk ((hSμ s).measurable.comp measurable_snd))
    have hms : MeasurableSet {q : ℝ × X | S (q.1 + s) q.2 ∈ W ↔ S q.1 (S s q.2) ∈ W} :=
      (hm1 hW).iff (hm2 hW)
    have h1 : ∀ᵐ t : ℝ, ∀ᵐ x ∂ν, S (t + s) x ∈ W ↔ S t (S s x) ∈ W :=
      Eventually.of_forall fun t => by filter_upwards [hSa t s] with x hx; rw [hx]
    filter_upwards [(Measure.ae_ae_comm (p := fun (t : ℝ) x => S (t + s) x ∈ W ↔
      S t (S s x) ∈ W) hms).1 h1] with x hx hxE
    rw [hEmem] at hxE ⊢
    filter_upwards [hx, (measurePreserving_add_right volume s).quasiMeasurePreserving.ae hxE]
      with t h2 h3 h4
    exact h3 ⟨by linarith [h4.1], h2.2 h4.2⟩
  have hinv : ∀ s, ∀ᵐ x ∂ν, S s x ∈ E ↔ x ∈ E := by
    intro s
    rcases le_total 0 s with hs | hs
    · exact hfwd s hs
    · filter_upwards [(hSμ s).quasiMeasurePreserving.ae (hfwd (-s) (by linarith)), hSa (-s) s,
        hS0] with x h1 h2 h3
      rw [← h1, ← h2, neg_add_cancel, h3]
  refine ⟨hE, hinv, ?_⟩
  -- one late time suffices for the disjointness
  have hms : MeasurableSet {q : X × ℝ | q.1 ∈ E → ¬(T₀ ≤ q.2 ∧ S q.2 q.1 ∈ W)} :=
    (measurable_fst hE).imp hZ.compl
  have h1 : ∀ᵐ x ∂ν, ∀ᵐ t : ℝ, x ∈ E → ¬(T₀ ≤ t ∧ S t x ∈ W) :=
    Eventually.of_forall fun x => by
      by_cases hx : x ∈ E
      · filter_upwards [(hEmem x).1 hx] with t ht _ using ht
      · exact Eventually.of_forall fun t h => absurd h hx
  have h2 := (Measure.ae_ae_comm (p := fun x (t : ℝ) => x ∈ E → ¬(T₀ ≤ t ∧ S t x ∈ W)) hms).1 h1
  have h3 : ∃ᶠ t : ℝ in ae volume, T₀ ≤ t := by
    refine frequently_ae_iff.2 ?_
    change volume (Ici T₀) ≠ 0
    rw [Real.volume_Ici]
    exact ENNReal.top_ne_zero
  obtain ⟨t, ht, h4⟩ := (h3.and_eventually h2).exists
  have h5 : ν (S t ⁻¹' (E ∩ W)) = 0 := by
    refine measure_eq_zero_iff_ae_notMem.2 ?_
    filter_upwards [h4, hinv t] with x h6 h7 h8
    exact h6 (h7.1 h8.1) ⟨ht, h8.2⟩
  rw [(hSμ t).measure_preimage (hE.inter hW).nullMeasurableSet] at h5
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h5] with x h6 h7 h8 using h6 ⟨h7, h8⟩

/-- Almost every point of a skew product of a mixing flow with a compact group visits the set
`D × (a₀ + V)` at arbitrarily late times, a set of times of positive measure, when a trigonometric
polynomial is close to a function that is supported in `V` and when its nontrivial characters are
not trivial on the drift. -/
theorem skvi_visits {Y G κ : Type*} [MeasurableSpace Y] [AddCommGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [CompactSpace G] [SecondCountableTopology G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure Y} [IsProbabilityMeasure μ] (haar : Measure G)
    [haar.IsAddHaarMeasure] [IsProbabilityMeasure haar] {φ : ℝ → Y → Y} {I : Y → Y}
    {w : ℝ → Y → G} (β : ℝ →+ G) (hβ : Continuous β)
    (hφ : Measurable fun p : ℝ × Y => φ p.1 p.2) (hφμ : ∀ t, MeasurePreserving (φ t) μ μ)
    (hφa : ∀ s t, ∀ᵐ y ∂μ, φ (s + t) y = φ t (φ s y)) (hφ0 : ∀ᵐ y ∂μ, φ 0 y = y)
    (hmix : MixingFlow μ φ) (hIμ : MeasurePreserving I μ μ) (hII : ∀ᵐ y ∂μ, I (I y) = y)
    (hφI : ∀ t, ∀ᵐ y ∂μ, φ t (I y) = I (φ (-t) y)) (hw : Measurable fun p : ℝ × Y => w p.1 p.2)
    (hwa : ∀ s t, ∀ᵐ y ∂μ, w (s + t) y = w s y + w t (φ s y))
    (hwI : ∀ t, ∀ᵐ y ∂μ, w t (I y) = w (-t) y) (F : Finset κ) (χ : κ → AddChar G Circle)
    (hχ : ∀ k, Continuous (χ k)) (c : κ → ℂ) {k₀ : κ} (hk₀ : k₀ ∈ F) (hχ₀ : ∀ a, χ k₀ a = 1)
    (hβχ : ∀ k ∈ F, k ≠ k₀ → ∃ t, χ k (β t) ≠ 1) {g : G → ℝ} {δ : ℝ} {V : Set G}
    (hV : MeasurableSet V) (hgV : ∀ a ∉ V, g a = 0)
    (hδ : ∀ a, ‖∑ k ∈ F, c k * (χ k a : ℂ) - g a‖ ≤ δ) (hc : δ < ‖c k₀‖)
    {D : Set Y} (hD : MeasurableSet D) (hD0 : μ D ≠ 0) (a₀ : G) (T₀ : ℝ) :
    ∀ᵐ p ∂μ.prod haar,
      volume {t : ℝ | T₀ ≤ t ∧ φ t p.1 ∈ D ∧ p.2 + w t p.1 + β t - a₀ ∈ V} ≠ 0 := by
  classical
  obtain ⟨ν, hν⟩ : ∃ ν, ν = μ.prod haar := ⟨_, rfl⟩
  have hνp : IsProbabilityMeasure ν := hν ▸ inferInstance
  have hfst : ∀ {P : Y → Prop}, (∀ᵐ y ∂μ, P y) → ∀ᵐ p ∂ν, P p.1 := fun h => by
    rw [hν]; exact Measure.quasiMeasurePreserving_fst.ae h
  -- the skew product, the translations and the reversal
  obtain ⟨S, hSdef⟩ : ∃ S : ℝ → Y × G → Y × G,
      ∀ t p, S t p = (φ t p.1, p.2 + (w t p.1 + β t)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨τ, hτdef⟩ : ∃ τ : G → Y × G → Y × G, ∀ a p, τ a p = (p.1, p.2 + a) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨R, hRdef⟩ : ∃ R : Y × G → Y × G, ∀ p, R p = (I p.1, p.2) := ⟨_, fun _ => rfl⟩
  have hSm : Measurable fun p : ℝ × (Y × G) => S p.1 p.2 := by
    simp only [hSdef]
    have h1 : Measurable fun p : ℝ × (Y × G) => (p.1, p.2.1) := by fun_prop
    have h2 : Measurable fun p : ℝ × (Y × G) => β p.1 := hβ.measurable.comp measurable_fst
    exact (hφ.comp h1).prodMk ((measurable_snd.comp measurable_snd).add ((hw.comp h1).add h2))
  have hτ : Measurable fun p : G × (Y × G) => τ p.1 p.2 := by
    simp only [hτdef]; fun_prop
  have hwm : ∀ t, Measurable (w t) := fun t => hw.comp measurable_prodMk_left
  have hSμ : ∀ t, MeasurePreserving (S t) ν ν := fun t => by
    rw [hν, funext (hSdef t)]
    refine (hφμ t).skew_product (g := fun y a => a + (w t y + β t)) ?_ ?_
    · have := hwm t
      unfold Function.uncurry
      fun_prop
    · exact Eventually.of_forall fun y => (measurePreserving_add_right haar (w t y + β t)).map_eq
  have hτμ : ∀ a, MeasurePreserving (τ a) ν ν := fun a => by
    rw [hν, funext (hτdef a)]
    exact (MeasurePreserving.id μ).prod (measurePreserving_add_right haar a)
  have hRμ : MeasurePreserving R ν ν := by
    rw [hν, funext hRdef]
    exact hIμ.prod (MeasurePreserving.id haar)
  have hw0 : ∀ᵐ y ∂μ, w 0 y = 0 := by
    filter_upwards [hwa 0 0, hφ0] with y h1 h2
    rw [h2, add_zero] at h1
    exact left_eq_add.1 h1
  have hS0 : ∀ᵐ p ∂ν, S 0 p = p := by
    filter_upwards [hfst hφ0, hfst hw0] with p h1 h2
    rw [hSdef, h1, h2, map_zero, add_zero, add_zero]
  have hSa : ∀ s t, ∀ᵐ p ∂ν, S (s + t) p = S s (S t p) := fun s t => by
    filter_upwards [hfst (hφa t s), hfst (hwa t s)] with p h1 h2
    simp only [hSdef]
    rw [add_comm s t, h1, h2, map_add]
    refine Prod.ext rfl ?_
    simp only
    abel
  -- the bad set
  set W : Set (Y × G) := {p | p.1 ∈ D ∧ p.2 - a₀ ∈ V} with hWdef
  have hW : MeasurableSet W :=
    (measurable_fst hD).inter ((measurable_snd.sub_const a₀) hV)
  obtain ⟨hE, hEinv, hEW⟩ := skvi_bad_set hSm hSμ hS0 hSa hW T₀
  have hset : ∀ p : Y × G, {t : ℝ | T₀ ≤ t ∧ S t p ∈ W} =
      {t : ℝ | T₀ ≤ t ∧ φ t p.1 ∈ D ∧ p.2 + w t p.1 + β t - a₀ ∈ V} := fun p => by
    ext t
    simp only [hSdef, hWdef, mem_ofPred_eq, add_assoc]
  simp only [hset] at hE hEinv hEW
  rw [← hν]
  set E : Set (Y × G) :=
    {p | volume {t : ℝ | T₀ ≤ t ∧ φ t p.1 ∈ D ∧ p.2 + w t p.1 + β t - a₀ ∈ V} = 0} with hEdef
  suffices hE0 : ν E = 0 by
    filter_upwards [measure_eq_zero_iff_ae_notMem.1 hE0] with p hp using hp
  -- the indicator function and its projections
  obtain ⟨e, he⟩ : ∃ e : Y × G → ℝ, e = E.indicator fun _ => 1 := ⟨_, rfl⟩
  have hem : Measurable e := he ▸ measurable_const.indicator hE
  have he0 : ∀ p, 0 ≤ e p := fun p => he ▸ indicator_nonneg (fun _ _ => zero_le_one) p
  have he1 : ∀ p, e p ≤ 1 := fun p => by
    rw [he]; exact indicator_le_self' (fun _ _ => zero_le_one) p
  have heE : ∀ p, e p = 0 ↔ p ∉ E := fun p => by simp [he]
  have hen : ∀ p, ‖e p‖ ≤ 1 := fun p => by rw [Real.norm_of_nonneg (he0 p)]; exact he1 p
  obtain ⟨f, hf⟩ : ∃ f : Y × G → ℂ, ∀ p, f p = (e p : ℂ) := ⟨_, fun _ => rfl⟩
  have hfm : Measurable f := by
    rw [funext hf]; exact Complex.measurable_ofReal.comp hem
  have hfL : MemLp f 2 ν := MemLp.of_bound hfm.aestronglyMeasurable 1
    (Eventually.of_forall fun p => by rw [hf, Complex.norm_real]; exact hen p)
  have hfS : ∀ t, ∀ᵐ p ∂ν, f (S t p) = f p := fun t => by
    filter_upwards [hEinv t] with p hp
    rw [hf, hf, he]
    by_cases h : p ∈ E
    · rw [indicator_of_mem h, indicator_of_mem (hp.2 h)]
    · rw [indicator_of_notMem h, indicator_of_notMem (fun h' => h (hp.1 h'))]
  have hτa : ∀ a b p, τ (a + b) p = τ a (τ b p) := fun a b p => by
    simp only [hτdef]; rw [add_comm a b, add_assoc]
  have hSτ : ∀ t a, ∀ p, S t (τ a p) = τ a (S t p) := fun t a p => by
    simp only [hSdef, hτdef]
    refine Prod.ext rfl ?_
    simp only
    abel
  -- functions that are invariant under the translations live on the first factor
  have hdesc : ∀ h : Y × G → ℂ, Measurable h → (∀ a, ∀ᵐ p ∂ν, h (τ a p) = h p) →
      ∀ c : ℝ → ℂ, (∀ t, ∀ᵐ p ∂ν, h (S t p) = c t * h p) →
      ∃ h' : Y → ℂ, Measurable h' ∧ (∀ᵐ p ∂ν, h p = h' p.1) ∧
        ∀ t, ∀ᵐ y ∂μ, h' (φ t y) = c t * h' y := by
    intro h hh h1 c h2
    simp only [hτdef] at h1
    rw [hν] at h1
    obtain ⟨h', hh', h3⟩ := skvi_descend haar hh h1
    rw [← hν] at h3
    refine ⟨h', hh', h3, fun t => skvi_ae_fst (haar := haar) ?_⟩
    rw [← hν]
    filter_upwards [h3, (hSμ t).quasiMeasurePreserving.ae h3, h2 t] with p h4 h5 h6
    rw [hSdef] at h5
    rw [← h4, ← h6, hSdef]
    exact h5.symm
  have herg : ∀ h : Y × G → ℂ, Measurable h → (∀ a, ∀ᵐ p ∂ν, h (τ a p) = h p) →
      (∀ t, ∀ᵐ p ∂ν, h (S t p) = h p) → ∃ c : ℂ, ∀ᵐ p ∂ν, h p = c := by
    intro h hh h1 h2
    obtain ⟨h', hh', h3, h4⟩ := hdesc h hh h1 (fun _ => 1) (by simpa using h2)
    obtain ⟨C, hC⟩ := skvi_mixing_const hmix hh' (by simpa using h4)
    refine ⟨C, ?_⟩
    filter_upwards [h3, hfst hC] with p h5 h6
    rw [h5, h6]
  have hproj : ∀ k ∈ F, k ≠ k₀ → ∀ᵐ p ∂ν, charProj haar τ (χ k) f p = 0 := by
    intro k hk hkk
    by_contra hne
    simp only [skvi_charProj_eq] at hne
    obtain ⟨t, ht⟩ := hβχ k hk hkk
    refine ht (character_trivial_on_drift haar τ S R β hβ hτ (fun p => by simp [hτdef]) hτa hτμ hSμ
      hS0 hSa (fun t a => Eventually.of_forall (hSτ t a)) hRμ ?_ ?_ ?_ herg ?_ f hfL hfS (χ k)
      (hχ k) hne t)
    · filter_upwards [hfst hII] with p hp
      rw [hRdef, hRdef, hp]
    · exact fun a => Eventually.of_forall fun p => by simp only [hRdef, hτdef]
    · intro t
      filter_upwards [hfst (hφI (-t)), hfst (hwI (-t))] with p h1 h2
      simp only [hRdef, hSdef, hτdef]
      rw [h1, h2, neg_neg, two_mul, map_add, map_neg]
      refine Prod.ext rfl ?_
      simp only
      abel
    · intro h hh h1 h2 c h3
      obtain ⟨h', hh', h4, h5⟩ := hdesc h hh h2 c h3
      refine skvi_mixing_trivial hφμ hφa hmix hh' (skvi_ae_fst (haar := haar) ?_) h5
      rw [← hν]
      filter_upwards [h1, h4] with p h6 h7
      rw [← h7, h6]
  -- the projection to the trivial character is constant
  obtain ⟨C, hC⟩ : ∃ C : ℂ, ∀ᵐ p ∂ν, charProj haar τ (χ k₀) f p = C :=
    herg _ (measurable_charProj haar hτ (hχ k₀) hfm)
      (fun a => Eventually.of_forall fun p => by
        rw [charProj_translate haar hτa, hχ₀, Circle.coe_one, one_mul])
      (fun t => charProj_comp_ae haar hτ hτμ (χ k₀) hfm (hSμ t).measurable
        (fun a => Eventually.of_forall (hSτ t a)) (hfS t))
  have hC' : ∀ p, charProj haar τ (χ k₀) f p = ((∫ a, e (τ a p) ∂haar : ℝ) : ℂ) := fun p => by
    simp only [skvi_charProj_eq, hχ₀, Circle.coe_one, map_one, one_mul, hf]
    exact integral_ofReal
  -- one point of `D` where everything holds
  obtain ⟨y, hyD, hyF, hyC, hyW⟩ : ∃ y ∈ D,
      (∀ k ∈ F, k ≠ k₀ → charProj haar τ (χ k) f (y, a₀) = 0) ∧
      charProj haar τ (χ k₀) f (y, a₀) = C ∧ ∀ᵐ a ∂haar, (y, a) ∈ E → (y, a) ∉ W := by
    have h1 : ∀ᵐ p ∂ν, ∀ k ∈ F, k ≠ k₀ → charProj haar τ (χ k) f p = 0 := by
      refine (ae_ball_iff F.countable_toSet).2 fun k hk => ?_
      by_cases hkk : k = k₀
      · exact Eventually.of_forall fun p h => absurd hkk h
      · filter_upwards [hproj k hk hkk] with p hp _ using hp
    have h2 : ∀ᵐ p ∂ν, (∀ k ∈ F, k ≠ k₀ → charProj haar τ (χ k) f p = 0) ∧
        charProj haar τ (χ k₀) f p = C ∧ (p ∈ E → p ∉ W) := by
      filter_upwards [h1, hC, hEW] with p h3 h4 h5 using ⟨h3, h4, h5⟩
    rw [hν] at h2
    have h3 : ∃ᶠ y in ae μ, y ∈ D := frequently_ae_mem_iff.2 hD0
    obtain ⟨y, hyD, hy⟩ := (h3.and_eventually (Measure.ae_ae_of_ae_prod h2)).exists
    obtain ⟨b, hb1, hb2, -⟩ := hy.exists
    have hb : (y, b) = τ (b - a₀) (y, a₀) := by rw [hτdef, add_sub_cancel]
    refine ⟨y, hyD, fun k hk hkk => ?_, ?_, ?_⟩
    · have h4 := hb1 k hk hkk
      rw [hb, charProj_translate haar hτa] at h4
      exact (mul_eq_zero.1 h4).resolve_left (Circle.coe_ne_zero _)
    · rw [hb, charProj_translate haar hτa, hχ₀, Circle.coe_one, one_mul] at hb2
      exact hb2
    · filter_upwards [hy] with a ha using ha.2.2
  -- the slice of the indicator function
  obtain ⟨u, hu⟩ : ∃ u : G → ℝ, ∀ a, u a = e (τ a (y, a₀)) := ⟨_, fun _ => rfl⟩
  have hum : Measurable u := by
    rw [funext hu]; exact hem.comp (hτ.comp measurable_prodMk_right)
  have hu0 : ∀ a, 0 ≤ u a := fun a => hu a ▸ he0 _
  have hui : Integrable u haar := Integrable.of_bound hum.aestronglyMeasurable 1
    (Eventually.of_forall fun a => hu a ▸ hen _)
  have huV : ∀ᵐ a ∂haar, g a * u a = 0 := by
    filter_upwards [(measurePreserving_add_left haar a₀).quasiMeasurePreserving.ae hyW] with a ha
    by_cases haV : a ∈ V
    · have h1 : (y, a₀ + a) ∉ E := fun h => ha h ⟨hyD, by simpa using haV⟩
      rw [hu, hτdef, (heE _).2 h1, mul_zero]
    · rw [hgV a haV, zero_mul]
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ a, u a ∂haar := ⟨_, rfl⟩
  have hCm : C = (m : ℂ) := by
    rw [← hyC, hC', hm]; simp only [hu]
  have hm0 : 0 ≤ m := hm ▸ integral_nonneg hu0
  have hχi : ∀ k, Integrable (fun a => (χ k a : ℂ) * (u a : ℂ)) haar := fun k => by
    refine hui.ofReal.bdd_mul (c := 1)
      (continuous_induced_dom.comp (hχ k)).aestronglyMeasurable
      (Eventually.of_forall fun a => (Circle.norm_coe _).le)
  have hχu : ∀ k ∈ F, k ≠ k₀ → ∫ a, (χ k a : ℂ) * (u a : ℂ) ∂haar = 0 := by
    intro k hk hkk
    have h1 := congrArg (starRingEnd ℂ) (hyF k hk hkk)
    rw [skvi_charProj_eq, ← integral_conj, map_zero] at h1
    rw [← h1]
    refine integral_congr_ae (Eventually.of_forall fun a => ?_)
    simp only [map_mul, Complex.conj_conj, hf, Complex.conj_ofReal, hu]
  have hχu₀ : ∫ a, (χ k₀ a : ℂ) * (u a : ℂ) ∂haar = m := by
    simp only [hχ₀, Circle.coe_one, one_mul]
    rw [hm]; exact integral_ofReal
  have hsum : ∫ a, (∑ k ∈ F, c k * (χ k a : ℂ) - g a) * (u a : ℂ) ∂haar = c k₀ * m := by
    have h1 : ∀ᵐ a ∂haar, (∑ k ∈ F, c k * (χ k a : ℂ) - g a) * (u a : ℂ) =
        ∑ k ∈ F, c k * ((χ k a : ℂ) * (u a : ℂ)) := by
      filter_upwards [huV] with a ha
      have h2 : (g a : ℂ) * (u a : ℂ) = 0 := by exact_mod_cast ha
      rw [sub_mul, h2, sub_zero, Finset.sum_mul]
      exact Finset.sum_congr rfl fun k _ => mul_assoc _ _ _
    rw [integral_congr_ae h1, integral_finsetSum F fun k _ => (hχi k).const_mul (c k),
      Finset.sum_eq_single_of_mem k₀ hk₀, integral_const_mul, hχu₀]
    intro k hk hkk
    rw [integral_const_mul, hχu k hk hkk, mul_zero]
  have hbound : ‖c k₀ * m‖ ≤ δ * m := by
    rw [← hsum, hm, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hui.const_mul δ) (Eventually.of_forall fun a => ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hu0 a)]
    exact mul_le_mul_of_nonneg_right (hδ a) (hu0 a)
  have hmz : m = 0 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hm0] at hbound
    by_contra hne
    have hpos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hne)
    exact absurd (le_of_mul_le_mul_right hbound hpos) (not_le.2 hc)
  -- the bad set is null
  have h1 : ∀ᵐ p ∂ν, ∀ᵐ a ∂haar, τ a p ∉ E := by
    filter_upwards [hC] with p hp
    rw [hC', hCm, hmz] at hp
    have h2 : ∫ a, e (τ a p) ∂haar = 0 := by exact_mod_cast hp
    have h3 : Integrable (fun a => e (τ a p)) haar := Integrable.of_bound
      (hem.comp (hτ.comp measurable_prodMk_right)).aestronglyMeasurable 1
      (Eventually.of_forall fun a => hen _)
    filter_upwards [(integral_eq_zero_iff_of_nonneg (fun a => he0 _) h3).1 h2] with a ha
    exact (heE _).1 ha
  have hms : MeasurableSet {q : (Y × G) × G | τ q.2 q.1 ∉ E} :=
    ((hτ.comp measurable_swap) hE).compl
  obtain ⟨a, ha⟩ := ((Measure.ae_ae_comm (p := fun p a => τ a p ∉ E) hms).1 h1).exists
  rw [← (hτμ a).measure_preimage hE.nullMeasurableSet]
  exact measure_eq_zero_iff_ae_notMem.2 ha

/-! ### The torus -/

section Torus

variable {d : Type*} [Fintype d]

/-- The Fourier monomial as a character of the torus. -/
noncomputable def skvi_char (n : d → ℤ) : AddChar (UnitAddTorus d) Circle where
  toFun a := ∏ i, AddCircle.toCircle (n i • a i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' a b := by
    simp only [Pi.add_apply, smul_add, AddCircle.toCircle_add, Finset.prod_mul_distrib]

/-- The value of a character as a product. -/
theorem skvi_char_apply (n : d → ℤ) (a : UnitAddTorus d) :
    skvi_char n a = ∏ i, AddCircle.toCircle (n i • a i) := by rfl

/-- The character has the values of the Fourier monomial. -/
theorem skvi_char_coe (n : d → ℤ) (a : UnitAddTorus d) :
    (skvi_char n a : ℂ) = UnitAddTorus.mFourier n a := by
  rw [skvi_char_apply]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, AddCircle.fourier_apply]
  exact map_prod Circle.coeHom _ _

/-- The characters of the torus are continuous. -/
theorem skvi_char_continuous (n : d → ℤ) : Continuous (skvi_char n) := by
  refine continuous_induced_rng.2 ?_
  have h : (Subtype.val ∘ skvi_char n : UnitAddTorus d → ℂ) = UnitAddTorus.mFourier n :=
    funext (skvi_char_coe n)
  exact h ▸ (UnitAddTorus.mFourier n).continuous

/-- The line through zero with the direction `b` on the torus. -/
noncomputable def skvi_line (b : d → ℝ) : ℝ →+ UnitAddTorus d where
  toFun t i := ((t * b i : ℝ) : UnitAddCircle)
  map_zero' := by funext i; simp
  map_add' s t := by funext i; simp [add_mul]

omit [Fintype d] in
/-- The coordinates of a point of the line. -/
theorem skvi_line_apply (b : d → ℝ) (t : ℝ) :
    skvi_line b t = fun i => ((t * b i : ℝ) : UnitAddCircle) := by rfl

omit [Fintype d] in
/-- The line is continuous. -/
theorem skvi_line_continuous (b : d → ℝ) : Continuous (skvi_line b) := by
  refine continuous_pi fun i => ?_
  exact (AddCircle.continuous_mk' (1 : ℝ)).comp (continuous_id.mul continuous_const)

/-- The value of a character on a line. -/
theorem skvi_char_line (n : d → ℤ) (b : d → ℝ) (t : ℝ) :
    (skvi_char n (skvi_line b t) : ℂ) =
      Complex.exp (((2 * Real.pi * (∑ i, (n i : ℝ) * b i) * t : ℝ) : ℂ) * Complex.I) := by
  rw [skvi_char_coe, skvi_line_apply]
  simp only [UnitAddTorus.mFourier, ContinuousMap.coe_mk, AddCircle.fourier_coe_apply]
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- A character is not trivial on a line that is not orthogonal to its frequency. -/
theorem skvi_char_line_ne {n : d → ℤ} {b : d → ℝ} (h : ∑ i, (n i : ℝ) * b i ≠ 0) :
    ∃ t, skvi_char n (skvi_line b t) ≠ 1 := by
  refine ⟨(2 * ∑ i, (n i : ℝ) * b i)⁻¹, fun h1 => ?_⟩
  have h2 := skvi_char_line n b (2 * ∑ i, (n i : ℝ) * b i)⁻¹
  rw [h1, show 2 * Real.pi * (∑ i, (n i : ℝ) * b i) * (2 * ∑ i, (n i : ℝ) * b i)⁻¹ = Real.pi by
    field_simp, Complex.exp_pi_mul_I, Circle.coe_one] at h2
  norm_num at h2

/-- The volume of the unit circle is a probability measure. -/
local instance skvi_isProbabilityMeasure_circle :
    IsProbabilityMeasure (volume : Measure UnitAddCircle) := ⟨UnitAddCircle.measure_univ⟩

/-- The mean of a nontrivial Fourier monomial is zero. -/
theorem skvi_integral_mFourier {n : d → ℤ} (hn : n ≠ 0) :
    ∫ x, UnitAddTorus.mFourier n x ∂(volume : Measure (UnitAddTorus d)) = 0 := by
  classical
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.1 hn
  have hne : ∑ i, (n i : ℝ) * (Pi.single i₀ 1 : d → ℝ) i ≠ 0 := by
    rw [Finset.sum_eq_single i₀]
    · simpa using hi₀
    · intro i _ hi; rw [Pi.single_eq_of_ne hi, mul_zero]
    · simp
  obtain ⟨t, ht⟩ := skvi_char_line_ne hne
  have h1 := integral_add_right_eq_self (μ := (volume : Measure (UnitAddTorus d)))
    (fun x => (skvi_char n x : ℂ)) (skvi_line (Pi.single i₀ 1) t)
  simp only [AddChar.map_add_eq_mul, Circle.coe_mul, integral_mul_const] at h1
  simp only [← skvi_char_coe]
  by_contra h0
  exact ht (Circle.ext (((mul_eq_left₀ h0).1 h1).trans Circle.coe_one.symm))

/-- A trigonometric polynomial that is closer to a function supported in a given ball than the
absolute value of its mean. -/
theorem skvi_polynomial {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (F : Finset (d → ℤ)) (c : (d → ℤ) → ℂ) (g : UnitAddTorus d → ℝ) (δ : ℝ), 0 ∈ F ∧
      (∀ a ∉ Metric.ball (0 : UnitAddTorus d) ρ, g a = 0) ∧
      (∀ a, ‖∑ n ∈ F, c n * (skvi_char n a : ℂ) - g a‖ ≤ δ) ∧ δ < ‖c 0‖ := by
  classical
  obtain ⟨g, hg⟩ : ∃ g : UnitAddTorus d → ℝ, ∀ x, g x = max 0 (ρ - dist x 0) :=
    ⟨_, fun _ => rfl⟩
  have hgc : Continuous g := by rw [funext hg]; fun_prop
  obtain ⟨m, hm⟩ : ∃ m, m = ∫ x, g x ∂(volume : Measure (UnitAddTorus d)) := ⟨_, rfl⟩
  have hm0 : 0 < m := by
    rw [hm]
    refine hgc.integral_pos_of_hasCompactSupport_nonneg_ne_zero (x := 0)
      (HasCompactSupport.of_compactSpace _) (fun x => hg x ▸ le_max_left _ _) ?_
    rw [hg, dist_self, sub_zero, max_eq_right hρ.le]
    exact hρ.ne'
  let G : C(UnitAddTorus d, ℂ) := ⟨fun x => (g x : ℂ), Complex.continuous_ofReal.comp hgc⟩
  have hG : G ∈ (Submodule.span ℂ (range (UnitAddTorus.mFourier (d := d)))).topologicalClosure := by
    rw [UnitAddTorus.span_mFourier_closure_eq_top]; trivial
  obtain ⟨p, hp, hpG⟩ := Metric.mem_closure_iff.1 hG (m / 4) (by positivity)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 hp
  have hpx : ∀ a, p a = ∑ n ∈ insert 0 c.support, c n * (skvi_char n a : ℂ) := by
    intro a
    rw [← hc, Finsupp.sum_of_support_subset c (Finset.subset_insert 0 c.support) _ (by simp)]
    simp [skvi_char_coe]
  have hpG' : ∀ a, ‖p a - g a‖ ≤ m / 4 := fun a => by
    have h1 := (ContinuousMap.dist_apply_le_dist (f := p) (g := G) a).trans
      ((dist_comm p G).trans_le hpG.le)
    rwa [dist_eq_norm] at h1
  have hi : ∀ f : UnitAddTorus d → ℂ, Continuous f →
      Integrable f (volume : Measure (UnitAddTorus d)) :=
    fun f hf => hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : ∫ x, p x ∂(volume : Measure (UnitAddTorus d)) = c 0 := by
    simp only [hpx, skvi_char_coe]
    rw [integral_finsetSum _ fun n _ =>
        (hi _ (UnitAddTorus.mFourier n).continuous).const_mul (c n),
      Finset.sum_eq_single_of_mem 0 (Finset.mem_insert_self _ _)]
    · simp [UnitAddTorus.mFourier_zero]
    · intro n _ hn
      rw [integral_const_mul, skvi_integral_mFourier hn, mul_zero]
  refine ⟨insert 0 c.support, c, g, m / 4, Finset.mem_insert_self _ _, fun a ha => ?_,
    fun a => hpx a ▸ hpG' a, ?_⟩
  · rw [Metric.mem_ball, not_lt] at ha
    rw [hg]; exact max_eq_left (by linarith)
  · have h1 : ‖∫ x, (p x - g x) ∂(volume : Measure (UnitAddTorus d))‖ ≤ m / 4 := by
      simpa using norm_integral_le_of_norm_le_const (μ := (volume : Measure (UnitAddTorus d)))
        (Eventually.of_forall hpG')
    have h2 : ∫ x, (g x : ℂ) ∂(volume : Measure (UnitAddTorus d)) = (m : ℂ) := by
      rw [hm]; exact integral_ofReal
    have hgi : Integrable (fun x => (g x : ℂ)) (volume : Measure (UnitAddTorus d)) :=
      hi _ (Complex.continuous_ofReal.comp hgc)
    rw [integral_sub (hi _ p.continuous) hgi, hmean, h2] at h1
    have h3 := norm_sub_norm_le (m : ℂ) (c 0)
    rw [norm_sub_rev, Complex.norm_real, Real.norm_of_nonneg hm0.le] at h3
    linarith

end Torus

/-- For a mixing flow with a reversal and a displacement in a torus almost every point visits a given set
at arbitrarily late times, a set of times of positive measure, with a displacement in a given
neighbourhood, for all drifts outside of finitely many hyperplanes that depend only on the
neighbourhood. -/
theorem skew_visits {d : Type*} [Fintype d] {B : Set (UnitAddTorus d)} (hB : B ∈ 𝓝 0) :
    ∃ Ξ : Set (d → ℤ), Ξ.Finite ∧ 0 ∉ Ξ ∧
      ∀ {Y : Type u} [MeasurableSpace Y] (μ : Measure Y) [IsProbabilityMeasure μ] (φ : ℝ → Y → Y)
        (I : Y → Y) (w : ℝ → Y → UnitAddTorus d) (b : d → ℝ),
        Measurable (fun p : ℝ × Y => φ p.1 p.2) → (∀ t, MeasurePreserving (φ t) μ μ) →
        (∀ s t, ∀ᵐ y ∂μ, φ (s + t) y = φ t (φ s y)) →
        (∀ᵐ y ∂μ, φ 0 y = y) → MixingFlow μ φ → MeasurePreserving I μ μ → (∀ᵐ y ∂μ, I (I y) = y) →
        (∀ t, ∀ᵐ y ∂μ, φ t (I y) = I (φ (-t) y)) → Measurable (fun p : ℝ × Y => w p.1 p.2) →
        (∀ s t, ∀ᵐ y ∂μ, w (s + t) y = w s y + w t (φ s y)) →
        (∀ t, ∀ᵐ y ∂μ, w t (I y) = w (-t) y) → (∀ n ∈ Ξ, ∑ i, (n i : ℝ) * b i ≠ 0) →
        ∀ D, MeasurableSet D → μ D ≠ 0 → ∀ (a₀ : UnitAddTorus d) (T₀ : ℝ),
          ∀ᵐ p ∂(μ.prod (volume : Measure (UnitAddTorus d))), volume {t : ℝ | T₀ ≤ t ∧ φ t p.1 ∈ D ∧
            p.2 + w t p.1 + (fun i => ((t * b i : ℝ) : UnitAddCircle)) - a₀ ∈ B} ≠ 0 := by
  classical
  have hcirc := skvi_isProbabilityMeasure_circle
  obtain ⟨ρ, hρ, hρB⟩ := Metric.mem_nhds_iff.1 hB
  obtain ⟨F, c, g, δ, h0F, hg, hδ, hc⟩ := skvi_polynomial (d := d) hρ
  refine ⟨↑(F.erase 0), Finset.finite_toSet _, by simp, ?_⟩
  intro Y _ μ _ φ I w b hφ hφμ hφa hφ0 hmix hIμ hII hφI hw hwa hwI hb D hD hD0 a₀ T₀
  filter_upwards [skvi_visits (volume : Measure (UnitAddTorus d)) (skvi_line b)
    (skvi_line_continuous b) hφ hφμ hφa hφ0 hmix hIμ hII hφI hw hwa hwI F skvi_char
    skvi_char_continuous c h0F (fun a => by simp [skvi_char_apply])
    (fun n hn hn0 => skvi_char_line_ne (hb n (Finset.mem_coe.2 (Finset.mem_erase.2 ⟨hn0, hn⟩))))
    measurableSet_ball hg hδ hc hD hD0 a₀ T₀] with p hp h0
  refine hp (measure_mono_null ?_ h0)
  rintro t ⟨h1, h2, h3⟩
  exact ⟨h1, h2, hρB h3⟩

end HardBallsBox
