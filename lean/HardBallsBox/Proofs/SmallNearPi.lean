-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.SmallNearProd
public import Mathlib.MeasureTheory.Constructions.Pi

/-!
# Sets that are small near hypersurfaces: finite products

A finite product splits, isometrically and with the product measure, into one factor and the product of
the others. So the bound for one factor of a product of two spaces gives the bound for each factor.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

section Split

variable {Q : Type*} [Fintype Q] [DecidableEq Q] {E : Q → Type*} [∀ a, NormedAddCommGroup (E a)]
  [∀ a, NormedSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)] [∀ a, MeasurableSpace (E a)]
  [∀ a, BorelSpace (E a)]

theorem snpi_isometry (a : Q) : Isometry (Homeomorph.piSplitAt a E) := by
  refine Isometry.of_dist_eq fun y z => ?_
  rw [Prod.dist_eq]
  refine le_antisymm (max_le (dist_le_pi_dist y z a)
    ((dist_pi_le_iff dist_nonneg).2 fun b => dist_le_pi_dist y z b)) ?_
  refine (dist_pi_le_iff (dist_nonneg.trans (le_max_left _ _))).2 fun b => ?_
  by_cases h : b = a
  · subst h
    exact le_max_left _ _
  · exact le_trans (dist_le_pi_dist (fun j : {j // j ≠ a} => y j) (fun j => z j) ⟨b, h⟩)
      (le_max_right _ _)

theorem snpi_preserving (μ : ∀ a, Measure (E a)) [∀ a, SigmaFinite (μ a)] (a : Q) :
    MeasurePreserving (Homeomorph.piSplitAt a E).symm.toMeasurableEquiv
      ((μ a).prod (Measure.pi fun b : {b // b ≠ a} => μ b)) (Measure.pi μ) := by
  refine ⟨MeasurableEquiv.measurable _, (Measure.pi_eq fun s hs => ?_).symm⟩
  rw [MeasurableEquiv.map_apply]
  have h1 : (Homeomorph.piSplitAt a E).symm.toMeasurableEquiv ⁻¹' (univ.pi s) =
      s a ×ˢ univ.pi fun b : {b // b ≠ a} => s b := by
    ext p
    obtain ⟨y, rfl⟩ := (Homeomorph.piSplitAt a E).surjective p
    have h2 : (Homeomorph.piSplitAt a E).symm.toMeasurableEquiv (Homeomorph.piSplitAt a E y) = y :=
      (Homeomorph.piSplitAt a E).symm_apply_apply y
    rw [mem_preimage, h2]
    refine ⟨fun h => ⟨h a trivial, fun b _ => h b trivial⟩, fun h b _ => ?_⟩
    by_cases hb : b = a
    · subst hb; exact h.1
    · exact h.2 ⟨b, hb⟩ trivial
  rw [h1, Measure.prod_prod, Measure.pi_pi, Fintype.prod_eq_mul_prod_subtype_ne _ a]

/-- The measure of a set of the product, computed in the split product. -/
theorem snpi_measure (μ : ∀ a, Measure (E a)) [∀ a, SigmaFinite (μ a)] (a : Q)
    (S : Set (∀ a, E a)) : Measure.pi μ S =
      ((μ a).prod (Measure.pi fun b : {b // b ≠ a} => μ b))
        ((Homeomorph.piSplitAt a E).symm ⁻¹' S) :=
  ((snpi_preserving μ a).measure_preimage_equiv S).symm

theorem snpi_symm_apply (a : Q) (p : E a × ∀ b : {b // b ≠ a}, E b) :
    (Homeomorph.piSplitAt a E).symm p a = p.1 ∧
      ∀ b : {b // b ≠ a}, (Homeomorph.piSplitAt a E).symm p b = p.2 b := by
  have h := (Homeomorph.piSplitAt a E).apply_symm_apply p
  exact ⟨congrArg Prod.fst h, fun b => congrFun (congrArg Prod.snd h) b⟩

/-- The bound near closed sets for the sets that are small in one factor. -/
theorem snpi_factor (μ : ∀ a, Measure (E a)) [∀ a, (μ a).IsAddHaarMeasure] {B : ∀ a, Set (E a)}
    (hB : ∀ a, IsOpen (B a)) (hBb : ∀ a, Bornology.IsBounded (B a)) {Bad : ∀ a, ℝ → Set (E a)}
    {K : ∀ a, ℕ → Set (E a)} (a : Q) (h : SmallNear (μ a) (B a) (Bad a) (K a))
    {F : ℕ → Set (∀ a, E a)} (hF : ∀ j, IsClosed (F j)) (hanti : Antitone F)
    (hnull : ∀ i, μH[(Module.finrank ℝ (∀ a, E a) : ℝ) - 1]
      {y | y a ∈ K a i ∧ y ∈ closure (univ.pi B) ∧ ∀ j, y ∈ F j} = 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ j, ∀ᶠ ε : ℝ in 𝓝[>] 0, Measure.pi μ (univ.pi B ∩ F j ∩ {y | y a ∈ Bad a ε}) ≤
      ENNReal.ofReal (δ * ε) := by
  set e := Homeomorph.piSplitAt a E with he
  have hdim : (Module.finrank ℝ (∀ a, E a) : ℝ) = (Module.finrank ℝ (E a) : ℝ) +
      Module.finrank ℝ (∀ b : {b // b ≠ a}, E b) := by
    rw [Module.finrank_pi_fintype, Module.finrank_pi_fintype]
    have h1 : ∑ b, Module.finrank ℝ (E b) = Module.finrank ℝ (E a) +
        ∑ b : {b // b ≠ a}, Module.finrank ℝ (E b) :=
      Fintype.sum_eq_add_sum_subtype_ne (fun b => Module.finrank ℝ (E b)) a
    rw [h1]
    push_cast
    rfl
  have hsymm : ∀ p : E a × ∀ b : {b // b ≠ a}, E b, e.symm p a = p.1 ∧
      ∀ b : {b // b ≠ a}, e.symm p b = p.2 b := snpi_symm_apply a
  have hopen : IsOpen (univ.pi fun b : {b // b ≠ a} => B b) :=
    isOpen_set_pi finite_univ fun b _ => hB b
  have hbdd : Bornology.IsBounded (univ.pi fun b : {b // b ≠ a} => B b) :=
    Bornology.isBounded_pi.2 (Or.inr fun b => hBb b)
  obtain ⟨j, hj⟩ := snpr_half (μ a) (Measure.pi fun b : {b // b ≠ a} => μ b) (hBb a) hopen hbdd h
    (F := fun j => e.symm ⁻¹' F j) (fun j => (hF j).preimage e.symm.continuous)
    (fun i j hij y hy => hanti hij hy) (fun i => by
      have h2 := hnull i
      rw [hdim, ← (snpi_isometry a).hausdorffMeasure_image (Or.inr e.surjective)] at h2
      refine measure_mono_null (fun p hp => ?_) h2
      refine ⟨e.symm p, ⟨?_, ?_, hp.2.2⟩, e.apply_symm_apply p⟩
      · rw [(hsymm p).1]; exact hp.1.1
      · rw [closure_pi_set]
        have h3 := hp.2.1
        rw [closure_pi_set] at h3
        intro b _
        by_cases hb : b = a
        · subst hb; rw [(hsymm p).1]; exact hp.1.2
        · rw [(hsymm p).2 ⟨b, hb⟩]; exact h3 ⟨b, hb⟩ trivial) hδ
  refine ⟨j, hj.mono fun ε hε => ?_⟩
  rw [snpi_measure μ a]
  refine (measure_mono fun p hp => ?_).trans hε
  refine ⟨⟨⟨?_, fun b _ => ?_⟩, hp.1.2⟩, ?_⟩
  · have := hp.1.1 a trivial
    rwa [(hsymm p).1] at this
  · have := hp.1.1 b trivial
    rwa [(hsymm p).2 b] at this
  · have : e.symm p a ∈ Bad a ε := hp.2
    rwa [(hsymm p).1] at this

/-- The volume of the sets that are small in one factor. -/
theorem snpi_volume (μ : ∀ a, Measure (E a)) [∀ a, (μ a).IsAddHaarMeasure] {B : ∀ a, Set (E a)}
    (hBb : ∀ a, Bornology.IsBounded (B a)) {Bad : ∀ a, ℝ → Set (E a)} {K : ∀ a, ℕ → Set (E a)}
    (a : Q) (h : SmallNear (μ a) (B a) (Bad a) (K a)) :
    ∃ K₀ : ℝ, 0 ≤ K₀ ∧ ∀ᶠ ε : ℝ in 𝓝[>] 0, Measure.pi μ (univ.pi B ∩ {y | y a ∈ Bad a ε}) ≤
      ENNReal.ofReal (K₀ * ε) := by
  obtain ⟨c, hc⟩ := h.1
  have hfin : ∀ b, μ b (B b) ≠ ⊤ := fun b => (hBb b).measure_lt_top.ne
  set P : ℝ≥0∞ := ∏ b : {b // b ≠ a}, μ b (B b) with hP
  have hPtop : P ≠ ⊤ := ENNReal.prod_ne_top fun b _ => hfin b
  refine ⟨|c| * P.toReal, by positivity, ?_⟩
  filter_upwards [hc, self_mem_nhdsWithin] with ε hε hε0
  have hε0 : (0 : ℝ) < ε := hε0
  have hsub : (univ.pi B ∩ {y | y a ∈ Bad a ε}) ⊆
      univ.pi (Function.update B a (B a ∩ Bad a ε)) := by
    intro y hy b _
    by_cases hb : b = a
    · subst hb
      rw [Function.update_self]
      exact ⟨hy.1 b trivial, hy.2⟩
    · rw [Function.update_of_ne hb]
      exact hy.1 b trivial
  refine (measure_mono hsub).trans ?_
  rw [Measure.pi_pi, Fintype.prod_eq_mul_prod_subtype_ne _ a, Function.update_self]
  have h2 : ∏ b : {b // b ≠ a}, μ b (Function.update B a (B a ∩ Bad a ε) b) = P :=
    Finset.prod_congr rfl fun b _ => by rw [Function.update_of_ne b.2]
  rw [h2]
  calc μ a (B a ∩ Bad a ε) * P ≤ ENNReal.ofReal (|c| * ε) * ENNReal.ofReal P.toReal := by
        rw [ENNReal.ofReal_toReal hPtop]
        gcongr
        exact hε.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (le_abs_self _) hε0.le))
    _ = ENNReal.ofReal (|c| * P.toReal * ε) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        ring

end Split

/-- The property of being small near given hypersurfaces passes to finite products. -/
theorem smallNear_pi {Q : Type*} [Fintype Q] {E : Q → Type*} [∀ a, NormedAddCommGroup (E a)]
    [∀ a, NormedSpace ℝ (E a)] [∀ a, FiniteDimensional ℝ (E a)] [∀ a, MeasurableSpace (E a)]
    [∀ a, BorelSpace (E a)] (μ : ∀ a, Measure (E a)) [∀ a, (μ a).IsAddHaarMeasure]
    {B : ∀ a, Set (E a)} (hB : ∀ a, IsOpen (B a)) (hBb : ∀ a, Bornology.IsBounded (B a))
    {Bad : ∀ a, ℝ → Set (E a)} {K : ∀ a, ℕ → Set (E a)}
    (h : ∀ a, SmallNear (μ a) (B a) (Bad a) (K a)) :
    ∃ f : ℕ → Set (∀ a, E a), (∀ i, f i = ∅ ∨ ∃ a j, f i = {y | y a ∈ K a j}) ∧
      SmallNear (Measure.pi μ) (univ.pi B) (fun ε => {y | ∃ a, y a ∈ Bad a ε}) f := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (Option (Q × ℕ))
  let f : ℕ → Set (∀ a, E a) := fun i =>
    match e i with
    | none => ∅
    | some p => {y | y p.1 ∈ K p.1 p.2}
  have hf : ∀ a j, ∃ i, f i = {y | y a ∈ K a j} := by
    intro a j
    obtain ⟨i, hi⟩ := he (some (a, j))
    exact ⟨i, by simp only [f, hi]⟩
  have hunion : ∀ (S : Set (∀ a, E a)) (ε : ℝ),
      Measure.pi μ (S ∩ {y | ∃ a, y a ∈ Bad a ε}) ≤
        ∑ a, Measure.pi μ (S ∩ {y | y a ∈ Bad a ε}) := by
    intro S ε
    refine (measure_mono ?_).trans (measure_iUnion_fintype_le _ _)
    rintro y ⟨hy, a, ha⟩
    exact mem_iUnion.2 ⟨a, hy, ha⟩
  refine ⟨f, fun i => ?_, ?_, ?_⟩
  · rcases hi : e i with _ | p
    · exact Or.inl (by simp only [f, hi])
    · exact Or.inr ⟨p.1, p.2, by simp only [f, hi]⟩
  · choose c hc0 hc using fun a => snpi_volume μ hBb a (h a)
    refine ⟨∑ a, c a, ?_⟩
    filter_upwards [eventually_all.2 hc, self_mem_nhdsWithin] with ε hε hε0
    have hε0 : (0 : ℝ) < ε := hε0
    refine (hunion _ ε).trans ((Finset.sum_le_sum fun a _ => hε a).trans (le_of_eq ?_))
    rw [← ENNReal.ofReal_sum_of_nonneg fun a _ => mul_nonneg (hc0 a) hε0.le, Finset.sum_mul]
  · intro F hF hanti hnull δ hδ
    have hn : (0 : ℝ) < (Fintype.card Q : ℝ) + 1 := by positivity
    have hstep : ∀ a, ∃ j, ∀ᶠ ε : ℝ in 𝓝[>] 0,
        Measure.pi μ (univ.pi B ∩ F j ∩ {y | y a ∈ Bad a ε}) ≤
          ENNReal.ofReal (δ / (Fintype.card Q + 1) * ε) := fun a =>
      snpi_factor μ hB hBb a (h a) hF hanti (fun i => by
        obtain ⟨k, hk⟩ := hf a i
        refine measure_mono_null (fun y hy => ?_) (hnull k)
        rw [hk]
        exact ⟨⟨hy.1, hy.2.1⟩, hy.2.2⟩) (div_pos hδ hn)
    choose j hj using hstep
    refine ⟨Finset.univ.sup j, ?_⟩
    filter_upwards [eventually_all.2 hj, self_mem_nhdsWithin] with ε hε hε0
    have hε0 : (0 : ℝ) < ε := hε0
    have hle : ∀ a, Measure.pi μ (univ.pi B ∩ F (Finset.univ.sup j) ∩ {y | y a ∈ Bad a ε}) ≤
        ENNReal.ofReal (δ / (Fintype.card Q + 1) * ε) := fun a =>
      (measure_mono (inter_subset_inter_left _ (inter_subset_inter_right _
        (hanti (Finset.le_sup (Finset.mem_univ a)))))).trans (hε a)
    refine (hunion _ ε).trans ((Finset.sum_le_sum fun a _ => hle a).trans ?_)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (Fintype.card Q : ℝ) * (δ / (Fintype.card Q + 1) * ε) =
        (Fintype.card Q / (Fintype.card Q + 1)) * (δ * ε) := by ring
    rw [h3]
    have h4 : (Fintype.card Q : ℝ) / (Fintype.card Q + 1) ≤ 1 := by
      rw [div_le_one hn]; linarith
    have h5 : 0 ≤ δ * ε := by positivity
    nlinarith

end HardBallsBox
