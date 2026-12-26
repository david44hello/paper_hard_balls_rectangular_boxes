-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.DistortionDefs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# A finite product of mixing flows is mixing

For boxes the correlations factor. The convergence passes from the boxes to all measurable sets,
first in the second set and then in the first one, by a general statement: when a family of measures
below a finite measure converges on a π-system that generates the σ-algebra, and on the whole space,
then it converges on every measurable set.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

/-- Convergence of measures below a fixed finite measure passes from a generating π-system to all
measurable sets. -/
theorem mxpi_tendsto_of_isPiSystem {X α : Type*} {l : Filter α} [m : MeasurableSpace X]
    {μ ρ : Measure X} [IsFiniteMeasure μ] {σ : α → Measure X} (hσ : ∀ t, σ t ≤ μ) (hρ : ρ ≤ μ)
    {C : Set (Set X)} (hgen : m = MeasurableSpace.generateFrom C) (hC : IsPiSystem C)
    (huniv : Tendsto (fun t => σ t univ) l (𝓝 (ρ univ)))
    (h : ∀ s ∈ C, Tendsto (fun t => σ t s) l (𝓝 (ρ s))) {s : Set X} (hs : MeasurableSet s) :
    Tendsto (fun t => σ t s) l (𝓝 (ρ s)) := by
  have hfσ : ∀ t s, σ t s ≠ ∞ := fun t s => ((hσ t s).trans_lt (measure_lt_top μ s)).ne
  have hfρ : ∀ s, ρ s ≠ ∞ := fun s => ((hρ s).trans_lt (measure_lt_top μ s)).ne
  induction s, hs using MeasurableSpace.induction_on_inter hgen hC with
  | empty => simpa using tendsto_const_nhds
  | basic s hs => exact h s hs
  | compl s hs ih =>
    simp only [measure_compl hs (hfσ _ s), measure_compl hs (hfρ s)]
    exact ENNReal.Tendsto.sub huniv ih (Or.inl (hfρ univ))
  | iUnion f hd hf ih =>
    have hsum : Summable fun i => (μ (f i)).toReal := by
      refine ENNReal.summable_toReal ?_
      rw [← measure_iUnion hd hf]
      exact measure_ne_top μ _
    rw [← ENNReal.tendsto_toReal_iff (fun t => hfσ t _) (hfρ _)]
    simp only [measure_iUnion hd hf, ENNReal.tsum_toReal_eq (fun i => hfσ _ (f i)),
      ENNReal.tsum_toReal_eq (fun i => hfρ (f i))]
    refine tendsto_tsum_of_dominated_convergence hsum
      (fun i => (ENNReal.tendsto_toReal_iff (fun t => hfσ t _) (hfρ _)).2 (ih i))
      (Eventually.of_forall fun t i => ?_)
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.toReal_mono (measure_ne_top μ _) (hσ t _)

/-- A measure preserving flow of a probability space is mixing when the correlations converge for the
sets of a π-system that generates the σ-algebra and contains the whole space. -/
theorem mxpi_mixingFlow_of_isPiSystem {X : Type*} [m : MeasurableSpace X] {μ : Measure X}
    [IsProbabilityMeasure μ] {T : ℝ → X → X} (hT : ∀ t, MeasurePreserving (T t) μ μ)
    {C : Set (Set X)} (hgen : m = MeasurableSpace.generateFrom C) (hC : IsPiSystem C)
    (huniv : univ ∈ C)
    (h : ∀ A ∈ C, ∀ B ∈ C, Tendsto (fun t => μ (A ∩ T t ⁻¹' B)) atTop (𝓝 (μ A * μ B))) :
    MixingFlow μ T := by
  have hmeas : ∀ A ∈ C, MeasurableSet A := fun A hA => by
    rw [hgen]; exact MeasurableSpace.measurableSet_generateFrom hA
  have hsmul : ∀ s : Set X, μ s • μ ≤ μ := fun s A => by
    simpa using mul_le_of_le_one_left (zero_le (a := μ A)) (prob_le_one (μ := μ) (s := s))
  have step : ∀ A ∈ C, ∀ B, MeasurableSet B →
      Tendsto (fun t => μ (A ∩ T t ⁻¹' B)) atTop (𝓝 (μ A * μ B)) := by
    intro A hA B hB
    have key : ∀ t (B : Set X), MeasurableSet B →
        (μ.restrict A).map (T t) B = μ (A ∩ T t ⁻¹' B) := fun t B hB => by
      rw [Measure.map_apply (hT t).measurable hB, Measure.restrict_apply ((hT t).measurable hB),
        inter_comm]
    have := mxpi_tendsto_of_isPiSystem (l := atTop) (μ := μ) (ρ := μ A • μ)
      (σ := fun t => (μ.restrict A).map (T t))
      (fun t => (Measure.map_mono Measure.restrict_le_self (hT t).measurable).trans_eq (hT t).map_eq)
      (hsmul A) hgen hC
      (by
        simpa only [key _ _ MeasurableSet.univ, smul_apply, smul_eq_mul]
          using h A hA univ huniv)
      (fun s hs => by
        simpa only [key _ _ (hmeas s hs), smul_apply, smul_eq_mul] using h A hA s hs) hB
    simpa only [key _ _ hB, smul_apply, smul_eq_mul] using this
  intro A B hA hB
  have key : ∀ t (A : Set X), MeasurableSet A →
      μ.restrict (T t ⁻¹' B) A = μ (A ∩ T t ⁻¹' B) := fun t A hA => Measure.restrict_apply hA
  have := mxpi_tendsto_of_isPiSystem (l := atTop) (μ := μ) (ρ := μ B • μ)
    (σ := fun t => μ.restrict (T t ⁻¹' B)) (fun t => Measure.restrict_le_self) (hsmul B) hgen hC
    (by
      simpa only [key _ _ MeasurableSet.univ, smul_apply, smul_eq_mul, mul_comm (μ B)]
        using step univ huniv B hB)
    (fun s hs => by
      simpa only [key _ _ (hmeas s hs), smul_apply, smul_eq_mul, mul_comm (μ B)]
        using step s hs B hB) hA
  simpa only [key _ _ hA, smul_apply, smul_eq_mul, mul_comm (μ B)] using this

/-- A finite product of mixing flows is mixing. -/
theorem mixing_pi {Q : Type*} [Fintype Q] {Y : Q → Type*} [∀ q, MeasurableSpace (Y q)]
    (μ : ∀ q, Measure (Y q)) [∀ q, IsProbabilityMeasure (μ q)] (φ : ∀ q, ℝ → Y q → Y q)
    (hm : ∀ q t, MeasurePreserving (φ q t) (μ q) (μ q)) (h : ∀ q, MixingFlow (μ q) (φ q)) :
    MixingFlow (Measure.pi μ) fun t y q => φ q t (y q) := by
  refine mxpi_mixingFlow_of_isPiSystem (fun t => measurePreserving_pi μ μ fun q => hm q t)
    generateFrom_pi.symm isPiSystem_pi ⟨fun _ => univ, fun _ _ => MeasurableSet.univ, pi_univ _⟩ ?_
  rintro _ ⟨s, hs, rfl⟩ _ ⟨r, hr, rfl⟩
  have hbox : ∀ t : ℝ, univ.pi s ∩ (fun (y : ∀ q, Y q) q => φ q t (y q)) ⁻¹' univ.pi r =
      univ.pi fun q => s q ∩ φ q t ⁻¹' r q := fun t => by
    ext y
    simp only [mem_inter_iff, mem_preimage, mem_univ_pi, forall_and]
  simp only [hbox, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact ENNReal.tendsto_finsetProd_of_ne_top _
    (fun q _ => h q (s q) (r q) (hs q (mem_univ q)) (hr q (mem_univ q)))
    (fun q _ => ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))

end HardBallsBox
