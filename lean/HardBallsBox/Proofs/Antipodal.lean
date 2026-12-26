-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ReductionBase
public import HardBallsBox.Proofs.FreeFactor
public import HardBallsBox.Proofs.WithinBase
public import HardBallsBox.Proofs.AvoidLines
public import HardBallsBox.Proofs.HausdorffProduct
public import HardBallsBox.Proofs.TailKinds
public import HardBallsBox.Proofs.TailAntipodal
public import HardBallsBox.Proofs.RankFamily

/-!
# The orbits of two equal balls that use one antipodal pair of parities

Two balls of equal mass in a box whose axes all have walls, with collisions of the parities `±ε₀`
only. The half sums and half differences `(q_i ∓ ε₀ q_j) / 2` and the same combinations of the
velocities give two independent states, and each of them follows an orbit of two balls on a torus.
All parities are admissible in the box, also the mixed ones. Hence, when one of the two orbits comes
near a hyperplane of the lattice, the other one has to keep a distance from a line. An orbit of two
balls on a torus with a nonzero velocity comes near such a hyperplane at arbitrarily late times, so
the other orbit belongs to a thin set.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Apod

/-! ### Half sums and half differences -/

section Pairs

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ν : ℕ}

/-- The configuration of two balls with the half difference `p.1` and the half sum `p.2`, for the signs
`ε` of the second ball. -/
@[expose] noncomputable def apodComb (i j : κ) (hij : i ≠ j) (hκ : ∀ l, l = i ∨ l = j) (ε : Fin ν → ℤˣ) :
    (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) ≃ₗ[ℝ] Conf κ ν where
  toFun p := fun l => WithLp.toLp 2 fun s =>
    if l = i then p.1 s + p.2 s else ((ε s : ℤ) : ℝ) * (p.2 s - p.1 s)
  invFun q := (WithLp.toLp 2 fun s => (q i s - ((ε s : ℤ) : ℝ) * q j s) / 2,
    WithLp.toLp 2 fun s => (q i s + ((ε s : ℤ) : ℝ) * q j s) / 2)
  map_add' p p' := by
    ext l s
    by_cases h : l = i <;> simp [h] <;> ring
  map_smul' c p := by
    ext l s
    by_cases h : l = i <;> simp [h] <;> ring
  left_inv p := by
    have h1 : ∀ s, ((ε s : ℤ) : ℝ) * ((ε s : ℤ) : ℝ) = 1 := fun s => by
      rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]
    refine Prod.ext ?_ ?_ <;> ext s <;> simp only [hij.symm, ite_true, ite_false] <;>
      [linear_combination ((p.1 s - p.2 s) / 2) * h1 s; linear_combination ((p.2 s - p.1 s) / 2) * h1 s]
  right_inv q := by
    have h1 : ∀ s, ((ε s : ℤ) : ℝ) * ((ε s : ℤ) : ℝ) = 1 := fun s => by
      rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]
    ext l s
    rcases hκ l with rfl | rfl
    · simp only [ite_true]; ring
    · simp only [hij.symm, ite_false]
      linear_combination (q l s) * h1 s

/-- The state of two balls with given states of the half difference and of the half sum. -/
@[expose] noncomputable def apodState (i j : κ) (hij : i ≠ j) (hκ : ∀ l, l = i ∨ l = j) (ε : Fin ν → ℤˣ) :
    ((EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) ×
      (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))) ≃L[ℝ] (Conf κ ν × Conf κ ν) :=
  (ContinuousLinearEquiv.prodProdProdComm ℝ (EuclideanSpace ℝ (Fin ν)) (EuclideanSpace ℝ (Fin ν))
    (EuclideanSpace ℝ (Fin ν)) (EuclideanSpace ℝ (Fin ν))).trans
    ((apodComb i j hij hκ ε).toContinuousLinearEquiv.prodCongr
      (apodComb i j hij hκ ε).toContinuousLinearEquiv)

variable {i j : κ} {hij : i ≠ j} {hκ : ∀ l, l = i ∨ l = j} {ε : Fin ν → ℤˣ}

theorem apodState_apply (x y : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) :
    apodState i j hij hκ ε (x, y) =
      (apodComb i j hij hκ ε (x.1, y.1), apodComb i j hij hκ ε (x.2, y.2)) := rfl

theorem apodComb_fst (p : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) (s : Fin ν) :
    apodComb i j hij hκ ε p i s = p.1 s + p.2 s := by
  simp [apodComb]

theorem apodComb_snd (p : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) (s : Fin ν) :
    apodComb i j hij hκ ε p j s = ((ε s : ℤ) : ℝ) * (p.2 s - p.1 s) := by
  simp [apodComb, hij.symm]

/-- The exchange of the two factors is the change of the parity to its negative. -/
theorem apodState_swap (x y : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) :
    apodState i j hij hκ (-ε) (y, x) = apodState i j hij hκ ε (x, y) := by
  have h : ∀ a c : EuclideanSpace ℝ (Fin ν),
      apodComb i j hij hκ (-ε) (c, a) = apodComb i j hij hκ ε (a, c) := by
    intro a c
    ext l s
    rcases hκ l with rfl | rfl
    · rw [apodComb_fst, apodComb_fst]; ring
    · rw [apodComb_snd, apodComb_snd, Pi.neg_apply, Units.val_neg, Int.cast_neg]; ring
  rw [apodState_apply, apodState_apply, h, h]

/-- A common translation and a common drift are the second component for the trivial parity. -/
theorem apodState_move (x c : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) :
    apodState i j hij hκ 1 (x, c) =
      ((apodState i j hij hκ 1 (x, 0)).1 + (fun _ => c.1),
        (apodState i j hij hκ 1 (x, 0)).2 + (fun _ => c.2)) := by
  have h : ∀ a c : EuclideanSpace ℝ (Fin ν),
      apodComb i j hij hκ 1 (a, c) = apodComb i j hij hκ 1 (a, 0) + fun _ => c := by
    intro a c
    ext l s
    rw [Pi.add_apply, PiLp.add_apply]
    rcases hκ l with rfl | rfl
    · rw [apodComb_fst, apodComb_fst]; simp
    · rw [apodComb_snd, apodComb_snd]; simp; ring
  rw [apodState_apply, apodState_apply, h x.1, h x.2]
  rfl

/-- The representing vectors of a linear form in the two factors. -/
theorem apod_sum_inner {m : ℝ} {mass : κ → ℝ} (hm : ∀ l, mass l = m) (z q : Conf κ ν) :
    ∑ l, mass l * inner ℝ (z l) (q l) =
      2 * m * (inner ℝ ((apodComb i j hij hκ ε).symm z).1 ((apodComb i j hij hκ ε).symm q).1 +
        inner ℝ ((apodComb i j hij hκ ε).symm z).2 ((apodComb i j hij hκ ε).symm q).2) := by
  obtain ⟨p, rfl⟩ := (apodComb i j hij hκ ε).surjective z
  obtain ⟨p', rfl⟩ := (apodComb i j hij hκ ε).surjective q
  rw [LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
  have h0 : (Finset.univ : Finset κ) = {i, j} := by
    ext l; simpa using hκ l
  rw [h0, Finset.sum_pair hij, hm, hm]
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, apodComb_fst, apodComb_snd,
    ← Finset.sum_add_distrib, ← mul_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have h1 : ((ε s : ℤ) : ℝ) * ((ε s : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]
  linear_combination (m * (p'.2 s - p'.1 s) * (p.2 s - p.1 s)) * h1

end Pairs

/-! ### Linear forms with a negative quadratic form -/

section Forms

variable {ν : ℕ}

/-- The linear forms on the states of one vector whose representing vectors have a negative inner
product. -/
@[expose] def apodNeg (ν : ℕ) :
    Set ((EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) →L[ℝ] ℝ) :=
  {L | ∃ z w : EuclideanSpace ℝ (Fin ν), inner ℝ z w < 0 ∧
    ∀ ξ, L ξ = inner ℝ z ξ.1 + inner ℝ w ξ.2}

theorem isOpen_apodNeg : IsOpen (apodNeg ν) := by
  let V := EuclideanSpace ℝ (Fin ν)
  let A : ((V × V) →L[ℝ] ℝ) → V := fun L =>
    (InnerProductSpace.toDual ℝ V).symm (L.comp (ContinuousLinearMap.inl ℝ V V))
  let B : ((V × V) →L[ℝ] ℝ) → V := fun L =>
    (InnerProductSpace.toDual ℝ V).symm (L.comp (ContinuousLinearMap.inr ℝ V V))
  have hA : Continuous A := (InnerProductSpace.toDual ℝ V).symm.continuous.comp
    (continuous_id.clm_comp continuous_const)
  have hB : Continuous B := (InnerProductSpace.toDual ℝ V).symm.continuous.comp
    (continuous_id.clm_comp continuous_const)
  have hA' : ∀ L a, inner ℝ (A L) a = L (a, 0) := fun L a =>
    InnerProductSpace.toDual_symm_apply
  have hB' : ∀ L a, inner ℝ (B L) a = L (0, a) := fun L a =>
    InnerProductSpace.toDual_symm_apply
  have h : apodNeg ν = {L | inner ℝ (A L) (B L) < 0} := by
    ext L
    constructor
    · rintro ⟨z, w, h1, h2⟩
      have h3 : A L = z := ext_inner_right ℝ fun a => by rw [hA', h2]; simp
      have h4 : B L = w := ext_inner_right ℝ fun a => by rw [hB', h2]; simp
      change inner ℝ (A L) (B L) < 0
      rw [h3, h4]
      exact h1
    · intro h1
      refine ⟨A L, B L, h1, fun ξ => ?_⟩
      rw [hA', hB', ← map_add]
      simp
  rw [h]
  exact isOpen_lt (hA.inner hB) continuous_const

theorem zero_notMem_apodNeg :
    (0 : (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) →L[ℝ] ℝ) ∉ apodNeg ν := by
  rintro ⟨z, w, h1, h2⟩
  have h3 := h2 (z, 0)
  have h4 : z = 0 := by simpa using h3.symm
  rw [h4, inner_zero_left] at h1
  exact lt_irrefl _ h1

end Forms

/-! ### Null sets and the two factors -/

section Null

variable {κ : Type*} [Fintype κ] [DecidableEq κ] {ν : ℕ}
  {i j : κ} {hij : i ≠ j} {hκ : ∀ l, l = i ∨ l = j} {ε : Fin ν → ℤˣ}

theorem apod_image_null {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [NormedAddCommGroup F]
    [NormedSpace ℝ F] [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] (L : E ≃L[ℝ] F)
    (μ : Measure E) [μ.IsAddHaarMeasure] (μ' : Measure F) [μ'.IsAddHaarMeasure] {B : Set E}
    (hB : μ B = 0) : μ' (L '' B) = 0 := by
  have h1 : μ' ≪ μ.map L := Measure.absolutelyContinuous_isAddHaarMeasure _ _
  refine h1 ?_
  have h2 : μ.map L (L '' B) = μ (L ⁻¹' (L '' B)) :=
    L.toHomeomorph.toMeasurableEquiv.map_apply _
  rw [h2, L.injective.preimage_image, hB]

/-- A set of states of the first factor is null when the states of two balls over it belong to a null
set. -/
theorem apod_volume_null {S : Set (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))}
    {B : Set (Conf κ ν × Conf κ ν)}
    (hB : (Measure.addHaar : Measure (Conf κ ν × Conf κ ν)) B = 0)
    (h : ∀ x ∈ S, ∀ c, apodState i j hij hκ ε (x, c) ∈ B) :
    (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))) S = 0 := by
  let V := EuclideanSpace ℝ (Fin ν)
  have h1 := apod_image_null (apodState i j hij hκ ε).symm Measure.addHaar
    ((Measure.addHaar : Measure (V × V)).prod (Measure.addHaar : Measure (V × V))) hB
  have h2 : S ×ˢ (univ : Set (V × V)) ⊆ (apodState i j hij hκ ε).symm '' B := by
    rintro ⟨x, c⟩ ⟨hx, -⟩
    exact ⟨_, h x hx c, ContinuousLinearEquiv.symm_apply_apply _ _⟩
  have h3 := measure_mono_null h2 h1
  rw [Measure.prod_prod] at h3
  refine (mul_eq_zero.1 h3).resolve_right ?_
  exact (Measure.measure_univ_pos.2 (NeZero.ne _)).ne'

theorem apod_finrank (i j : κ) (hij : i ≠ j) (hκ : ∀ l, l = i ∨ l = j) :
    Module.finrank ℝ (Conf κ ν × Conf κ ν) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) +
        Module.finrank ℝ (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) := by
  rw [← (apodState i j hij hκ 1).toLinearEquiv.finrank_eq]
  exact Module.finrank_prod

theorem apod_finrank_vec :
    Module.finrank ℝ (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) = ν + ν := by
  rw [Module.finrank_prod, finrank_euclideanSpace_fin]

/-- The same for the measure of the hypersurfaces. -/
theorem apod_hausdorff_null (hν : 2 ≤ ν) (i j : κ) (hij : i ≠ j) (hκ : ∀ l, l = i ∨ l = j)
    (ε : Fin ν → ℤˣ)
    {S : Set (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))}
    {B : Set (Conf κ ν × Conf κ ν)}
    (hB : μH[(Module.finrank ℝ (Conf κ ν × Conf κ ν) : ℝ) - 1] B = 0)
    (h : ∀ x ∈ S, ∀ c, apodState i j hij hκ ε (x, c) ∈ B) :
    μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) : ℝ) - 1] S = 0 := by
  rw [apod_finrank i j hij hκ] at hB
  have hk := apod_finrank_vec (ν := ν)
  generalize Module.finrank ℝ (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) = k at hB hk ⊢
  have hk2 : (4 : ℝ) ≤ k := by exact_mod_cast (by omega : 4 ≤ k)
  let e : (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) ≃L[ℝ] (Fin k → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [apod_finrank_vec, Module.finrank_fin_fun, hk])
  let L : (Conf κ ν × Conf κ ν) ≃L[ℝ]
      ((EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) × (Fin k → ℝ)) :=
    (apodState i j hij hκ ε).symm.trans ((ContinuousLinearEquiv.refl ℝ _).prodCongr e)
  have h1 : μH[((k : ℝ) - 1) + k] (L '' B) = 0 := by
    have h2 : ((k : ℝ) - 1) + k = ((k + k : ℕ) : ℝ) - 1 := by push_cast; ring
    have h3 := L.toContinuousLinearMap.lipschitzWith.hausdorffMeasure_image_le
      (d := ((k + k : ℕ) : ℝ) - 1)
      (by push_cast; linarith) B
    rw [hB, mul_zero] at h3
    rw [h2]
    exact nonpos_iff_eq_zero.1 h3
  refine hausdorff_null_of_prod (k := k) (by linarith) one_pos (measure_mono_null ?_ h1)
  rintro ⟨x, w⟩ ⟨hx, -⟩
  refine ⟨_, h x hx (e.symm w), ?_⟩
  change ((ContinuousLinearEquiv.refl ℝ _).prodCongr e)
    ((apodState i j hij hκ ε).symm (apodState i j hij hκ ε (x, e.symm w))) = (x, w)
  rw [ContinuousLinearEquiv.symm_apply_apply]
  exact Prod.ext rfl (e.apply_symm_apply w)

/-- The states with velocity zero are null on the hypersurfaces. -/
theorem apod_rest_null (hν : 2 ≤ ν) :
    μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) : ℝ) - 1]
      {x : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν) | x.2 = 0} = 0 := by
  rw [apod_finrank_vec]
  have h1 : μH[((ν + ν : ℕ) : ℝ) - 1] (univ : Set (EuclideanSpace ℝ (Fin ν))) = 0 := by
    have h2 : ((ν + ν : ℕ) : ℝ) - 1 = (((ν + ν - 1 : ℕ) : ℝ≥0) : ℝ) := by
      rw [NNReal.coe_natCast, Nat.cast_sub (by omega), Nat.cast_one]
    rw [h2]
    refine hausdorffMeasure_of_dimH_lt ?_
    rw [Real.dimH_univ_eq_finrank, finrank_euclideanSpace_fin]
    exact_mod_cast (by omega : ν < ν + ν - 1)
  have h3 := (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin ν))
    (EuclideanSpace ℝ (Fin ν))).lipschitzWith.hausdorffMeasure_image_le (d := ((ν + ν : ℕ) : ℝ) - 1)
      (by have : (4 : ℝ) ≤ ((ν + ν : ℕ) : ℝ) := by exact_mod_cast (by omega : 4 ≤ ν + ν)
          linarith) univ
  rw [h1, mul_zero] at h3
  refine measure_mono_null ?_ (nonpos_iff_eq_zero.1 h3)
  rintro ⟨a, b⟩ (h : b = 0)
  exact ⟨a, mem_univ a, by rw [h]; rfl⟩

theorem apod_rest_volume (hν : 2 ≤ ν) :
    ∀ᵐ x ∂(Measure.addHaar : Measure (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))),
      x.2 ≠ 0 := by
  have h1 : LinearMap.ker (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin ν)) (EuclideanSpace ℝ (Fin ν))) ≠
      ⊤ := by
    intro h
    have h2 : ((0 : EuclideanSpace ℝ (Fin ν)),
        EuclideanSpace.single (⟨0, by omega⟩ : Fin ν) (1 : ℝ)) ∈
          LinearMap.ker (LinearMap.snd ℝ (EuclideanSpace ℝ (Fin ν)) (EuclideanSpace ℝ (Fin ν))) := by
      rw [h]; exact Submodule.mem_top
    have h3 : EuclideanSpace.single (⟨0, by omega⟩ : Fin ν) (1 : ℝ) = 0 := h2
    simpa using congrArg (fun x : EuclideanSpace ℝ (Fin ν) => x ⟨0, by omega⟩) h3
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) (Measure.addHaar_submodule _ _ h1)
  exact not_not.1 hx

end Null

/-! ### Common translations and drifts -/

section Move

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {ν : ℕ} {M : Model κ ν}

theorem apod_sameRel (hbox : M.box = ∅) (x : Conf κ ν) (c : EuclideanSpace ℝ (Fin ν)) :
    Rfam.SameRel M x (x + fun _ => c) := by
  intro e
  ext s
  have h1 : ((e.ε s : ℤ) : ℝ) = 1 := by
    rw [e.parity s (by rw [hbox]; exact Finset.notMem_empty s)]; simp
  rw [relVel_apply, relVel_apply, h1]
  simp only [Pi.add_apply, PiLp.add_apply]
  ring

/-- The reflection at a contact commutes with a common translation and a common drift. -/
theorem apod_out_move (hbox : M.box = ∅) (e : M.Contact) (q V : Conf κ ν)
    (c d : EuclideanSpace ℝ (Fin ν)) :
    e.out (q + fun _ => c) (V + fun _ => d) = e.out q V + fun _ => d := by
  rw [e.out_eq, e.out_eq, ← (apod_sameRel hbox q c).rel e, ← apod_sameRel hbox V d e.e]
  exact add_sub_right_comm _ _ _

/-- An orbit with a common translation and a common drift is an orbit. -/
theorem apod_orbit_move (hbox : M.box = ∅) {q v : ℝ → Conf κ ν} {x : Conf κ ν × Conf κ ν}
    (h : M.OrbitOf (Ici 0) q v x) (c d : EuclideanSpace ℝ (Fin ν)) :
    M.OrbitOf (Ici 0) (fun t => q t + fun _ => c + t • d) (fun t => v t + fun _ => d)
      (x.1 + (fun _ => c), x.2 + fun _ => d) := by
  obtain ⟨h1, h2⟩ := h
  obtain ⟨h3, h4⟩ := Prod.mk.inj h2
  refine ⟨?_, Prod.ext ?_ ?_⟩
  · rw [regularOn_iff] at h1 ⊢
    intro t ht
    obtain ⟨vm, ε, hε, hl, hr, h⟩ := h1 t ht
    refine ⟨vm + fun _ => d, ε, hε, fun u hu => ?_, fun u hu => ?_, ?_⟩
    · obtain ⟨h5, h6⟩ := hl u hu
      refine ⟨congrArg (· + fun _ => d) h5, ?_⟩
      funext l
      simp only [h6, Pi.add_apply, Pi.smul_apply]
      module
    · obtain ⟨h5, h6⟩ := hr u hu
      refine ⟨congrArg (· + fun _ => d) h5, ?_⟩
      funext l
      simp only [h6, Pi.add_apply, Pi.smul_apply]
      module
    · rcases h with ⟨h5, h6⟩ | ⟨e, h5, h6, h7⟩
      · exact Or.inl ⟨congrArg (· + fun _ => d) h5, (apod_sameRel hbox _ _).ustrict h6⟩
      · refine Or.inr ⟨e, (apod_sameRel hbox _ _).only h5, ?_, ?_⟩
        · rw [← (apod_sameRel hbox (q t) _).rel e, ← apod_sameRel hbox vm d e.e]
          exact h6
        · rw [apod_out_move hbox, ← h7]
  · funext l
    simp only [h3, Pi.add_apply, zero_smul, add_zero]
  · simp only [h4]

theorem apod_internalFun_move [Nonempty κ] (hbox : M.box = ∅) (V : Conf κ ν)
    (d : EuclideanSpace ℝ (Fin ν)) : M.internalFun (V + fun _ => d) = M.internalFun V := by
  have hm : 0 < ∑ i, M.mass i := Finset.sum_pos (fun i _ => M.mass_pos i) Finset.univ_nonempty
  ext i s
  have h1 : ∑ l, M.mass l * (V l s + d s) =
      ∑ l, M.mass l * V l s + (∑ l, M.mass l) * d s := by
    simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul]
  have h2 : s ∉ M.box := by rw [hbox]; exact Finset.notMem_empty s
  simp only [internalFun, h2, ite_false, Pi.add_apply, PiLp.add_apply]
  rw [h1, add_div, mul_div_cancel_left₀ _ hm.ne']
  ring

theorem apod_window_move [Nonempty κ] (hbox : M.box = ∅) {x : Conf κ ν × Conf κ ν}
    (h : M.WindowLater x) (c d : EuclideanSpace ℝ (Fin ν)) :
    M.WindowLater (x.1 + (fun _ => c), x.2 + fun _ => d) := by
  obtain ⟨q, v, h1, b, hb, h2, s, l, h3, h4⟩ := h
  refine ⟨_, _, apod_orbit_move hbox h1 c d, b, hb, ?_, s, l, ?_⟩
  · exact ((ustrict_iff _).1 ((apod_sameRel hbox _ _).ustrict (h2.stab_strict h1.1 hb.le))).2
  · have h5 := apod_sameRel hbox (v b) d
    obtain ⟨h6, h7⟩ := Rfam.follows_congr l _ _ _ _ s (apod_sameRel hbox (q b) (c + b • d)) h5 h3
    refine ⟨h6, ?_⟩
    simp only at h4 h7 ⊢
    rw [← h7, ← Rfam.neutral_congr _ _ _ h5, h4, apod_internalFun_move hbox]

variable (M) in
/-- The state is interior, and its orbit keeps at the times `t k` a distance from the lines in the
direction of the axis `s`. -/
@[expose] def ApodLines (i j : κ) (s : Fin ν) (c : ℝ) (t : ℕ → ℝ) (x : Conf κ ν × Conf κ ν) : Prop :=
  M.UStrict x.1 ∧ ∃ q v, M.OrbitOf (Ici 0) q v x ∧ ∀ k, 0 ≤ t k →
    ∀ n : Fin ν → ℤ, (2 * M.radius) ^ 2 ≤ c ^ 2 + ∑ s' ∈ Finset.univ.erase s,
      (q (t k) i s' - q (t k) j s' - n s' * M.period s') ^ 2

theorem apod_lines_move (hbox : M.box = ∅) {i j : κ} {s : Fin ν} {c : ℝ} {t : ℕ → ℝ}
    {x : Conf κ ν × Conf κ ν} (h : ApodLines M i j s c t x) (a b : EuclideanSpace ℝ (Fin ν)) :
    ApodLines M i j s c t (x.1 + (fun _ => a), x.2 + fun _ => b) := by
  obtain ⟨h1, q, v, h2, h3⟩ := h
  refine ⟨(apod_sameRel hbox _ _).ustrict h1, _, _, apod_orbit_move hbox h2 a b,
    fun k hk n => (h3 k hk n).trans_eq ?_⟩
  congr 1
  refine Finset.sum_congr rfl fun s' _ => ?_
  simp only [Pi.add_apply, PiLp.add_apply]
  ring

end Move

/-! ### An orbit of two balls on a torus comes near a hyperplane of the lattice -/

section Recur

/-- Numbers below the half periods and below the diameter whose squares have a sum above the square of
the diameter. -/
theorem apod_exists_radii {ν : ℕ} (hν : 2 ≤ ν) {R : ℝ} (hR : 0 < R) {P : Fin ν → ℝ}
    (hP : ∀ s, 0 < P s) (h : R ^ 2 < ∑ s, (P s / 2) ^ 2) :
    ∃ c : Fin ν → ℝ, (∀ s, 0 ≤ c s ∧ c s < R ∧ 2 * c s < P s) ∧ R ^ 2 < ∑ s, c s ^ 2 := by
  set m : Fin ν → ℝ := fun s => min R (P s / 2) with hm
  have hm0 : ∀ s, 0 < m s := fun s => lt_min hR (half_pos (hP s))
  have h1 : R ^ 2 < ∑ s, m s ^ 2 := by
    by_cases h2 : ∀ s, P s / 2 ≤ R
    · refine h.trans_eq (Finset.sum_congr rfl fun s _ => ?_)
      rw [hm]; simp only [min_eq_right (h2 s)]
    · push Not at h2
      obtain ⟨s₀, hs₀⟩ := h2
      have h3 : m s₀ = R := min_eq_left hs₀.le
      have : Nontrivial (Fin ν) := Fin.nontrivial_iff_two_le.2 hν
      obtain ⟨s₁, hs₁⟩ := exists_ne s₀
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ s₀), h3]
      have h4 : m s₁ ^ 2 ≤ ∑ s ∈ Finset.univ.erase s₀, m s ^ 2 :=
        Finset.single_le_sum (f := fun s => m s ^ 2) (fun s _ => sq_nonneg _)
          (Finset.mem_erase.2 ⟨hs₁, Finset.mem_univ _⟩)
      have h5 := pow_pos (hm0 s₁) 2
      linarith
  set S := ∑ s, m s ^ 2 with hS
  have hS0 : 0 < S := (pow_pos hR 2).trans h1
  obtain ⟨x, hx1, hx2⟩ := exists_between ((div_lt_one hS0).2 h1)
  have hx0 : 0 < x := (div_pos (pow_pos hR 2) hS0).trans hx1
  have h6 : √x < 1 := by rw [Real.sqrt_lt' one_pos]; simpa using hx2
  have h7 : ∀ s, √x * m s < m s := fun s => by
    have := mul_lt_mul_of_pos_right h6 (hm0 s)
    linarith
  refine ⟨fun s => √x * m s, fun s => ⟨mul_nonneg (Real.sqrt_nonneg _) (hm0 s).le,
    (h7 s).trans_le (min_le_left _ _), ?_⟩, ?_⟩
  · have := (h7 s).trans_le (min_le_right _ _)
    linarith
  · simp only [mul_pow, Real.sq_sqrt hx0.le, ← Finset.mul_sum]
    rwa [div_lt_iff₀ hS0] at hx1

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {ν : ℕ} {M : Model κ ν}

theorem apod_contact_rel (hbox : M.box = ∅) {i j : κ} (hij : i < j) (hκ : ∀ l, l = i ∨ l = j)
    (c : M.Contact) (q : Conf κ ν) (s : Fin ν) :
    c.rel q s = q i s - q j s - c.n s * M.period s := by
  have hi : c.e.i = i := by
    rcases hκ c.e.i with h | h
    · exact h
    · rcases hκ c.e.j with h' | h'
      · exact absurd (h ▸ h' ▸ c.lt) hij.asymm
      · exact absurd (h.trans h'.symm) c.e.ne
  have hj : c.e.j = j := (hκ c.e.j).resolve_left fun h => c.e.ne (hi.trans h.symm)
  have h1 : ((c.e.ε s : ℤ) : ℝ) = 1 := by
    rw [c.e.parity s (by rw [hbox]; exact Finset.notMem_empty s)]; simp
  change q c.e.i s - ((c.e.ε s : ℤ) : ℝ) * q c.e.j s - c.n s * M.period s = _
  rw [h1, hi, hj, one_mul]

/-- A strict configuration of two balls on the torus shows that the half periods have a long
diagonal. -/
theorem apod_diagonal (hbox : M.box = ∅) {i j : κ} (hij : i < j) (hκ : ∀ l, l = i ∨ l = j)
    {q : Conf κ ν} (h : M.UStrict q) : (2 * M.radius) ^ 2 < ∑ s, (M.period s / 2) ^ 2 := by
  have hr := M.radius_pos
  let c : M.Contact := ⟨⟨i, j, 1, hij.ne, fun _ _ => rfl⟩,
    fun s => round ((q i s - q j s) / M.period s), hij⟩
  have h1 := pow_lt_pow_left₀ (h c) (by positivity) two_ne_zero
  refine h1.trans_le ?_
  rw [EuclideanSpace.real_norm_sq_eq]
  refine Finset.sum_le_sum fun s _ => ?_
  have hp : 0 < M.period s := period_pos s
  rw [apod_contact_rel hbox hij hκ c q s]
  change (q i s - q j s - (round ((q i s - q j s) / M.period s) : ℝ) * M.period s) ^ 2 ≤ _
  have h2 := abs_sub_round ((q i s - q j s) / M.period s)
  have h3 : q i s - q j s - (round ((q i s - q j s) / M.period s) : ℝ) * M.period s =
      ((q i s - q j s) / M.period s - round ((q i s - q j s) / M.period s)) * M.period s := by
    rw [sub_mul, div_mul_cancel₀ _ hp.ne']
  rw [h3, sq_le_sq, abs_mul, abs_of_pos hp, abs_of_pos (half_pos hp)]
  have := mul_le_mul_of_nonneg_right h2 hp.le
  linarith

/-- After the last collision the motion is free. -/
theorem apod_free_motion {q v : ℝ → Conf κ ν} (h : M.IsURegularTrajectoryOn (Ici 0) q v) {T : ℝ}
    (hT : 0 ≤ T) (hfree : ∀ t ≥ T, M.IsFree q t) {u : ℝ} (hu : 0 ≤ u) :
    q (T + u) = q T + u • v T := by
  rcases hu.eq_or_lt with rfl | hu
  · rw [add_zero, zero_smul, add_zero]
  have h1 := h.stab_shift hT
  have hreg : M.IsURegularTrajectoryOn (Icc 0 u) (shift q T) (shift v T) := fun τ hτ => h1 τ hτ.1
  have hfr : ∀ τ ∈ Icc 0 u, M.IsFree (shift q T) τ := fun τ hτ =>
    hfree (T + τ) (by linarith [hτ.1])
  obtain ⟨s, l, h2, h3, h4, h5, h6⟩ := exists_follows_of_regular hu hreg
    (hfr 0 ⟨le_rfl, hu.le⟩) (hfr u ⟨hu.le, le_rfl⟩)
  cases l with
  | nil =>
    rw [stab_totalTime_nil] at h4
    have h7 := congrArg Prod.fst h5
    rw [endState, h4, stab_shift_zero, stab_shift_zero] at h7
    exact h7.symm
  | cons a l =>
    exfalso
    obtain ⟨τ, hτ, c, -, hc⟩ := (mem_symbolsOn_iff hreg Ioc_subset_Icc_self a.1.e).1
      ((h6 a.1.e).2 ⟨a, List.mem_cons_self, rfl⟩)
    exact hfr τ (Ioc_subset_Icc_self hτ) _ _ ((c.uactive_iff _).2 hc)

/-- The velocity does not vanish later. -/
theorem apod_velocity_ne {q v : ℝ → Conf κ ν} (h : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.IsFree q 0) (hv : v 0 ≠ 0) {T : ℝ} (hT : 0 ≤ T) (hfree : M.IsFree q T) :
    v T ≠ 0 := by
  rcases hT.eq_or_lt with rfl | hT
  · exact hv
  intro h1
  obtain ⟨s, l, h2, h3, h4, h5, -⟩ := exists_follows_of_regular hT (fun τ hτ => h τ hτ.1) h0 hfree
  have h6 := Rfam.map_reverse _ (Rfam.isUnit_wordOf l _ _ _ h3) (v 0)
  have h7 := congrArg Prod.snd h5
  rw [Rfam.endState_snd] at h7
  rw [h7, h1, map_zero] at h6
  exact hv h6.symm

/-- An orbit of two balls on the torus with a relative velocity comes near a hyperplane of the lattice at
arbitrarily late times. -/
theorem apod_recur (hν : 2 ≤ ν) (hbox : M.box = ∅) {i j : κ} (hij : i < j)
    (hκ : ∀ l, l = i ∨ l = j) {q v : ℝ → Conf κ ν} (h : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.UStrict (q 0)) (hv : v 0 ≠ 0) (hanti : ∀ t, v t j = -v t i) :
    ∃ (s : Fin ν) (c : ℝ), 0 ≤ c ∧ c < 2 * M.radius ∧ 2 * c < M.period s ∧
      ∀ T : ℝ, ∃ t ≥ T, ∃ n : ℤ, |q t i s - q t j s - n * M.period s| ≤ c := by
  have hr := M.radius_pos
  have hp : ∀ s, 0 < M.period s := fun s => period_pos s
  obtain ⟨c, hc, hcs⟩ := apod_exists_radii hν (by positivity : 0 < 2 * M.radius) hp
    (apod_diagonal hbox hij hκ h0)
  suffices H : ∃ s, ∀ T : ℝ, ∃ t ≥ T, ∃ n : ℤ, |q t i s - q t j s - n * M.period s| ≤ c s by
    obtain ⟨s, hs⟩ := H
    exact ⟨s, c s, (hc s).1, (hc s).2.1, (hc s).2.2, hs⟩
  by_cases hcoll : ∀ T : ℝ, ∃ t ≥ T, ¬ M.IsFree q t
  · -- at every collision one coordinate is small
    by_contra hcon
    push Not at hcon
    choose T hT using hcon
    obtain ⟨B, hB⟩ := Finite.exists_le T
    obtain ⟨t, ht, h1⟩ := hcoll B
    unfold IsFree at h1
    push Not at h1
    obtain ⟨e, n, h1⟩ := h1
    have h2 := (Contact.uactive_iff ⟨e, n, h1.1⟩ _).1 h1
    have h3 : ∑ s, (Contact.rel ⟨e, n, h1.1⟩ (q t) s) ^ 2 < ∑ s, c s ^ 2 := by
      rw [← EuclideanSpace.real_norm_sq_eq, h2]; exact hcs
    obtain ⟨s, -, hs⟩ := Finset.exists_lt_of_sum_lt h3
    rw [apod_contact_rel hbox hij hκ] at hs
    have h4 := hT s t ((hB s).trans ht) (n s)
    rw [sq_lt_sq, abs_of_nonneg (hc s).1] at hs
    exact lt_asymm h4 hs
  · -- after the last collision one coordinate moves with constant speed
    push Not at hcoll
    obtain ⟨T₀, hT₀⟩ := hcoll
    set T := max T₀ 0 with hTdef
    have hT0 : 0 ≤ T := le_max_right _ _
    have hfree : ∀ t ≥ T, M.IsFree q t := fun t ht => hT₀ t ((le_max_left _ _).trans ht)
    have h1 := apod_velocity_ne h ((ustrict_iff _).1 h0).2 hv hT0 (hfree T le_rfl)
    have h2 : v T i ≠ 0 := by
      intro h2
      refine h1 (funext fun l => ?_)
      rcases hκ l with rfl | rfl
      · exact h2
      · rw [hanti, h2, neg_zero]; rfl
    obtain ⟨s, hs⟩ : ∃ s, v T i s ≠ 0 := by
      by_contra h3
      push Not at h3
      exact h2 (by ext s; exact h3 s)
    refine ⟨s, fun T' => ?_⟩
    set w := 2 * v T i s with hw
    set y := q T i s - q T j s with hy
    have hw0 : w ≠ 0 := mul_ne_zero two_ne_zero hs
    set K := max (T' - T) 0 with hK
    obtain ⟨n, hn⟩ : ∃ n : ℤ, K ≤ (n * M.period s - y) / w := by
      rcases lt_or_gt_of_ne hw0 with h3 | h3
      · obtain ⟨n, hn⟩ := exists_int_lt ((K * w + y) / M.period s)
        refine ⟨n, ?_⟩
        rw [lt_div_iff₀ (hp s)] at hn
        rw [le_div_iff_of_neg h3]
        linarith
      · obtain ⟨n, hn⟩ := exists_int_gt ((K * w + y) / M.period s)
        refine ⟨n, ?_⟩
        rw [div_lt_iff₀ (hp s)] at hn
        rw [le_div_iff₀ h3]
        linarith
    set u := (n * M.period s - y) / w with hu
    have hu0 : 0 ≤ u := (le_max_right _ _).trans hn
    refine ⟨T + u, ?_, n, ?_⟩
    · have := (le_max_left (T' - T) 0).trans hn
      linarith
    · have h3 := apod_free_motion h hT0 hfree hu0
      have h4 : q (T + u) i s - q (T + u) j s - n * M.period s = 0 := by
        have h5 : u * w = n * M.period s - y := div_mul_cancel₀ _ hw0
        rw [h3]
        simp only [Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hanti,
          PiLp.neg_apply]
        rw [hw, hy] at h5
        linarith
      rw [h4, abs_zero]
      exact (hc s).1

end Recur

/-! ### The two factors of an orbit with one antipodal pair of parities -/

section Factors

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

variable (M) in
/-- The system of two balls in which all axes are periodic. -/
abbrev apodTorus : Model (Finset.univ : Finset ι) ν := M.sub Finset.univ M.box subset_rfl

/-- A ball as a ball of the member of the inductive family with all balls. -/
abbrev apodBall (i : ι) : (Finset.univ : Finset ι) := ⟨i, Finset.mem_univ i⟩

theorem apod_torus_box : (apodTorus M).box = ∅ := by
  change M.box \ M.box = ∅
  exact Finset.sdiff_self _

/-- Unfolding the walls does not change the periods. -/
theorem apod_torus_period (s : Fin ν) : (apodTorus M).period s = M.period s := by
  by_cases h : s ∈ M.box <;> simp [period, width, Model.sub, h]

theorem apodBall_ne {i j : ι} (hij : i < j) : apodBall i ≠ apodBall j :=
  fun h => hij.ne (congrArg Subtype.val h)

theorem apodBall_cases {i j : ι} (hι : ∀ l, l = i ∨ l = j) (l : (Finset.univ : Finset ι)) :
    l = apodBall i ∨ l = apodBall j :=
  (hι l).imp Subtype.ext Subtype.ext

/-- The state of the two balls on the torus with the centre of mass at rest in the origin. -/
@[expose] noncomputable def apodCentred {i j : ι} (hij : i < j) (hι : ∀ l, l = i ∨ l = j)
    (x : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) :
    Conf (Finset.univ : Finset ι) ν × Conf (Finset.univ : Finset ι) ν :=
  apodState (apodBall i) (apodBall j) (apodBall_ne hij) (apodBall_cases hι) 1 (x, 0)

variable {i j : ι} {hij : i < j} {hι : ∀ l, l = i ∨ l = j} {ε : Fin ν → ℤˣ}

theorem apod_relHalf_apply (q : Conf ι ν) (l : (Finset.univ : Finset ι)) (s : Fin ν) :
    relHalf i ε j q l s =
      (if (l : ι) = i then (1 : ℝ) else -1) * ((q i s - ((ε s : ℤ) : ℝ) * q j s) / 2) := rfl

theorem apod_relHalf_add_smul (a b : Conf ι ν) (u : ℝ) :
    relHalf i ε j (a + u • b) = relHalf i ε j a + u • relHalf i ε j b := by
  ext l s
  simp only [apod_relHalf_apply, Pi.add_apply, Pi.smul_apply, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]
  ring

theorem apod_relHalf_neg (hij : i < j) (q : Conf ι ν) :
    relHalf i ε j q (apodBall j) = -relHalf i ε j q (apodBall i) := by
  ext s
  rw [PiLp.neg_apply, apod_relHalf_apply, apod_relHalf_apply, ite_eq_left rfl,
    ite_eq_right hij.ne']
  ring

theorem apod_relHalf_sub (hij : i < j) (q : Conf ι ν) (s : Fin ν) :
    relHalf i ε j q (apodBall i) s - relHalf i ε j q (apodBall j) s =
      q i s - ((ε s : ℤ) : ℝ) * q j s := by
  rw [apod_relHalf_neg hij, PiLp.neg_apply, apod_relHalf_apply, ite_eq_left rfl]
  ring

theorem apod_relHalf_fst (hij : i < j) (hι : ∀ l, l = i ∨ l = j) (a c : EuclideanSpace ℝ (Fin ν)) :
    relHalf i ε j (apodComb i j hij.ne hι ε (a, c)) =
      apodComb (apodBall i) (apodBall j) (apodBall_ne hij) (apodBall_cases hι) 1 (a, 0) := by
  ext l s
  have h1 : ((ε s : ℤ) : ℝ) * ((ε s : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]
  rw [apod_relHalf_apply, apodComb_fst, apodComb_snd]
  rcases apodBall_cases hι l with rfl | rfl
  · rw [apodComb_fst, ite_eq_left rfl]
    simp only [PiLp.zero_apply]
    linear_combination (-(c s - a s) / 2) * h1
  · rw [apodComb_snd, ite_eq_right hij.ne', Pi.one_apply, Units.val_one, Int.cast_one]
    simp only [PiLp.zero_apply]
    linear_combination ((c s - a s) / 2) * h1

theorem apod_relHalf_snd (hij : i < j) (hι : ∀ l, l = i ∨ l = j) (a c : EuclideanSpace ℝ (Fin ν)) :
    relHalf i (-ε) j (apodComb i j hij.ne hι ε (a, c)) =
      apodComb (apodBall i) (apodBall j) (apodBall_ne hij) (apodBall_cases hι) 1 (c, 0) := by
  ext l s
  have h1 : ((ε s : ℤ) : ℝ) * ((ε s : ℤ) : ℝ) = 1 := by
    rcases Int.units_eq_one_or (ε s) with h | h <;> simp [h]
  rw [apod_relHalf_apply, apodComb_fst, apodComb_snd, Pi.neg_apply, Units.val_neg, Int.cast_neg]
  rcases apodBall_cases hι l with rfl | rfl
  · rw [apodComb_fst, ite_eq_left rfl]
    simp only [PiLp.zero_apply]
    linear_combination ((c s - a s) / 2) * h1
  · rw [apodComb_snd, ite_eq_right hij.ne', Pi.one_apply, Units.val_one, Int.cast_one]
    simp only [PiLp.zero_apply]
    linear_combination (-(c s - a s) / 2) * h1

/-- The relative vector for each parity is interior on the torus. -/
theorem apod_relHalf_strict (hbox : M.box = Finset.univ) (hij : i < j) (hι : ∀ l, l = i ∨ l = j)
    (ε : Fin ν → ℤˣ) {q : Conf ι ν} (h : M.UStrict q) :
    (apodTorus M).UStrict (relHalf i ε j q) := by
  intro c
  have h1 := h ⟨⟨i, j, ε, hij.ne, fun s hs => absurd (hbox ▸ Finset.mem_univ s) hs⟩, c.n, hij⟩
  refine h1.trans_eq (congrArg norm ?_)
  ext s
  rw [apod_contact_rel apod_torus_box (i := apodBall i) (j := apodBall j) hij
    (apodBall_cases hι) c, apod_relHalf_sub hij, apod_torus_period]
  rfl

theorem apod_extend (hbox : M.box = Finset.univ) (hij : i < j) (hι : ∀ l, l = i ∨ l = j)
    (ε : Fin ν → ℤˣ) {q v : ℝ → Conf ι ν} (h : M.IsURegularTrajectoryOn (Ici 0) q v)
    (h0 : M.UStrict (q 0))
    (h1 : (apodTorus M).IsURegularTrajectoryOn (Ioi 0) (fun t => relHalf i ε j (q t))
      (fun t => relHalf i ε j (v t))) :
    (apodTorus M).IsURegularTrajectoryOn (Ici 0) (fun t => relHalf i ε j (q t))
      (fun t => relHalf i ε j (v t)) := by
  rw [regularOn_iff] at h h1 ⊢
  intro t ht
  rcases (mem_Ici.1 ht).eq_or_lt with ht0 | ht0
  · subst ht0
    obtain ⟨vm, δ, hδ, hl, hr, h2⟩ := h 0 ht
    have h3 : v 0 = vm := by
      rcases h2 with h2 | ⟨c, h2, -⟩
      · exact h2.1
      · exact absurd h0 (stab_not_strict h2)
    have h6 : ∀ (u : ℝ) (w : Conf ι ν), q u = q 0 + (u - 0) • w →
        relHalf i ε j (q u) = relHalf i ε j (q 0) + (u - 0) • relHalf i ε j w := fun u w hu => by
      rw [hu, apod_relHalf_add_smul]
    refine ⟨relHalf i ε j vm, δ, hδ, fun u hu => ⟨?_, h6 u _ (hl u hu).2⟩,
      fun u hu => ⟨?_, h6 u _ (hr u hu).2⟩, Or.inl ⟨?_, apod_relHalf_strict hbox hij hι ε h0⟩⟩
    · exact congrArg (relHalf i ε j) (hl u hu).1
    · exact congrArg (relHalf i ε j) (hr u hu).1
    · exact congrArg (relHalf i ε j) h3
  · exact h1 t ht0

/-- The relative vectors follow orbits on the torus, also at the time zero. -/
theorem apod_relHalf_orbit (hbox : M.box = Finset.univ) (hm : ∀ i j, M.mass i = M.mass j)
    (hij : i < j) (hι : ∀ l, l = i ∨ l = j) {ε₀ : Fin ν → ℤˣ} {q v : ℝ → Conf ι ν}
    (h : M.IsURegularTrajectoryOn (Ici 0) q v) (h0 : M.UStrict (q 0))
    (hε : M.symbolsOn (Ioi 0) q v ⊆ M.antipodalSymbols ε₀) :
    (apodTorus M).IsURegularTrajectoryOn (Ici 0) (fun t => relHalf i ε₀ j (q t))
        (fun t => relHalf i ε₀ j (v t)) ∧
      (apodTorus M).IsURegularTrajectoryOn (Ici 0) (fun t => relHalf i (-ε₀) j (q t))
        (fun t => relHalf i (-ε₀) j (v t)) := by
  obtain ⟨h1, h2⟩ := antipodal_trajectory (fun t ht => h t (mem_Ioi.1 ht).le) hbox hm hij hι
    (ε₀ := ε₀) fun e he => hε he
  exact ⟨apod_extend hbox hij hι ε₀ h h0 h1, apod_extend hbox hij hι (-ε₀) h h0 h2⟩

/-- The mixed parities: one coordinate of one relative vector and the other coordinates of the other one
have together at least the length of the diameter. -/
theorem apod_mixed (hbox : M.box = Finset.univ) (hij : i < j) (ε₀ : Fin ν → ℤˣ) {q : Conf ι ν}
    (h : M.UAdmissible q) (s : Fin ν) (n : Fin ν → ℤ) :
    (2 * M.radius) ^ 2 ≤
      (relHalf i (-ε₀) j q (apodBall i) s - relHalf i (-ε₀) j q (apodBall j) s -
          n s * (apodTorus M).period s) ^ 2 +
        ∑ s' ∈ Finset.univ.erase s, (relHalf i ε₀ j q (apodBall i) s' -
          relHalf i ε₀ j q (apodBall j) s' - n s' * (apodTorus M).period s') ^ 2 := by
  have hr := M.radius_pos
  have h1 := h i j hij.ne (Function.update ε₀ s (-ε₀ s))
    (fun s hs => absurd (hbox ▸ Finset.mem_univ s) hs) n
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [EuclideanSpace.real_norm_sq_eq, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)] at h2
  refine h2.trans_eq (congrArg₂ (· + ·) ?_ (Finset.sum_congr rfl fun s' hs' => ?_))
  · rw [apod_relHalf_sub hij, apod_torus_period]
    change (q i s - ((Function.update ε₀ s (-ε₀ s) s : ℤ) : ℝ) * q j s - n s * M.period s) ^ 2 = _
    rw [Function.update_self, Pi.neg_apply]
  · rw [apod_relHalf_sub hij, apod_torus_period]
    change (q i s' - ((Function.update ε₀ s (-ε₀ s) s' : ℤ) : ℝ) * q j s' - n s' * M.period s') ^ 2
      = _
    rw [Function.update_of_ne (Finset.mem_erase.1 hs').1]

/-- The two orbits on the torus of a state whose orbit uses one antipodal pair of parities. -/
theorem apod_orbits (hbox : M.box = Finset.univ) (hm : ∀ i j, M.mass i = M.mass j) (hij : i < j)
    (hι : ∀ l, l = i ∨ l = j) {ε₀ : Fin ν → ℤˣ}
    {x y : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)}
    (h : apodState i j hij.ne hι ε₀ (x, y) ∈ M.Within (M.antipodalSymbols ε₀)) :
    (apodTorus M).UStrict (apodCentred hij hι x).1 ∧
      (apodTorus M).UStrict (apodCentred hij hι y).1 ∧ ∃ q v : ℝ → Conf ι ν,
        M.IsURegularTrajectoryOn (Ici 0) q v ∧
        (apodTorus M).OrbitOf (Ici 0) (fun t => relHalf i ε₀ j (q t))
          (fun t => relHalf i ε₀ j (v t)) (apodCentred hij hι x) ∧
        (apodTorus M).OrbitOf (Ici 0) (fun t => relHalf i (-ε₀) j (q t))
          (fun t => relHalf i (-ε₀) j (v t)) (apodCentred hij hι y) := by
  obtain ⟨h1, q, v, ⟨h2, h3⟩, h4⟩ := h
  rw [apodState_apply] at h1 h3
  obtain ⟨h5, h6⟩ := Prod.mk.inj h3
  have h7 := apod_relHalf_strict hbox hij hι ε₀ h1
  have h8 := apod_relHalf_strict hbox hij hι (-ε₀) h1
  rw [apod_relHalf_fst hij hι] at h7
  rw [apod_relHalf_snd hij hι] at h8
  obtain ⟨h9, h10⟩ := apod_relHalf_orbit hbox hm hij hι h2 (by rw [h5]; exact h1) h4
  refine ⟨h7, h8, q, v, h2, ⟨h9, Prod.ext ?_ ?_⟩, ⟨h10, Prod.ext ?_ ?_⟩⟩
  · exact (congrArg (relHalf i ε₀ j) h5).trans (apod_relHalf_fst hij hι _ _)
  · exact (congrArg (relHalf i ε₀ j) h6).trans (apod_relHalf_fst hij hι _ _)
  · exact (congrArg (relHalf i (-ε₀) j) h5).trans (apod_relHalf_snd hij hι _ _)
  · exact (congrArg (relHalf i (-ε₀) j) h6).trans (apod_relHalf_snd hij hι _ _)

/-- When the second factor moves, the first factor keeps a distance from lines at times that depend only
on the second factor. -/
theorem apod_exists_lines (hν : 2 ≤ ν) (hbox : M.box = Finset.univ)
    (hm : ∀ i j, M.mass i = M.mass j) (hij : i < j) (hι : ∀ l, l = i ∨ l = j) (ε₀ : Fin ν → ℤˣ)
    {y : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)} (hy : y.2 ≠ 0) :
    ∃ (s : Fin ν) (c : ℝ) (t : ℕ → ℝ), 0 ≤ c ∧ c < 2 * (apodTorus M).radius ∧
      2 * c < (apodTorus M).period s ∧ Tendsto t atTop atTop ∧
      ∀ x, apodState i j hij.ne hι ε₀ (x, y) ∈ M.Within (M.antipodalSymbols ε₀) →
        ApodLines (apodTorus M) (apodBall i) (apodBall j) s c t (apodCentred hij hι x) := by
  by_cases hne : ∃ x₀, apodState i j hij.ne hι ε₀ (x₀, y) ∈ M.Within (M.antipodalSymbols ε₀)
  swap
  · have hs : Fin ν := ⟨0, by omega⟩
    exact ⟨hs, 0, fun k => k, le_rfl, by have := (apodTorus M).radius_pos; linarith,
      by have := period_pos (M := apodTorus M) hs; linarith, tendsto_natCast_atTop_atTop,
      fun x hx => absurd ⟨x, hx⟩ hne⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨-, h1, q₀, v₀, -, -, h2, h3⟩ := apod_orbits hbox hm hij hι hx₀
  have h4 : relHalf i (-ε₀) j (q₀ 0) = (apodCentred hij hι y).1 := congrArg Prod.fst h3
  have h5 : relHalf i (-ε₀) j (v₀ 0) = apodComb (apodBall i) (apodBall j) (apodBall_ne hij)
    (apodBall_cases hι) 1 (y.2, 0) := congrArg Prod.snd h3
  have h6 : relHalf i (-ε₀) j (v₀ 0) ≠ 0 := by
    rw [h5]
    intro h
    have h7 := (LinearEquiv.map_eq_zero_iff _).1 h
    exact hy (congrArg Prod.fst h7)
  obtain ⟨s, c, hc0, hc1, hc2, hc3⟩ := apod_recur hν apod_torus_box (i := apodBall i)
    (j := apodBall j) hij (apodBall_cases hι) h2 (h4 ▸ h1) h6
    fun t => apod_relHalf_neg hij _
  choose t ht n hn using fun k : ℕ => hc3 k
  refine ⟨s, c, t, hc0, hc1, hc2, tendsto_atTop_mono ht tendsto_natCast_atTop_atTop,
    fun x hx => ?_⟩
  obtain ⟨h7, -, q, v, h8, h9, h10, h11⟩ := apod_orbits hbox hm hij hι hx
  refine ⟨h7, _, _, h9, fun k hk n' => ?_⟩
  -- the orbit of the second factor does not depend on the first factor
  have h12 := (stab_regular_unique (T := t k)
    (fun τ hτ => (regularOn_iff _ _ _).1 h10 τ hτ.1)
    (fun τ hτ => (regularOn_iff _ _ _).1 h2 τ hτ.1)
    ((congrArg Prod.fst h11).trans h4.symm) ((congrArg Prod.snd h11).trans h5.symm)
    (t k) ⟨hk, le_rfl⟩).1
  have h13 := apod_mixed hbox hij ε₀ (h8 (t k) hk).1 s (Function.update n' s (n k))
  rw [h12, Function.update_self] at h13
  refine h13.trans (add_le_add ?_ (Finset.sum_le_sum fun s' hs' => ?_))
  · rw [sq_le_sq, abs_of_nonneg hc0]
    exact hn k
  · rw [Function.update_of_ne (Finset.mem_erase.1 hs').1]

variable (M) in
/-- The interior states of one factor without a sufficient window. -/
@[expose] def apodBad (hij : i < j) (hι : ∀ l, l = i ∨ l = j) :
    Set (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) :=
  {x | (apodTorus M).UStrict (apodCentred hij hι x).1 ∧
    ¬ (apodTorus M).WindowLater (apodCentred hij hι x)}

theorem apodBad_null (hij : i < j) (hι : ∀ l, l = i ∨ l = j) (hs : (apodTorus M).Settled) :
    (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)))
      (apodBad M hij hι) = 0 := by
  have : Nonempty (Finset.univ : Finset ι) := ⟨apodBall i⟩
  have h1 : (Measure.addHaar :
      Measure (Conf (Finset.univ : Finset ι) ν × Conf (Finset.univ : Finset ι) ν))
        {z | (apodTorus M).UStrict z.1 ∧ ¬ (apodTorus M).WindowLater z} = 0 := by
    refine measure_mono_null ?_ (ae_iff.1 hs.window)
    rintro z ⟨h1, h2⟩ h
    exact h2 (h h1)
  refine apod_volume_null (hij := apodBall_ne hij) (hκ := apodBall_cases hι) (ε := 1) h1
    fun x hx c => ?_
  rw [apodState_move]
  refine ⟨(apod_sameRel apod_torus_box _ _).ustrict hx.1, fun h => hx.2 ?_⟩
  have h2 := apod_window_move apod_torus_box h (-c.1) (-c.2)
  convert h2 using 1
  refine Prod.ext ?_ ?_ <;> funext l
  · exact (add_neg_cancel_right _ _).symm
  · exact (add_neg_cancel_right _ _).symm

/-- The projection of the states of two balls on the torus to the state of the half difference. -/
@[expose] noncomputable def apodProj (hij : i < j) (hι : ∀ l, l = i ∨ l = j) :
    (Conf (Finset.univ : Finset ι) ν × Conf (Finset.univ : Finset ι) ν) →L[ℝ]
      (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) :=
  (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))
    (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))).comp
    (apodState (ν := ν) (apodBall i) (apodBall j) (apodBall_ne hij)
      (apodBall_cases hι) 1).symm.toContinuousLinearMap

theorem apodProj_state (x c : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) :
    apodProj hij hι (apodState (apodBall i) (apodBall j) (apodBall_ne hij) (apodBall_cases hι) 1
      (x, c)) = x :=
  congrArg Prod.fst (ContinuousLinearEquiv.symm_apply_apply
    (apodState (apodBall i) (apodBall j) (apodBall_ne hij) (apodBall_cases hι) 1) (x, c))

/-- A linear form with a negative quadratic form on the first factor gives one on the states of two
balls. -/
theorem apod_negForm (hm : ∀ i j, M.mass i = M.mass j) (hij : i < j) (hι : ∀ l, l = i ∨ l = j)
    {L : (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) →L[ℝ] ℝ} (hL : L ∈ apodNeg ν) :
    (apodTorus M).NegForm (L.comp (apodProj hij hι)) := by
  obtain ⟨a, b, hab, hL⟩ := hL
  have hm0 : 0 < 2 * M.mass i := mul_pos two_pos (M.mass_pos i)
  set K := apodComb (ν := ν) (apodBall i) (apodBall j) (apodBall_ne hij) (apodBall_cases hι) 1
    with hK
  have h1 : ∀ z ξ, (apodTorus M).massInner z ξ = 2 * M.mass i *
      (inner ℝ (K.symm z).1 (K.symm ξ).1 + inner ℝ (K.symm z).2 (K.symm ξ).2) :=
    fun z ξ => apod_sum_inner (mass := (apodTorus M).mass) (m := M.mass i) (fun l => hm l i) z ξ
  refine ⟨K ((2 * M.mass i)⁻¹ • a, 0), K ((2 * M.mass i)⁻¹ • b, 0), ?_, fun ξ => ?_⟩
  · rw [h1, K.symm_apply_apply, K.symm_apply_apply]
    simp only [inner_zero_left, add_zero, real_inner_smul_left, real_inner_smul_right]
    have h2 : 2 * M.mass i * ((2 * M.mass i)⁻¹ * ((2 * M.mass i)⁻¹ * inner ℝ a b)) =
        (2 * M.mass i)⁻¹ * inner ℝ a b := by field_simp
    rw [h2]
    exact mul_neg_of_pos_of_neg (inv_pos.2 hm0) hab
  · rw [h1, h1, K.symm_apply_apply, K.symm_apply_apply]
    simp only [inner_zero_left, add_zero, real_inner_smul_left]
    rw [mul_inv_cancel_left₀ hm0.ne', mul_inv_cancel_left₀ hm0.ne']
    exact hL (apodProj hij hι ξ)

/-- The derivative of a function in other linear coordinates. -/
theorem apod_fderiv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E →L[ℝ] F) {φ : F → ℝ} {x : E}
    (h : DifferentiableAt ℝ φ (Φ x)) :
    fderiv ℝ (fun x => φ (Φ x)) x = (fderiv ℝ φ (Φ x)).comp Φ :=
  (h.hasFDerivAt.comp x Φ.hasFDerivAt).fderiv

theorem apod_analytic_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (Φ : E →L[ℝ] F) {φ : F → ℝ} {W : Set F}
    (h : AnalyticOnNhd ℝ φ W) : AnalyticOnNhd ℝ (fun x => φ (Φ x)) (Φ ⁻¹' W) :=
  fun x hx => (h _ hx).comp (Φ.analyticAt x)

theorem apod_card (hij : i < j) (hι : ∀ l, l = i ∨ l = j) :
    Fintype.card (Finset.univ : Finset ι) = 2 := by
  rw [Fintype.card_coe, ← Finset.card_pair hij.ne]
  congr 1
  ext l
  simpa using hι l

/-- The slices are null on the hypersurfaces. -/
theorem apod_slice_thin (hν : 2 ≤ ν) (hin : SemialgebraicGraphs) (hs : (apodTorus M).Settled)
    (hbox : M.box = Finset.univ) (hm : ∀ i j, M.mass i = M.mass j) (hij : i < j)
    (hι : ∀ l, l = i ∨ l = j) (ε₀ : Fin ν → ℤˣ)
    {y : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)} (hy : y.2 ≠ 0)
    {W : Set (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))}
    {φ : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν) → ℝ} (hW : IsOpen W)
    (hφ : AnalyticOnNhd ℝ φ W) (hd : ∀ x ∈ W, φ x = 0 → fderiv ℝ φ x ∈ apodNeg ν) :
    μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) : ℝ) - 1]
      {x ∈ W | φ x = 0 ∧ x ∉ apodBad M hij hι ∧
        apodState i j hij.ne hι ε₀ (x, y) ∈ M.Within (M.antipodalSymbols ε₀)} = 0 := by
  have : Nonempty (Finset.univ : Finset ι) := ⟨apodBall i⟩
  obtain ⟨s, c, t, hc0, hc1, hc2, ht, hlines⟩ := apod_exists_lines hν hbox hm hij hι ε₀ hy
  have h1 := (avoid_lines hν hin hs (apod_card hij hι) apod_torus_box (apodBall_ne hij) s hc0 hc1
    hc2 ht (A := {z | ApodLines (apodTorus M) (apodBall i) (apodBall j) s c t z})
    fun x hx => hx).1
  have hopen : IsOpen {z : Conf (Finset.univ : Finset ι) ν × Conf (Finset.univ : Finset ι) ν |
      (apodTorus M).UStrict z.1 ∧ apodProj hij hι z ∈ W} := by
    have h2 : IsOpen {q : Conf (Finset.univ : Finset ι) ν | (apodTorus M).UStrict q} := by
      simpa [UStrict] using isOpen_avoid (M := apodTorus M) ∅
    exact (h2.preimage continuous_fst).inter (hW.preimage (apodProj hij hι).continuous)
  have h3 := h1 _ (fun z => φ (apodProj hij hι z)) hopen (fun z hz => hz.1)
    (fun z hz => apod_analytic_comp (apodProj hij hι) hφ z hz.2) fun z hz hz0 => by
      rw [apod_fderiv_comp (apodProj hij hι) (hφ _ hz.2).differentiableAt]
      exact apod_negForm hm hij hι (hd _ hz.2 hz0)
  refine apod_hausdorff_null hν (apodBall i) (apodBall j) (apodBall_ne hij) (apodBall_cases hι) 1 h3
    fun x hx c' => ?_
  obtain ⟨hxW, hx0, hxN, hxA⟩ := hx
  have h5 := hlines x hxA
  have h6 : (apodTorus M).WindowLater (apodCentred hij hι x) := by
    by_contra h6
    exact hxN ⟨h5.1, h6⟩
  refine ⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [apodState_move]
    exact (apod_sameRel apod_torus_box _ _).ustrict h5.1
  · rw [apodProj_state]; exact hxW
  · simp only [apodProj_state]; exact hx0
  · rw [apodState_move]
    exact apod_lines_move apod_torus_box h5 _ _
  · rw [apodState_move]
    exact apod_window_move apod_torus_box h6 _ _

/-- The slices have volume zero. -/
theorem apod_slice_volume (hν : 2 ≤ ν) (hin : SemialgebraicGraphs) (hs : (apodTorus M).Settled)
    (hbox : M.box = Finset.univ) (hm : ∀ i j, M.mass i = M.mass j) (hij : i < j)
    (hι : ∀ l, l = i ∨ l = j) (ε₀ : Fin ν → ℤˣ)
    {y : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)} (hy : y.2 ≠ 0) :
    (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)))
      {x | apodState i j hij.ne hι ε₀ (x, y) ∈ M.Within (M.antipodalSymbols ε₀)} = 0 := by
  obtain ⟨s, c, t, hc0, hc1, hc2, ht, hlines⟩ := apod_exists_lines hν hbox hm hij hι ε₀ hy
  have h1 := (avoid_lines hν hin hs (apod_card hij hι) apod_torus_box (apodBall_ne hij) s hc0 hc1
    hc2 ht (A := {z | ApodLines (apodTorus M) (apodBall i) (apodBall j) s c t z})
    fun x hx => hx).2
  refine apod_volume_null (hij := apodBall_ne hij) (hκ := apodBall_cases hι) (ε := 1) h1
    fun x hx c' => ?_
  rw [apodState_move]
  exact apod_lines_move apod_torus_box (hlines x hx) _ _

theorem apod_symbols_neg (ε₀ : Fin ν → ℤˣ) :
    M.antipodalSymbols (-ε₀) = M.antipodalSymbols ε₀ := by
  ext e
  simp only [antipodalSymbols, neg_neg]
  exact or_comm

/-- A linear form with a negative quadratic form has such a component in one of the two factors. -/
theorem apod_negForm_factor (hm : ∀ i j, M.mass i = M.mass j) (hij : i < j)
    (hι : ∀ l, l = i ∨ l = j) (ε₀ : Fin ν → ℤˣ) {L : (Conf ι ν × Conf ι ν) →L[ℝ] ℝ}
    (hL : M.NegForm L) :
    (L.comp (apodState i j hij.ne hι ε₀).toContinuousLinearMap).comp
        (ContinuousLinearMap.inl ℝ _ _) ∈ apodNeg ν ∨
      (L.comp (apodState i j hij.ne hι ε₀).toContinuousLinearMap).comp
        (ContinuousLinearMap.inr ℝ _ _) ∈ apodNeg ν := by
  obtain ⟨z, w, hzw, hL⟩ := hL
  have hm0 : 0 < 2 * M.mass i := mul_pos two_pos (M.mass_pos i)
  set K := apodComb i j hij.ne hι ε₀ with hK
  have h1 : ∀ z ξ, M.massInner z ξ = 2 * M.mass i *
      (inner ℝ (K.symm z).1 (K.symm ξ).1 + inner ℝ (K.symm z).2 (K.symm ξ).2) :=
    fun z ξ => apod_sum_inner (fun l => hm l i) z ξ
  have h2 : ∀ x y, L (apodState i j hij.ne hι ε₀ (x, y)) =
      M.massInner z (K (x.1, y.1)) + M.massInner w (K (x.2, y.2)) := fun x y => hL _
  have h3 : ∀ a b : EuclideanSpace ℝ (Fin ν), inner ℝ a b < 0 →
      inner ℝ ((2 * M.mass i) • a) ((2 * M.mass i) • b) < 0 := fun a b hab => by
    rw [real_inner_smul_left, real_inner_smul_right]
    exact mul_neg_of_pos_of_neg hm0 (mul_neg_of_pos_of_neg hm0 hab)
  rw [h1] at hzw
  have h4 : inner ℝ (K.symm z).1 (K.symm w).1 < 0 ∨ inner ℝ (K.symm z).2 (K.symm w).2 < 0 := by
    by_contra h4
    push Not at h4
    exact absurd hzw (not_lt.2 (mul_nonneg hm0.le (add_nonneg h4.1 h4.2)))
  refine h4.imp (fun h => ⟨_, _, h3 _ _ h, fun ξ => ?_⟩) fun h => ⟨_, _, h3 _ _ h, fun ξ => ?_⟩
  · refine (h2 ξ 0).trans ?_
    rw [h1, h1, K.symm_apply_apply, K.symm_apply_apply, real_inner_smul_left, real_inner_smul_left]
    simp
  · refine (h2 0 ξ).trans ?_
    rw [h1, h1, K.symm_apply_apply, K.symm_apply_apply, real_inner_smul_left, real_inner_smul_left]
    simp

/-- The conclusion for the two factors, in the coordinates of the factors. -/
theorem apod_factors_null (hν : 2 ≤ ν) {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F]
    (Φ : ((EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) ×
      (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))) →L[ℝ] F)
    {N : Set (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))}
    (hN : (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))) N = 0)
    {W : Set F} (hW : IsOpen W) {φ : F → ℝ} (hφ : AnalyticOnNhd ℝ φ W)
    (hd : ∀ x ∈ W, φ x = 0 →
      ((fderiv ℝ φ x).comp Φ).comp (ContinuousLinearMap.inl ℝ _ _) ∈ apodNeg ν ∨
        ((fderiv ℝ φ x).comp Φ).comp (ContinuousLinearMap.inr ℝ _ _) ∈ apodNeg ν)
    {A : Set F} (hA : MeasurableSet A)
    (h1 : ∀ y : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν), y.2 ≠ 0 →
      ∀ (W₁ : Set (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)))
        (φ₁ : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν) → ℝ), IsOpen W₁ →
        AnalyticOnNhd ℝ φ₁ W₁ → (∀ x ∈ W₁, φ₁ x = 0 → fderiv ℝ φ₁ x ∈ apodNeg ν) →
        μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) : ℝ) - 1]
          {x ∈ W₁ | φ₁ x = 0 ∧ x ∉ N ∧ Φ (x, y) ∈ A} = 0)
    (h1' : ∀ y : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν), y.2 ≠ 0 →
      (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)))
        {x | Φ (x, y) ∈ A} = 0)
    (h2 : ∀ x : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν), x.2 ≠ 0 →
      ∀ (W₁ : Set (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)))
        (φ₁ : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν) → ℝ), IsOpen W₁ →
        AnalyticOnNhd ℝ φ₁ W₁ → (∀ x ∈ W₁, φ₁ x = 0 → fderiv ℝ φ₁ x ∈ apodNeg ν) →
        μH[(Module.finrank ℝ (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) : ℝ) - 1]
          {y ∈ W₁ | φ₁ y = 0 ∧ y ∉ N ∧ Φ (x, y) ∈ A} = 0)
    (h2' : ∀ x : EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν), x.2 ≠ 0 →
      (Measure.addHaar : Measure (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)))
        {y | Φ (x, y) ∈ A} = 0) :
    μH[(Module.finrank ℝ ((EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν)) ×
      (EuclideanSpace ℝ (Fin ν) × EuclideanSpace ℝ (Fin ν))) : ℝ) - 1]
        {x ∈ Φ ⁻¹' W | φ (Φ x) = 0 ∧ x ∈ Φ ⁻¹' A} = 0 := by
  have hrest := apod_rest_null hν
  have hvol := apod_rest_volume hν
  refine null_of_factors Measure.addHaar Measure.addHaar hN hN isOpen_apodNeg
    zero_notMem_apodNeg isOpen_apodNeg zero_notMem_apodNeg (hW.preimage Φ.continuous)
    (apod_analytic_comp Φ hφ) ?_ (Φ.continuous.measurable hA) ?_ ?_ ?_ ?_
  · intro x hx hx0
    rw [apod_fderiv_comp Φ (hφ _ hx).differentiableAt]
    exact hd _ hx hx0
  · filter_upwards [hvol] with y hy W₁ φ₁ h3 h4 h5
    exact h1 y hy W₁ φ₁ h3 h4 h5
  · intro W₁ φ₁ _ _ _
    refine measure_mono_null (fun x hx => ?_) hrest
    by_contra h
    exact hx.2.2 (h2' x h)
  · filter_upwards [hvol] with x hx W₁ φ₁ h3 h4 h5
    exact h2 x hx W₁ φ₁ h3 h4 h5
  · intro W₁ φ₁ _ _ _
    refine measure_mono_null (fun y hy => ?_) hrest
    by_contra h
    exact hy.2.2 (h1' y h)

/-- The orbits of two equal balls that use only one antipodal pair of parities form a thin set. -/
theorem thin_antipodal (hν : 2 ≤ ν) (hin : SemialgebraicGraphs) (hs : M.SmallerSettled)
    (hN : Fintype.card ι = 2) (hbox : M.box = Finset.univ) (hm : ∀ i j, M.mass i = M.mass j)
    (ε₀ : Fin ν → ℤˣ) : M.Thin (M.Within (M.antipodalSymbols ε₀)) := by
  -- the two balls
  obtain ⟨i, j, hij, hι⟩ : ∃ i j : ι, i < j ∧ ∀ l, l = i ∨ l = j := by
    obtain ⟨a, b, hab, h⟩ := Finset.card_eq_two.1 (Finset.card_univ.trans hN)
    have h1 : ∀ l, l = a ∨ l = b := fun l => by
      have := Finset.mem_univ l
      rw [h] at this
      simpa using this
    rcases lt_or_gt_of_ne hab with h2 | h2
    · exact ⟨a, b, h2, h1⟩
    · exact ⟨b, a, h2, fun l => (h1 l).symm⟩
  have hs' : (apodTorus M).Settled := hs Finset.univ M.box subset_rfl
    (by rw [Finset.card_univ, hN]) (Or.inr ⟨⟨0, by omega⟩, by rw [hbox]; exact Finset.mem_univ _⟩)
  intro W φ hW hWi hφ hd
  have hbad := apodBad_null hij hι hs'
  have hswap : ∀ x y, apodState i j hij.ne hι (-ε₀) (y, x) = apodState i j hij.ne hι ε₀ (x, y) :=
    fun x y => apodState_swap x y
  -- the slices in the two directions
  have hthin2 := fun x (hx : x.2 ≠ 0) W₁ φ₁ h1 h2 h3 =>
    @apod_slice_thin ι _ _ ν M i j hν hin hs' hbox hm hij hι (-ε₀) x hx W₁ φ₁ h1 h2 h3
  have hvol2 := fun x (hx : x.2 ≠ 0) =>
    apod_slice_volume hν hin hs' hbox hm hij hι (-ε₀) (y := x) hx
  simp only [apod_symbols_neg, hswap] at hthin2 hvol2
  have key := apod_factors_null hν (apodState i j hij.ne hι ε₀).toContinuousLinearMap hbad hW hφ
    (fun x hx hx0 => apod_negForm_factor hm hij hι ε₀ (hd x hx hx0))
    (measurableSet_within (M.antipodalSymbols ε₀))
    (fun y hy W₁ φ₁ h1 h2 h3 => apod_slice_thin hν hin hs' hbox hm hij hι ε₀ hy h1 h2 h3)
    (fun y hy => apod_slice_volume hν hin hs' hbox hm hij hι ε₀ hy) hthin2 hvol2
  generalize apodState i j hij.ne hι ε₀ = Φ at key
  -- back to the states of the two balls
  rw [Φ.toLinearEquiv.finrank_eq] at key
  have hpos : (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
    rw [apod_finrank i j hij.ne hι, apod_finrank_vec]
    have : (1 : ℝ) ≤ ((ν + ν + (ν + ν) : ℕ) : ℝ) := by exact_mod_cast (by omega)
    linarith
  have h5 := Φ.toContinuousLinearMap.lipschitzWith.hausdorffMeasure_image_le hpos
    {x ∈ Φ.toContinuousLinearMap ⁻¹' W | φ (Φ.toContinuousLinearMap x) = 0 ∧
      x ∈ Φ.toContinuousLinearMap ⁻¹' M.Within (M.antipodalSymbols ε₀)}
  rw [key, mul_zero] at h5
  refine measure_mono_null (fun x hx => ?_) (nonpos_iff_eq_zero.1 h5)
  obtain ⟨y, rfl⟩ := Φ.surjective x
  exact ⟨y, hx, rfl⟩

end Factors

end Apod

alias thin_antipodal := Apod.thin_antipodal

end Model

end HardBallsBox
