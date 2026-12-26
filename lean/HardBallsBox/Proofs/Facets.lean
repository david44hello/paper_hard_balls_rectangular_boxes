-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.PhaseNull
public import HardBallsBox.Proofs.Components
public import HardBallsBox.Proofs.BaireWall
public import HardBallsBox.Proofs.WallTransport
public import HardBallsBox.Proofs.WallConormal
public import HardBallsBox.Proofs.Exposed
public import HardBallsBox.Proofs.Onsp
public import HardBallsBox.Proofs.Folding
public import HardBallsBox.Proofs.Neutral
public import HardBallsBox.Proofs.Persistence
import all HardBallsBox.Proofs.Connected

/-!
# Crossing the facets of the velocity chambers

Finitely many hyperplanes of `𝒵`, given by unit normals of the mass metric, divide the velocities
into chambers, and all interior states with velocities off the hyperplanes are locally ergodic.

A chamber cannot split, because the interior of the unfolded configuration space is connected.
Suppose that two chambers that share a facet belong to different components. Then the hyperplane of
the facet is a wall over a small ball of velocities. Choose a symbol whose relative velocity does
not vanish on the normal of the facet, and an exposed contact of this symbol whose reflection maps
the hyperplane of the facet into none of the finitely many hyperplanes. Some velocity of the facet
is then reflected to a velocity off all hyperplanes, and in particular it is transverse to the
contact. The wall is carried through this collision, forward in time or, after time reversal,
backward, to a wall through a locally ergodic state, which is impossible.

Finally, two velocities off the hyperplanes are joined, after a small change of one of them, by a
segment that never meets two different hyperplanes at the same point.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal

namespace Model

namespace Face

/-! ### Finitely many proper subspaces -/

section Subspaces

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]

/-- Finitely many proper subspaces do not cover a nonempty open set. -/
theorem face_exists_notMem {S : Set (Submodule ℝ X)} (hS : S.Finite) (h : ∀ K ∈ S, K ≠ ⊤)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) : ∃ x ∈ U, ∀ K ∈ S, x ∉ K := by
  have : CompleteSpace X := FiniteDimensional.completeSpace ℝ X
  have h1 : Dense (⋂ K ∈ S, ((K : Set X)ᶜ)) := by
    refine dense_biInter_of_isOpen
      (fun K _ => (Submodule.isClosed_of_finiteDimensional K).isOpen_compl) hS.countable
      fun K hK => ?_
    rw [← interior_eq_empty_iff_dense_compl]
    by_contra hcon
    exact h K hK (K.eq_top_of_nonempty_interior' (ne_empty_iff_nonempty.1 hcon))
  obtain ⟨x, hx, hxU⟩ := h1.inter_open_nonempty U hU hne
  exact ⟨x, hx, fun K hK => by simpa using mem_iInter₂.1 hxU K hK⟩

/-- Finitely many nonzero linear forms have a common point of a given nonempty open set where none
of them vanishes. -/
theorem face_exists_ne_zero {S : Set (X →ₗ[ℝ] ℝ)} (hS : S.Finite) (h : ∀ f ∈ S, f ≠ 0)
    {U : Set X} (hU : IsOpen U) (hne : U.Nonempty) : ∃ x ∈ U, ∀ f ∈ S, f x ≠ 0 := by
  obtain ⟨x, hx, h1⟩ := face_exists_notMem (hS.image LinearMap.ker) (by
    rintro _ ⟨f, hf, rfl⟩ h2
    exact h f hf (LinearMap.ker_eq_top.1 h2)) hU hne
  exact ⟨x, hx, fun f hf h2 => h1 _ ⟨f, hf, rfl⟩ h2⟩

end Subspaces

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-- The linear form `V ↦ ⟨w, V⟩` on `𝒵`. -/
noncomputable def faceForm (M : Model ι ν) (w : Conf ι ν) : M.velSpace →ₗ[ℝ] ℝ :=
  (M.massForm w) ∘ₗ M.velSpace.subtype

theorem faceForm_apply (w : Conf ι ν) (V : M.velSpace) : faceForm M w V = M.massInner w V.1 :=
  massForm_apply w V.1

theorem faceForm_ne_zero {w : Conf ι ν} (hw : w ∈ M.velSpace) (h0 : w ≠ 0) :
    faceForm M w ≠ 0 := by
  intro h
  have h1 := LinearMap.congr_fun h ⟨w, hw⟩
  rw [faceForm_apply] at h1
  exact h0 (mInner_self_eq_zero.1 h1)

theorem face_continuous (w : Conf ι ν) :
    Continuous fun V : M.velSpace => M.massInner w V.1 := by
  have h := (faceForm M w).continuous_of_finiteDimensional
  simpa only [← faceForm_apply] using h

theorem face_ne_zero_of_unit {w : Conf ι ν} (h : M.massInner w w = 1) : w ≠ 0 := by
  rintro rfl
  simp at h

/-! ### The reflected hyperplane -/

/-- Some symbol sees a given nonzero vector of `𝒵`. -/
theorem face_exists_symbol (hN : 2 ≤ Fintype.card ι) {w : Conf ι ν} (hw : w ∈ M.velSpace)
    (h0 : w ≠ 0) : ∃ e : M.Symbol, e.i < e.j ∧ e.relVel w ≠ 0 := by
  by_contra! hcon
  refine h0 (relVel_eq_zero_of_connected {e : M.Symbol | e.i < e.j} ?_ ?_ w hw hcon)
  · intro a b
    rcases lt_trichotomy a b with h | rfl | h
    · exact Relation.ReflTransGen.single
        ⟨⟨a, b, fun _ => 1, h.ne, fun _ _ => rfl⟩, h, Or.inl ⟨rfl, rfl⟩⟩
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single
        ⟨⟨b, a, fun _ => 1, h.ne, fun _ _ => rfl⟩, h, Or.inr ⟨rfl, rfl⟩⟩
  · rintro s hs ⟨σ, hσ⟩
    obtain ⟨a, b, hab⟩ : ∃ a b : ι, a < b := by
      obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card ι)
      rcases lt_or_gt_of_ne hab with h | h
      · exact ⟨a, b, h⟩
      · exact ⟨b, a, h⟩
    have h1 := hσ ⟨a, b, fun _ => 1, hab.ne, fun _ _ => rfl⟩ hab
    have h2 := hσ ⟨a, b, Function.update (fun _ => 1) s (-1), hab.ne, fun s' hs' => by
      rw [Function.update_of_ne]; rintro rfl; exact hs' hs⟩ hab
    simp only [Function.update_self] at h1 h2
    exact absurd (h1.trans h2.symm) (by decide)

/-- In every nonempty open part of the sphere there is a collision normal whose reflection maps the
hyperplane orthogonal to `w₀` into none of finitely many given hyperplanes. -/
theorem face_exists_normal (hν : 2 ≤ ν) {F : Set (Conf ι ν)} (hF : F.Finite)
    (hF1 : ∀ w ∈ F, w ∈ M.velSpace ∧ M.massInner w w = 1) {w₀ : Conf ι ν}
    (hw₀ : w₀ ∈ M.velSpace) (h₀ : M.massInner w₀ w₀ = 1) (e : M.Symbol) (he : e.relVel w₀ ≠ 0)
    {O : Set (EuclideanSpace ℝ (Fin ν))} (hO : IsOpen O)
    (hne : (O ∩ Metric.sphere 0 1).Nonempty) :
    ∃ ω ∈ O ∩ Metric.sphere 0 1, ∀ w ∈ F, ∃ b ∈ M.velSpace, M.massInner w₀ b = 0 ∧
      M.massInner w (e.refl ω b) ≠ 0 := by
  set z := e.relVel w₀ with hz
  have hspan : ∀ y : EuclideanSpace ℝ (Fin ν), Submodule.span ℝ {y} ≠ ⊤ := by
    intro y hy
    have h1 := finrank_span_le_card (R := ℝ) ({y} : Set (EuclideanSpace ℝ (Fin ν)))
    rw [hy, finrank_top, finrank_euclideanSpace_fin] at h1
    simp at h1
    omega
  obtain ⟨x, ⟨hx0, hxO⟩, hxS⟩ := face_exists_notMem
    (S := {(Submodule.span ℝ {z})ᗮ} ∪ (fun w => Submodule.span ℝ {z - e.relVel w}) '' F ∪
      (fun w => Submodule.span ℝ {z + e.relVel w}) '' F)
    (((finite_singleton _).union (hF.image _)).union (hF.image _)) (by
      rintro K ((rfl | ⟨w, -, rfl⟩) | ⟨w, -, rfl⟩)
      · intro h
        have h1 : z ∈ (Submodule.span ℝ {z})ᗮ := h ▸ Submodule.mem_top
        exact he (inner_self_eq_zero.1 (Submodule.mem_orthogonal_singleton_iff_inner_right.1 h1))
      · exact hspan _
      · exact hspan _)
    (U := {0}ᶜ ∩ (fun x : EuclideanSpace ℝ (Fin ν) => ‖x‖⁻¹ • x) ⁻¹' O)
    (ContinuousOn.isOpen_inter_preimage (by
      refine ContinuousOn.smul (ContinuousOn.inv₀ continuous_norm.continuousOn ?_) continuousOn_id
      intro x hx
      exact norm_ne_zero_iff.2 hx) isOpen_compl_singleton hO) (by
    obtain ⟨ω, h1, h2⟩ := hne
    rw [mem_sphere_zero_iff_norm] at h2
    refine ⟨ω, fun h => ?_, ?_⟩
    · rw [mem_singleton_iff.1 h, norm_zero] at h2
      exact zero_ne_one h2
    · simpa [h2] using h1)
  have hxn : ‖x‖ ≠ 0 := norm_ne_zero_iff.2 hx0
  set ω := ‖x‖⁻¹ • x with hω
  have hω1 : ‖ω‖ = 1 := by rw [hω, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hxn]
  have hxω : x = ‖x‖ • ω := by rw [hω, smul_smul, mul_inv_cancel₀ hxn, one_smul]
  have hωz : inner ℝ ω z ≠ 0 := by
    intro h
    refine hxS _ (Or.inl (Or.inl rfl)) (Submodule.mem_orthogonal_singleton_iff_inner_left.2 ?_)
    rw [hxω, real_inner_smul_left, h, mul_zero]
  have hno : ∀ y, (2 * inner ℝ ω z) • ω = y → x ∈ Submodule.span ℝ {y} := by
    rintro y rfl
    refine Submodule.mem_span_singleton.2 ⟨‖x‖ * (2 * inner ℝ ω z)⁻¹, ?_⟩
    rw [smul_smul, mul_assoc, inv_mul_cancel₀ (mul_ne_zero two_ne_zero hωz), mul_one, ← hxω]
  refine ⟨ω, ⟨hxO, mem_sphere_zero_iff_norm.2 hω1⟩, fun w hw => ?_⟩
  obtain ⟨hwv, hw1⟩ := hF1 w hw
  set u := e.refl ω w with hu
  have huv : u ∈ M.velSpace := refl_mem_velSpace e ω hwv
  have huu : M.massInner u u = 1 := by rw [hu, mInner_refl_left, refl_refl e hω1, hw1]
  set a := M.massInner u w₀ with ha
  have hb0 : M.massInner w₀ (u - a • w₀) = 0 := by
    rw [mInner_sub_right, mInner_smul_right, h₀, mInner_comm, ← ha]; ring
  refine ⟨u - a • w₀, M.velSpace.sub_mem huv (M.velSpace.smul_mem _ hw₀), hb0, fun hcon => ?_⟩
  rw [← mInner_refl_left, ← hu] at hcon
  have hb : u - a • w₀ = 0 := by
    refine (mInner_self_eq_zero (M := M)).1 ?_
    rw [mInner_sub_left, hcon, mInner_smul_left, hb0]; ring
  have hua : u = a • w₀ := sub_eq_zero.1 hb
  have ha2 : a * a = 1 := by
    rw [hua, mInner_smul_left, mInner_smul_right, h₀, mul_one] at huu
    exact huu
  have hrel : e.relVel w = a • (z - (2 * inner ℝ ω z) • ω) := by
    have h1 : w = a • e.refl ω w₀ := by rw [← map_smul, ← hua, hu, refl_refl e hω1]
    calc e.relVel w = e.relVel (a • e.refl ω w₀) := by rw [← h1]
      _ = a • rho ω (e.relVel w₀) := by rw [map_smul, relVel_refl]
      _ = _ := rfl
  rcases mul_self_eq_one_iff.1 ha2 with h1 | h1
  · refine hxS _ (Or.inl (Or.inr ⟨w, hw, rfl⟩)) (hno _ ?_)
    rw [hrel, h1]; module
  · refine hxS _ (Or.inr ⟨w, hw, rfl⟩) (hno _ ?_)
    rw [hrel, h1]; module

/-! ### A single collision -/

/-- A state that leaves its only contact flies freely for a short time. -/
theorem face_exists_free (c : M.Contact) {q W : Conf ι ν} (hq : c.Only q)
    (hW : 0 < inner ℝ (c.rel q) (c.e.relVel W)) :
    ∃ δ > (0 : ℝ), ∀ u ∈ Ioc 0 δ, M.UStrict (q + u • W) := by
  have h1 : ∀ᶠ u : ℝ in 𝓝 0, ∀ c' : M.Contact, c' ∉ ({c} : Set M.Contact) →
      2 * M.radius < ‖c'.rel (q + u • W)‖ := by
    have hc : Continuous fun u : ℝ => q + u • W := by fun_prop
    refine hc.continuousAt.eventually ((isOpen_avoid (M := M) {c}).mem_nhds ?_)
    intro c' hc'
    simpa using hq.2 c' hc'
  obtain ⟨δ, hδ, h2⟩ := Metric.eventually_nhds_iff.1 h1
  refine ⟨δ / 2, by positivity, fun u hu c' => ?_⟩
  by_cases hc : c' = c
  · subst hc
    rw [c'.rel_add_smul]
    exact lt_norm_of_outgoing (by linarith [M.radius_pos]) hq.1 hW hu.1
  · refine h2 ?_ c' hc
    rw [Real.dist_eq, sub_zero, abs_of_pos hu.1]
    linarith [hu.2]

/-- A state just before a regular contact with an incoming velocity follows this contact. -/
theorem face_exists_follows (c : M.Contact) {q U : Conf ι ν} (hq : c.Only q)
    (hU : inner ℝ (c.rel q) (c.e.relVel U) < 0) :
    ∃ s s' : ℝ, M.UStrict (q - s • U) ∧ Follows (q - s • U) U s [(c, s')] ∧
      (endState (q - s • U) U s [(c, s')]).2 = c.out q U := by
  obtain ⟨s, hs, h1⟩ := face_exists_free c hq (W := -U) (by
    rw [map_neg, inner_neg_right]; linarith)
  obtain ⟨s', hs', h2⟩ := face_exists_free c hq (W := c.out q U) (by
    rw [c.inner_rel_out _ _ hq.1]; linarith)
  have h3 : q - s • U + s • U = q := sub_add_cancel _ _
  refine ⟨s, s', ?_, ⟨hs, fun u hu => ?_, ?_, ?_, ?_⟩, ?_⟩
  · have := h1 s ⟨hs, le_rfl⟩
    rwa [smul_neg, ← sub_eq_add_neg] at this
  · have := h1 (s - u) ⟨by linarith [hu.2], by linarith [hu.1]⟩
    convert this using 1
    module
  · simpa only [h3] using hq
  · simpa only [h3] using hU
  · simp only [h3]
    exact ⟨hs', h2⟩
  · simp only [endState, h3]

/-! ### Interior states -/

theorem face_isOpen_interiorStates : IsOpen M.interiorStates := by
  have h1 : IsOpen {q : Conf ι ν | M.UStrict q} := by
    simpa [UStrict] using isOpen_avoid (M := M) ∅
  exact (h1.preimage continuous_fst).inter (isOpen_compl_singleton.preimage continuous_snd)

theorem face_isOpen_cyl {D : Set M.velSpace} (hD : IsOpen D) :
    IsOpen {x ∈ M.interiorStates | x.2 ∈ D} :=
  face_isOpen_interiorStates.inter (hD.preimage continuous_snd)

/-- The interior of the unfolded configuration space is connected under Hypothesis (H). -/
theorem face_isConnected_interior (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH) :
    IsConnected (interior M.uconfSpace) := by
  set M' := M.sub Finset.univ ∅ (Finset.empty_subset _) with hM'
  have hconn : IsConnected (interior M'.confSpace) :=
    (hH Finset.univ ∅ (Finset.empty_subset _) (by simpa using hN)).2
  have hlen : ∀ s, M'.len s = M.len s := by
    intro s; simp [hM', sub]
  have hbox : M'.box = M.box := by simp [hM', sub]
  have hrad : M'.radius = M.radius := rfl
  have hwid : ∀ s, M'.width s = M.width s := fun s => by simp only [width, hlen, hrad]
  set g : Conf (Finset.univ : Finset ι) ν → Conf ι ν := fun q i => q ⟨i, Finset.mem_univ i⟩ with hg
  have hgc : Continuous g := by fun_prop
  have hrel : ∀ q i j n, M'.rel q i j n = M.rel (g q) i.1 j.1 n := by
    intro q i j n
    ext s
    simp [rel_apply, hlen, hg]
  have hstrict : ∀ q, M'.Strict q ↔ M.Strict (g q) := by
    intro q
    constructor
    · refine fun h => ⟨fun i s hs => ?_, fun i j hij n hn => ?_⟩
      · have := h.1 ⟨i, Finset.mem_univ i⟩ s (hbox ▸ hs)
        rwa [hwid] at this
      · have := h.2 ⟨i, Finset.mem_univ i⟩ ⟨j, Finset.mem_univ j⟩ (by simpa using hij) n
          (fun s hs => hn s (hbox ▸ hs))
        rwa [hrel] at this
    · refine fun h => ⟨fun i s hs => ?_, fun i j hij n hn => ?_⟩
      · rw [hwid]
        exact h.1 i.1 s (hbox ▸ hs)
      · rw [hrel]
        exact h.2 i.1 j.1 (fun h' => hij (Subtype.ext h')) n (fun s hs => hn s (hbox ▸ hs))
  have htrans : ∀ p q, -p + q ∈ M'.translations → -g p + g q ∈ M.translations := by
    rintro p q ⟨h1, h2⟩
    refine ⟨fun s hs i => h1 s (hbox ▸ hs) ⟨i, Finset.mem_univ i⟩, fun s hs => ?_⟩
    obtain ⟨a, ha⟩ := h2 s (hbox ▸ hs)
    refine ⟨a, fun i => ?_⟩
    obtain ⟨n, hn⟩ := ha ⟨i, Finset.mem_univ i⟩
    exact ⟨n, by rw [← hlen]; exact hn⟩
  let G : M'.Reduced → M.Reduced := fun x => Quotient.liftOn' x (fun q => M.proj (g q))
    fun p q hpq => QuotientAddGroup.eq.2 (htrans p q (QuotientAddGroup.leftRel_apply.1 hpq))
  have hG : Continuous G := by
    rw [← QuotientAddGroup.isOpenQuotientMap_mk.continuous_comp_iff]
    exact QuotientAddGroup.continuous_mk.comp hgc
  have h1 : interior M.confSpace = G '' interior M'.confSpace := by
    rw [interior_confSpace, interior_confSpace]
    ext x
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨M'.proj fun i => q i.1, ⟨fun i => q i.1, (hstrict _).2 hq, rfl⟩, rfl⟩
    · rintro ⟨-, ⟨q, hq, rfl⟩, rfl⟩
      exact ⟨g q, (hstrict q).1 hq, rfl⟩
  have h2 : IsConnected (interior M.confSpace) := by
    rw [h1]
    exact hconn.image G hG.continuousOn
  exact (isConnected_interior_unfolded_iff M h2.nonempty).2 h2

theorem face_uproj_mem {q : Conf ι ν} : M.uproj q ∈ interior M.uconfSpace ↔ M.UStrict q := by
  rw [uproj_mem_interior, uAvoids_iff_uStrict]

theorem face_exists_uStrict (hconn : IsConnected (interior M.uconfSpace)) :
    ∃ q : Conf ι ν, M.UStrict q := by
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  exact ⟨q, face_uproj_mem.1 hx⟩

/-- The states with velocity in a hyperplane of `𝒵` are a null set. -/
theorem face_null_hyperplane {w : Conf ι ν} (hw : w ∈ M.velSpace) (h0 : w ≠ 0) :
    (Measure.addHaar : Measure M.LState) {x | M.massInner w x.2.1 = 0} = 0 := by
  have h1 := Measure.addHaar_submodule (Measure.addHaar : Measure M.LState)
    (LinearMap.ker (faceForm M w ∘ₗ LinearMap.snd ℝ (Conf ι ν) M.velSpace)) (by
      intro h
      have h2 := LinearMap.congr_fun (LinearMap.ker_eq_top.1 h) ((0 : Conf ι ν), ⟨w, hw⟩)
      change faceForm M w ⟨w, hw⟩ = 0 at h2
      rw [faceForm_apply] at h2
      exact h0 (mInner_self_eq_zero.1 h2))
  convert h1 using 2
  ext x
  simp [faceForm_apply]

/-! ### Chambers -/

/-- States near which the set `B` is null. -/
def faceNull (B : Set M.LState) : Set M.LState :=
  {x | ∃ O, IsOpen O ∧ x ∈ O ∧ (Measure.addHaar : Measure M.LState) (O ∩ B) = 0}

theorem face_isOpen_null (B : Set M.LState) : IsOpen (faceNull B) := by
  rw [isOpen_iff_forall_mem_open]
  rintro x ⟨O, hO, hx, h⟩
  exact ⟨O, fun y hy => ⟨O, hO, hy, h⟩, hO, hx⟩

theorem face_null_of_subset {B C : Set M.LState} (h : C ⊆ faceNull B) :
    (Measure.addHaar : Measure M.LState) (C ∩ B) = 0 := by
  refine measure_null_of_locally_null _ fun x hx => ?_
  obtain ⟨O, hO, hxO, h1⟩ := h hx.1
  exact ⟨O ∩ B, inter_mem (mem_nhdsWithin_of_mem_nhds (hO.mem_nhds hxO))
    (mem_of_superset self_mem_nhdsWithin inter_subset_right), h1⟩

theorem face_null_disjoint {B : Set M.LState} {x : M.LState} (h : x ∈ faceNull B)
    (h' : x ∈ faceNull Bᶜ) : False := by
  obtain ⟨O, hO, hx, h1⟩ := h
  obtain ⟨O', hO', hx', h1'⟩ := h'
  refine (hO.inter hO').measure_ne_zero (Measure.addHaar : Measure M.LState) ⟨x, hx, hx'⟩ ?_
  refine measure_mono_null (fun y hy => ?_) (measure_union_null h1 h1')
  by_cases hB : y ∈ B
  · exact Or.inl ⟨hy.1, hB⟩
  · exact Or.inr ⟨hy.2, hB⟩

/-- The translations that are divided out keep the states near which an invariant set is null. -/
theorem face_null_translate {E : Set M.UPhase} {x : M.LState}
    (hx : x ∈ faceNull (M.toPhase ⁻¹' E)) {h : Conf ι ν} (hh : h ∈ M.utranslations) :
    (x.1 + h, x.2) ∈ faceNull (M.toPhase ⁻¹' E) := by
  obtain ⟨O, hO, hxO, h1⟩ := hx
  have hc : Continuous fun y : M.LState => y + ((-h, 0) : M.LState) := by fun_prop
  have : MeasurableAdd M.LState :=
    ⟨fun a => (continuous_const.add continuous_id).measurable,
      fun a => (continuous_id.add continuous_const).measurable⟩
  refine ⟨(fun y : M.LState => y + ((-h, 0) : M.LState)) ⁻¹' O, hO.preimage hc, ?_, ?_⟩
  · have : (x.1 + h, x.2) + ((-h, 0) : M.LState) = x := by
      ext1
      · simp
      · simp
    rw [mem_preimage, this]
    exact hxO
  · have h1' : (Measure.addHaar : Measure M.LState)
        ((fun y : M.LState => y + ((-h, 0) : M.LState)) ⁻¹' (O ∩ M.toPhase ⁻¹' E)) = 0 := by
      rw [measure_preimage_add_right]
      exact h1
    refine measure_mono_null (fun y hy => ?_) h1'
    refine ⟨hy.1, ?_⟩
    have h2 : M.toPhase (y + ((-h, 0) : M.LState)) = M.toPhase y := by
      refine Prod.ext (QuotientAddGroup.eq.2 ?_) ?_
      · have : -(y + ((-h, 0) : M.LState)).1 + y.1 = h := by simp
        rw [this]
        exact hh
      · change M.toUnitSpeed (y.2 + 0) = M.toUnitSpeed y.2
        rw [add_zero]
    change M.toPhase (y + ((-h, 0) : M.LState)) ∈ E
    rw [h2]
    exact hy.2

/-- A velocity chamber of locally ergodic states belongs to one component. The velocity zero is
excluded, since the nonzero velocities of a chamber around zero need not be connected. -/
theorem face_oneComponent {T : ℝ → M.UPhase → M.UPhase}
    (hconn : IsConnected (interior M.uconfSpace)) {D : Set M.velSpace}
    (hDc : IsPreconnected D) (h0 : (0 : M.velSpace) ∉ D)
    (h : ∀ x ∈ M.interiorStates, x.2 ∈ D → LocallyErgodic T x) :
    OneComponent T {x ∈ M.interiorStates | x.2 ∈ D} := by
  intro E hE
  set A := M.toPhase ⁻¹' E with hA
  set C := {x ∈ M.interiorStates | x.2 ∈ D} with hC
  have hcover : C ⊆ faceNull A ∪ faceNull Aᶜ := by
    intro x hx
    obtain ⟨O, hO, hxO, -, h1⟩ := h x hx.1 hx.2
    rcases h1 E hE with h1 | h1
    · exact Or.inl ⟨O, hO, hxO, h1⟩
    · exact Or.inr ⟨O, hO, hxO, by rwa [← sdiff_eq]⟩
  let π : M.LState → M.UReduced × M.velSpace := Prod.map M.uproj id
  have hπ : IsOpenMap π := (QuotientAddGroup.isOpenMap_coe).prodMap IsOpenMap.id
  have hpre : IsPreconnected (interior M.uconfSpace ×ˢ D) := hconn.isPreconnected.prod hDc
  have hCmem : ∀ x : M.LState, π x ∈ interior M.uconfSpace ×ˢ D ↔ x ∈ C := by
    intro x
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨⟨face_uproj_mem.1 h1, ?_⟩, h2⟩
      rintro h3
      exact h0 (h3 ▸ h2)
    · rintro ⟨h1, h2⟩
      exact ⟨face_uproj_mem.2 h1.1, h2⟩
  have hsurj : ∀ y : M.UReduced × M.velSpace, ∃ x, π x = y := by
    rintro ⟨y, V⟩
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective y
    exact ⟨(q, V), rfl⟩
  by_cases h1 : (C ∩ faceNull A).Nonempty
  · by_cases h2 : (C ∩ faceNull Aᶜ).Nonempty
    · exfalso
      obtain ⟨x₁, hx₁, hx₁'⟩ := h1
      obtain ⟨x₂, hx₂, hx₂'⟩ := h2
      obtain ⟨y, hy, ⟨z₁, hz₁, hz₁'⟩, ⟨z₂, hz₂, hz₂'⟩⟩ := hpre (π '' faceNull A) (π '' faceNull Aᶜ)
        (hπ _ (face_isOpen_null A)) (hπ _ (face_isOpen_null Aᶜ)) (by
          intro y hy
          obtain ⟨x, rfl⟩ := hsurj y
          rcases hcover ((hCmem x).1 hy) with h3 | h3
          · exact Or.inl ⟨x, h3, rfl⟩
          · exact Or.inr ⟨x, h3, rfl⟩)
        ⟨π x₁, (hCmem x₁).2 hx₁, x₁, hx₁', rfl⟩ ⟨π x₂, (hCmem x₂).2 hx₂, x₂, hx₂', rfl⟩
      have h3 : π z₁ = π z₂ := hz₁'.trans hz₂'.symm
      have h4 : -z₁.1 + z₂.1 ∈ M.utranslations := QuotientAddGroup.eq.1
        (congrArg (fun y : M.UReduced × M.velSpace => y.1) h3)
      have h5 : z₁.2 = z₂.2 :=
        congrArg (fun y : M.UReduced × M.velSpace => y.2) h3
      have h6 := face_null_translate hz₁ h4
      rw [add_neg_cancel_left, h5] at h6
      exact face_null_disjoint h6 hz₂
    · refine Or.inl (face_null_of_subset fun x hx => (hcover hx).resolve_right fun h3 => ?_)
      exact h2 ⟨x, hx, h3⟩
  · refine Or.inr ?_
    rw [sdiff_eq]
    exact face_null_of_subset fun x hx => (hcover hx).resolve_left fun h3 => h1 ⟨x, hx, h3⟩

/-! ### Walls at facets -/

/-- There is no wall through a locally ergodic state. -/
theorem face_not_wall {T : ℝ → M.UPhase → M.UPhase} {W : Set M.LState} {φ : M.LState → ℝ}
    {n : M.LState → Conf ι ν × Conf ι ν} (hw : IsWall T W φ n) {x : M.LState} (hx : x ∈ W)
    (h0 : φ x = 0) (hl : LocallyErgodic T x) : False := by
  obtain ⟨O, hO, hxO, -, hone⟩ := hl
  obtain ⟨E, hE, hp, hm⟩ := hw.separates
  obtain ⟨hn, hn1, hn2, -, -, hd⟩ := hw.conormal x hx h0
  have hcd : ContDiffAt ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) φ x := hw.smooth.contDiffAt (hw.isOpen.mem_nhds hx)
  have hdiff : DifferentiableAt ℝ φ x := hcd.differentiableAt (by simp)
  have hcont : ContinuousOn φ W := hw.smooth.continuousOn
  set ξ : M.LState := ((n x).1, ⟨(n x).2, hn2⟩) with hξ
  have hpos : 0 < fderiv ℝ φ x ξ := by
    rw [hd]
    rcases ne_or_eq (n x).1 0 with h1 | h1
    · exact add_pos_of_pos_of_nonneg (mInner_self_pos h1) (mInner_self_nonneg _)
    · refine add_pos_of_nonneg_of_pos (mInner_self_nonneg _) (mInner_self_pos fun h2 => hn ?_)
      exact Prod.ext h1 h2
  -- the function takes both signs near the state
  have hline : HasDerivAt (fun t : ℝ => φ (x + t • ξ)) (fderiv ℝ φ x ξ) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => x + t • ξ) ξ 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const ξ).const_add x
    have h2 : HasFDerivAt φ (fderiv ℝ φ x) (x + (0 : ℝ) • ξ) := by
      simpa using hdiff.hasFDerivAt
    exact h2.comp_hasDerivAt (0 : ℝ) h1
  have hnear : ∀ᶠ t : ℝ in 𝓝 0, x + t • ξ ∈ O ∩ W := by
    have h1 : Continuous fun t : ℝ => x + t • ξ := by fun_prop
    refine h1.continuousAt.eventually ((hO.inter hw.isOpen).mem_nhds ?_)
    simpa using ⟨hxO, hx⟩
  have hslope := hline.tendsto_slope_zero
  have hs : ∀ᶠ t : ℝ in 𝓝[≠] 0, 0 < t⁻¹ • (φ (x + t • ξ)) ∧ x + t • ξ ∈ O ∩ W := by
    refine ((hslope.eventually (lt_mem_nhds hpos)).mono fun t ht => ?_).and
      (hnear.filter_mono nhdsWithin_le_nhds)
    simpa [h0] using ht
  have hplus : (O ∩ (W ∩ {y | 0 < φ y})).Nonempty := by
    have h0' : Ioi (0 : ℝ) ⊆ {0}ᶜ := fun t ht => ne_of_gt (mem_Ioi.1 ht)
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ :=
      ((hs.filter_mono (nhdsWithin_mono (0 : ℝ) h0')).and self_mem_nhdsWithin).exists
    refine ⟨_, h2.1, h2.2, ?_⟩
    have h4 : (0 : ℝ) < t⁻¹ := inv_pos.2 h3
    exact (mul_pos_iff_of_pos_left h4).1 h1
  have hminus : (O ∩ (W ∩ {y | φ y < 0})).Nonempty := by
    have h0' : Iio (0 : ℝ) ⊆ {0}ᶜ := fun t ht => ne_of_lt (mem_Iio.1 ht)
    obtain ⟨t, ⟨h1, h2⟩, h3⟩ :=
      ((hs.filter_mono (nhdsWithin_mono (0 : ℝ) h0')).and self_mem_nhdsWithin).exists
    refine ⟨_, h2.1, h2.2, ?_⟩
    have h4 : t⁻¹ < 0 := inv_lt_zero.2 h3
    exact not_le.1 fun h5 => absurd h1 (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg h4.le h5))
  have hop : IsOpen (O ∩ (W ∩ {y | 0 < φ y})) :=
    hO.inter (hcont.isOpen_inter_preimage hw.isOpen isOpen_Ioi)
  have hom : IsOpen (O ∩ (W ∩ {y | φ y < 0})) :=
    hO.inter (hcont.isOpen_inter_preimage hw.isOpen isOpen_Iio)
  rcases hone E hE with h1 | h1
  · refine hop.measure_ne_zero (Measure.addHaar : Measure M.LState) hplus ?_
    refine measure_mono_null (fun y hy => ?_) (measure_union_null h1 hp)
    by_cases hy1 : y ∈ M.toPhase ⁻¹' E
    · exact Or.inl ⟨hy.1, hy1⟩
    · exact Or.inr ⟨hy.2, hy1⟩
  · refine hom.measure_ne_zero (Measure.addHaar : Measure M.LState) hminus ?_
    refine measure_mono_null (fun y hy => ?_) (measure_union_null h1 hm)
    by_cases hy1 : y ∈ M.toPhase ⁻¹' E
    · exact Or.inr ⟨hy.2, hy1⟩
    · exact Or.inl ⟨hy.1, hy1⟩

/-- Two different components on the two sides of a velocity hyperplane make it a wall. -/
theorem face_isWall {T : ℝ → M.UPhase → M.UPhase} {w₀ : Conf ι ν} (hw₀ : w₀ ∈ M.velSpace)
    (h1 : w₀ ≠ 0) {B : Set M.velSpace} (hB : IsOpen B) {x₀ : M.LState}
    (hx₀ : x₀ ∈ M.interiorStates) (hxB : x₀.2 ∈ B) (hx0 : M.massInner w₀ x₀.2.1 = 0)
    (hpos : OneComponent T {x ∈ M.interiorStates | x.2 ∈ B ∩ {V | 0 < M.massInner w₀ V.1}})
    (hneg : OneComponent T {x ∈ M.interiorStates | x.2 ∈ B ∩ {V | M.massInner w₀ V.1 < 0}})
    {E : Set M.UPhase} (hE : IsInvariant T E)
    (hp : (Measure.addHaar : Measure M.LState)
      ({x ∈ M.interiorStates | x.2 ∈ B ∩ {V | 0 < M.massInner w₀ V.1}} \ M.toPhase ⁻¹' E) = 0)
    (hm : (Measure.addHaar : Measure M.LState)
      ({x ∈ M.interiorStates | x.2 ∈ B ∩ {V | M.massInner w₀ V.1 < 0}} ∩ M.toPhase ⁻¹' E) = 0) :
    IsWall T {x ∈ M.interiorStates | x.2 ∈ B} (fun x => M.massInner w₀ x.2.1)
      (fun _ => (0, w₀)) := by
  set L : M.LState →L[ℝ] ℝ :=
    LinearMap.toContinuousLinearMap (faceForm M w₀ ∘ₗ LinearMap.snd ℝ (Conf ι ν) M.velSpace) with hL
  have hLa : (fun x : M.LState => M.massInner w₀ x.2.1) = L := by
    funext x
    exact (faceForm_apply w₀ x.2).symm
  have hsp : {x ∈ M.interiorStates | x.2 ∈ B} ∩ {x | 0 < M.massInner w₀ x.2.1} =
      {x ∈ M.interiorStates | x.2 ∈ B ∩ {V | 0 < M.massInner w₀ V.1}} := by
    ext x; exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  have hsm : {x ∈ M.interiorStates | x.2 ∈ B} ∩ {x | M.massInner w₀ x.2.1 < 0} =
      {x ∈ M.interiorStates | x.2 ∈ B ∩ {V | M.massInner w₀ V.1 < 0}} := by
    ext x; exact ⟨fun h => ⟨h.1.1, h.1.2, h.2⟩, fun h => ⟨⟨h.1, h.2.1⟩, h.2.2⟩⟩
  refine ⟨face_isOpen_cyl hB, fun x hx => hx.1, ?_, ⟨x₀, ⟨hx₀, hxB⟩, hx0⟩, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hLa]
    exact L.contDiff.contDiffOn
  · intro x _ hx1
    refine ⟨fun h => h1 (congrArg Prod.snd h), M.velSpace.zero_mem, hw₀, by simp, hx1,
      fun ξ => ?_⟩
    rw [hLa, L.fderiv]
    simp only [mInner_zero_left, zero_add]
    exact faceForm_apply w₀ ξ.2
  · intro x _ hx1
    exact Eventually.of_forall fun _ => hx1
  · exact ⟨E, hE, by rw [hsp]; exact hp, by rw [hsm]; exact hm⟩
  · rw [hsp]; exact hpos
  · rw [hsm]; exact hneg

/-- A velocity hyperplane of the family is not a wall: some state of the wall would be carried by one
collision to a velocity off all hyperplanes. -/
theorem face_cross (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) {F : Set (Conf ι ν)} (hF : F.Finite)
    (hF1 : ∀ w ∈ F, w ∈ M.velSpace ∧ M.massInner w w = 1)
    (h : ∀ x ∈ M.interiorStates, (∀ w ∈ F, M.massInner w x.2.1 ≠ 0) → LocallyErgodic T x)
    {w₀ : Conf ι ν} (hw₀ : w₀ ∈ F) {B : Set M.velSpace} (hB : IsOpen B) {V₀ : M.velSpace}
    (hV₀ : V₀ ∈ B) (hV0 : M.massInner w₀ V₀.1 = 0)
    (hwall : ∀ V ∈ B, V ≠ 0 → M.massInner w₀ V.1 = 0 →
      IsWall T {x ∈ M.interiorStates | x.2 ∈ B} (fun x => M.massInner w₀ x.2.1)
        (fun _ => (0, w₀))) : False := by
  obtain ⟨hwv, hw1⟩ := hF1 w₀ hw₀
  obtain ⟨e, he, hrel⟩ := face_exists_symbol hN hwv (face_ne_zero_of_unit hw1)
  obtain ⟨O, hO, hOne, hexp⟩ := exists_exposed M hν hH hN e he
  obtain ⟨ω, hωO, hωF⟩ := face_exists_normal hν hF hF1 hwv hw1 e hrel hO hOne
  obtain ⟨q, m, honly, hqω, -⟩ := hexp ω hωO
  set c : M.Contact := ⟨e, m, he⟩ with hc
  have hr : (0 : ℝ) < 2 * M.radius := by linarith [M.radius_pos]
  have hout : ∀ U, c.out q U = e.refl ω U := by
    intro U
    change e.refl ((2 * M.radius)⁻¹ • c.rel q) U = _
    rw [hqω, smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  -- a velocity of the facet that is reflected off all hyperplanes
  obtain ⟨V, hVB, hV0', hVF⟩ : ∃ V ∈ B, M.massInner w₀ V.1 = 0 ∧
      ∀ w ∈ F, M.massInner w (e.refl ω V.1) ≠ 0 := by
    set K := LinearMap.ker (faceForm M w₀) with hK
    let f : Conf ι ν → (K →ₗ[ℝ] ℝ) := fun w =>
      M.massForm w ∘ₗ e.refl ω ∘ₗ M.velSpace.subtype ∘ₗ K.subtype
    have hf : ∀ w b, f w b = M.massInner w (e.refl ω b.1.1) := fun w b => massForm_apply _ _
    obtain ⟨V, hV1, hV2⟩ := face_exists_ne_zero (X := K) (S := f '' F) (hF.image f) (by
      rintro _ ⟨w, hwF, rfl⟩ h1
      obtain ⟨b, hb, hb0, hb1⟩ := hωF w hwF
      refine hb1 ?_
      have h2 := LinearMap.congr_fun h1
        ⟨⟨b, hb⟩, LinearMap.mem_ker.2 ((faceForm_apply w₀ ⟨b, hb⟩).trans hb0)⟩
      rw [hf] at h2
      exact h2) (hB.preimage continuous_subtypeVal)
      ⟨⟨V₀, LinearMap.mem_ker.2 ((faceForm_apply w₀ V₀).trans hV0)⟩, hV₀⟩
    refine ⟨V.1, hV1, (faceForm_apply w₀ V.1).symm.trans (LinearMap.mem_ker.1 V.2),
      fun w hwF => ?_⟩
    rw [← hf]
    exact hV2 _ ⟨w, hwF, rfl⟩
  -- it is transverse to the contact
  have htr : inner ℝ (c.rel q) (e.relVel V.1) ≠ 0 := by
    intro h1
    rw [hqω, real_inner_smul_left] at h1
    have h2 : inner ℝ ω (e.relVel V.1) = 0 := (mul_eq_zero.1 h1).resolve_left hr.ne'
    refine hVF w₀ hw₀ ?_
    rw [refl_apply, h2, mul_zero, zero_smul, sub_zero, hV0']
  have hVne : V ≠ 0 := by
    rintro rfl
    exact htr (by simp)
  have hw := hwall V hVB hVne hV0'
  -- the wall is carried through the collision to a locally ergodic state
  have key : ∀ (U : M.velSpace) (W : Set M.LState) (φ : M.LState → ℝ)
      (n : M.LState → Conf ι ν × Conf ι ν), IsWall T W φ n → U ≠ 0 →
      inner ℝ (c.rel q) (e.relVel U.1) < 0 → (∀ p, M.UStrict p → (p, U) ∈ W ∧ φ (p, U) = 0) →
      (∀ w ∈ F, M.massInner w (e.refl ω U.1) ≠ 0) → False := by
    intro U W φ n hwall hU0 hinc hmem hUF
    obtain ⟨s, s', hs, hfol, hend⟩ := face_exists_follows c honly hinc
    obtain ⟨h1, h2⟩ := hmem _ hs
    obtain ⟨W', φ', n', hwall', x', hx', hx0', hxe, -⟩ :=
      hwall.transport hT (by omega) hN h1 h2 hfol
    refine face_not_wall hwall' hx' hx0' (h x' (hwall'.subset hx') fun w hwF => ?_)
    have h3 : x'.2.1 = e.refl ω U.1 := by
      rw [← hout, ← hend]
      exact congrArg Prod.snd hxe
    rw [h3]
    exact hUF w hwF
  rcases lt_or_gt_of_ne htr with h1 | h1
  · exact key V _ _ _ hw hVne h1 (fun p hp => ⟨⟨⟨hp, hVne⟩, hVB⟩, hV0'⟩) hVF
  · refine key (-V) _ _ _ (hw.reverse hT (by omega) hN) (neg_ne_zero.2 hVne) ?_ (fun p hp => ?_)
      (fun w hwF => ?_)
    · change inner ℝ (c.rel q) (e.relVel (-V.1)) < 0
      rw [map_neg, inner_neg_right]; linarith
    · have h2 : rev ((p, -V) : M.LState) = (p, V) := by simp [rev]
      refine ⟨?_, ?_⟩
      · rw [mem_preimage, h2]
        exact ⟨⟨hp, hVne⟩, hVB⟩
      · rw [h2]
        exact hV0'
    · change M.massInner w (e.refl ω (-V.1)) ≠ 0
      rw [map_neg, ← neg_one_smul ℝ, mInner_smul_right]
      exact mul_ne_zero (by norm_num) (hVF w hwF)

/-! ### Labels of velocities -/

/-- Velocities near which the set `A` is null in the cylinder over the interior. -/
def faceLab (A : Set M.LState) : Set M.velSpace :=
  {V | ∃ D, IsOpen D ∧ V ∈ D ∧
    (Measure.addHaar : Measure M.LState) ({x ∈ M.interiorStates | x.2 ∈ D} ∩ A) = 0}

theorem face_isOpen_lab (A : Set M.LState) : IsOpen (faceLab A) := by
  rw [isOpen_iff_forall_mem_open]
  rintro V ⟨D, hD, hV, h⟩
  exact ⟨D, fun V' hV' => ⟨D, hD, hV', h⟩, hD, hV⟩

theorem face_lab_disjoint (hconn : IsConnected (interior M.uconfSpace)) {w₀ : Conf ι ν}
    (hw₀ : w₀ ∈ M.velSpace) (h0 : w₀ ≠ 0) {A : Set M.LState} {V : M.velSpace}
    (h : V ∈ faceLab A) (h' : V ∈ faceLab Aᶜ) : False := by
  obtain ⟨D, hD, hV, h1⟩ := h
  obtain ⟨D', hD', hV', h1'⟩ := h'
  obtain ⟨q, hq⟩ := face_exists_uStrict hconn
  obtain ⟨V', hV'D, hV'0⟩ := face_exists_ne_zero (X := M.velSpace) (S := {faceForm M w₀})
    (finite_singleton _) (by rintro _ rfl; exact faceForm_ne_zero hw₀ h0) (hD.inter hD')
    ⟨V, hV, hV'⟩
  have hne : V' ≠ 0 := by
    rintro rfl
    exact hV'0 _ rfl (map_zero _)
  refine (face_isOpen_cyl (hD.inter hD')).measure_ne_zero (Measure.addHaar : Measure M.LState)
    ⟨(q, V'), ⟨hq, hne⟩, hV'D⟩ ?_
  refine measure_mono_null (fun y hy => ?_) (measure_union_null h1 h1')
  by_cases hB : y ∈ A
  · exact Or.inl ⟨⟨hy.1, hy.2.1⟩, hB⟩
  · exact Or.inr ⟨⟨hy.1, hy.2.2⟩, hB⟩

/-- The velocities off the hyperplanes with the given normals form an open set. -/
theorem face_isOpen_off {F : Set (Conf ι ν)} (hF : F.Finite) :
    IsOpen {V : M.velSpace | ∀ w ∈ F, M.massInner w V.1 ≠ 0} := by
  have h1 : {V : M.velSpace | ∀ w ∈ F, M.massInner w V.1 ≠ 0} =
      ⋂ w ∈ F, {V : M.velSpace | M.massInner w V.1 ≠ 0} := by
    ext V; simp
  rw [h1]
  exact hF.isOpen_biInter fun w _ => isOpen_ne_fun (face_continuous w) continuous_const

section Labels

variable (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH)
  {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) {F : Set (Conf ι ν)} (hF : F.Finite)
  (hFne : F.Nonempty) (hF1 : ∀ w ∈ F, w ∈ M.velSpace ∧ M.massInner w w = 1)
  (h : ∀ x ∈ M.interiorStates, (∀ w ∈ F, M.massInner w x.2.1 ≠ 0) → LocallyErgodic T x)
  {E : Set M.UPhase} (hE : IsInvariant T E)

include hN hH hF hFne h hE

/-- A velocity off the hyperplanes has a label. -/
theorem face_lab_off {V : M.velSpace} (hV : ∀ w ∈ F, M.massInner w V.1 ≠ 0) :
    V ∈ faceLab (M.toPhase ⁻¹' E) ∪ faceLab (M.toPhase ⁻¹' E)ᶜ := by
  obtain ⟨ρ, hρ, h1⟩ := Metric.isOpen_iff.1 (face_isOpen_off hF) V hV
  obtain ⟨w, hw⟩ := hFne
  rcases face_oneComponent (T := T) (face_isConnected_interior hN hH)
    (convex_ball V ρ).isPreconnected
    (fun h2 => h1 h2 w hw (by simp)) (fun x hx hx2 => h x hx (h1 hx2)) E hE with h2 | h2
  · exact Or.inl ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hρ, h2⟩
  · exact Or.inr ⟨_, Metric.isOpen_ball, Metric.mem_ball_self hρ, by rwa [← sdiff_eq]⟩

include hν hT hF1

/-- A velocity on only one of the hyperplanes has a label. -/
theorem face_lab_facet {V₀ : M.velSpace} {w₀ : Conf ι ν} (hw₀ : w₀ ∈ F)
    (hV0 : M.massInner w₀ V₀.1 = 0)
    (honly : ∀ w ∈ F, M.massInner w V₀.1 = 0 → w = w₀ ∨ w = -w₀) :
    V₀ ∈ faceLab (M.toPhase ⁻¹' E) ∪ faceLab (M.toPhase ⁻¹' E)ᶜ := by
  obtain ⟨hwv, hw1⟩ := hF1 w₀ hw₀
  have hw0 := face_ne_zero_of_unit hw1
  have hconn := face_isConnected_interior hN hH
  obtain ⟨ρ, hρ, h1⟩ := Metric.isOpen_iff.1
    (face_isOpen_off (M := M) (hF.subset (sep_subset F fun w => M.massInner w V₀.1 ≠ 0))) V₀
    fun w hw => hw.2
  set B := Metric.ball V₀ ρ with hB
  have hBo : IsOpen B := Metric.isOpen_ball
  have hV₀ : V₀ ∈ B := Metric.mem_ball_self hρ
  have hoff : ∀ V ∈ B, M.massInner w₀ V.1 ≠ 0 → ∀ w ∈ F, M.massInner w V.1 ≠ 0 := by
    intro V hV h2 w hw
    by_cases h3 : M.massInner w V₀.1 = 0
    · rcases honly w hw h3 with rfl | rfl
      · exact h2
      · rw [← neg_one_smul ℝ, mInner_smul_left]
        exact mul_ne_zero (by norm_num) h2
    · exact h1 hV w ⟨hw, h3⟩
  have hlin : IsLinearMap ℝ fun V : M.velSpace => M.massInner w₀ V.1 := by
    simpa only [← faceForm_apply] using (faceForm M w₀).isLinear
  have hpos : OneComponent T {x ∈ M.interiorStates | x.2 ∈ B ∩ {V | 0 < M.massInner w₀ V.1}} :=
    face_oneComponent hconn
      ((convex_ball V₀ ρ).inter (convex_halfSpace_gt hlin 0)).isPreconnected
      (fun h2 => by simpa using h2.2)
      fun x hx hx2 => h x hx (hoff _ hx2.1 (ne_of_gt hx2.2))
  have hneg : OneComponent T {x ∈ M.interiorStates | x.2 ∈ B ∩ {V | M.massInner w₀ V.1 < 0}} :=
    face_oneComponent hconn
      ((convex_ball V₀ ρ).inter (convex_halfSpace_lt hlin 0)).isPreconnected
      (fun h2 => by simpa using h2.2)
      fun x hx hx2 => h x hx (hoff _ hx2.1 (ne_of_lt hx2.2))
  have hglue : ∀ A : Set M.LState,
      (Measure.addHaar : Measure M.LState)
        ({x ∈ M.interiorStates | x.2 ∈ B ∩ {V | 0 < M.massInner w₀ V.1}} ∩ A) = 0 →
      (Measure.addHaar : Measure M.LState)
        ({x ∈ M.interiorStates | x.2 ∈ B ∩ {V | M.massInner w₀ V.1 < 0}} ∩ A) = 0 →
      V₀ ∈ faceLab A := by
    intro A h2 h3
    refine ⟨B, hBo, hV₀, measure_mono_null (fun x hx => ?_)
      (measure_union_null (measure_union_null h2 h3) (face_null_hyperplane hwv hw0))⟩
    rcases lt_trichotomy (M.massInner w₀ x.2.1) 0 with h4 | h4 | h4
    · exact Or.inl (Or.inr ⟨⟨hx.1.1, hx.1.2, h4⟩, hx.2⟩)
    · exact Or.inr h4
    · exact Or.inl (Or.inl ⟨⟨hx.1.1, hx.1.2, h4⟩, hx.2⟩)
  -- a facet between two components is a wall
  have hno : ∀ E' : Set M.UPhase, IsInvariant T E' →
      (Measure.addHaar : Measure M.LState)
        ({x ∈ M.interiorStates | x.2 ∈ B ∩ {V | 0 < M.massInner w₀ V.1}} \ M.toPhase ⁻¹' E') = 0 →
      (Measure.addHaar : Measure M.LState)
        ({x ∈ M.interiorStates | x.2 ∈ B ∩ {V | M.massInner w₀ V.1 < 0}} ∩ M.toPhase ⁻¹' E') = 0 →
      False := by
    intro E' hE' h2 h3
    obtain ⟨q, hq⟩ := face_exists_uStrict hconn
    exact face_cross hν hN hH hT hF hF1 h hw₀ hBo hV₀ hV0 fun V hVB hV hV1 =>
      face_isWall hwv hw0 hBo (x₀ := (q, V)) ⟨hq, hV⟩ hVB hV1 hpos hneg hE' h2 h3
  have hE' : IsInvariant T Eᶜ := ⟨hE.1.compl, fun t => (hE.2 t).compl⟩
  rcases hpos E hE with h2 | h2 <;> rcases hneg E hE with h3 | h3
  · exact Or.inl (hglue _ h2 h3)
  · refine (hno Eᶜ hE' ?_ ?_).elim
    · rwa [preimage_compl, sdiff_compl]
    · rwa [preimage_compl, ← sdiff_eq]
  · exact (hno E hE h2 h3).elim
  · exact Or.inr (hglue _ (by rwa [← sdiff_eq]) (by rwa [← sdiff_eq]))

/-- Two velocities off the hyperplanes have the same label. -/
theorem face_lab_segment {V₁ V₂ : M.velSpace} (hV₁ : ∀ w ∈ F, M.massInner w V₁.1 ≠ 0)
    (h₁ : V₁ ∈ faceLab (M.toPhase ⁻¹' E)) (h₂ : V₂ ∈ faceLab (M.toPhase ⁻¹' E)ᶜ) : False := by
  set A := M.toPhase ⁻¹' E with hA
  have hconn := face_isConnected_interior hN hH
  -- a small change of the second velocity
  let f : Conf ι ν × Conf ι ν → (M.velSpace →ₗ[ℝ] ℝ) := fun p =>
    faceForm M (M.massInner p.2 V₁.1 • p.1 - M.massInner p.1 V₁.1 • p.2)
  obtain ⟨V₃, hV₃, h₃⟩ := face_exists_ne_zero (X := M.velSpace)
    (S := f '' {p ∈ F ×ˢ F | ¬ (p.2 = p.1 ∨ p.2 = -p.1)})
    (((hF.prod hF).subset (sep_subset _ _)).image f) (by
      rintro _ ⟨⟨w, w'⟩, ⟨⟨hw, hw'⟩, hne⟩, rfl⟩
      simp only at hw hw' hne
      obtain ⟨hwv, hw1⟩ := hF1 w hw
      obtain ⟨hwv', hw1'⟩ := hF1 w' hw'
      refine faceForm_ne_zero (M.velSpace.sub_mem (M.velSpace.smul_mem _ hwv)
        (M.velSpace.smul_mem _ hwv')) fun h0 => hne ?_
      simp only at h0
      have ha := hV₁ w' hw'
      have hb := hV₁ w hw
      set a := M.massInner w' V₁.1
      set b := M.massInner w V₁.1
      have h1 : a • w = b • w' := sub_eq_zero.1 h0
      have h2 : a * a = b * b := by
        have h3 := congrArg (fun u => M.massInner u u) h1
        simpa only [mInner_smul_left, mInner_smul_right, hw1, hw1', mul_one] using h3
      rcases mul_self_eq_mul_self_iff.1 h2 with h3 | h3
      · left
        rw [h3] at h1
        exact (smul_right_injective _ hb h1).symm
      · right
        rw [h3, neg_smul, ← smul_neg] at h1
        exact (smul_right_injective _ hb h1).symm)
    (face_isOpen_lab Aᶜ) ⟨V₂, h₂⟩
  obtain ⟨V, -, hVa, hVb⟩ := (convex_segment (𝕜 := ℝ) V₁ V₃).isPreconnected (faceLab A) (faceLab Aᶜ)
    (face_isOpen_lab A) (face_isOpen_lab Aᶜ) (by
      rintro V ⟨a, b, -, -, hab, rfl⟩
      have hval : ∀ w, M.massInner w (a • V₁ + b • V₃).1 =
          a * M.massInner w V₁.1 + b * M.massInner w V₃.1 := by
        intro w
        rw [← mInner_smul_right, ← mInner_smul_right, ← mInner_add_right]
        rfl
      by_cases hoff : ∀ w ∈ F, M.massInner w (a • V₁ + b • V₃).1 ≠ 0
      · exact face_lab_off hN hH hF hFne h hE hoff
      push Not at hoff
      obtain ⟨w₀, hw₀, h0⟩ := hoff
      refine face_lab_facet hν hN hH hT hF hFne hF1 h hE hw₀ h0 fun w hw h1 => ?_
      by_contra hne
      have h2 := h₃ _ ⟨(w₀, w), ⟨⟨hw₀, hw⟩, hne⟩, rfl⟩
      have h3 : f (w₀, w) V₃ = M.massInner w V₁.1 * M.massInner w₀ V₃.1 -
          M.massInner w₀ V₁.1 * M.massInner w V₃.1 := by
        change faceForm M _ V₃ = _
        rw [faceForm_apply, mInner_sub_left, mInner_smul_left, mInner_smul_left]
      rw [h3] at h2
      rw [hval] at h0 h1
      have h4 : b * (M.massInner w V₁.1 * M.massInner w₀ V₃.1 -
          M.massInner w₀ V₁.1 * M.massInner w V₃.1) = 0 := by
        linear_combination M.massInner w V₁.1 * h0 - M.massInner w₀ V₁.1 * h1
      have h5 : b = 0 := (mul_eq_zero.1 h4).resolve_right h2
      have h6 : a = 1 := by linarith
      rw [h5, h6] at h0
      exact hV₁ w₀ hw₀ (by linarith))
    ⟨V₁, left_mem_segment ℝ _ _, h₁⟩ ⟨V₃, right_mem_segment ℝ _ _, hV₃⟩
  obtain ⟨w₀, hw₀⟩ := hFne
  exact face_lab_disjoint hconn (hF1 w₀ hw₀).1 (face_ne_zero_of_unit (hF1 w₀ hw₀).2) hVa hVb

/-- All interior states belong to one component. -/
theorem face_conclusion :
    (Measure.addHaar : Measure M.LState) (M.interiorStates ∩ M.toPhase ⁻¹' E) = 0 ∨
      (Measure.addHaar : Measure M.LState) (M.interiorStates \ M.toPhase ⁻¹' E) = 0 := by
  -- a label of all velocities off the hyperplanes is a label of all interior states
  have hall : ∀ A : Set M.LState,
      (∀ V : M.velSpace, (∀ w ∈ F, M.massInner w V.1 ≠ 0) → V ∈ faceLab A) →
      (Measure.addHaar : Measure M.LState) (M.interiorStates ∩ A) = 0 := by
    intro A hA
    have h1 : (Measure.addHaar : Measure M.LState)
        {x ∈ M.interiorStates ∩ A | ∀ w ∈ F, M.massInner w x.2.1 ≠ 0} = 0 := by
      refine measure_null_of_locally_null _ fun x hx => ?_
      obtain ⟨D, hD, hxD, h2⟩ := hA x.2 hx.2
      refine ⟨_, ?_, h2⟩
      have h3 : {x : M.LState | x.2 ∈ D} ∈ 𝓝 x := (hD.preimage continuous_snd).mem_nhds hxD
      filter_upwards [mem_nhdsWithin_of_mem_nhds h3, self_mem_nhdsWithin] with y hy hy'
      exact ⟨⟨hy'.1.1, hy⟩, hy'.1.2⟩
    have h2 : (Measure.addHaar : Measure M.LState)
        (⋃ w ∈ F, {x : M.LState | M.massInner w x.2.1 = 0}) = 0 :=
      (measure_biUnion_null_iff hF.countable).2 fun w hw =>
        face_null_hyperplane (hF1 w hw).1 (face_ne_zero_of_unit (hF1 w hw).2)
    refine measure_mono_null (fun x hx => ?_) (measure_union_null h1 h2)
    by_cases hoff : ∀ w ∈ F, M.massInner w x.2.1 ≠ 0
    · exact Or.inl ⟨hx, hoff⟩
    · push Not at hoff
      obtain ⟨w, hw, h0⟩ := hoff
      exact Or.inr (mem_iUnion₂.2 ⟨w, hw, h0⟩)
  obtain ⟨V₁, -, hV₁⟩ := face_exists_ne_zero (X := M.velSpace) (S := faceForm M '' F)
    (hF.image _) (by
      rintro _ ⟨w, hw, rfl⟩
      exact faceForm_ne_zero (hF1 w hw).1 (face_ne_zero_of_unit (hF1 w hw).2))
    isOpen_univ univ_nonempty
  have hV₁' : ∀ w ∈ F, M.massInner w V₁.1 ≠ 0 := fun w hw => by
    rw [← faceForm_apply]
    exact hV₁ _ ⟨w, hw, rfl⟩
  rcases face_lab_off hN hH hF hFne h hE hV₁' with h1 | h1
  · exact Or.inl (hall _ fun V hV => (face_lab_off hN hH hF hFne h hE hV).resolve_right
      fun h2 => face_lab_segment hν hN hH hT hF hFne hF1 h hE hV₁' h1 h2)
  · rw [sdiff_eq]
    exact Or.inr (hall _ fun V hV => (face_lab_off hN hH hF hFne h hE hV).resolve_left
      fun h2 => face_lab_segment hν hN hH hT hF hFne hF1 h hE hV h2 h1)

end Labels

/-! ### The theorem -/

/-- A proper subspace of `𝒵` has a unit normal. -/
theorem face_exists_unit {H : Submodule ℝ (Conf ι ν)} (hH : H < M.velSpace) :
    ∃ w ∈ M.velSpace, M.massInner w w = 1 ∧ ∀ b ∈ H, M.massInner w b = 0 := by
  obtain ⟨v, hv, hvH⟩ := exists_mem_notMem_of_lt hH
  obtain ⟨b, hb, h1⟩ := exists_decomp M H v
  have hne : v - b ≠ 0 := fun h => hvH (sub_eq_zero.1 h ▸ hb)
  have hpos := mInner_self_pos (M := M) hne
  set t := M.massInner (v - b) (v - b) with ht
  have hs : √t * √t = t := Real.mul_self_sqrt hpos.le
  have hs0 : √t ≠ 0 := (Real.sqrt_pos.2 hpos).ne'
  refine ⟨(√t)⁻¹ • (v - b), M.velSpace.smul_mem _ (M.velSpace.sub_mem hv (hH.le hb)), ?_,
    fun x hx => ?_⟩
  · rw [mInner_smul_left, mInner_smul_right, ← ht]
    nth_rewrite 3 [← hs]
    field_simp
  · rw [mInner_smul_left, h1 x hx, mul_zero]

/-- Finitely many proper subspaces of `𝒵` lie in the hyperplanes of finitely many unit normals. -/
theorem face_exists_normals (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    {P : Set (Submodule ℝ (Conf ι ν))} (hP : P.Finite) (hP' : ∀ H ∈ P, H < M.velSpace) :
    ∃ F : Set (Conf ι ν), F.Finite ∧ F.Nonempty ∧
      (∀ w ∈ F, w ∈ M.velSpace ∧ M.massInner w w = 1) ∧
      ∀ V : Conf ι ν, (∀ w ∈ F, M.massInner w V ≠ 0) → ∀ H ∈ P, V ∉ H := by
  have hbot : ⊥ < M.velSpace := by
    obtain ⟨a, b, hab⟩ := Fintype.one_lt_card_iff.1 (by omega : 1 < Fintype.card ι)
    let e : M.Symbol := ⟨a, b, fun _ => 1, hab, fun _ _ => rfl⟩
    refine bot_lt_iff_ne_bot.2 fun h0 => ?_
    have h1 := gen_mem_velSpace e ⟨0, by omega⟩
    rw [h0, Submodule.mem_bot] at h1
    exact gen_ne_zero e _ h1
  have h1 : ∀ H ∈ insert ⊥ P, ∃ w ∈ M.velSpace, M.massInner w w = 1 ∧
      ∀ b ∈ H, M.massInner w b = 0 := by
    rintro H (rfl | hH)
    · exact face_exists_unit hbot
    · exact face_exists_unit (hP' H hH)
  choose! g hg1 hg2 hg3 using h1
  refine ⟨g '' insert ⊥ P, (hP.insert _).image g, ⟨g ⊥, ⊥, mem_insert _ _, rfl⟩, ?_, ?_⟩
  · rintro _ ⟨H, hH, rfl⟩
    exact ⟨hg1 H hH, hg2 H hH⟩
  · intro V hV H hH hVH
    exact hV _ ⟨H, mem_insert_of_mem _ hH, rfl⟩ (hg3 H (mem_insert_of_mem _ hH) V hVH)

/-- Crossing the facets of the velocity chambers at exposed cylinders. -/
theorem oneComponent_of_chambers (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hH : M.HypothesisH)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T)
    {P : Set (Submodule ℝ (Conf ι ν))} (hP : P.Finite) (hP' : ∀ H ∈ P, H < M.velSpace)
    (h : ∀ x ∈ M.interiorStates, (∀ H ∈ P, x.2.1 ∉ H) → LocallyErgodic T x) :
    OneComponent T M.interiorStates := by
  obtain ⟨F, hF, hFne, hF1, hFP⟩ := face_exists_normals hν hN hP hP'
  intro E hE
  exact face_conclusion hν hN hH hT hF hFne hF1 (fun x hx hx2 => h x hx (hFP _ hx2)) hE

end Face

alias oneComponent_of_chambers := Face.oneComponent_of_chambers

end Model

end HardBallsBox
