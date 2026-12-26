-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.GenericWindows
public import HardBallsBox.Proofs.ModeData
public import HardBallsBox.Proofs.LeafDataPrefix
public import HardBallsBox.Proofs.AngleRank
public import HardBallsBox.Proofs.LeafSlices
public import HardBallsBox.Proofs.NonSeparating
public import HardBallsBox.Proofs.FinalBase
public import HardBallsBox.Proofs.ModeBase
public import HardBallsBox.Proofs.RankFamily
public import HardBallsBox.Proofs.CutVolume
public import HardBallsBox.Proofs.InsufficientTube
public import HardBallsBox.Proofs.PrefixBalanced

/-!
# The states with two exact tails do not separate locally

Let `z` be a state on an orbit with generic ranks, with a tail of the type `m₁` in the future and a tail of
the type `m₂` in the past. Near `z` the flat vectors of the future are the neutral vectors of a word
in the future, and the vectors that are carried back in time to flat vectors of the past are the
neutral vectors of a long word in the past. The vectors with both properties correspond to the neutral
vectors of the joint word that starts at the end of the word in the future and runs back in time. All
these dimensions are locally constant by genericity, so the two flat spaces meet at an angle bounded
from below, and the slices in the directions of the positions are trivial. This holds at `z` and also
at the end of the word in the future, and the closed set of the states with both tails is carried by
the flow from one state to the other. So it does not separate.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology Module
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Lons

open Rfam

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

/-! ### Words of nearby states -/

/-- Two words from one state: the longer one continues after the shorter one, with its own contacts. -/
theorem lons_rest (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s s' : ℝ)
    (l' : List (M.Contact × ℝ)), Follows q V s l → Follows q V s' l' →
    totalTime s l < totalTime s' l' →
    ∃ (r : ℝ) (k : List (M.Contact × ℝ)),
      Follows (endState q V s l).1 (endState q V s l).2 r k ∧
      totalTime r k = totalTime s' l' - totalTime s l ∧ ∀ a ∈ k, a ∈ l' := by
  have hno : ∀ {c : M.Contact} {x : Conf ι ν}, c.Only x → ¬ M.UStrict x := fun h h' =>
    (h' _).ne' h.1
  induction l with
  | nil =>
    intro q V s s' l' hF hF' hlt
    obtain ⟨hs, h1⟩ := hF
    simp only [endState]
    cases l' with
    | nil =>
      obtain ⟨hs', h1'⟩ := hF'
      have hss : s < s' := by simpa [totalTime] using hlt
      refine ⟨s' - s, [], ⟨sub_pos.2 hss, fun u hu => ?_⟩, by simp [totalTime], fun a ha => ha⟩
      have h2 := h1' (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
      rwa [show q + (s + u) • V = q + s • V + u • V by module] at h2
    | cons b l' =>
      obtain ⟨hs', h1', h2, h3, h4⟩ := hF'
      have hss : s < s' := by
        by_contra h
        exact hno h2 (h1 s' ⟨hs', not_lt.1 h⟩)
      have key : q + s • V + (s' - s) • V = q + s' • V := by module
      refine ⟨s' - s, b :: l', ⟨sub_pos.2 hss, fun u hu => ?_, ?_, ?_, ?_⟩, ?_, fun a ha => ha⟩
      · have h2 := h1' (s + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        rwa [show q + (s + u) • V = q + s • V + u • V by module] at h2
      · rwa [key]
      · rwa [key]
      · rwa [key]
      · rw [totalTime_cons, totalTime_cons, stab_totalTime_nil]; ring
  | cons a l ih =>
    intro q V s s' l' hF hF' hlt
    obtain ⟨hs, h1, h2, h3, h4⟩ := hF
    cases l' with
    | nil =>
      exfalso
      obtain ⟨hs', h1'⟩ := hF'
      have h5 := h4.totalTime_pos
      rw [totalTime_cons] at hlt
      have h6 : s + totalTime a.2 l < s' := by simpa [totalTime] using hlt
      exact hno h2 (h1' s ⟨hs, by linarith⟩)
    | cons b l' =>
      obtain ⟨hs', h1', h2', h3', h4'⟩ := hF'
      have hss : s = s' := by
        rcases lt_trichotomy s s' with h | h | h
        · exact absurd (h1' s ⟨hs, h⟩) (hno h2)
        · exact h
        · exact absurd (h1 s' ⟨hs', h⟩) (hno h2')
      subst hss
      obtain ⟨c, x⟩ := a
      obtain ⟨c', x'⟩ := b
      have hcc : c = c' := by
        by_contra h
        exact (h2'.2 c h).ne' h2.1
      subst hcc
      rw [totalTime_cons, totalTime_cons] at hlt
      obtain ⟨r, k, h5, h6, h7⟩ := ih _ _ _ _ _ h4 h4' (by simpa using hlt)
      refine ⟨r, k, h5, ?_, fun a ha => List.mem_cons_of_mem _ (h7 a ha)⟩
      rw [h6, totalTime_cons, totalTime_cons]
      simp only
      ring

/-- The states near `x₀` follow the same contacts for the same time, and all such words end near the end of
the word of `x₀`. -/
theorem lons_near {x₀ : Conf ι ν × Conf ι ν} (h0 : M.UStrict x₀.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x₀.1 x₀.2 s l) {U : Set (Conf ι ν × Conf ι ν)}
    (hU : U ∈ 𝓝 (endState x₀.1 x₀.2 s l)) :
    ∀ᶠ x in 𝓝 x₀, M.UStrict x.1 ∧ (∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' ∧
      l'.map Prod.fst = l.map Prod.fst ∧ totalTime s' l' = totalTime s l) ∧
      ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' →
        totalTime s' l' = totalTime s l →
          endState x.1 x.2 s' l' ∈ U ∧ l'.map Prod.fst = l.map Prod.fst := by
  obtain ⟨F, hF1, hF2, hF3⟩ := follows_persist_strict hF h0
  have hc : Tendsto F (𝓝 x₀) (𝓝 (endState x₀.1 x₀.2 s l)) := by
    have h := hF1.continuousAt.tendsto
    rwa [hF2] at h
  filter_upwards [hF3, hc hU] with x hx hxU
  obtain ⟨h1, s₁, l₁, h2, h3, h4, h5⟩ := hx
  refine ⟨h1, ⟨s₁, l₁, h3, h2, h4⟩, fun s' l' hF' hT' => ?_⟩
  obtain ⟨rfl, rfl⟩ := Follows.stab_unique l₁ _ _ _ _ _ h3 hF' (h4.trans hT'.symm)
  exact ⟨by rw [h5]; exact hxU, h2⟩

theorem lons_neg_continuous : Continuous fun x : Conf ι ν × Conf ι ν => (x.1, -x.2) := by fun_prop

/-- The words of the states near `x₀`, run back in time, have the contacts of the reversed word of `x₀`. -/
theorem lons_reverse_near {x₀ : Conf ι ν × Conf ι ν} (h0 : M.UStrict x₀.1) {s sr : ℝ}
    {l lr : List (M.Contact × ℝ)} (hF : Follows x₀.1 x₀.2 s l)
    (hr : Follows (endState x₀.1 x₀.2 s l).1 (-(endState x₀.1 x₀.2 s l).2) sr lr)
    (hT : totalTime sr lr = totalTime s l) {U : Set (Conf ι ν × Conf ι ν)}
    (hU : U ∈ 𝓝 ((endState x₀.1 x₀.2 s l).1, -(endState x₀.1 x₀.2 s l).2)) :
    ∀ᶠ x in 𝓝 x₀, M.UStrict x.1 ∧ (∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' ∧
      l'.map Prod.fst = l.map Prod.fst ∧ totalTime s' l' = totalTime s l) ∧
      ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' →
        totalTime s' l' = totalTime s l →
          ((endState x.1 x.2 s' l').1, -(endState x.1 x.2 s' l').2) ∈ U ∧
          l'.map Prod.fst = l.map Prod.fst ∧ ∃ (s₁ : ℝ) (l₁ : List (M.Contact × ℝ)),
            Follows (endState x.1 x.2 s' l').1 (-(endState x.1 x.2 s' l').2) s₁ l₁ ∧
            l₁.map Prod.fst = lr.map Prod.fst ∧ totalTime s₁ l₁ = totalTime s l ∧
            endState (endState x.1 x.2 s' l').1 (-(endState x.1 x.2 s' l').2) s₁ l₁ = (x.1, -x.2) ∧
            wordOf (endState x.1 x.2 s' l').1 (-(endState x.1 x.2 s' l').2) s₁ l₁ =
              (wordOf x.1 x.2 s' l').reverse := by
  have hP := Follows.stab_strict_end l _ _ _ hF
  have h1 := lons_near (x₀ := ((endState x₀.1 x₀.2 s l).1, -(endState x₀.1 x₀.2 s l).2)) hP hr
    (U := univ) univ_mem
  have h2 : (fun x : Conf ι ν × Conf ι ν => (x.1, -x.2)) ⁻¹'
      (U ∩ {y | ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' →
        totalTime s' l' = totalTime s l → l'.map Prod.fst = lr.map Prod.fst}) ∈
      𝓝 (endState x₀.1 x₀.2 s l) := by
    refine lons_neg_continuous.continuousAt.preimage_mem_nhds (inter_mem hU ?_)
    filter_upwards [h1] with y hy s' l' hy1 hy2
    exact (hy.2.2 s' l' hy1 (hy2.trans hT.symm)).2
  filter_upwards [lons_near h0 hF h2] with x hx
  refine ⟨hx.1, hx.2.1, fun s' l' hF' hT' => ?_⟩
  obtain ⟨⟨h3, h4⟩, h5⟩ := hx.2.2 s' l' hF' hT'
  obtain ⟨s₁, l₁, g1, g2, g3, g4⟩ := follows_reverse l' x.1 x.2 s' hx.1 hF'
  exact ⟨h3, h5, s₁, l₁, g1, h4 s₁ l₁ g1 (g2.trans hT'), g2.trans hT', g3, g4⟩

/-! ### Neutral vectors with an arbitrary common part -/

/-- A common translation is carried along a word without a change. -/
theorem lons_tangent_common {k : Conf ι ν} (hk : ∀ e : M.Symbol, e.relVel k = 0)
    (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    tangentMap q V s l (k, 0) = (k, 0) := by
  induction l with
  | nil => intro q V s; rw [tangentMap_nil, freeMap_apply, smul_zero, add_zero]
  | cons a l ih =>
    intro q V s
    have h1 : a.1.out (q + s • V) k = k := by
      rw [Contact.out, refl_apply, hk, inner_zero_right, mul_zero, zero_smul, sub_zero]
    have h2 : a.1.kick (q + s • V) V k = 0 := by
      refine kick_eq_zero _ _ _ _ ?_
      rw [Contact.contactVar_apply, Contact.hitVar_apply, hk, inner_zero_right, mul_zero, zero_smul,
        add_zero]
    rw [tangentMap_cons_zero, h1, h2]
    exact ih _ _ _

section Common

variable [Nonempty ι]

variable (M) in
/-- The removal of the common part as a linear map. -/
@[expose] noncomputable def lonsInt : Conf ι ν →ₗ[ℝ] Conf ι ν where
  toFun := M.internalFun
  map_add' := Cuts.cut_internalFun_add
  map_smul' := Cuts.cut_internalFun_smul

theorem lonsInt_apply (w : Conf ι ν) : lonsInt M w = M.internalFun w := rfl

theorem lonsInt_mem (w : Conf ι ν) : lonsInt M w ∈ M.velSpace := (M.internal w).2

theorem lonsInt_of_mem {w : Conf ι ν} (hw : w ∈ M.velSpace) : lonsInt M w = w :=
  Cuts.cut_internalFun_of_mem hw

/-- The dimension of the space of the vectors whose part without the common translations lies in `K`. -/
theorem lons_finrank_comap {K : Submodule ℝ (Conf ι ν)} (hK : K ≤ M.velSpace) :
    finrank ℝ (K.comap (lonsInt M)) = finrank ℝ K + finrank ℝ (LinearMap.ker (lonsInt M)) := by
  have h1 : K.comap (lonsInt M) = K ⊔ LinearMap.ker (lonsInt M) := by
    ext w
    constructor
    · intro hw
      refine Submodule.mem_sup.2 ⟨lonsInt M w, hw, w - lonsInt M w, ?_, by abel⟩
      rw [LinearMap.mem_ker, map_sub, lonsInt_of_mem (lonsInt_mem w), sub_self]
    · intro hw
      obtain ⟨u, hu, k, hk, rfl⟩ := Submodule.mem_sup.1 hw
      rw [Submodule.mem_comap, map_add, LinearMap.mem_ker.1 hk, add_zero, lonsInt_of_mem (hK hu)]
      exact hu
  have h2 : K ⊓ LinearMap.ker (lonsInt M) = ⊥ := by
    refine (Submodule.eq_bot_iff _).2 fun w hw => ?_
    rw [← lonsInt_of_mem (hK hw.1)]
    exact LinearMap.mem_ker.1 hw.2
  have h3 := Submodule.finrank_sup_add_finrank_inf_eq K (LinearMap.ker (lonsInt M))
  rw [h2, finrank_bot, add_zero] at h3
  rw [h1, h3]

/-- The membership in the space of the vectors that arrive in flat vectors, by the word of the state. -/
theorem lons_mem_prefixSpace {N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)}
    {x : Conf ι ν × Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l)
    {cs : List M.Contact} (hl : l.map Prod.fst = cs) {T : ℝ} (hT : totalTime s l = T)
    (w : Conf ι ν) : w ∈ prefixSpace cs T N x ↔
      (tangentMap x.1 x.2 s l (w, 0)).1 ∈ N (endState x.1 x.2 s l) ∧
        (tangentMap x.1 x.2 s l (w, 0)).2 = 0 := by
  have h : ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows x.1 x.2 s l ∧ l.map Prod.fst = cs ∧
      totalTime s l = T := ⟨s, l, hF, hl, hT⟩
  have h1 := h.choose_spec.choose_spec
  obtain ⟨h2, h3⟩ := Follows.stab_unique l _ _ _ _ _ hF h1.1 (hT.trans h1.2.2.symm)
  rw [prefixSpace, dite_eq_left h, ← h3, ← h2]
  rfl

/-- When the flat vectors of the final state are the neutral vectors of a word, then the vectors that
arrive in them are the neutral vectors of the joint word. -/
theorem lons_prefix_iff {N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)}
    {x : Conf ι ν × Conf ι ν} {s : ℝ} {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l)
    {cs : List M.Contact} (hl : l.map Prod.fst = cs) {T : ℝ} (hT : totalTime s l = T) {W : M.Word}
    (hN : ∀ w, M.internalFun w ∈ Word.neutral W (endState x.1 x.2 s l).2 ↔
      w ∈ N (endState x.1 x.2 s l)) (w : Conf ι ν) :
    w ∈ prefixSpace cs T N x ↔
      M.internalFun w ∈ Word.neutral (wordOf x.1 x.2 s l ++ W) x.2 := by
  rw [lons_mem_prefixSpace hF hl hT, Pref.pref_neutral_append]
  set p := M.internalFun w with hp
  have hpZ : p ∈ M.velSpace := lonsInt_mem w
  have hk : ∀ e : M.Symbol, e.relVel (w - p) = 0 := fun e => by
    rw [map_sub, hp, Cuts.cut_relVel_internalFun, sub_self]
  have h1 : tangentMap x.1 x.2 s l (w, 0) = tangentMap x.1 x.2 s l (p, 0) + (w - p, 0) := by
    rw [← lons_tangent_common hk l x.1 x.2 s, ← map_add]
    congr 1
    ext1
    · simp
    · simp
  have h2 : ∀ u ∈ M.velSpace, M.internalFun (u + (w - p)) = u := fun u hu => by
    rw [← lonsInt_apply, map_add, map_sub, lonsInt_of_mem hu, lonsInt_of_mem hpZ, lonsInt_apply, ← hp,
      sub_self, add_zero]
  have h3 : p ∈ Word.neutral (wordOf x.1 x.2 s l) x.2 →
      ((tangentMap x.1 x.2 s l (w, 0)).1 ∈ N (endState x.1 x.2 s l) ↔
        Word.map (wordOf x.1 x.2 s l) p ∈ Word.neutral W (Word.map (wordOf x.1 x.2 s l) x.2)) := by
    intro h
    rw [h1, tangentMap_neutral l _ _ _ hF p h, ← hN, ← endState_snd]
    simp only [Prod.mk_add_mk]
    rw [h2 _ (Word.map_mem_velSpace _ hpZ)]
  constructor
  · rintro ⟨h4, h5⟩
    have h6 : p ∈ Word.neutral (wordOf x.1 x.2 s l) x.2 := by
      refine neutral_of_tangentMap l _ _ _ hF p hpZ ?_
      rw [h1] at h5
      simpa using h5
    exact ⟨h6, (h3 h6).1 h4⟩
  · rintro ⟨h4, h5⟩
    refine ⟨(h3 h4).2 h5, ?_⟩
    rw [h1, tangentMap_neutral l _ _ _ hF p h4]
    simp

end Common

/-! ### Locally constant dimensions -/

/-- Near a state with generic ranks the neutral spaces of a word have a constant dimension. -/
theorem lons_rank {x₀ : Conf ι ν × Conf ι ν} (h0 : M.UStrict x₀.1) (hg : M.GenericRanks x₀) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x₀.1 x₀.2 s l) :
    ∀ᶠ x in 𝓝 x₀, ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows x.1 x.2 s' l' →
      l'.map Prod.fst = l.map Prod.fst →
        finrank ℝ (Word.neutral (wordOf x.1 x.2 s' l') x.2) =
          finrank ℝ (Word.neutral (wordOf x₀.1 x₀.2 s l) x₀.2) := by
  have hl : l.map Prod.fst = List.ofFn (l.map Prod.fst).get := (List.ofFn_get _).symm
  have hw : FollowsWord (l.map Prod.fst).get x₀ := ⟨h0, s, l, hF, hl⟩
  filter_upwards [hg _ _ hw, Tb74.itub_neutralDim_le _ hw] with x h1 h2 s' l' hF' hl'
  rw [← neutralDim_eq hw hF hl, ← neutralDim_eq h2.1 hF' (hl'.trans hl)]
  exact le_antisymm h2.2 h1

/-- The vectors that are neutral for a word and, run back from its beginning, for another word, correspond
to the neutral vectors of the joint word that starts at the end of the first one. -/
theorem lons_finrank_inf {w W : M.Word} (hw : Word.IsUnit w) (V : Conf ι ν) :
    finrank ℝ (Word.neutral w V ⊓ Word.neutral W (-V) : Submodule ℝ (Conf ι ν)) =
      finrank ℝ (Word.neutral (w.reverse ++ W) (-(Word.map w V))) := by
  have hinj : Function.Injective (Word.map w) := fun u u' h => by
    rw [← map_reverse w hw u, h, map_reverse w hw u']
  have h1 : Word.neutral (w.reverse ++ W) (-(Word.map w V)) =
      (Word.neutral w V ⊓ Word.neutral W (-V) : Submodule ℝ (Conf ι ν)).map (Word.map w) := by
    ext u
    have hu : Word.map w (Word.map w.reverse u) = u := by
      have h := map_reverse w.reverse (isUnit_reverse hw) u
      rwa [List.reverse_reverse] at h
    have h2 : ∀ u', Word.map w u' ∈ Word.neutral (w.reverse ++ W) (-(Word.map w V)) ↔
        u' ∈ Word.neutral w V ∧ u' ∈ Word.neutral W (-V) := fun u' => by
      rw [Pref.pref_neutral_append, mem_neutral_reverse w hw, map_neg, map_reverse w hw,
        map_reverse w hw]
    constructor
    · intro h
      refine ⟨Word.map w.reverse u, ?_, hu⟩
      rw [← hu] at h
      exact (h2 _).1 h
    · rintro ⟨u', hu', rfl⟩
      exact (h2 _).2 hu'
  rw [h1]
  exact (Submodule.equivMapOfInjective _ hinj _).finrank_eq

/-! ### The closed set of a tail along the flow -/

theorem lons_symbols {l l' : List (M.Contact × ℝ)} (h : l'.map Prod.fst = l.map Prod.fst)
    {P : Set M.Symbol} (hP : ∀ a ∈ l, a.1.e ∈ P) : ∀ a ∈ l', a.1.e ∈ P := by
  intro a ha
  have h1 : a.1 ∈ l.map Prod.fst := h ▸ List.mem_map_of_mem ha
  obtain ⟨b, hb, hba⟩ := List.mem_map.1 h1
  rw [← hba]
  exact hP b hb

/-- The closed set of the states with a tail in `P` is invariant along words with contacts in `P`. -/
theorem lons_tailClosure_iff {P : Set M.Symbol} {x : Conf ι ν × Conf ι ν} (h0 : M.UStrict x.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows x.1 x.2 s l) (hP : ∀ a ∈ l, a.1.e ∈ P) :
    x ∈ M.tailClosure P ↔ endState x.1 x.2 s l ∈ M.tailClosure P := by
  constructor
  · intro h j
    obtain ⟨j', hj'⟩ := exists_nat_gt ((j : ℝ) + totalTime s l)
    rw [mem_closure_iff_nhds]
    intro U hU
    obtain ⟨x', ⟨-, s₁, l₁, g1, g2, g3⟩, -, ⟨s', l', k2, -, k4⟩, k5⟩ :=
      ((mem_closure_iff_frequently.1 (h j')).and_eventually (lons_near h0 hF hU)).exists
    have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    obtain ⟨r, k, e1, e2, e3⟩ := lons_rest l' _ _ _ _ _ k2 g1 (by rw [k4]; linarith)
    exact ⟨endState x'.1 x'.2 s' l', (k5 s' l' k2 k4).1, Follows.stab_strict_end l' _ _ _ k2, r, k,
      e1, by rw [e2, k4]; linarith, fun a ha => g3 a (e3 a ha)⟩
  · intro h j
    rw [mem_closure_iff_nhds]
    intro U hU
    have h1 := lons_near h0 hF (U := univ) univ_mem
    obtain ⟨z, ⟨-, s₂, l₂, g1, g2, g3⟩, Y, ⟨hYU, hY⟩, hY0, s', l', e1, e2, e3⟩ :=
      ((mem_closure_iff_frequently.1 (h j)).and_eventually
        (Tb74.itub_back h0 hF (inter_mem hU h1))).exists
    rw [← e3] at g1
    obtain ⟨r, k, f1, f2, f3, -, -⟩ := follows_append l' _ _ _ _ _ e1 g1
    refine ⟨Y, hYU, hY0, r, k, f1, ?_, fun a ha => ?_⟩
    · rw [f2]
      linarith [e1.totalTime_pos]
    · have h2 : a.1 ∈ l'.map Prod.fst ++ l₂.map Prod.fst := f3 ▸ List.mem_map_of_mem ha
      rcases List.mem_append.1 h2 with h3 | h3
      · obtain ⟨b, hb, hba⟩ := List.mem_map.1 h3
        rw [← hba]
        exact lons_symbols (hY.2.2 s' l' e1 e2).2 hP b hb
      · obtain ⟨b, hb, hba⟩ := List.mem_map.1 h3
        rw [← hba]
        exact g3 b hb

/-- The set of the states with both tails is carried along a word to the same set for the longer word in
the past. -/
theorem lons_set_iff {x₀ : Conf ι ν × Conf ι ν} (h0 : M.UStrict x₀.1) {s sr : ℝ}
    {l lr : List (M.Contact × ℝ)} (hF : Follows x₀.1 x₀.2 s l)
    (hr : Follows (endState x₀.1 x₀.2 s l).1 (-(endState x₀.1 x₀.2 s l).2) sr lr)
    (hT : totalTime sr lr = totalTime s l) {P : Set M.Symbol} (hP : ∀ a ∈ l, a.1.e ∈ P)
    {S₂ : Set (Conf ι ν × Conf ι ν)} {cs : List M.Contact} {T : ℝ} {y₀ : Conf ι ν × Conf ι ν}
    (hw : AlongWord cs T (x₀.1, -x₀.2) y₀) :
    ∀ᶠ x in 𝓝 x₀, ∀ y, AlongWord (l.map Prod.fst) (totalTime s l) x y →
      ((y ∈ M.tailClosure P ∧
          (y.1, -y.2) ∈ prefixSet (lr.map Prod.fst ++ cs) (totalTime s l + T) S₂) ↔
        (x ∈ M.tailClosure P ∧ (x.1, -x.2) ∈ prefixSet cs T S₂)) := by
  obtain ⟨s₃, l₃, k1, k2, k3, -⟩ := hw
  have h1 := lons_near (x₀ := (x₀.1, -x₀.2)) h0 k1 (U := univ) univ_mem
  filter_upwards [lons_reverse_near h0 hF hr hT (U := univ) univ_mem,
    (lons_neg_continuous.tendsto x₀).eventually h1] with x hx hx3
  rintro y ⟨s', l', g1, g2, g3, rfl⟩
  obtain ⟨-, -, s₁, l₁, e1, e2, e3, e4, -⟩ := hx.2.2 s' l' g1 g3
  obtain ⟨-, ⟨s₄, l₄, d1, d2, d3⟩, -⟩ := hx3
  rw [← lons_tailClosure_iff hx.1 g1 (lons_symbols g2 hP)]
  refine and_congr_right fun _ => ?_
  constructor
  · rintro h z ⟨s₅, l₅, f1, f2, f3, f4⟩
    obtain ⟨r, k, p1, p2, p3, p4, -⟩ := follows_append l₁ _ _ _ s₅ l₅ e1 (by rw [e4]; exact f1)
    exact h z ⟨r, k, p1, by rw [p3, e2, f2], by rw [p2, e3, f3], by rw [p4, e4]; exact f4⟩
  · rintro h z ⟨s₅, l₅, f1, f2, f3, f4⟩
    obtain ⟨r, k, p1, p2, p3, p4, -⟩ := follows_append l₁ _ _ _ s₄ l₄ e1 (by rw [e4]; exact d1)
    obtain ⟨rfl, rfl⟩ := Follows.stab_unique k _ _ _ _ _ p1 f1 (by rw [p2, e3, d3, k3, f3])
    exact h z ⟨s₄, l₄, d1, d2.trans k2, d3.trans k3, by rw [← f4, p4, e4]⟩

/-- Near the state the closed set is null, since no leaf passes through its points. -/
theorem lons_null {S : Set (Conf ι ν × Conf ι ν)}
    {N : Conf ι ν × Conf ι ν → Submodule ℝ (Conf ι ν)} {x₀ : Conf ι ν × Conf ι ν} {ρ c C₀ : ℝ}
    (h : M.LeafData S N x₀ ρ c C₀) : ∃ ρ' > (0 : ℝ),
      (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (Metric.ball x₀ ρ' ∩ S) = 0 := by
  obtain ⟨H, -, ρ₀, hρ₀, h1⟩ := h.leaves
  obtain ⟨⟨K₀, h2⟩, -⟩ := h1 ρ₀ ⟨hρ₀, le_rfl⟩ 1 one_pos
  refine ⟨ρ₀, hρ₀, ?_⟩
  have h3 : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (Metric.ball x₀ ρ₀ ∩ S) ≤
        ENNReal.ofReal (K₀ * ε) := by
    filter_upwards [h2, self_mem_nhdsWithin] with ε hε h0
    refine (measure_mono ?_).trans hε
    rintro y ⟨hy, hyS⟩
    refine ⟨hy, ?_⟩
    rintro ⟨V, -, hV, h4⟩
    have h5 := (h4 y.1 (Metric.mem_ball_self (by rw [one_mul]; exact h0))).1
    rw [hV] at h5
    exact h5 hyS
  have h4 : Tendsto (fun ε : ℝ => ENNReal.ofReal (K₀ * ε)) (𝓝[>] 0) (𝓝 0) := by
    have h5 : Tendsto (fun ε : ℝ => ENNReal.ofReal (K₀ * ε)) (𝓝 0) (𝓝 (ENNReal.ofReal (K₀ * 0))) :=
      (ENNReal.continuous_ofReal.comp (continuous_const.mul continuous_id)).tendsto 0
    rw [mul_zero, ENNReal.ofReal_zero] at h5
    exact h5.mono_left nhdsWithin_le_nhds
  exact le_antisymm (ge_of_tendsto h4 h3) bot_le

/-! ### Orbits -/

section Orbit

variable {q v : ℝ → Conf ι ν}

theorem lons_exact_later {m : TailMode M} {a a' : ℝ} (h : m.Exact q v a) (ha : a ≤ a') :
    m.Exact q v a' :=
  ⟨(symbolsOn_mono (Ioi_subset_Ioi ha)).trans h.1, h.2⟩

theorem lons_exact_shift {m : TailMode M} {a : ℝ} (h : m.Exact q v a) :
    m.Exact (shift q a) (shift v a) 0 := by
  refine ⟨?_, fun V hV h2 h3 => Pref.pref_rich_shift (h.2.1 V hV h2 h3) a, fun V hV b a' => ?_⟩
  · rw [Pref.pref_symbolsOn_shift, image_const_add_Ioi, add_zero]
    exact h.1
  · rw [Pref.pref_symbolsOn_shift, image_const_add_Ioi]
    exact h.2.2 V hV b (a + a')

theorem lons_regular_shift (h : M.IsURegularTrajectoryOn univ q v) (a : ℝ) :
    M.IsURegularTrajectoryOn univ (shift q a) (shift v a) := by
  intro τ _
  obtain ⟨h1, vm, ε, hε, h2, h3, h4⟩ := h (a + τ) (mem_univ _)
  refine ⟨h1, vm, ε, hε, fun u hu => ?_, fun u hu => ?_, h4⟩
  · obtain ⟨h5, h6⟩ := h2 (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩
  · obtain ⟨h5, h6⟩ := h3 (a + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h5, h6.trans (by rw [add_sub_add_left_eq_sub]; rfl)⟩

/-- A word from a state of the orbit ends at a state of the orbit, and its symbols are those of the
orbit. -/
theorem lons_end (h : M.IsURegularTrajectoryOn univ q v) {a : ℝ} (ha : M.UStrict (q a)) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows (q a) (v a) s l) :
    endState (q a) (v a) s l = (q (a + totalTime s l), v (a + totalTime s l)) ∧
      M.UStrict (q (a + totalTime s l)) ∧ ∀ x ∈ l, x.1.e ∈ M.symbolsOn (Ioi a) q v := by
  have h1 : endState (q a) (v a) s l = (q (a + totalTime s l), v (a + totalTime s l)) := by
    have h2 := Follows.stab_endState_eq (q := shift q a) (v := shift v a) (s := s) (l := l)
      (fun τ _ => lons_regular_shift h a τ (mem_univ _)) (by rw [stab_shift_zero]; exact ha)
      (by rw [stab_shift_zero, stab_shift_zero]; exact hF)
    rwa [stab_shift_zero, stab_shift_zero] at h2
  have h2 : M.UStrict (q (a + totalTime s l)) := by
    have h3 := Follows.stab_strict_end l _ _ _ hF
    rwa [h1] at h3
  refine ⟨h1, h2, fun x hx => ?_⟩
  obtain ⟨s₀, l₀, g1, g2, -, g4⟩ := exists_piece h (lt_add_of_pos_right a hF.totalTime_pos) h2
  obtain ⟨rfl, rfl⟩ := Follows.stab_unique l _ _ _ _ _ hF g1 (by rw [g2]; ring)
  exact symbolsOn_mono Ioc_subset_Ioi_self ((g4 _).2 ⟨x, hx, rfl⟩)

end Orbit

/-! ### The data at one state of the orbit -/

/-- The data of both sides of time at one state of the orbit, and the triviality of the slices. -/
theorem lons_side (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate) {N₀ : ℕ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) (hin : SemialgebraicGraphs)
    (hs : M.SmallerSettled)
    (hrich : ∀ (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box), (M.sub V S hS).RichWordsTheorem)
    {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v) (hgen : M.GenericOrbit q v)
    {m₁ m₂ : TailMode M} (hp₁ : m₁.Proper) (hp₂ : m₂.Proper) {a b : ℝ}
    (ha : M.UStrict (q a)) (hb : M.UStrict (q b)) (h₁ : m₁.Exact q v a) {q₂ v₂ : ℝ → Conf ι ν}
    (hq₂ : M.OrbitOf (Ici 0) q₂ v₂ (q b, -v b)) (h₂ : m₂.Exact q₂ v₂ 0) {cs : List M.Contact} {T : ℝ}
    (hw : AlongWord cs T (q a, -v a) (q b, -v b)) :
    ∃ (s : ℝ) (l : List (M.Contact × ℝ)), Follows (q a) (v a) s l ∧
      (∀ᶠ y in 𝓝 (q a, v a), ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' →
        l'.map Prod.fst = l.map Prod.fst → totalTime s' l' = totalTime s l →
          ∀ w, M.internalFun w ∈ Word.neutral (wordOf y.1 y.2 s' l') y.2 ↔ w ∈ m₁.flat y.2) ∧
      (∃ ρ c C₀ : ℝ, M.LeafData (M.tailClosure m₁.symbols) (fun x => m₁.flat x.2) (q a, v a) ρ c C₀) ∧
      (∃ ρ c C₀ : ℝ, M.LeafData (prefixSet cs T (M.tailClosure m₂.symbols))
        (prefixSpace cs T fun x => m₂.flat x.2) (q a, -v a) ρ c C₀) ∧
      ∃ ρ > (0 : ℝ), SlicesTrivial {x | x ∈ M.tailClosure m₁.symbols ∧
        (x.1, -x.2) ∈ prefixSet cs T (M.tailClosure m₂.symbols)} (q a, v a) ρ := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  obtain ⟨hw₁, s, l, hF, hfl⟩ := windows_of_generic hν hrich (x := (q a, v a)) ha
    ⟨fun τ _ => lons_regular_shift hreg a τ (mem_univ _), by rw [stab_shift_zero, stab_shift_zero]⟩
    (lons_exact_shift h₁) (hgen a ha).1
  obtain ⟨hw₂, s₂, l₂, hF₂, hfl₂⟩ := windows_of_generic hν hrich (x := (q b, -v b)) hb hq₂ h₂
    (hgen b hb).2
  obtain ⟨ρ₁, c₁, C₁, hD₁⟩ := leafData_of_mode hν hN hM hε₀ hcoll hin hs hp₁
    (x₀ := (q a, v a)) ha hw₁
  obtain ⟨ρ₂, c₂, C₂, hD₂⟩ := leafData_of_mode hν hN hM hε₀ hcoll hin hs hp₂
    (x₀ := (q b, -v b)) hb hw₂
  obtain ⟨s₃, l₃, hF₃, hl₃, hT₃, he₃⟩ := hw
  -- the vectors that arrive in the flat space of the past are neutral for a long word
  have key : ∀ᶠ x in 𝓝 (q a, -v a), ∃ (r : ℝ) (k : List (M.Contact × ℝ)), Follows x.1 x.2 r k ∧
      k.map Prod.fst = cs ++ l₂.map Prod.fst ∧ prefixSpace cs T (fun x => m₂.flat x.2) x =
        (Word.neutral (wordOf x.1 x.2 r k) x.2).comap (lonsInt M) := by
    have hU : ∀ᶠ y in 𝓝 (endState (q a) (-v a) s₃ l₃),
        (∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' ∧
          l'.map Prod.fst = l₂.map Prod.fst ∧ totalTime s' l' = totalTime s₂ l₂) ∧
        ∀ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows y.1 y.2 s' l' →
          l'.map Prod.fst = l₂.map Prod.fst → totalTime s' l' = totalTime s₂ l₂ →
            ∀ w, M.internalFun w ∈ Word.neutral (wordOf y.1 y.2 s' l') y.2 ↔ w ∈ m₂.flat y.2 := by
      rw [he₃]
      filter_upwards [hfl₂, lons_near (x₀ := (q b, -v b)) hb hF₂ (U := univ) univ_mem] with y h3 h4
      exact ⟨h4.2.1, h3⟩
    filter_upwards [lons_near (x₀ := (q a, -v a)) ha hF₃ hU] with x hx
    obtain ⟨-, ⟨s', l', g1, g2, g3⟩, hx⟩ := hx
    obtain ⟨⟨⟨s'', l'', e1, e2, e3⟩, hflat⟩, -⟩ := hx s' l' g1 g3
    obtain ⟨r, k, f1, -, f3, -, f5⟩ := follows_append l' _ _ _ _ _ g1 e1
    refine ⟨r, k, f1, by rw [f3, g2, hl₃, e2], ?_⟩
    ext w
    rw [lons_prefix_iff g1 (g2.trans hl₃) (g3.trans hT₃) (hflat s'' l'' e1 e2 e3) w, ← f5]
    rfl
  obtain ⟨r₀, k₀, a1, a2, a3⟩ := key.self_of_nhds
  have hrank₁ : ∀ᶠ x in 𝓝 (q a, -v a),
      finrank ℝ (prefixSpace cs T (fun x => m₂.flat x.2) x) =
        finrank ℝ (prefixSpace cs T (fun x => m₂.flat x.2) (q a, -v a)) := by
    filter_upwards [key, lons_rank (x₀ := (q a, -v a)) ha (hgen a ha).2 a1] with x hx h3
    obtain ⟨r, k, b1, b2, b3⟩ := hx
    rw [b3, a3, lons_finrank_comap (Word.neutral_le _ _), lons_finrank_comap (Word.neutral_le _ _),
      h3 r k b1 (b2.trans a2.symm)]
  obtain ⟨ρ₃, c₃, C₃, hD₃⟩ := leafData_prefix hD₂ (x₀ := (q a, -v a)) ha
    ⟨s₃, l₃, hF₃, hl₃, hT₃, he₃⟩ hrank₁
  -- the common vectors of both sides are neutral for the joint word from the end of the future word
  obtain ⟨sr, lr, hr1, hr2, hr3, hr4⟩ := follows_reverse l (q a) (v a) s ha hF
  obtain ⟨hE, haE, -⟩ := lons_end hreg ha hF
  have hgE : M.GenericRanks ((endState (q a) (v a) s l).1, -(endState (q a) (v a) s l).2) := by
    rw [hE]; exact (hgen _ haE).2
  have hsE : M.UStrict (endState (q a) (v a) s l).1 := by rw [hE]; exact haE
  obtain ⟨r₅, k₅, c1, -, c3, -, -⟩ := follows_append lr _ _ _ r₀ k₀ hr1 (by rw [hr3]; exact a1)
  have hD := lons_rank (x₀ := ((endState (q a) (v a) s l).1, -(endState (q a) (v a) s l).2)) hsE hgE c1
  have hrank₂ : ∀ᶠ x in 𝓝 (q a, v a), finrank ℝ
      ↥(m₁.flat x.2 ⊓ prefixSpace cs T (fun x => m₂.flat x.2) (x.1, -x.2)) =
        finrank ℝ (Word.neutral (wordOf (endState (q a) (v a) s l).1 (-(endState (q a) (v a) s l).2)
          r₅ k₅) (-(endState (q a) (v a) s l).2)) + finrank ℝ (LinearMap.ker (lonsInt M)) := by
    filter_upwards [lons_reverse_near (x₀ := (q a, v a)) ha hF hr1 hr2 hD, hfl,
      (lons_neg_continuous.tendsto (q a, v a)).eventually key] with x hx hflat hk
    obtain ⟨-, ⟨s', l', g1, g2, g3⟩, hx⟩ := hx
    obtain ⟨r, k, f1, f2, f3⟩ := hk
    obtain ⟨hyU, -, s₁, l₁, e1, e2, e3, e4, e5⟩ := hx s' l' g1 g3
    obtain ⟨r', k', d1, -, d3, -, d5⟩ := follows_append l₁ _ _ _ r k e1 (by rw [e4]; exact f1)
    have h5 : m₁.flat x.2 ⊓ prefixSpace cs T (fun x => m₂.flat x.2) (x.1, -x.2) =
        (Word.neutral (wordOf x.1 x.2 s' l') x.2 ⊓
          Word.neutral (wordOf x.1 (-x.2) r k) (-x.2)).comap (lonsInt M) := by
      rw [f3]
      ext w
      rw [Submodule.mem_inf, ← hflat s' l' g1 g2 g3 w]
      rfl
    rw [h5, lons_finrank_comap (inf_le_left.trans (Word.neutral_le _ _)),
      lons_finrank_inf (isUnit_wordOf l' _ _ _ g1), ← hyU r' k' d1 (by rw [d3, c3, e2, f2, a2])]
    rw [d5, e5, e4, endState_snd]
  obtain ⟨κ, hκ, hang⟩ := angle_of_rank (M := M) (N₁ := fun x => m₁.flat x.2)
    (N₂ := fun x => prefixSpace cs T (fun x => m₂.flat x.2) (x.1, -x.2)) (x₀ := (q a, v a))
    (hD₁.flat_closed _ (Metric.mem_ball_self hD₁.pos))
    (fun y w w₀ hy hyw hw₀ => hD₃.flat_closed _ (Metric.mem_ball_self hD₃.pos)
      (fun n => ((y n).1, -(y n).2)) w w₀ ((lons_neg_continuous.tendsto (q a, v a)).comp hy) hyw hw₀)
    (by filter_upwards [hrank₂] with x hx; rw [hx, hrank₂.self_of_nhds])
  exact ⟨s, l, hF, hfl, ⟨ρ₁, c₁, C₁, hD₁⟩, ⟨ρ₃, c₃, C₃, hD₃⟩,
    slices_of_leafData (F := m₁.flat) hD₁ hD₃ hκ hang⟩

/-! ### The closed set does not separate -/

/-- Near a state on an orbit with generic ranks and with finest types of its tails the closed set of the
states with these tails is null and does not separate. -/
theorem local_nonseparation (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate) {N₀ : ℕ}
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) (hcoll : M.CollisionBound N₀ ε₀) (hin : SemialgebraicGraphs)
    (hs : M.SmallerSettled)
    (hrich : ∀ (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box), (M.sub V S hS).RichWordsTheorem)
    {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn univ q v) (hgen : M.GenericOrbit q v)
    {m₁ m₂ : TailMode M} (hp₁ : m₁.Proper) (hp₂ : m₂.Proper) {a b : ℝ} (hba : b < a)
    (ha : M.UStrict (q a)) (hb : M.UStrict (q b)) (h₁ : m₁.Exact q v a) {q₂ v₂ : ℝ → Conf ι ν}
    (hq₂ : M.OrbitOf (Ici 0) q₂ v₂ (q b, -v b)) (h₂ : m₂.Exact q₂ v₂ 0) {cs : List M.Contact}
    (hw : AlongWord cs (a - b) (q a, -v a) (q b, -v b))
    (hesc : ∃ ρ > (0 : ℝ), M.RotationEscapes (M.tailClosure m₁.symbols) m₁.flat (q a, v a) ρ)
    {S : Set (Conf ι ν × Conf ι ν)}
    (hS : S = {x | x ∈ M.tailClosure m₁.symbols ∧
      (x.1, -x.2) ∈ prefixSet cs (a - b) (M.tailClosure m₂.symbols)}) :
    ∃ ρ > (0 : ℝ), IsOpen (Metric.ball (q a, v a) ρ \ S) ∧
      (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) (Metric.ball (q a, v a) ρ ∩ S) = 0 ∧
      ∀ x ∈ Metric.ball (q a, v a) ρ, ∀ O ∈ 𝓝 x, ∃ G ⊆ O, IsOpen G ∧ x ∈ G ∧
        IsPreconnected (G \ S) := by
  obtain ⟨ρr, hρr, hR⟩ := hesc
  obtain ⟨s, l, hF, hfl, ⟨ρ₁, c₁, C₁, hD₁⟩, ⟨ρ₂, c₂, C₂, hD₂⟩, ρs, hρs, hsl⟩ :=
    lons_side hν hN hM hε₀ hcoll hin hs hrich hreg hgen hp₁ hp₂ ha hb h₁ hq₂ h₂ hw
  obtain ⟨hE, haE, hsym⟩ := lons_end hreg ha hF
  obtain ⟨sr, lr, hr1, hr2, hr3, -⟩ := follows_reverse l (q a) (v a) s ha hF
  -- the state at the end of the word in the future
  have hw' : AlongWord (lr.map Prod.fst ++ cs) (totalTime s l + (a - b))
      (q (a + totalTime s l), -v (a + totalTime s l)) (q b, -v b) := by
    obtain ⟨s₃, l₃, k1, k2, k3, k4⟩ := hw
    obtain ⟨r, k, p1, p2, p3, p4, -⟩ := follows_append lr _ _ _ s₃ l₃ hr1 (by rw [hr3]; exact k1)
    rw [hE] at p1 p4
    refine ⟨r, k, p1, by rw [p3, k2], by rw [p2, hr2, k3], p4.trans ?_⟩
    rw [hE] at hr3
    simp only at hr3 ⊢
    rw [hr3]
    exact k4
  obtain ⟨-, -, -, -, -, -, ρt, hρt, hsl'⟩ := lons_side hν hN hM hε₀ hcoll hin hs hrich hreg hgen
    hp₁ hp₂ haE hb (lons_exact_later h₁ (le_add_of_nonneg_right hF.totalTime_pos.le)) hq₂ h₂ hw'
  have hiff := lons_set_iff (x₀ := (q a, v a)) ha hF hr1 hr2 (fun x hx => h₁.1 (hsym x hx))
    (S₂ := M.tailClosure m₂.symbols) hw
  obtain ⟨ρn, hρn, hnull⟩ := lons_null hD₁
  have hJ : (fun x : Conf ι ν × Conf ι ν => (x.1, -x.2)) ⁻¹' Metric.ball (q a, -v a) ρ₂ ∈
      𝓝 (q a, v a) :=
    lons_neg_continuous.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hD₂.pos)
  obtain ⟨ρe, hρe, hev⟩ := Metric.eventually_nhds_iff_ball.1 (hiff.and (hfl.and hJ))
  obtain ⟨ρ, hρ, hle⟩ : ∃ ρ > (0 : ℝ), ρ ≤ ρ₁ ∧ ρ ≤ ρr ∧ ρ ≤ ρs ∧ ρ ≤ ρt ∧ ρ ≤ ρn ∧ ρ ≤ ρe :=
    ⟨min ρ₁ (min ρr (min ρs (min ρt (min ρn ρe)))),
      lt_min hD₁.pos (lt_min hρr (lt_min hρs (lt_min hρt (lt_min hρn hρe)))),
      by simp⟩
  obtain ⟨hl1, hlr, hls, hlt, hln, hle⟩ := hle
  have hb1 := Metric.ball_subset_ball (x := (q a, v a)) hl1
  have hbe := Metric.ball_subset_ball (x := (q a, v a)) hle
  have hopen : IsOpen (Metric.ball (q a, v a) ρ \ S) := by
    have h3 : Metric.ball (q a, v a) ρ \ S = Metric.ball (q a, v a) ρ ∩
        ((Metric.ball (q a, v a) ρ₁ \ M.tailClosure m₁.symbols) ∪
          (fun x : Conf ι ν × Conf ι ν => (x.1, -x.2)) ⁻¹' (Metric.ball (q a, -v a) ρ₂ \
            prefixSet cs (a - b) (M.tailClosure m₂.symbols))) := by
      ext x
      constructor
      · rintro ⟨hx, hxS⟩
        refine ⟨hx, ?_⟩
        by_cases h4 : x ∈ M.tailClosure m₁.symbols
        · exact Or.inr ⟨(hev x (hbe hx)).2.2, fun h5 => hxS (hS ▸ ⟨h4, h5⟩)⟩
        · exact Or.inl ⟨hb1 hx, h4⟩
      · rintro ⟨hx, h4 | h4⟩
        · refine ⟨hx, fun h5 => h4.2 ?_⟩
          rw [hS] at h5
          exact h5.1
        · refine ⟨hx, fun h5 => h4.2 ?_⟩
          rw [hS] at h5
          exact h5.2
    rw [h3]
    exact Metric.isOpen_ball.inter
      (hD₁.isOpen_diff.union (hD₂.isOpen_diff.preimage lons_neg_continuous))
  have hSs : S ⊆ M.tailClosure m₁.symbols := by
    rw [hS]; exact fun x hx => hx.1
  have hnull' : (Measure.addHaar : Measure (Conf ι ν × Conf ι ν))
      (Metric.ball (q a, v a) ρ ∩ S) = 0 :=
    measure_mono_null (inter_subset_inter (Metric.ball_subset_ball hln) hSs) hnull
  have hesc : M.RotationEscapes S m₁.flat (q a, v a) ρ := by
    intro x hx η hη
    obtain ⟨q', A, γ, g1, g2, g3, g4, g5, g6⟩ := hR x (Metric.ball_subset_ball hlr hx) η hη
    exact ⟨q', A, γ, g1, g2, g3, g4, g5, fun h => g6 (hSs h)⟩
  have hsl0 : SlicesTrivial S (q a, v a) ρ := by
    rw [hS]
    exact fun Q B g1 g2 g3 g4 => hsl Q B g1 g2 g3 (g4.trans (Metric.ball_subset_ball hls))
  obtain ⟨ρ', hρ', hsep⟩ := nonseparating_of_slices (F := m₁.flat) hρ
    (fun x hx => hD₁.strict x (hb1 hx)) hopen hnull' hsl0
    (fun Q B g1 g2 g3 g4 => hsl' Q B g1 g2 g3 (g4.trans (Metric.ball_subset_ball hlt)))
    (cs := l.map Prod.fst) (t₁ := totalTime s l) ⟨s, l, hF, rfl, rfl, hE⟩
    (fun x hx y hy => by rw [hS]; exact (hev x (hbe hx)).1 y hy)
    (fun x hx s' l' g1 g2 g3 w hw => ((hev x (hbe hx)).2.1 s' l' g1 g2 g3 w).1 hw) hesc
  refine ⟨min ρ ρ', lt_min hρ hρ', ?_, ?_, fun x hx =>
    hsep x (Metric.ball_subset_ball (min_le_right _ _) hx)⟩
  · have h3 : Metric.ball (q a, v a) (min ρ ρ') \ S =
        Metric.ball (q a, v a) (min ρ ρ') ∩ (Metric.ball (q a, v a) ρ \ S) := by
      ext x
      exact ⟨fun h => ⟨h.1, Metric.ball_subset_ball (min_le_left _ _) h.1, h.2⟩,
        fun h => ⟨h.1, h.2.2⟩⟩
    rw [h3]
    exact Metric.isOpen_ball.inter hopen
  · exact measure_mono_null
      (inter_subset_inter_left _ (Metric.ball_subset_ball (min_le_left _ _))) hnull'

end Lons

alias local_nonseparation := Lons.local_nonseparation

end Model

end HardBallsBox
