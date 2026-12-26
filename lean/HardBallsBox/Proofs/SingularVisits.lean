-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.SlimBase
public import HardBallsBox.Proofs.VisitsNull
public import HardBallsBox.Proofs.FutureCover
public import HardBallsBox.Proofs.PastSingularCover
public import HardBallsBox.Proofs.WithinBase
public import HardBallsBox.Proofs.AvoidingNull
public import HardBallsBox.Proofs.NonSimple
public import HardBallsBox.Proofs.BackwardCuts
public import HardBallsBox.Proofs.CutVolume
public import HardBallsBox.Proofs.AlmostSure
public import HardBallsBox.Proofs.AnsatzFlowout

/-!
# The past of the states that run into a singularity soon

Under time reversal the states that run into a singularity become states whose past contains a
singularity. They lie on countably many analytic hypersurfaces with a negative quadratic form, so
almost all of them that have a sufficient window later on visit a given open set at arbitrarily large
multiples of a given path length.

It remains to find the sufficient window. The states in the first free flight after the singularity
have one by the Ansatz. Hence almost all of them visit the open set of the states with a window
arbitrarily late, and the window is still ahead when the orbit has passed the next collisions. The
passage to the later states preserves null sets.

Finally a visit of the reversed orbit after the path length `i h` is a visit of the orbit that starts
at the path length `k h` in the past, after the path length `(k - i) h`.
-/

public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

namespace Svis

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν} [Nonempty ι]

/-! ### Time reversal in the phase space -/

variable (M) in
/-- The reversal of the velocity in the phase space. -/
@[expose] def svisRev (z : M.UPhase) : M.UPhase := (z.1, -z.2)

theorem svis_continuous_rev : Continuous (svisRev M) :=
  continuous_fst.prodMk continuous_snd.neg

theorem svis_rev_rev (z : M.UPhase) : svisRev M (svisRev M z) = z := Prod.ext rfl (neg_neg _)

theorem svis_toPhase_rev (x : Conf ι ν × Conf ι ν) :
    M.toPhase (M.restState (Cuts.cutRev x)) = svisRev M (M.toPhase (M.restState x)) := by
  have h1 : M.internalFun (-x.2) = -M.internalFun x.2 := map_neg (Cutn.cutnInt M) x.2
  refine Prod.ext rfl (Subtype.ext ?_)
  change (M.massNorm (M.internalFun (-x.2)))⁻¹ • M.internalFun (-x.2) =
    -((M.massNorm (M.internalFun x.2))⁻¹ • M.internalFun x.2)
  rw [h1, Tran.massNorm_neg, smul_neg]

/-! ### The last free flight before a singularity -/

/-- Before a singularity there is an interval of times in the last free flight. -/
theorem svis_last_flight (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    EndsSingular q V s l → ∃ t₀ t₁ : ℝ, 0 ≤ t₀ ∧ t₀ < t₁ ∧ ∀ t ∈ Ioo t₀ t₁,
      ∃ (s' : ℝ) (l' : List (M.Contact × ℝ)), Follows q V s' l' ∧ totalTime s' l' = t ∧
        ∃ s'' : ℝ, EndsSingular (M := M) (endState q V s' l').1 (endState q V s' l').2 s'' [] := by
  induction l with
  | nil =>
    rintro q V s ⟨hs, h1, h2⟩
    refine ⟨0, s, le_rfl, hs, fun t ht => ⟨t, [], ⟨ht.1, fun u hu =>
      h1 u ⟨hu.1, hu.2.trans_lt ht.2⟩⟩, stab_totalTime_nil t, s - t, sub_pos.2 ht.2,
      fun u hu => ?_, ?_⟩⟩
    · change M.UStrict (q + t • V + u • V)
      have h3 : q + t • V + u • V = q + (t + u) • V := by module
      rw [h3]
      exact h1 _ ⟨by linarith [hu.1, ht.1], by linarith [hu.2]⟩
    · change M.SingularHit (q + t • V + (s - t) • V) V
      have h3 : q + t • V + (s - t) • V = q + s • V := by module
      rw [h3]
      exact h2
  | cons a l ih =>
    rintro q V s ⟨hs, h1, h2, h3, h4⟩
    obtain ⟨t₀, t₁, h5, h6, h7⟩ := ih _ _ _ h4
    refine ⟨s + t₀, s + t₁, by linarith, by linarith, fun t ht => ?_⟩
    obtain ⟨s', l', h8, h9, h10⟩ := h7 (t - s) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    refine ⟨s, (a.1, s') :: l', ⟨hs, h1, h2, h3, h8⟩, ?_, h10⟩
    rw [totalTime_cons, h9, add_sub_cancel]

/-- A state that runs into a singularity reaches the last free flight before it after a rational path
length. -/
theorem svis_exists_rat {b : Conf ι ν × Conf ι ν} (hsp : 0 < M.speed b) {s : ℝ}
    {l : List (M.Contact × ℝ)} (h : EndsSingular b.1 b.2 s l) :
    ∃ r : ℚ, (0 : ℝ) < r ∧ ∃ z, M.AfterPath r b z ∧ ∃ s' : ℝ, EndsSingular (M := M) z.1 z.2 s' [] := by
  obtain ⟨t₀, t₁, h0, h1, h2⟩ := svis_last_flight l _ _ _ h
  obtain ⟨r, hr₀, hr₁⟩ := exists_rat_btwn (mul_lt_mul_of_pos_right h1 hsp)
  obtain ⟨s', l', h3, h4, h5⟩ := h2 (r / M.speed b)
    ⟨(lt_div_iff₀ hsp).2 hr₀, (div_lt_iff₀ hsp).2 hr₁⟩
  exact ⟨r, (mul_nonneg h0 hsp.le).trans_lt hr₀, _,
    ⟨s', l', h3, by rw [h4, div_mul_cancel₀ _ hsp.ne'], rfl⟩, h5⟩

/-! ### The open set of the states with a window -/

/-- Near the phase point of a state with a sufficient window all states have one. -/
theorem svis_window_nhds {y : Conf ι ν × Conf ι ν} (hy : M.UStrict y.1) (hsp : 0 < M.speed y)
    (hw : M.HasWindow y) : ∃ U : Set M.UPhase, IsOpen U ∧ M.toPhase (M.restState y) ∈ U ∧
      ∀ z : Conf ι ν × Conf ι ν, M.toPhase (M.restState z) ∈ U → M.HasWindow z := by
  obtain ⟨s, l, hF, hn⟩ := hw
  have hrel : Rfam.SameRel M y.2 (M.internalFun y.2) := fun e => (Cutn.cutn_sameRel y.2 e).symm
  obtain ⟨hF', hword⟩ := Rfam.follows_congr l y.1 y.2 y.1 (M.internalFun y.2) s (fun _ => rfl)
    hrel hF
  rw [hword, Rfam.neutral_congr _ _ _ hrel] at hn
  have h1 : Asuf.AsufWin M (totalTime s l + 1) y.1 (M.internalFun y.2) :=
    ⟨hy, s, l, hF', lt_add_one _, hn⟩
  obtain ⟨L, h2⟩ := h1.speed (inv_pos.2 hsp)
  have hne : (M.toPhase (M.restState y)).2 ≠ 0 := by
    refine smul_ne_zero (inv_pos.2 hsp).ne' fun h => ?_
    exact (Cuts.cut_interior_of_speed hy hsp).2 h
  refine ⟨Asuf.asufPts M L, Asuf.asuf_isOpen_pts L,
    Asuf.asuf_mem_pts (z := M.toPhase (M.restState y)) (q := y.1) rfl rfl hne h2, fun z hz => ?_⟩
  obtain ⟨h3, h4⟩ := Asuf.asuf_win_of_mem hz (q := z.1) rfl rfl
  have h5 : 0 < M.speed z := by
    refine lt_of_le_of_ne (Cuts.cut_speed_nonneg z) fun h0 => h3 ?_
    change (M.speed z)⁻¹ • (M.restState z).2 = 0
    rw [← h0, inv_zero, zero_smul]
  obtain ⟨L', h6⟩ := h4.speed h5
  have h7 : M.speed z • ((M.toPhase (M.restState z)).2 : Conf ι ν) = (M.internal z.2 : Conf ι ν) := by
    change M.speed z • (M.speed z)⁻¹ • (M.internal z.2 : Conf ι ν) = _
    rw [smul_smul, mul_inv_cancel₀ h5.ne', one_smul]
  rw [h7] at h6
  obtain ⟨m, hm⟩ := Avoi.internal_add_common (M := M) z.2
  have h8 := h6.hasWindow (M.internal z.2).2 0 m
  rw [map_zero, add_zero, ← hm] at h8
  exact h8

/-- In a settled system there is a nonempty open set of phase points with a window. -/
theorem svis_exists_window_set (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hs : M.Settled)
    (hne : ∃ x : Conf ι ν × Conf ι ν, M.UStrict x.1) :
    ∃ U : Set M.UPhase, IsOpen U ∧
      (∃ x : Conf ι ν × Conf ι ν, M.UStrict x.1 ∧ 0 < M.speed x ∧
        M.toPhase (M.restState x) ∈ U) ∧
      ∀ z : Conf ι ν × Conf ι ν, M.toPhase (M.restState z) ∈ U → M.HasWindow z := by
  have ho : IsOpen {x : Conf ι ν × Conf ι ν | M.UStrict x.1} :=
    Comp.comp_isOpen_strict.preimage continuous_fst
  obtain ⟨x, hx, hxw⟩ : ∃ x : Conf ι ν × Conf ι ν, M.UStrict x.1 ∧ M.WindowLater x := by
    have h1 := ho.measure_pos (Measure.addHaar : Measure (Conf ι ν × Conf ι ν)) hne
    obtain ⟨x, hx, h2⟩ := ((frequently_ae_iff.2 h1.ne').and_eventually hs.window).exists
    exact ⟨x, hx, h2 hx⟩
  obtain ⟨q, v, ⟨hreg, -⟩, b, hb, hfree, hw⟩ := hxw
  have h1 : M.UStrict (q b) := hfree.stab_strict hreg hb.le
  have h2 : 0 < M.speed (q b, v b) := Avog.speed_pos_of_window (by omega) hN hw
  obtain ⟨U, hU, h3, h4⟩ := svis_window_nhds (y := (q b, v b)) h1 h2 hw
  exact ⟨U, hU, ⟨(q b, v b), h1, h2, h3⟩, h4⟩

/-- When the orbit of a state comes to the open set of the states with a window arbitrarily late, then
each later state of the orbit still has a window ahead. -/
theorem svis_window_carry {x z : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1) {r : ℝ} (hr : 0 < r)
    (hxz : M.AfterPath r x z) (hw : M.WindowLater x) {h : ℝ} (hh : 0 < h) {U : Set M.UPhase}
    (hU : ∀ y : Conf ι ν × Conf ι ν, M.toPhase (M.restState y) ∈ U → M.HasWindow y)
    (hrec : ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ y, M.AfterPath (k * h) x y ∧ M.toPhase (M.restState y) ∈ U) :
    M.WindowLater z := by
  obtain ⟨q, v, ⟨hreg, h0⟩, -⟩ := hw
  have hsp := Cuts.cut_speed_pos hr hxz
  -- the states of the orbit in terms of the path length
  have key : ∀ (r' : ℝ) (y : Conf ι ν × Conf ι ν), M.AfterPath r' x y →
      (q (r' / M.speed x), v (r' / M.speed x)) = y := by
    rintro r' y ⟨s, l, hF, hT, hE⟩
    have hT' : r' / M.speed x = totalTime s l := by rw [← hT, mul_div_cancel_right₀ _ hsp.ne']
    subst h0
    rw [hT', ← hE]
    exact (Follows.stab_endState_eq (fun τ hτ => hreg τ hτ.1) hx hF).symm
  obtain ⟨k₀, hk₀⟩ := exists_nat_gt (r / h)
  obtain ⟨k, hk, y, hy, hyU⟩ := hrec k₀
  have hrk : r < k * h := by
    rw [div_lt_iff₀ hh] at hk₀
    have h1 : (k₀ : ℝ) ≤ k := by exact_mod_cast hk
    exact hk₀.trans_le (mul_le_mul_of_nonneg_right h1 hh.le)
  have h1 := key r z hxz
  have h2 := key _ y hy
  set t₁ := r / M.speed x with ht₁
  set t₂ := k * h / M.speed x with ht₂
  have h12 : t₁ < t₂ := div_lt_div_of_pos_right hrk hsp
  have hsum : t₁ + (t₂ - t₁) = t₂ := add_sub_cancel _ _
  have hys : M.UStrict (q t₂) := by
    have h3 := Cuts.cut_ap_strict hy
    rwa [← h2] at h3
  refine ⟨shift q t₁, shift v t₁, ⟨hreg.stab_shift (div_pos hr hsp).le, ?_⟩, t₂ - t₁,
    sub_pos.2 h12, ?_, ?_⟩
  · rw [stab_shift_zero, stab_shift_zero, h1]
  · change ∀ e n, ¬ M.UActive (q (t₁ + (t₂ - t₁))) e n
    rw [hsum]
    exact ((ustrict_iff _).1 hys).2
  · change M.HasWindow (q (t₁ + (t₂ - t₁)), v (t₁ + (t₂ - t₁)))
    rw [hsum, h2]
    exact hU y hyU

/-! ### Null sets of states with a singularity in the past -/

/-- Almost every state that has run out of a singularity and has a sufficient window later on visits a
given open set after arbitrarily large multiples of a given path length. -/
theorem svis_visits (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs)
    (hs : M.Settled) {U : Set M.UPhase} (hU : IsOpen U)
    (hne : ∃ x : Conf ι ν × Conf ι ν, M.UStrict x.1 ∧ 0 < M.speed x ∧ M.toPhase (M.restState x) ∈ U)
    {h : ℝ} (hh : 0 < h) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x : Conf ι ν × Conf ι ν | M.UStrict x.1 ∧
        (∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular x.1 (-x.2) s l) ∧ M.WindowLater x ∧
        ¬ ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ y, M.AfterPath (k * h) x y ∧
          M.toPhase (M.restState y) ∈ U} = 0 := by
  obtain ⟨N₀, ε₀, hε₀, hcoll⟩ := hs.collision
  obtain ⟨T, hT, hmix⟩ := hs.flow
  obtain ⟨K, hK, hcov⟩ := futureSingular_cover M
  choose W φ hW hWi hφ hd hKW using hK
  have hnull : ∀ i, μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x ∈ Cutn.cutnFlip ι ν ⁻¹' W i | φ i (Cutn.cutnFlip ι ν x) = 0 ∧ M.WindowLater x ∧
        ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ y, M.AfterPath (k * h) x y →
          M.toPhase (M.restState y) ∉ U} = 0 := by
    intro i
    have hφ1 : ∀ x ∈ Cutn.cutnFlip ι ν ⁻¹' W i, ContDiffAt ℝ 1 (φ i) (x.1, -x.2) := fun x hx =>
      (hφ i _ hx).contDiffAt
    refine visits_null hν hN hs.nondegenerate hin hε₀ hcoll hT hmix
      (W := Cutn.cutnFlip ι ν ⁻¹' W i) (φ := fun x => φ i (Cutn.cutnFlip ι ν x))
      ((hW i).preimage (Cutn.cutnFlip ι ν).continuous) (fun x hx => hWi i (Cutn.cutnFlip ι ν x) hx)
      (fun x hx => (Cutn.cutn_flip_deriv (hφ1 x hx)).1.contDiffWithinAt) (fun x hx h0 => ?_) hU
      hne hh
    obtain ⟨z, w, hzw, hdz⟩ := hd i _ hx h0
    refine ⟨z, -w, ?_, fun ξ => ?_⟩
    · rw [stab_neg_right]
      linarith
    · rw [(Cutn.cutn_flip_deriv (hφ1 x hx)).2]
      refine (hdz (ξ.1, -ξ.2)).trans ?_
      simp only
      rw [stab_neg_right, stab_neg_left]
  refine measure_mono_null ?_ (measure_iUnion_null hnull)
  rintro x ⟨hx, hsing, hw, hrec⟩
  obtain ⟨i, hi⟩ := hcov (x.1, -x.2) hx hsing
  rw [hKW i] at hi
  push Not at hrec
  exact mem_iUnion.2 ⟨i, hi.1, hi.2, hw, hrec⟩

/-- Almost every state in the first free flight after a singularity comes from a simple one. -/
theorem svis_simple_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hM : M.Nondegenerate) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x : Conf ι ν × Conf ι ν | M.UStrict x.1 ∧ 0 < M.speed x ∧
        (∃ s : ℝ, EndsSingular (M := M) x.1 (-x.2) s []) ∧ ¬ M.PastSingular x} = 0 := by
  obtain ⟨hd, hdim⟩ := Pans.pans_dimension (M := M) hν hN
  rw [hdim]
  refine measure_mono_null ?_ (Pans.pans_move_null (LinearMap.ker (Cutn.cutnInt M)) hd
    (nonsimple_null hν hN hM))
  rintro ⟨q, V⟩ ⟨hq, hsp, ⟨s, hs, h1, h2⟩, hnot⟩
  simp only at hq h1 h2
  -- the velocity before the singularity, without the common drift and with energy `1/2`
  set V₀ := Cutn.cutnInt M (-V) with hV₀
  have hV₀m : V₀ ∈ M.velSpace := Cutn.cutnInt_mem _
  have hβ : 0 < M.massNorm V₀ := by
    rw [← Cutn.cutn_speed_neg q q V] at hsp
    exact hsp
  set β := M.massNorm V₀ with hβdef
  have hV₀0 : V₀ ≠ 0 := by
    intro h0
    rw [hβdef, h0, massNorm, mInner_zero_left, Real.sqrt_zero] at hβ
    exact lt_irrefl _ hβ
  set κ := -V - V₀ with hκdef
  have hκ : Cutn.cutnInt M κ = 0 := by
    rw [hκdef, map_sub, Cutn.cutnInt_of_mem hV₀m, ← hV₀, sub_self]
  have hκ0 := Pans.pans_noncNull hκ
  have hU : β • β⁻¹ • V₀ = V₀ := by rw [smul_smul, mul_inv_cancel₀ hβ.ne', one_smul]
  have hrel : ∀ e : M.Symbol, e.relVel (-V) = β • e.relVel (β⁻¹ • V₀) := fun e => by
    rw [← map_smul, hU]; exact (Cutn.cutn_sameRel (-V) e).symm
  have hsm : M.SingularHit (q + s • -V) (β⁻¹ • V₀) :=
    Ssnu.ssnu_singularHit_smul (inv_pos.2 hβ) (Cutn.cutn_singularHit_congr (fun _ => rfl)
      (fun e => (Cutn.cutn_sameRel (-V) e).symm) h2)
  have hE : M.kinetic (β⁻¹ • V₀) = 1 / 2 := Ssnu.ssnu_kinetic_unit hV₀0
  refine ⟨(q + s • -V, β⁻¹ • V₀), ⟨⟨M.velSpace.smul_mem _ hV₀m, hE, Ssnu.ssnu_admissible hs h1,
    hsm, fun c hc => ?_⟩, fun hsec => hnot ?_⟩, s, -β, -κ, ?_, ?_⟩
  · obtain ⟨h3, h4⟩ := Ssnu.ssnu_touch hs h1 hc
    rw [hrel] at h3 h4
    rw [real_inner_smul_right] at h3
    exact ⟨nonpos_of_mul_nonpos_right h3 hβ, fun h0 => h4 (by rw [h0, smul_zero])⟩
  · have h3 : M.SimpleSingular (q + s • -V) (-(β⁻¹ • V₀)) := hsec.2.2
    have h4 := Pans.pans_simple_move hβ (Final.noncNull_smul (-1) hκ0) h3
    have h5 : β • -(β⁻¹ • V₀) + (-1 : ℝ) • κ = V := by
      rw [smul_neg, hU, hκdef]; module
    rw [h5] at h4
    refine ⟨s, hs, fun u hu => ?_, ?_⟩
    · change M.UStrict (q - u • V)
      rcases hu.1.eq_or_lt with h6 | h6
      · rw [← h6, zero_smul, sub_zero]; exact hq
      · have h7 := h1 u ⟨h6, hu.2⟩
        rwa [smul_neg, ← sub_eq_add_neg] at h7
    · change M.SimpleSingular (q - s • V) V
      rwa [smul_neg, ← sub_eq_add_neg] at h4
  · rw [LinearMap.mem_ker, map_neg, hκ, neg_zero]
  · have h3 : -β • β⁻¹ • V₀ + -κ = V := by
      rw [neg_smul, hU, hκdef]; abel
    refine Prod.ext ?_ h3.symm
    change q = q + s • -V + s • (-β • β⁻¹ • V₀ + -κ)
    rw [h3]
    module

/-- Almost every state with a singularity in the past has a sufficient window later on. -/
theorem svis_window_null (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs)
    (hs : M.Settled) (hne : ∃ x : Conf ι ν × Conf ι ν, M.UStrict x.1) {h : ℝ} (hh : 0 < h) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {x : Conf ι ν × Conf ι ν | M.UStrict x.1 ∧ 0 < M.speed x ∧
        (∃ (s : ℝ) (l : List (M.Contact × ℝ)), EndsSingular x.1 (-x.2) s l) ∧
        ¬ M.WindowLater x} = 0 := by
  obtain ⟨U, hU, hUne, hUw⟩ := svis_exists_window_set hν hN hs hne
  have hdim : (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ Module.finrank ℝ (Conf ι ν × Conf ι ν) := by
      exact_mod_cast Cutn.cutn_finrank (ν := ν) hν hN
    linarith
  -- the bad states in the first free flight after the singularity
  set B : Set (Conf ι ν × Conf ι ν) := {x | M.UStrict x.1 ∧ 0 < M.speed x ∧
    (∃ s : ℝ, EndsSingular (M := M) x.1 (-x.2) s []) ∧ ¬ (M.WindowLater x ∧ ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ y,
      M.AfterPath (k * h) x y ∧ M.toPhase (M.restState y) ∈ U)} with hB
  have hB0 : μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1] B = 0 := by
    refine measure_mono_null ?_ (measure_union_null (svis_simple_null hν hN hs.nondegenerate)
      (measure_union_null (pastSingular_window_null hν hN hs.ansatz)
        (svis_visits hν hN hin hs hU hUne hh)))
    rintro x ⟨h1, h2, ⟨s, h3⟩, h4⟩
    by_cases h5 : M.PastSingular x
    · by_cases h6 : M.WindowLater x
      · exact Or.inr (Or.inr ⟨h1, ⟨s, [], h3⟩, h6, fun h7 => h4 ⟨h6, h7⟩⟩)
      · exact Or.inr (Or.inl ⟨h5, h6⟩)
    · exact Or.inl ⟨h1, h2, ⟨s, h3⟩, h5⟩
  -- the later states are images of these states
  have himg : ∀ r : ℚ, μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      (Cuts.cutMap M r '' {x ∈ B | (0 : ℝ) < r ∧ x ∈ Cuts.cutDom M r}) = 0 := fun r =>
    Ssnu.ssnu_image_null (fun x hx => by
      obtain ⟨-, D, hD, -⟩ := Cuts.cut_hasFDerivAt hx.2.1 hx.2.2
      exact hD.differentiableAt) hdim (measure_mono_null (sep_subset _ _) hB0)
  refine measure_mono_null ?_ (measure_iUnion_null himg)
  rintro x ⟨hx, hsp, ⟨s, l, hE⟩, hw⟩
  have hsp' : 0 < M.speed (Cuts.cutRev x) := by rwa [Cuts.cut_speed_rev]
  obtain ⟨r, hr, z, hz, s', hs'⟩ := svis_exists_rat hsp' hE
  have hzs := Cuts.cut_ap_strict hz
  have h1 : M.AfterPath r (Cuts.cutRev z) x := by
    have h2 := Cuts.cut_ap_rev (y := Cuts.cutRev x) hx hz
    rwa [Cuts.cutRev_cutRev] at h2
  refine mem_iUnion.2 ⟨r, Cuts.cutRev z, ⟨⟨hzs, ?_, ⟨s', ?_⟩, fun h2 => hw ?_⟩, hr, hzs, x, h1⟩,
    Cuts.cutMap_eq hr h1⟩
  · rw [Cuts.cut_speed_rev, Cuts.cut_speed_after hz]
    exact hsp'
  · change EndsSingular z.1 (- -z.2) s' []
    rwa [neg_neg]
  · exact svis_window_carry (x := Cuts.cutRev z) hzs hr h1 h2.1 hh hUw h2.2

/-! ### The visits before the singularity -/

/-- When the reversed orbit of `b` visits the reversed set after arbitrarily large multiples of `h`, then
`b` has a past with many visits. -/
theorem svis_past_visits {b : Conf ι ν × Conf ι ν} (hb : M.UStrict b.1) {h : ℝ} (hh : 0 < h)
    {U : Set M.UPhase} (hrec : ∀ k₀ : ℕ, ∃ k ≥ k₀, ∃ y, M.AfterPath (k * h) (Cuts.cutRev b) y ∧
      M.toPhase (M.restState y) ∈ svisRev M ⁻¹' U) (J : ℕ) :
    ∃ (k : ℕ) (y : Conf ι ν × Conf ι ν), 1 ≤ k ∧ M.UStrict y.1 ∧ M.AfterPath (k * h) y b ∧
      J ≤ M.pathVisits U h k y := by
  set S : Set ℕ := {k | 1 ≤ k ∧ ∃ y, M.AfterPath (k * h) (Cuts.cutRev b) y ∧
    M.toPhase (M.restState y) ∈ svisRev M ⁻¹' U} with hS
  have hSinf : S.Infinite := by
    refine Set.infinite_of_not_bddAbove ?_
    rintro ⟨m, hm⟩
    obtain ⟨k, hk, y, hy⟩ := hrec (m + 1)
    have h1 : k ≤ m := hm ⟨by omega, y, hy⟩
    omega
  obtain ⟨A, hAS, hAJ⟩ := hSinf.exists_subset_card_eq J
  obtain ⟨k, ⟨hk1, y', hy', -⟩, hk⟩ := hSinf.exists_gt (A.sup id)
  have hAk : ∀ i ∈ A, i < k := fun i hi => (Finset.le_sup (f := id) hi).trans_lt hk
  have h1 : M.AfterPath (k * h) (Cuts.cutRev y') b := by
    have h2 := Cuts.cut_ap_rev (y := Cuts.cutRev b) hb hy'
    rwa [Cuts.cutRev_cutRev] at h2
  refine ⟨k, Cuts.cutRev y', hk1, show M.UStrict y'.1 from Cuts.cut_ap_strict hy', h1, ?_⟩
  have hinj : InjOn (fun i => k - i) (A : Set ℕ) := by
    intro i hi j hj hij
    have h2 := hAk i hi
    have h3 := hAk j hj
    simp only at hij
    omega
  rw [← hAJ, ← Finset.card_image_of_injOn hinj, ← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard ?_ ((Set.finite_Icc 1 k).subset fun i hi => ⟨hi.1, hi.2.1⟩)
  intro j hj
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 hj)
  have hik := hAk i hi
  obtain ⟨hi1, y, hy, hyU⟩ := hAS hi
  refine ⟨by omega, Nat.sub_le _ _, Cuts.cutRev y, ?_, ?_⟩
  · have hi0 : (0 : ℝ) < i * h := mul_pos (by exact_mod_cast hi1) hh
    have hik' : (i : ℝ) * h < k * h := mul_lt_mul_of_pos_right (by exact_mod_cast hik) hh
    have h2 := Cuts.cut_ap_rev (Cuts.cut_ap_strict hy)
      (Cuts.cut_ap_rest (y := Cuts.cutRev b) hi0 hik' hb hy hy')
    rwa [← sub_mul, ← Nat.cast_sub hik.le] at h2
  · rw [svis_toPhase_rev]
    exact hyU

/-- Almost every state that runs into a singularity soon has visited a given open subset of the phase
space arbitrarily often in the past. -/
theorem singular_visits (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs)
    (hs : M.Settled) {U : Set M.UPhase} (hU : IsOpen U)
    (hne : ∃ x : Conf ι ν × Conf ι ν, M.UStrict x.1 ∧ 0 < M.speed x ∧ M.toPhase (M.restState x) ∈ U)
    {h : ℝ} (hh : 0 < h) (N : ℕ) {ℓ₀ ℓ₁ : ℝ} (hℓ : 0 < ℓ₀) (J : ℕ) :
    μH[(Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1]
      {b : Conf ι ν × Conf ι ν | M.restState b ∈ M.singularSoon N ℓ₀ ℓ₁ ∧
        ¬ ∃ (k : ℕ) (y : Conf ι ν × Conf ι ν), 1 ≤ k ∧ M.UStrict y.1 ∧ M.AfterPath (k * h) y b ∧
          J ≤ M.pathVisits U h k y} = 0 := by
  have hdim : (0 : ℝ) ≤ (Module.finrank ℝ (Conf ι ν × Conf ι ν) : ℝ) - 1 := by
    have h1 : (1 : ℝ) ≤ Module.finrank ℝ (Conf ι ν × Conf ι ν) := by
      exact_mod_cast Cutn.cutn_finrank (ν := ν) hν hN
    linarith
  have hne' : ∃ x : Conf ι ν × Conf ι ν, M.UStrict x.1 ∧ 0 < M.speed x ∧
      M.toPhase (M.restState x) ∈ svisRev M ⁻¹' U := by
    obtain ⟨x, h1, h2, h3⟩ := hne
    refine ⟨Cuts.cutRev x, h1, by rwa [Cuts.cut_speed_rev], ?_⟩
    rw [svis_toPhase_rev, mem_preimage, svis_rev_rev]
    exact h3
  have hnull := measure_union_null
    (svis_window_null hν hN hin hs ⟨hne.choose, hne.choose_spec.1⟩ hh)
    (svis_visits hν hN hin hs (hU.preimage svis_continuous_rev) hne' hh)
  refine measure_mono_null ?_ (Ssnu.ssnu_image_null (f := Cutn.cutnFlip ι ν)
    (fun x _ => (Cutn.cutnFlip ι ν).differentiableAt) hdim hnull)
  rintro b ⟨hb, hnot⟩
  obtain ⟨h1, h2, s, l, h3⟩ := Cutn.cutn_singularSoon hb
  have h3' : EndsSingular (Cuts.cutRev b).1 (-(Cuts.cutRev b).2) s l := by
    change EndsSingular b.1 (- -b.2) s l
    rwa [neg_neg]
  refine ⟨Cuts.cutRev b, ?_, Cuts.cutRev_cutRev b⟩
  by_cases h4 : M.WindowLater (Cuts.cutRev b)
  · exact Or.inr ⟨h1, ⟨s, l, h3'⟩, h4, fun h5 => hnot (svis_past_visits h1 hh h5 J)⟩
  · exact Or.inl ⟨h1, by rwa [Cuts.cut_speed_rev], ⟨s, l, h3'⟩, h4⟩

end Svis

alias singular_visits := Svis.singular_visits

end Model

end HardBallsBox
