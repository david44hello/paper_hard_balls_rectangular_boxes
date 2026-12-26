-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.ModeBase
public import HardBallsBox.Proofs.ModeSplitting
public import HardBallsBox.Proofs.GenericWindows
public import HardBallsBox.Proofs.TwoPoint
public import HardBallsBox.Proofs.WithinBase
public import HardBallsBox.Proofs.Distortion
public import HardBallsBox.Proofs.Stable

/-!
# The closed set of the tails of a type and the overlaps in the smaller systems

A real orbit that uses only symbols of a type gives regular orbits of all smaller systems, whose
positions come from the position of the real orbit, at which no two balls overlap. The positions of
the smaller systems at a fixed time depend continuously on the state, so a limit of such states does
not lead to an overlap.
-/

public section

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

section Image

variable {κ : Type*} [Fintype κ] [LinearOrder κ] {M' : Model κ ν}

/-- The image of an orbit in a smaller system is regular when each contact is seen or not seen there. -/
theorem viol_image {π : Conf ι ν →ₗ[ℝ] Conf κ ν} (hs : ∀ q, M.UStrict q → M'.UStrict (π q))
    {I : Set ℝ} {q v : ℝ → Conf ι ν} (hreg : M.IsURegularTrajectoryOn I q v)
    (h : ∀ τ ∈ I, ∀ c : M.Contact, c.Only (q τ) →
      (∃ c' : M'.Contact, Wnge.WngeHit π c c') ∨ Wnge.WngeMiss M' π c) :
    M'.IsURegularTrajectoryOn I (fun t => π (q t)) (fun t => π (v t)) := by
  rw [regularOn_iff] at hreg ⊢
  intro t ht
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := hreg t ht
  refine ⟨π vm, ε, hε, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h4, h5⟩ := h1 u hu
    exact ⟨congrArg π h4, by simp only [h5, map_add, map_smul]⟩
  · obtain ⟨h4, h5⟩ := h2 u hu
    exact ⟨congrArg π h4, by simp only [h5, map_add, map_smul]⟩
  · rcases h3 with ⟨h4, h5⟩ | ⟨c, h4, h5, h6⟩
    · exact Or.inl ⟨congrArg π h4, hs _ h5⟩
    · rcases h t ht c h4 with ⟨c', hc⟩ | hc
      · refine Or.inr ⟨c', hc.only _ h4, by rw [hc.inner]; exact h5, ?_⟩
        simp only [h6]
        exact (hc.out _ _).symm
      · refine Or.inl ⟨?_, hc.strict _ h4⟩
        simp only [h6]
        exact hc.out _ _

/-- The position of the smaller system at the time `T` is the image of the real position. -/
theorem viol_twoPoint [Nonempty κ] {π : Conf ι ν →ₗ[ℝ] Conf κ ν}
    (hs : ∀ q, M.UStrict q → M'.UStrict (π q)) {T : ℝ} (hT : 0 < T) {q v : ℝ → Conf ι ν}
    (hreg : M.IsURegularTrajectoryOn (Icc 0 T) q v)
    (h : ∀ τ ∈ Icc 0 T, ∀ c : M.Contact, c.Only (q τ) →
      (∃ c' : M'.Contact, Wnge.WngeHit π c c') ∨ Wnge.WngeMiss M' π c)
    (hy : (π (q 0), π (v 0)) ∈ M'.regularTo T) :
    π (q 0) + (twoPoint M' T (π (q 0), π (v 0))).2 = π (q T) := by
  have h1 := ((Twop.twoPoint_props (M := M') hT).2.2.2 _ hy (fun t => π (q t)) (fun t => π (v t))
    ⟨viol_image hs hreg h, rfl⟩).1
  rw [h1]
  simp

/-- The position part of the two-point map is continuous. -/
theorem viol_tendsto [Nonempty κ] (π : Conf ι ν →ₗ[ℝ] Conf κ ν) {T : ℝ} (hT : 0 < T)
    {x : Conf ι ν × Conf ι ν} (hx : (π x.1, π x.2) ∈ M'.regularTo T)
    {y : ℕ → Conf ι ν × Conf ι ν} (hy : Tendsto y atTop (𝓝 x)) :
    (∀ᶠ n in atTop, (π (y n).1, π (y n).2) ∈ M'.regularTo T) ∧
      Tendsto (fun n => π (y n).1 + (twoPoint M' T (π (y n).1, π (y n).2)).2) atTop
        (𝓝 (π x.1 + (twoPoint M' T (π x.1, π x.2)).2)) := by
  have hc : Continuous π := LinearMap.continuous_of_finiteDimensional π
  have h1 : Tendsto (fun n => (π (y n).1, π (y n).2)) atTop (𝓝 (π x.1, π x.2)) :=
    ((hc.comp continuous_fst).prodMk (hc.comp continuous_snd)).continuousAt.tendsto.comp hy
  obtain ⟨h2, h3, -, -⟩ := Twop.twoPoint_props (M := M') hT
  refine ⟨h1.eventually (h2.mem_nhds hx), ?_⟩
  have h4 : ContinuousAt (twoPoint M' T) (π x.1, π x.2) :=
    (h3.contDiffAt (h2.mem_nhds hx)).continuousAt
  exact ((hc.comp continuous_fst).continuousAt.tendsto.comp hy).add
    ((continuous_snd.tendsto _).comp (h4.tendsto.comp h1))

/-- The length of the image of a difference tends to zero with the images. -/
theorem viol_inner (N : Model κ ν) (π : Conf ι ν →ₗ[ℝ] Conf κ ν) {f : ℕ → Conf ι ν} {Q : Conf ι ν}
    (h : Tendsto (fun n => π (f n)) atTop (𝓝 (π Q))) :
    Tendsto (fun n => N.massInner (π (f n - Q)) (π (f n - Q))) atTop (𝓝 0) := by
  have h3 : Tendsto (fun n => π (f n - Q)) atTop (𝓝 0) := by
    have h4 := h.sub_const (π Q)
    simpa using h4
  simpa using stab_tendsto_mInner (M := N) h3 h3

end Image

/-- A word is followed by a regular orbit whose contacts are those of the word. -/
theorem viol_orbit {y : Conf ι ν × Conf ι ν} (hy : M.UStrict y.1) {s : ℝ}
    {l : List (M.Contact × ℝ)} (hF : Follows y.1 y.2 s l) :
    ∃ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Icc 0 (totalTime s l)) q v ∧
      (q 0, v 0) = y ∧ ∀ τ ∈ Icc 0 (totalTime s l), ∀ c : M.Contact, c.Only (q τ) →
        ∃ a ∈ l, a.1.e = c.e := by
  obtain ⟨q, v, h1, h2, h3⟩ := exists_glued l _ _ _ hF
  have hs : 0 < s := by
    cases l with
    | nil => exact hF.1
    | cons a l => exact hF.1
  have hT := hF.totalTime_pos
  obtain ⟨hv0, hq0⟩ := h1 0 hs
  have hq0' : q 0 = y.1 := by rw [hq0, zero_smul, add_zero]
  have h0 : M.RegularAt q v 0 := by
    refine ⟨y.2, s, hs, fun u hu => ?_, fun u hu => ?_, Or.inl ⟨hv0, by rw [hq0']; exact hy⟩⟩
    · obtain ⟨h4, h5⟩ := h1 u (by linarith [hu.2])
      exact ⟨h4, by rw [h5, hq0', sub_zero]⟩
    · obtain ⟨h4, h5⟩ := h1 u (by linarith [hu.2])
      exact ⟨h4.trans hv0.symm, by rw [h5, hq0', hv0, sub_zero]⟩
  have hreg : M.IsURegularTrajectoryOn (Icc 0 (totalTime s l)) q v := by
    rw [regularOn_iff]
    intro t ht
    rcases ht.1.eq_or_lt with rfl | h4
    · exact h0
    · exact h2 t ⟨h4, ht.2⟩
  have hend : M.UStrict (q (totalTime s l)) := by
    have h8 : q (totalTime s l) = (endState y.1 y.2 s l).1 := congrArg Prod.fst h3
    rw [h8]; exact hF.stab_strict_end
  obtain ⟨s', l', -, h5, h6, -, h7⟩ := exists_follows_of_regular hT hreg
    ((ustrict_iff _).1 (by rw [hq0']; exact hy)).2 ((ustrict_iff _).1 hend).2
  rw [hq0', hv0] at h5
  obtain ⟨rfl, rfl⟩ := h5.stab_unique _ _ _ _ _ _ hF h6
  refine ⟨q, v, hreg, Prod.ext hq0' hv0, fun τ hτ c hc => ?_⟩
  have hτ0 : 0 < τ := by
    refine lt_of_le_of_ne hτ.1 fun h8 => ?_
    rw [← h8, hq0'] at hc
    exact (hy c).ne' hc.1
  exact (h7 c.e).1 ((mem_symbolsOn_iff hreg Ioc_subset_Icc_self _).2
    ⟨τ, ⟨hτ0, hτ.2⟩, c, rfl, hc.1⟩)

/-- When the orbits of the smaller systems lead to an overlap, the state is not a limit of states with
tails of the type. -/
theorem violates_notMem {m : TailMode M} {T₀ : ℝ} (hT : 0 < T₀) {x : Conf ι ν × Conf ι ν}
    (hx : M.UStrict x.1) (h : m.Violates T₀ x) : x ∉ M.tailClosure m.symbols := by
  intro hmem
  obtain ⟨T, hTT, ⟨hr₁, hr₂⟩, Q, ⟨he₁, he₂⟩, c, hc⟩ := h
  have hT0 : 0 < T := hT.trans_le hTT
  obtain ⟨j, hj⟩ := exists_nat_ge T
  obtain ⟨y, hy, hlim⟩ := mem_closure_iff_seq_limit.1 (hmem j)
  -- the real orbits and their positions at the time `T`
  have hpos : ∀ n, ∃ q v : ℝ → Conf ι ν, M.IsURegularTrajectoryOn (Icc 0 T) q v ∧
      (q 0, v 0) = y n ∧ ∀ τ ∈ Icc 0 T, ∀ c : M.Contact, c.Only (q τ) → c.e ∈ m.symbols := by
    intro n
    obtain ⟨h1, s, l, hF, hle, hsym⟩ := hy n
    obtain ⟨q, v, h2, h3, h4⟩ := viol_orbit h1 hF
    have hsub : Icc 0 T ⊆ Icc 0 (totalTime s l) := Icc_subset_Icc_right (hj.trans hle)
    refine ⟨q, v, fun t ht => h2 t (hsub ht), h3, fun τ hτ c hc => ?_⟩
    obtain ⟨a, ha, h5⟩ := h4 τ (hsub hτ) c hc
    rw [← h5]
    exact hsym a ha
  choose q v hreg h0 hsym using hpos
  have hq0 : ∀ n, q n 0 = (y n).1 := fun n => congrArg Prod.fst (h0 n)
  have hv0 : ∀ n, v n 0 = (y n).2 := fun n => congrArg Prod.snd (h0 n)
  -- the parts of the positions converge
  have hproj : ∀ V ∈ m.parts, V ∉ m.anti →
      Tendsto (fun n => m.proj V (q n T)) atTop (𝓝 (m.proj V Q)) := by
    intro V hV hVa
    have : Nonempty V := (m.nonempty V hV).to_subtype
    obtain ⟨h1, h2⟩ := viol_tendsto (M' := m.small V) (m.proj V) hT0 (hr₁ V hV hVa) hlim
    rw [← he₁ V hV hVa] at h2
    refine h2.congr' ?_
    filter_upwards [h1] with n hn
    have h3 := viol_twoPoint (M' := m.small V) (Wnge.wnge_proj_strict m V) hT0 (hreg n)
      (fun τ hτ c hc => by
        by_cases hi : c.e.i ∈ V
        · exact Or.inl (Wnge.wnge_cluster_hit m hV (hsym n τ hτ c hc) hi)
        · exact Or.inr (Wnge.wnge_cluster_miss m hV (hsym n τ hτ c hc) hi))
      (by rw [hq0, hv0]; exact hn)
    rwa [hq0, hv0] at h3
  have hhalf : ∀ V ∈ m.anti, ∀ (hV : V.Nonempty) (b : ℤˣ),
      Tendsto (fun n => m.half V hV b (q n T)) atTop (𝓝 (m.half V hV b Q)) := by
    intro V hVa hV b
    have : Nonempty V := hV.to_subtype
    obtain ⟨h1, h2⟩ := viol_tendsto (M' := m.torus V) (m.half V hV b) hT0 (hr₂ V hVa hV b) hlim
    rw [← he₂ V hVa hV b] at h2
    refine h2.congr' ?_
    filter_upwards [h1] with n hn
    have h3 := viol_twoPoint (M' := m.torus V) (Wnge.wnge_half_strict m hVa hV b) hT0 (hreg n)
      (fun τ hτ c hc => by
        have hs := hsym n τ hτ c hc
        by_cases hi : c.e.i ∈ V ∧ c.e.ε = b • m.par V
        · obtain ⟨W, hW, hi', hj', -⟩ := id hs
          obtain rfl := Wnge.wnge_part_unique m (m.anti_sub hVa) hW hi.1 hi'
          have h9 := Wnge.wnge_half_hit m hVa hV b c.n
          rw [← Wnge.wnge_base_eq m hVa hV b hi.1 hj' hi.2] at h9
          exact Or.inl ⟨_, h9⟩
        · exact Or.inr (Wnge.wnge_half_miss m hVa hV b hs hi))
      (by rw [hq0, hv0]; exact hn)
    rwa [hq0, hv0] at h3
  -- so the positions converge
  have hne : ∀ V ∈ m.anti, V.Nonempty := fun V hV => m.nonempty V (m.anti_sub hV)
  have hQ : Tendsto (fun n => q n T) atTop (𝓝 Q) := by
    have h1 : Tendsto (fun n => M.massInner (q n T - Q) (q n T - Q)) atTop (𝓝 0) := by
      have h4 := fun n => (mode_splitting m hne).1 (q n T - Q) (q n T - Q)
      simp only [h4]
      rw [show (0 : ℝ) = ∑ V ∈ m.parts \ m.anti, (0 : ℝ) + ∑ V ∈ m.anti.attach, ∑ b : ℤˣ, (0 : ℝ) by
        simp]
      refine (tendsto_finsetSum _ fun V hV => ?_).add (tendsto_finsetSum _ fun V _ =>
        tendsto_finsetSum _ fun b _ => viol_inner (m.torus V.1) _ (hhalf V.1 V.2 _ b))
      obtain ⟨hV1, hV2⟩ := Finset.mem_sdiff.1 hV
      exact viol_inner (m.small V) _ (hproj V hV1 hV2)
    obtain ⟨K, hK, hKb⟩ := stab_norm_sq_le M
    have h5 : Tendsto (fun n => ‖q n T - Q‖ ^ 2) atTop (𝓝 0) :=
      squeeze_zero (fun n => by positivity) (fun n => hKb _) (by simpa using h1.const_mul K)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have h6 := (Real.continuous_sqrt.tendsto 0).comp h5
    simpa [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] using h6
  -- real positions have no overlap
  have hle : ∀ n, 2 * M.radius ≤ ‖c.rel (q n T)‖ := fun n => by
    obtain ⟨hadm, -⟩ := hreg n T ⟨hT0.le, le_rfl⟩
    exact hadm c.e.i c.e.j c.e.ne c.e.ε c.e.parity c.n
  have h7 : Tendsto (fun n => ‖c.rel (q n T)‖) atTop (𝓝 ‖c.rel Q‖) :=
    (c.continuous_rel.norm.tendsto Q).comp hQ
  exact absurd (ge_of_tendsto' h7 hle) (not_le.2 hc)

/-- Real orbits that use only symbols of the type are orbits of the smaller systems, and they belong to the
closed set. -/
theorem mem_tailClosure {P : Set M.Symbol} {x : Conf ι ν × Conf ι ν} (hx : M.UStrict x.1)
    {q v : ℝ → Conf ι ν} (hq : M.OrbitOf (Ici 0) q v x) (h : M.symbolsOn (Ioi 0) q v ⊆ P) :
    x ∈ M.tailClosure P := by
  intro j
  refine subset_closure ⟨hx, ?_⟩
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  obtain ⟨t, ht, hfree⟩ := Dist.exists_free_right (M := M) (q := q) (v := v)
    (show (j : ℝ) < j + 1 by linarith) fun u hu =>
      (regularOn_iff _ _ _).1 hq.1 u (hj.trans hu.1)
  have ht0 : 0 < t := hj.trans_lt ht.1
  obtain ⟨s, l, hF, hT, -⟩ := Wmea.exists_word hx hq ht0 ((ustrict_iff _).1 hfree).2
  refine ⟨s, l, hF, by rw [hT]; exact ht.1.le, fun a ha => h ?_⟩
  have h1 := (Wmea.word_symbols hx hq hF a.1.e).2 ⟨a, ha, rfl⟩
  exact symbolsOn_mono (show Ioc 0 (totalTime s l) ⊆ Ioi 0 from Ioc_subset_Ioi_self) h1

end Model

end HardBallsBox
