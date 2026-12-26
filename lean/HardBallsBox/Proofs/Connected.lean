-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.Nondegenerate

/-!
# Long sides give a connected interior

The interior of the reduced configuration space is the image of the strictly admissible lifted
configurations. For long sides every such configuration is joined to a row of equally spaced
balls, and neighbours in the row can be exchanged through the second axis.
-/

public section

namespace HardBallsBox

open Set Topology

namespace Model

variable {ι : Type*} {ν : ℕ} (M : Model ι ν)

/-- Strictly admissible lifted configurations: no wall and no other ball is touched. -/
def Strict (q : Conf ι ν) : Prop :=
  (∀ i, ∀ s ∈ M.box, 0 < q i s ∧ q i s < M.width s) ∧
  ∀ i j, i ≠ j → ∀ n, M.IsShift n → 2 * M.radius < ‖M.rel q i j n‖

theorem Strict.admissible {q : Conf ι ν} (h : M.Strict q) : M.Admissible q :=
  ⟨fun i s hs => ⟨(h.1 i s hs).1.le, (h.1 i s hs).2.le⟩, fun i j hij n hn => (h.2 i j hij n hn).le⟩

theorem abs_rel_le (q : Conf ι ν) (i j : ι) (n : Fin ν → ℤ) (s : Fin ν) :
    |q i s - q j s - n s * M.len s| ≤ ‖M.rel q i j n‖ :=
  PiLp.norm_apply_le (M.rel q i j n) s

theorem continuous_rel (i j : ι) (n : Fin ν → ℤ) : Continuous fun q : Conf ι ν => M.rel q i j n := by
  unfold rel
  fun_prop

/-- The strictly admissible configurations form an open set. -/
theorem isOpen_strict [Finite ι] : IsOpen {q : Conf ι ν | M.Strict q} := by
  classical
  have := Fintype.ofFinite ι
  rw [isOpen_iff_mem_nhds]
  intro q hq
  have h1 : ∀ᶠ p : Conf ι ν in 𝓝 q, ∀ i, ∀ s ∈ M.box, 0 < p i s ∧ p i s < M.width s := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro s
    by_cases hs : s ∈ M.box
    · have hc : Continuous fun p : Conf ι ν => p i s := by fun_prop
      filter_upwards [hc.continuousAt.eventually (lt_mem_nhds (hq.1 i s hs).1),
        hc.continuousAt.eventually (gt_mem_nhds (hq.1 i s hs).2)] with p h1 h2 _ using ⟨h1, h2⟩
    · exact Filter.Eventually.of_forall fun p h => (hs h).elim
  have h2 : ∀ᶠ p : Conf ι ν in 𝓝 q, ∀ i j, i ≠ j → ∀ n, M.IsShift n →
      2 * M.radius < ‖M.rel p i j n‖ := by
    rw [Filter.eventually_all]
    intro i
    rw [Filter.eventually_all]
    intro j
    by_cases hij : i = j
    · exact Filter.Eventually.of_forall fun p h => (h hij).elim
    -- only finitely many shifts matter near `q`
    set B : Fin ν → ℝ := fun s => |q i s - q j s| + 1 + 2 * M.radius with hB
    set K : Set (Fin ν → ℤ) := {n | ∀ s, |(n s : ℝ)| * M.len s ≤ B s} with hK
    have hKfin : K.Finite := by
      refine (Set.Finite.pi fun s : Fin ν => Set.finite_Icc (-⌈B s / M.len s⌉) ⌈B s / M.len s⌉).subset
        fun n hn s _ => ?_
      have h3 : |(n s : ℝ)| ≤ B s / M.len s := (le_div_iff₀ (M.len_pos s)).2 (hn s)
      have h4 := abs_le.1 (h3.trans (Int.le_ceil _))
      exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
    have h3 : ∀ᶠ p : Conf ι ν in 𝓝 q, ∀ n ∈ K, M.IsShift n → 2 * M.radius < ‖M.rel p i j n‖ := by
      rw [Filter.eventually_all_finite hKfin]
      intro n _
      by_cases hn : M.IsShift n
      · filter_upwards [(M.continuous_rel i j n).norm.continuousAt.eventually
          (lt_mem_nhds (hq.2 i j hij n hn))] with p hp _ using hp
      · exact Filter.Eventually.of_forall fun p h => (hn h).elim
    have h4 : ∀ᶠ p : Conf ι ν in 𝓝 q, ∀ s, |p i s - p j s| < |q i s - q j s| + 1 := by
      rw [Filter.eventually_all]
      intro s
      have hc : Continuous fun p : Conf ι ν => |p i s - p j s| := by fun_prop
      exact hc.continuousAt.eventually (gt_mem_nhds (lt_add_one _))
    filter_upwards [h3, h4] with p hp hp' _ n hn
    by_cases hnK : n ∈ K
    · exact hp n hnK hn
    · simp only [hK, Set.mem_ofPred_eq, not_forall, not_le] at hnK
      obtain ⟨s, hs⟩ := hnK
      refine lt_of_lt_of_le ?_ (M.abs_rel_le p i j n s)
      have h5 : |(n s : ℝ) * M.len s| ≤ |p i s - p j s - n s * M.len s| + |p i s - p j s| := by
        have := abs_sub (p i s - p j s - n s * M.len s) (p i s - p j s)
        simpa using this
      rw [abs_mul, abs_of_pos (M.len_pos s)] at h5
      have := hp' s
      simp only [hB] at hs
      linarith
  filter_upwards [h1, h2] with p h1 h2 using ⟨h1, h2⟩

/-- Translations change the lifted differences by a lattice shift only. -/
theorem admissible_add_translation {q h : Conf ι ν} (hh : h ∈ M.translations)
    (hq : M.Admissible q) : M.Admissible (q + h) := by
  classical
  obtain ⟨h0, h1⟩ := hh
  refine ⟨fun i s hs => by simpa [h0 s hs i] using hq.1 i s hs, fun i j hij n hn => ?_⟩
  have h2 : ∀ s, ∃ k : ℤ, h i s - h j s = k * M.len s ∧ (s ∈ M.box → k = 0) := by
    intro s
    by_cases hs : s ∈ M.box
    · exact ⟨0, by simp [h0 s hs i, h0 s hs j], fun _ => rfl⟩
    · obtain ⟨c, hc⟩ := h1 s hs
      obtain ⟨a, ha⟩ := hc i
      obtain ⟨b, hb⟩ := hc j
      exact ⟨a - b, by rw [ha, hb]; push_cast; ring, fun h => (hs h).elim⟩
  choose k hk hk0 using h2
  have h3 : M.rel (q + h) i j n = M.rel q i j (fun s => n s - k s) := by
    ext s
    have := hk s
    simp only [rel_apply, Pi.add_apply, PiLp.add_apply]
    push_cast
    linear_combination this
  rw [h3]
  exact hq.2 i j hij _ fun s hs => by simp [hn s hs, hk0 s hs]

/-- Moving the ball `i` a little against its difference vector to `j` decreases that distance. -/
theorem strict_of_mem_interior {q : Conf ι ν}
    (hq : q ∈ interior {q : Conf ι ν | M.Admissible q}) : M.Strict q := by
  classical
  have hadm : M.Admissible q := interior_subset hq
  have key : ∀ d : Conf ι ν, ∃ t : ℝ, 0 < t ∧ t < 1 ∧ M.Admissible (q + t • d) := by
    intro d
    have hc : Continuous fun t : ℝ => q + t • d := by fun_prop
    have h1 : ∀ᶠ t : ℝ in 𝓝 0, M.Admissible (q + t • d) := by
      have h2 : (fun t : ℝ => q + t • d) 0 ∈ interior {q : Conf ι ν | M.Admissible q} := by simpa
      filter_upwards [hc.continuousAt.eventually (isOpen_interior.mem_nhds h2)] with t ht
      exact interior_subset ht
    obtain ⟨ε, hε, h3⟩ := Metric.eventually_nhds_iff.1 h1
    refine ⟨min (ε / 2) (1 / 2), by positivity, by
      have := min_le_right (ε / 2) (1 / 2 : ℝ); linarith, h3 ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_pos (by positivity)]
    have := min_le_left (ε / 2) (1 / 2 : ℝ); linarith
  refine ⟨fun i s hs => ⟨?_, ?_⟩, fun i j hij n hn => ?_⟩
  · refine lt_of_le_of_ne (hadm.1 i s hs).1 fun h => ?_
    obtain ⟨t, ht, -, h1⟩ := key (Pi.single i (EuclideanSpace.single s (-1 : ℝ)))
    have := (h1.1 i s hs).1
    simp [← h] at this
    linarith
  · refine lt_of_le_of_ne (hadm.1 i s hs).2 fun h => ?_
    obtain ⟨t, ht, -, h1⟩ := key (Pi.single i (EuclideanSpace.single s (1 : ℝ)))
    have := (h1.1 i s hs).2
    simp [h] at this
    linarith
  · refine lt_of_le_of_ne (hadm.2 i j hij n hn) fun h => ?_
    obtain ⟨t, ht, ht1, h1⟩ := key (Pi.single i (-M.rel q i j n))
    have h2 := h1.2 i j hij n hn
    have h3 : M.rel (q + t • (Pi.single i (-M.rel q i j n) : Conf ι ν)) i j n =
        (1 - t) • M.rel q i j n := by
      ext s
      simp [rel_apply, Pi.single_eq_of_ne hij.symm]
      ring
    rw [h3, norm_smul, Real.norm_of_nonneg (by linarith), ← h] at h2
    have := M.radius_pos
    nlinarith

/-- The interior of the reduced configuration space consists of the classes of the strictly
admissible configurations. -/
theorem interior_confSpace [Finite ι] : interior M.confSpace = M.proj '' {q | M.Strict q} := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨q, M.strict_of_mem_interior ?_, rfl⟩
    have hc : Continuous (M.proj) := QuotientAddGroup.continuous_mk
    refine interior_maximal ?_ (isOpen_interior.preimage hc) hx
    intro p hp
    obtain ⟨p', hp', h⟩ := interior_subset hp
    have h1 : -p' + p ∈ M.translations := QuotientAddGroup.eq.1 h
    have h2 := M.admissible_add_translation h1 hp'
    simpa using h2
  · refine interior_maximal (Set.image_mono fun q hq => Strict.admissible M hq) ?_
    exact QuotientAddGroup.isOpenMap_coe _ M.isOpen_strict

/-! ### Segments of strictly admissible configurations -/

/-- On a segment between two numbers of the same weak sign, the absolute value is at least the
smaller of the absolute values at the ends. -/
theorem min_abs_le_of_mul_nonneg {u w t : ℝ} (h : 0 ≤ u * w) (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    min |u| |w| ≤ |(1 - t) * u + t * w| := by
  rcases mul_nonneg_iff.1 h with ⟨hu, hw⟩ | ⟨hu, hw⟩
  · rw [abs_of_nonneg hu, abs_of_nonneg hw, abs_of_nonneg (by nlinarith)]
    rcases min_cases u w with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2] <;> nlinarith
  · rw [abs_of_nonpos hu, abs_of_nonpos hw, abs_of_nonpos (by nlinarith)]
    rcases min_cases (-u) (-w) with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> rw [h2] <;> nlinarith

/-- A configuration strictly between the walls, in which every pair is separated along some axis,
is strictly admissible. -/
theorem strict_of_axis {q : Conf ι ν} (hw : ∀ i, ∀ s ∈ M.box, 0 < q i s ∧ q i s < M.width s)
    (h : ∀ i j, i ≠ j → ∃ s, ∀ n : ℤ, (s ∈ M.box → n = 0) →
      2 * M.radius < |q i s - q j s - n * M.len s|) : M.Strict q := by
  refine ⟨hw, fun i j hij n hn => ?_⟩
  obtain ⟨s, hs⟩ := h i j hij
  exact (hs (n s) (hn s)).trans_le (M.abs_rel_le q i j n s)

/-- Two configurations are joined through classes of strictly admissible configurations. -/
def Linked (p q : Conf ι ν) : Prop := JoinedIn (M.proj '' {q | M.Strict q}) (M.proj p) (M.proj q)

theorem Linked.symm {p q : Conf ι ν} (h : M.Linked p q) : M.Linked q p := JoinedIn.symm h

theorem Linked.trans {p q r : Conf ι ν} (h : M.Linked p q) (h' : M.Linked q r) : M.Linked p r :=
  JoinedIn.trans h h'

theorem linked_of_segment {p q : Conf ι ν}
    (h : ∀ t : ℝ, 0 ≤ t → t ≤ 1 → M.Strict fun i => (1 - t) • p i + t • q i) : M.Linked p q := by
  have hc : Continuous fun t : unitInterval =>
      M.proj fun i => (1 - (t : ℝ)) • p i + (t : ℝ) • q i := by
    refine QuotientAddGroup.continuous_mk.comp ?_
    fun_prop
  refine ⟨⟨⟨_, hc⟩, by simp, by simp⟩, fun t => ⟨_, h t t.2.1 t.2.2, rfl⟩⟩

theorem linked_of_translation {p q : Conf ι ν} (hq : M.Strict q) (h : -p + q ∈ M.translations) :
    M.Linked p q := by
  have : M.proj p = M.proj q := QuotientAddGroup.eq.2 h
  unfold Linked
  rw [this]
  exact JoinedIn.refl ⟨q, hq, rfl⟩

/-- The value along a segment between two points strictly between the walls. -/
theorem between_of_segment {a b w t : ℝ} (ha : 0 < a ∧ a < w) (hb : 0 < b ∧ b < w) (h0 : 0 ≤ t)
    (h1 : t ≤ 1) : 0 < (1 - t) * a + t * b ∧ (1 - t) * a + t * b < w := by
  rcases h0.eq_or_lt with rfl | h0
  · simpa using ha
  · constructor
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) ha.1.le, mul_pos h0 hb.1]
    · nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_pos.2 ha.2).le, mul_pos h0 (sub_pos.2 hb.2)]

/-! ### Slots and the exchange height -/

/-- Equally spaced slots along an axis, more than `2 r` apart, also modulo the period. -/
structure Slots (s : Fin ν) (N : ℕ) (y : Fin N → ℝ) : Prop where
  mono : StrictMono y
  wall : s ∈ M.box → ∀ a, 0 < y a ∧ y a < M.width s
  sep : ∀ a b, a ≠ b → ∀ n : ℤ, (s ∈ M.box → n = 0) → 2 * M.radius < |y a - y b - n * M.len s|
  diam : ∀ a b, y b - y a < M.len s

theorem exists_slots (s : Fin ν) {N : ℕ} (hN : 2 ≤ N) (hL : 2 * N * M.radius < M.len s) :
    ∃ y : Fin N → ℝ, M.Slots s N y := by
  have hr := M.radius_pos
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hle : ∀ a : Fin N, (a : ℝ) + 1 ≤ N := fun a => by exact_mod_cast a.2
  have hstep : ∀ a b : Fin N, a < b → (a : ℝ) + 1 ≤ b := fun a b h => by exact_mod_cast h
  by_cases hs : s ∈ M.box
  · have hw : 2 * M.radius * (N - 1) < M.width s := by unfold width; nlinarith
    have hN1 : (0 : ℝ) < N - 1 := by linarith
    set δ : ℝ := (2 * M.radius + M.width s / (N - 1)) / 2 with hδ
    have h1 : 2 * M.radius < M.width s / (N - 1) := by rw [lt_div_iff₀ hN1]; exact hw
    have hδr : 2 * M.radius < δ := by rw [hδ]; linarith
    have hδw : (N - 1) * δ < M.width s := by
      have : (N - 1) * (M.width s / (N - 1)) = M.width s := by field_simp
      rw [hδ]; nlinarith
    set η : ℝ := (M.width s - (N - 1) * δ) / 2 with hη
    have hη0 : 0 < η := by rw [hη]; linarith
    have hδ0 : 0 < δ := by linarith
    have hup : ∀ a : Fin N, (a : ℝ) * δ ≤ (N - 1) * δ := fun a => by
      have := hle a; gcongr; linarith
    have hlo : ∀ a : Fin N, (0 : ℝ) ≤ a * δ := fun a => by positivity
    have hlt : ∀ a b : Fin N, a < b → 2 * M.radius < (b : ℝ) * δ - a * δ := fun a b h => by
      have := hstep a b h; nlinarith
    refine ⟨fun a => η + a * δ, ⟨fun a b h => ?_, fun _ a => ⟨?_, ?_⟩, fun a b hab n hn => ?_,
      fun a b => ?_⟩⟩
    · have := hlt a b h; linarith
    · have := hlo a; linarith
    · have := hup a; rw [hη]; linarith
    · rw [hn hs]
      simp only [Int.cast_zero, zero_mul, sub_zero]
      rcases lt_or_gt_of_ne hab with h | h
      · have := hlt a b h; rw [abs_sub_comm, lt_abs]; left; linarith
      · have := hlt b a h; rw [lt_abs]; left; linarith
    · have h2 := hup b
      have h3 := hlo a
      have : M.width s < M.len s := by unfold width; linarith
      linarith
  · have hN0 : (0 : ℝ) < N := by linarith
    set δ : ℝ := M.len s / N with hδ
    have hδL : N * δ = M.len s := by rw [hδ]; field_simp
    have hδr : 2 * M.radius < δ := by rw [hδ, lt_div_iff₀ hN0]; linarith
    have hδ0 : 0 < δ := by linarith
    have hpos : ∀ a b : Fin N, a < b → δ ≤ (b : ℝ) * δ - a * δ := fun a b h => by
      have := hstep a b h; nlinarith
    have hdiam : ∀ a b : Fin N, (b : ℝ) * δ - a * δ ≤ M.len s - δ := fun a b => by
      have := hle b
      have h3 : (0 : ℝ) ≤ a * δ := by positivity
      nlinarith
    have hsep : ∀ a b : Fin N, a < b → ∀ n : ℤ,
        2 * M.radius < |(b : ℝ) * δ - a * δ - n * M.len s| := by
      intro a b h n
      have h1 := hpos a b h
      have h2 := hdiam a b
      have hL0 := M.len_pos s
      rcases le_or_gt n 0 with hn | hn
      · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
        rw [lt_abs]; left; nlinarith
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
        rw [lt_abs]; right; nlinarith
    refine ⟨fun a => a * δ, ⟨fun a b h => ?_, fun h => (hs h).elim, fun a b hab n _ => ?_,
      fun a b => ?_⟩⟩
    · have := hpos a b h; linarith
    · rcases lt_or_gt_of_ne hab with h | h
      · have := hsep a b h (-n)
        rw [← abs_neg]
        convert this using 2
        push_cast; ring
      · exact hsep b a h n
    · have := hdiam a b; linarith

/-- A base height and a lifting distance along an axis: a ball that is lifted passes a ball that
stays. -/
theorem exists_height (s : Fin ν) {N : ℕ} (hN : 2 ≤ N) (hL : 2 * N * M.radius < M.len s) :
    ∃ c d : ℝ, (s ∈ M.box → (0 < c ∧ c < M.width s) ∧ 0 < c + d ∧ c + d < M.width s) ∧
      ∀ n : ℤ, (s ∈ M.box → n = 0) → 2 * M.radius < |d - n * M.len s| := by
  have hr := M.radius_pos
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hL4 : 4 * M.radius < M.len s := by nlinarith
  by_cases hs : s ∈ M.box
  · have hw : 2 * M.radius < M.width s := by unfold width; linarith
    refine ⟨(M.width s - (2 * M.radius + M.width s) / 2) / 2, (2 * M.radius + M.width s) / 2,
      fun _ => ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩, fun n hn => ?_⟩
    rw [hn hs, lt_abs]; left; simp; linarith
  · refine ⟨0, M.len s / 2, fun h => (hs h).elim, fun n _ => ?_⟩
    rcases le_or_gt n 0 with hn | hn
    · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      rw [lt_abs]; left; nlinarith
    · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
      rw [lt_abs]; right; nlinarith

/-! ### Rows -/

section Rows

variable (s₀ s₁ : Fin ν) {N : ℕ} (y : Fin N → ℝ) (c : Fin ν → ℝ)

/-- The configuration with prescribed coordinates along the first axis and along the second axis,
all other coordinates being equal to those of `c`. -/
noncomputable def arrange (f g : ι → ℝ) : Conf ι ν := fun i =>
  WithLp.toLp 2 fun s => if s = s₀ then f i else if s = s₁ then g i else c s

variable {s₀ s₁ y c}

theorem arrange_first (f g : ι → ℝ) (i : ι) : arrange s₀ s₁ c f g i s₀ = f i := by
  simp [arrange]

theorem arrange_second (h01 : s₁ ≠ s₀) (f g : ι → ℝ) (i : ι) :
    arrange s₀ s₁ c f g i s₁ = g i := by
  simp [arrange, h01]

theorem arrange_segment (f g f' g' : ι → ℝ) (t : ℝ) :
    (fun i => (1 - t) • arrange s₀ s₁ c f g i + t • arrange s₀ s₁ c f' g' i) =
      arrange s₀ s₁ c (fun i => (1 - t) * f i + t * f' i) fun i => (1 - t) * g i + t * g' i := by
  funext i
  ext s
  simp only [arrange, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  split_ifs <;> ring

theorem arrange_wall (hc : ∀ s ∈ M.box, 0 < c s ∧ c s < M.width s) {f g : ι → ℝ}
    (hf : s₀ ∈ M.box → ∀ i, 0 < f i ∧ f i < M.width s₀)
    (hg : s₁ ∈ M.box → ∀ i, 0 < g i ∧ g i < M.width s₁) (i : ι) (s : Fin ν) (hs : s ∈ M.box) :
    0 < arrange s₀ s₁ c f g i s ∧ arrange s₀ s₁ c f g i s < M.width s := by
  simp only [arrange]
  split_ifs with h h'
  · subst h; exact hf hs i
  · subst h'; exact hg hs i
  · exact hc s hs

/-- Exchanging two neighbours of a row. -/
theorem linked_swap (h01 : s₁ ≠ s₀) (hy : M.Slots s₀ N y)
    (hc : ∀ s ∈ M.box, 0 < c s ∧ c s < M.width s) {d : ℝ}
    (hd : s₁ ∈ M.box → 0 < c s₁ + d ∧ c s₁ + d < M.width s₁)
    (hd' : ∀ n : ℤ, (s₁ ∈ M.box → n = 0) → 2 * M.radius < |d - n * M.len s₁|)
    (σ : ι ≃ Fin N) (a b : Fin N) (hab : (b : ℕ) = a + 1) :
    M.Linked (arrange s₀ s₁ c (fun i => y (σ i)) fun _ => c s₁)
      (arrange s₀ s₁ c (fun i => y (Equiv.swap a b (σ i))) fun _ => c s₁) := by
  classical
  have hne : a ≠ b := by intro h; rw [h] at hab; omega
  set A : ι := σ.symm a with hA
  have hσA : σ A = a := by simp [hA]
  have hiA : ∀ i, σ i = a ↔ i = A := fun i => by rw [hA, Equiv.eq_symm_apply]
  set g : ι → ℝ := fun i => if i = A then c s₁ + d else c s₁ with hg
  have hcg : s₁ ∈ M.box → ∀ _ : ι, 0 < c s₁ ∧ c s₁ < M.width s₁ := fun h _ => hc _ h
  have hgg : s₁ ∈ M.box → ∀ i, 0 < g i ∧ g i < M.width s₁ := fun h i => by
    simp only [hg]; split_ifs
    · exact hd h
    · exact hc _ h
  have hyw : ∀ τ : ι → Fin N, s₀ ∈ M.box → ∀ i, 0 < y (τ i) ∧ y (τ i) < M.width s₀ :=
    fun τ h i => hy.wall h _
  -- lifting, or lowering, one ball while the first coordinates stay in different slots
  have lift : ∀ (τ : ι → Fin N), Function.Injective τ → ∀ g₁ g₂ : ι → ℝ,
      (s₁ ∈ M.box → ∀ i, 0 < g₁ i ∧ g₁ i < M.width s₁) →
      (s₁ ∈ M.box → ∀ i, 0 < g₂ i ∧ g₂ i < M.width s₁) →
      M.Linked (arrange s₀ s₁ c (fun i => y (τ i)) g₁) (arrange s₀ s₁ c (fun i => y (τ i)) g₂) := by
    intro τ hτ g₁ g₂ h₁ h₂
    refine M.linked_of_segment fun t ht0 ht1 => ?_
    rw [arrange_segment]
    refine M.strict_of_axis (M.arrange_wall hc
      (fun h i => between_of_segment (hyw τ h i) (hyw τ h i) ht0 ht1)
      fun h i => between_of_segment (h₁ h i) (h₂ h i) ht0 ht1) fun i j hij => ⟨s₀, fun n hn => ?_⟩
    rw [arrange_first, arrange_first]
    have := hy.sep (τ i) (τ j) (fun h => hij (hτ h)) n hn
    convert this using 2
    ring
  have hinj : Function.Injective fun i => Equiv.swap a b (σ i) :=
    (Equiv.injective _).comp σ.injective
  refine Linked.trans M (lift σ σ.injective _ g hcg hgg)
    (Linked.trans M ?_ (lift _ hinj g _ hgg hcg))
  -- exchanging the first coordinates while one ball is lifted
  refine M.linked_of_segment fun t ht0 ht1 => ?_
  rw [arrange_segment]
  refine M.strict_of_axis (M.arrange_wall hc
    (fun h i => between_of_segment (hyw σ h i) (hyw (fun i => Equiv.swap a b (σ i)) h i) ht0 ht1)
    fun h i => between_of_segment (hgg h i) (hgg h i) ht0 ht1) fun i j hij => ?_
  -- a third ball stays on one side of the two slots
  have third : ∀ z : Fin N, z ≠ a → z ≠ b → ∀ p q : Fin N, (p = a ∧ q = b ∨ p = b ∧ q = a) →
      ∀ n : ℤ, (s₀ ∈ M.box → n = 0) →
      2 * M.radius < |(1 - t) * (y p - y z - n * M.len s₀) + t * (y q - y z - n * M.len s₀)| := by
    intro z hza hzb p q hpq n hn
    have hpz : p ≠ z := by rcases hpq with h | h <;> rw [h.1] <;> [exact hza.symm; exact hzb.symm]
    have hqz : q ≠ z := by rcases hpq with h | h <;> rw [h.2] <;> [exact hzb.symm; exact hza.symm]
    refine lt_of_lt_of_le (lt_min (hy.sep p z hpz n hn) (hy.sep q z hqz n hn))
      (min_abs_le_of_mul_nonneg ?_ ht0 ht1)
    have hL0 := M.len_pos s₀
    have hside : (y z < y p ∧ y z < y q) ∨ (y p < y z ∧ y q < y z) := by
      have h1 : (z : ℕ) ≠ a := fun h => hza (Fin.ext h)
      have h2 : (z : ℕ) ≠ b := fun h => hzb (Fin.ext h)
      have h3 : (z < a ∧ z < b) ∨ (a < z ∧ b < z) := by
        rcases lt_or_gt_of_ne h1 with h | h
        · left; exact ⟨h, by rw [Fin.lt_def]; omega⟩
        · right; exact ⟨h, by rw [Fin.lt_def]; omega⟩
      rcases h3 with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rcases hpq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inl ⟨hy.mono h, hy.mono h'⟩
      · exact Or.inl ⟨hy.mono h', hy.mono h⟩
      · exact Or.inr ⟨hy.mono h, hy.mono h'⟩
      · exact Or.inr ⟨hy.mono h', hy.mono h⟩
    have d1 := hy.diam z p
    have d2 := hy.diam z q
    have d3 := hy.diam p z
    have d4 := hy.diam q z
    rcases hside with ⟨h, h'⟩ | ⟨h, h'⟩
    · rcases le_or_gt n 0 with hn0 | hn0
      · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
        exact mul_nonneg (by nlinarith) (by nlinarith)
      · have : (1 : ℝ) ≤ n := by exact_mod_cast hn0
        exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by nlinarith)
    · rcases lt_or_ge n 0 with hn0 | hn0
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
        exact mul_nonneg (by nlinarith) (by nlinarith)
      · have : (0 : ℝ) ≤ n := by exact_mod_cast hn0
        exact mul_nonneg_of_nonpos_of_nonpos (by nlinarith) (by nlinarith)
  by_cases hi : σ i = a ∨ σ i = b
  · by_cases hj : σ j = a ∨ σ j = b
    · -- the two exchanged balls are separated along the second axis
      refine ⟨s₁, fun n hn => ?_⟩
      rw [arrange_second h01, arrange_second h01]
      rcases hi with hi | hi <;> rcases hj with hj | hj
      · exact (hij (σ.injective (hi.trans hj.symm))).elim
      · have h1 : i = A := (hiA i).1 hi
        have h2 : j ≠ A := fun h => hne (by rw [← hj, h, hσA])
        have := hd' n hn
        simp only [hg, h1, h2, ite_true, ite_false]
        convert this using 2; ring
      · have h1 : j = A := (hiA j).1 hj
        have h2 : i ≠ A := fun h => hne (by rw [← hi, h, hσA])
        have := hd' (-n) (fun h => by simp [hn h])
        simp only [hg, h1, h2, ite_true, ite_false]
        rw [← abs_neg]
        convert this using 2; push_cast; ring
      · exact (hij (σ.injective (hi.trans hj.symm))).elim
    · push Not at hj
      refine ⟨s₀, fun n hn => ?_⟩
      rw [arrange_first, arrange_first, Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]
      have := third (σ j) hj.1 hj.2 (σ i) (Equiv.swap a b (σ i)) (by
        rcases hi with h | h
        · left; simp [h]
        · right; simp [h]) n hn
      convert this using 2; ring
  · push Not at hi
    by_cases hj : σ j = a ∨ σ j = b
    · refine ⟨s₀, fun n hn => ?_⟩
      rw [arrange_first, arrange_first, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2]
      have := third (σ i) hi.1 hi.2 (σ j) (Equiv.swap a b (σ j)) (by
        rcases hj with h | h
        · left; simp [h]
        · right; simp [h]) (-n) (fun h => by simp [hn h])
      rw [← abs_neg]
      convert this using 2; push_cast; ring
    · push Not at hj
      refine ⟨s₀, fun n hn => ?_⟩
      rw [arrange_first, arrange_first, Equiv.swap_apply_of_ne_of_ne hi.1 hi.2,
        Equiv.swap_apply_of_ne_of_ne hj.1 hj.2]
      have := hy.sep (σ i) (σ j) (fun h => hij (σ.injective h)) n hn
      convert this using 2; ring

/-- All rows are linked. -/
theorem linked_rows (h01 : s₁ ≠ s₀) (hy : M.Slots s₀ N y)
    (hc : ∀ s ∈ M.box, 0 < c s ∧ c s < M.width s) {d : ℝ}
    (hd : s₁ ∈ M.box → 0 < c s₁ + d ∧ c s₁ + d < M.width s₁)
    (hd' : ∀ n : ℤ, (s₁ ∈ M.box → n = 0) → 2 * M.radius < |d - n * M.len s₁|)
    (σ σ' : ι ≃ Fin N) :
    M.Linked (arrange s₀ s₁ c (fun i => y (σ i)) fun _ => c s₁)
      (arrange s₀ s₁ c (fun i => y (σ' i)) fun _ => c s₁) := by
  have hrefl : ∀ σ : ι ≃ Fin N, M.Linked (arrange s₀ s₁ c (fun i => y (σ i)) fun _ => c s₁)
      (arrange s₀ s₁ c (fun i => y (σ i)) fun _ => c s₁) := by
    intro σ
    refine JoinedIn.refl ⟨_, M.strict_of_axis (M.arrange_wall hc (fun h i => hy.wall h _)
      fun h _ => hc _ h) fun i j hij => ⟨s₀, fun n hn => ?_⟩, rfl⟩
    rw [arrange_first, arrange_first]
    exact hy.sep _ _ (fun h => hij (σ.injective h)) n hn
  cases N with
  | zero =>
    have : σ = σ' := by ext i; exact (σ i).elim0
    rw [this]; exact hrefl σ'
  | succ m =>
    have key : ∀ τ : Equiv.Perm (Fin (m + 1)), ∀ σ : ι ≃ Fin (m + 1),
        M.Linked (arrange s₀ s₁ c (fun i => y (σ i)) fun _ => c s₁)
          (arrange s₀ s₁ c (fun i => y (τ (σ i))) fun _ => c s₁) := by
      intro τ
      have hτ : τ ∈ Submonoid.closure (Set.range fun i : Fin m => Equiv.swap i.castSucc i.succ) := by
        rw [Equiv.Perm.mclosure_swap_castSucc_succ]; trivial
      induction hτ using Submonoid.closure_induction with
      | mem τ hτ =>
        obtain ⟨i, rfl⟩ := hτ
        exact fun σ => M.linked_swap h01 hy hc hd hd' σ _ _ (by simp)
      | one => exact fun σ => hrefl σ
      | mul τ₁ τ₂ _ _ h₁ h₂ => exact fun σ => Linked.trans M (h₂ σ) (h₁ (σ.trans τ₂))
    have := key (σ.symm.trans σ') σ
    simpa using this

/-- Every strictly admissible configuration is linked to some row. -/
theorem exists_linked_row [Fintype ι] (h01 : s₁ ≠ s₀) (hN : N = Fintype.card ι)
    (hy : M.Slots s₀ N y) (hc : ∀ s ∈ M.box, 0 < c s ∧ c s < M.width s) (q : Conf ι ν)
    (hq : M.Strict q) :
    ∃ σ : ι ≃ Fin N, M.Linked q (arrange s₀ s₁ c (fun i => y (σ i)) fun _ => c s₁) := by
  classical
  -- a representative whose first coordinates lie in one period
  obtain ⟨p, hpq, hpd⟩ : ∃ p : Conf ι ν, -q + p ∈ M.translations ∧
      ∀ i j, p i s₀ - p j s₀ < M.len s₀ := by
    by_cases hs : s₀ ∈ M.box
    · refine ⟨q, by simp, fun i j => ?_⟩
      have h1 := hq.1 i s₀ hs
      have h2 := hq.1 j s₀ hs
      have h3 : M.width s₀ < M.len s₀ := by unfold width; have := M.radius_pos; linarith
      linarith
    · have hL := M.len_pos s₀
      have hfr : ∀ x : ℝ, Int.fract (x / M.len s₀) * M.len s₀ = x - ⌊x / M.len s₀⌋ * M.len s₀ := by
        intro x
        rw [Int.fract, sub_mul, div_mul_cancel₀ _ hL.ne']
      refine ⟨fun i => q i + EuclideanSpace.single s₀ (-(⌊q i s₀ / M.len s₀⌋ * M.len s₀)),
        ⟨fun s hs' i => ?_, fun s hs' => ⟨0, fun i => ?_⟩⟩, fun i j => ?_⟩
      · have : s ≠ s₀ := fun h => hs (h ▸ hs')
        simp [this]
      · by_cases h : s = s₀
        · subst h; exact ⟨-⌊q i s / M.len s⌋, by simp⟩
        · exact ⟨0, by simp [h]⟩
      · have h1 := Int.fract_lt_one (q i s₀ / M.len s₀)
        have h2 := Int.fract_nonneg (q j s₀ / M.len s₀)
        have h3 := hfr (q i s₀)
        have h4 := hfr (q j s₀)
        simp only [PiLp.add_apply, PiLp.single_apply, ite_true]
        nlinarith
  have hp : M.Strict p := by
    have h1 : M.proj p ∈ interior M.confSpace := by
      rw [M.interior_confSpace]
      exact ⟨q, hq, QuotientAddGroup.eq.2 hpq⟩
    refine M.strict_of_mem_interior ?_
    refine interior_maximal ?_ (isOpen_interior.preimage
      (QuotientAddGroup.continuous_mk (N := M.translations))) h1
    intro p' hp'
    obtain ⟨p'', hp'', h⟩ := interior_subset hp'
    have h2 := M.admissible_add_translation (QuotientAddGroup.eq.1 h) hp''
    simpa using h2
  -- sort the balls along the first axis
  obtain ⟨σ, hσ⟩ : ∃ σ : ι ≃ Fin N, ∀ i j, σ i < σ j → p i s₀ ≤ p j s₀ := by
    subst hN
    set e := Fintype.equivFin ι
    set f : Fin (Fintype.card ι) → ℝ := fun a => p (e.symm a) s₀ with hf
    refine ⟨e.trans (Tuple.sort f).symm, fun i j hij => ?_⟩
    have := Tuple.monotone_sort f hij.le
    simpa [hf] using this
  refine ⟨σ, Linked.trans M (M.linked_of_translation hp hpq) ?_⟩
  -- first the coordinates along the first axis, then all others
  set p₁ : Conf ι ν := fun i => WithLp.toLp 2 fun s => if s = s₀ then y (σ i) else p i s with hp₁
  have hseg : ∀ (q₁ q₂ : Conf ι ν) (t : ℝ) (i : ι) (s : Fin ν),
      ((1 - t) • q₁ i + t • q₂ i) s = (1 - t) * q₁ i s + t * q₂ i s := fun _ _ _ _ _ => by simp
  have hp₁0 : ∀ i, p₁ i s₀ = y (σ i) := fun i => by simp [hp₁]
  have hp₁s : ∀ i s, s ≠ s₀ → p₁ i s = p i s := fun i s h => by simp [hp₁, h]
  have hw₁ : ∀ i, ∀ s ∈ M.box, 0 < p₁ i s ∧ p₁ i s < M.width s := fun i s hs => by
    by_cases h : s = s₀
    · subst h; rw [hp₁0]; exact hy.wall hs _
    · rw [hp₁s i s h]; exact hp.1 i s hs
  refine Linked.trans M (q := p₁) ?_ ?_
  · refine M.linked_of_segment fun t ht0 ht1 => ⟨fun i s hs => ?_, fun i j hij n hn => ?_⟩
    · rw [hseg]; exact between_of_segment (hp.1 i s hs) (hw₁ i s hs) ht0 ht1
    set u := p i s₀ - p j s₀ - n s₀ * M.len s₀ with hu
    set w := y (σ i) - y (σ j) - n s₀ * M.len s₀ with hw
    have hrel0 : M.rel (fun i => (1 - t) • p i + t • p₁ i) i j n s₀ = (1 - t) * u + t * w := by
      rw [rel_apply, hseg, hseg, hp₁0, hp₁0, hu, hw]; ring
    have hrels : ∀ s, s ≠ s₀ →
        M.rel (fun i => (1 - t) • p i + t • p₁ i) i j n s = M.rel p i j n s := by
      intro s hs
      rw [rel_apply, rel_apply, hseg, hseg, hp₁s i s hs, hp₁s j s hs]; ring
    have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
    have hsign : 0 ≤ u * w := by
      have hL := M.len_pos s₀
      have d1 := hpd i j
      have d2 := hpd j i
      have d3 := hy.diam (σ i) (σ j)
      have d4 := hy.diam (σ j) (σ i)
      rcases lt_or_gt_of_ne hne with h | h
      · have h1 := hσ i j h
        have h2 := hy.mono h
        rcases lt_or_ge (n s₀) 0 with hn0 | hn0
        · have : (n s₀ : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn0
          exact mul_nonneg (by rw [hu]; nlinarith) (by rw [hw]; nlinarith)
        · have : (0 : ℝ) ≤ n s₀ := by exact_mod_cast hn0
          exact mul_nonneg_of_nonpos_of_nonpos (by rw [hu]; nlinarith) (by rw [hw]; nlinarith)
      · have h1 := hσ j i h
        have h2 := hy.mono h
        rcases le_or_gt (n s₀) 0 with hn0 | hn0
        · have : (n s₀ : ℝ) ≤ 0 := by exact_mod_cast hn0
          exact mul_nonneg (by rw [hu]; nlinarith) (by rw [hw]; nlinarith)
        · have : (1 : ℝ) ≤ n s₀ := by exact_mod_cast hn0
          exact mul_nonneg_of_nonpos_of_nonpos (by rw [hu]; nlinarith) (by rw [hw]; nlinarith)
    have hmin := min_abs_le_of_mul_nonneg hsign ht0 ht1
    rcases min_choice |u| |w| with h | h
    · -- the distance does not decrease
      rw [h] at hmin
      refine (hp.2 i j hij n hn).trans_le ?_
      rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun s _ => ?_)
      by_cases hs : s = s₀
      · subst hs
        rw [hrel0, Real.norm_eq_abs, Real.norm_eq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) hmin 2
      · rw [hrels s hs]
    · rw [h] at hmin
      have h1 := hy.sep _ _ hne (n s₀) (hn s₀)
      refine (h1.trans_le hmin).trans_le ?_
      rw [← hrel0]
      exact PiLp.norm_apply_le (M.rel _ i j n) s₀
  · refine M.linked_of_segment fun t ht0 ht1 => ?_
    refine M.strict_of_axis (fun i s hs => ?_) fun i j hij => ⟨s₀, fun n hn => ?_⟩
    · rw [hseg]
      exact between_of_segment (hw₁ i s hs) (M.arrange_wall hc (fun h i => hy.wall h _)
        (fun h _ => hc _ h) i s hs) ht0 ht1
    · rw [hseg, hseg, hp₁0, hp₁0, arrange_first, arrange_first]
      have := hy.sep (σ i) (σ j) (fun h => hij (σ.injective h)) n hn
      convert this using 2; ring

end Rows

/-- Long sides give a nonempty connected interior. -/
theorem isConnected_interior_of_long [Fintype ι] (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hL : ∀ s, 2 * Fintype.card ι * M.radius < M.len s) :
    IsConnected (interior M.confSpace) := by
  classical
  set s₀ : Fin ν := ⟨0, by omega⟩ with hs₀
  set s₁ : Fin ν := ⟨1, by omega⟩ with hs₁
  have h01 : s₁ ≠ s₀ := by simp [hs₀, hs₁]
  obtain ⟨y, hy⟩ := M.exists_slots s₀ hN (hL s₀)
  have hheight := fun s => M.exists_height s hN (hL s)
  choose c d hcd hd' using hheight
  have hc : ∀ s ∈ M.box, 0 < c s ∧ c s < M.width s := fun s hs => (hcd s hs).1
  set σ₀ := Fintype.equivFin ι
  rw [M.interior_confSpace]
  refine IsPathConnected.isConnected ⟨M.proj (arrange s₀ s₁ c (fun i => y (σ₀ i)) fun _ => c s₁),
    ?_, ?_⟩
  · exact (M.linked_rows h01 hy hc (fun h => (hcd s₁ h).2) (hd' s₁) σ₀ σ₀).source_mem
  · rintro _ ⟨q, hq, rfl⟩
    obtain ⟨σ, hσ⟩ := M.exists_linked_row h01 rfl hy hc q hq
    exact JoinedIn.trans (M.linked_rows h01 hy hc (fun h => (hcd s₁ h).2) (hd' s₁) σ₀ σ)
      (JoinedIn.symm hσ)

/-- **Proposition 1.3.** If every side is longer than `2 N r`, then Hypothesis (H) holds. -/
theorem hypothesisH_of_long [Fintype ι] [LinearOrder ι] (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι)
    (hL : ∀ s, 2 * Fintype.card ι * M.radius < M.len s) : M.HypothesisH := by
  intro V S hS hV
  have hr := M.radius_pos
  have hNR : (2 : ℝ) ≤ Fintype.card ι := by exact_mod_cast hN
  have hVN : (V.card : ℝ) ≤ Fintype.card ι := by exact_mod_cast Finset.card_le_univ V
  have hsub : ∀ s, 2 * Fintype.card V * (M.sub V S hS).radius < (M.sub V S hS).len s := by
    intro s
    rw [Fintype.card_coe]
    have h1 := hL s
    simp only [sub]
    split_ifs
    · nlinarith
    · nlinarith
  exact ⟨nondegenerate_of_long _ hsub,
    isConnected_interior_of_long _ hν (by rwa [Fintype.card_coe]) hsub⟩

end Model

end HardBallsBox
