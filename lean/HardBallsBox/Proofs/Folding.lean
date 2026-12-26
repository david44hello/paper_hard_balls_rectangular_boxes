-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Unfolded
public import HardBallsBox.Proofs.Connected
public import HardBallsBox.Proofs.FlowDerivative
import all HardBallsBox.Proofs.Connected

/-!
# Folding

The rooftop map does not increase distances, and every folded distance is attained by a sign and a
lattice shift. Hence the unfolded configuration space is the full preimage of the configuration
space under folding, and one interior is connected exactly when the other one is.

For the last statement let `W` be the set of configurations with strict pair distances that may
touch walls. It is the image of the unfolded interior under folding. It lies between the interior
of the configuration space and the closure of that interior, and contracting the box coordinates
towards the midpoints moves compact parts of `W` into the interior. Conversely, the unfolded
interior is the union of the images of `W` under all choices of signs, and two choices that differ
in one sign share a configuration with that ball on the wall.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

/-! ### The rooftop map -/

theorem units_mul_self (σ : ℤˣ) : ((σ : ℤ) : ℝ) * ((σ : ℤ) : ℝ) = 1 := by
  rcases Int.units_eq_one_or σ with h | h <;> simp [h]

theorem abs_units (σ : ℤˣ) : |((σ : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or σ with h | h <;> simp [h]

theorem fold_le (a x : ℝ) (n : ℤ) : fold a x ≤ |x - 2 * n * a| :=
  ciInf_le ⟨0, by rintro _ ⟨m, rfl⟩; exact abs_nonneg _⟩ n

theorem fold_nonneg (a x : ℝ) : 0 ≤ fold a x := le_ciInf fun _ => abs_nonneg _

/-- The infimum is attained at the nearest lattice point. -/
theorem fold_eq_round {a : ℝ} (ha : 0 < a) (x : ℝ) :
    fold a x = |x - 2 * (round (x / (2 * a)) : ℤ) * a| := by
  refine le_antisymm (fold_le a x _) (le_ciInf fun n => ?_)
  have h2a : 0 < 2 * a := by linarith
  have key : ∀ m : ℤ, |x - 2 * m * a| = 2 * a * |x / (2 * a) - m| := by
    intro m
    rw [← abs_of_pos h2a, ← abs_mul, abs_of_pos h2a]
    congr 1
    field_simp
  rw [key, key]
  exact mul_le_mul_of_nonneg_left (round_le _ _) h2a.le

theorem fold_le_self {a : ℝ} (ha : 0 < a) (x : ℝ) : fold a x ≤ a := by
  have h2a : 0 < 2 * a := by linarith
  have h1 := abs_sub_round (x / (2 * a))
  have h2 : |x - 2 * (round (x / (2 * a)) : ℤ) * a| =
      2 * a * |x / (2 * a) - (round (x / (2 * a)) : ℤ)| := by
    rw [← abs_of_pos h2a, ← abs_mul, abs_of_pos h2a]
    congr 1
    field_simp
  rw [fold_eq_round ha, h2]
  nlinarith

/-- Every number is its folded value up to a sign and a lattice shift. -/
theorem exists_eq_fold {a : ℝ} (ha : 0 < a) (x : ℝ) :
    ∃ (σ : ℤˣ) (n : ℤ), x = ((σ : ℤ) : ℝ) * fold a x + 2 * n * a := by
  rw [fold_eq_round ha]
  set k : ℤ := round (x / (2 * a))
  rcases le_total 0 (x - 2 * k * a) with h | h
  · exact ⟨1, k, by rw [abs_of_nonneg h]; simp⟩
  · exact ⟨-1, k, by rw [abs_of_nonpos h]; simp⟩

theorem fold_of_mem {a x : ℝ} (h0 : 0 ≤ x) (h1 : x ≤ a) : fold a x = x := by
  refine le_antisymm (by simpa [abs_of_nonneg h0] using fold_le a x 0) (le_ciInf fun n => ?_)
  rcases le_or_gt n 0 with hn | hn
  · have : (n : ℝ) ≤ 0 := by exact_mod_cast hn
    rw [le_abs]; left; nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    rw [le_abs]; right; nlinarith

theorem fold_units_le (a x : ℝ) (σ : ℤˣ) (n : ℤ) :
    fold a (((σ : ℤ) : ℝ) * x + 2 * n * a) ≤ fold a x := by
  refine le_ciInf fun m => ?_
  have h := fold_le a (((σ : ℤ) : ℝ) * x + 2 * n * a) (σ * m + n)
  have h1 : ((σ : ℤ) : ℝ) * x + 2 * n * a - 2 * ((σ * m + n : ℤ) : ℝ) * a =
      ((σ : ℤ) : ℝ) * (x - 2 * m * a) := by push_cast; ring
  rwa [h1, abs_mul, abs_units, one_mul] at h

/-- The rooftop map is even and has the period `2 a`. -/
theorem fold_units (a x : ℝ) (σ : ℤˣ) (n : ℤ) :
    fold a (((σ : ℤ) : ℝ) * x + 2 * n * a) = fold a x := by
  refine le_antisymm (fold_units_le a x σ n) ?_
  have h := fold_units_le a (((σ : ℤ) : ℝ) * x + 2 * n * a) σ (-(σ * n))
  have h1 : ((σ : ℤ) : ℝ) * (((σ : ℤ) : ℝ) * x + 2 * n * a) + 2 * ((-(σ * n) : ℤ) : ℝ) * a = x := by
    push_cast
    linear_combination x * units_mul_self σ
  rwa [h1] at h

theorem abs_fold_sub_fold_le (a x y : ℝ) : |fold a x - fold a y| ≤ |x - y| := by
  have key : ∀ u w : ℝ, fold a u - |u - w| ≤ fold a w := by
    intro u w
    refine le_ciInf fun n => ?_
    have h1 := fold_le a u n
    have h2 : |u - 2 * n * a| ≤ |u - w| + |w - 2 * n * a| := by
      have := abs_add_le (u - w) (w - 2 * n * a)
      simpa using this
    linarith
  rw [abs_sub_le_iff]
  have h1 := key x y
  have h2 := key y x
  rw [abs_sub_comm y x] at h2
  constructor <;> linarith

theorem continuous_fold (a : ℝ) : Continuous (fold a) := by
  refine (LipschitzWith.of_dist_le_mul (K := 1) fun x y => ?_).continuous
  simpa [Real.dist_eq] using abs_fold_sub_fold_le a x y

/-- Lemma 2.1. -/
theorem abs_fold_sub_fold (a : ℝ) (ha : 0 < a) (x y : ℝ) :
    IsLeast {d : ℝ | ∃ ε : ℤˣ, ∃ n : ℤ, d = |x - ((ε : ℤ) : ℝ) * y - 2 * n * a|}
      |fold a x - fold a y| := by
  constructor
  · obtain ⟨σ, n, hx⟩ := exists_eq_fold ha x
    obtain ⟨τ, m, hy⟩ := exists_eq_fold ha y
    refine ⟨σ * τ, n - σ * τ * m, ?_⟩
    have h1 : x - (((σ * τ : ℤˣ) : ℤ) : ℝ) * y - 2 * ((n - σ * τ * m : ℤ) : ℝ) * a =
        ((σ : ℤ) : ℝ) * (fold a x - fold a y) := by
      push_cast
      linear_combination hx - ((σ : ℤ) : ℝ) * ((τ : ℤ) : ℝ) * hy -
        ((σ : ℤ) : ℝ) * fold a y * units_mul_self τ
    rw [h1, abs_mul, abs_units, one_mul]
  · rintro d ⟨ε, n, rfl⟩
    have h := abs_fold_sub_fold_le a x (((ε : ℤ) : ℝ) * y + 2 * n * a)
    rw [fold_units] at h
    rwa [sub_sub]

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-! ### Folding of configurations -/

theorem width_pos {s : Fin ν} (hs : s ∈ M.box) : 0 < M.width s := by
  have := M.box_len s hs
  unfold width; linarith

theorem foldConf_box (q : Conf ι ν) (i : ι) {s : Fin ν} (hs : s ∈ M.box) :
    M.foldConf q i s = fold (M.width s) (q i s) := by simp [foldConf, hs]

theorem foldConf_periodic (q : Conf ι ν) (i : ι) {s : Fin ν} (hs : s ∉ M.box) :
    M.foldConf q i s = q i s := by simp [foldConf, hs]

theorem urel_apply (q : Conf ι ν) (i j : ι) (ε : Fin ν → ℤˣ) (n : Fin ν → ℤ) (s : Fin ν) :
    M.urel q i j ε n s = q i s - ((ε s : ℤ) : ℝ) * q j s - n s * M.period s := rfl

theorem norm_le_of_abs_le {u w : EuclideanSpace ℝ (Fin ν)} (h : ∀ s, |u s| ≤ |w s|) :
    ‖u‖ ≤ ‖w‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun s _ => ?_)
  simpa [Real.norm_eq_abs] using sq_le_sq' (by linarith [abs_nonneg (u s), abs_nonneg (w s), h s])
    (h s)

theorem exists_rel_le (q : Conf ι ν) (i j : ι) {ε : Fin ν → ℤˣ} (hε : M.IsParity ε)
    (n : Fin ν → ℤ) :
    ∃ n', M.IsShift n' ∧ ‖M.rel (M.foldConf q) i j n'‖ ≤ ‖M.urel q i j ε n‖ := by
  refine ⟨fun s => if s ∈ M.box then 0 else n s, fun s hs => by simp [hs],
    norm_le_of_abs_le fun s => ?_⟩
  rw [rel_apply, urel_apply]
  by_cases hs : s ∈ M.box
  · have h := (abs_fold_sub_fold (M.width s) (M.width_pos hs) (q i s) (q j s)).2 ⟨ε s, n s, rfl⟩
    rw [foldConf_box _ _ _ hs, foldConf_box _ _ _ hs]
    simp only [hs, ite_true, period, Int.cast_zero, zero_mul, sub_zero]
    refine h.trans_eq ?_
    congr 1; ring
  · rw [foldConf_periodic _ _ _ hs, foldConf_periodic _ _ _ hs]
    simp [hs, period, hε s hs]

theorem exists_urel_le (q : Conf ι ν) (i j : ι) {n : Fin ν → ℤ} (hn : M.IsShift n) :
    ∃ ε n', M.IsParity ε ∧ ‖M.urel q i j ε n'‖ ≤ ‖M.rel (M.foldConf q) i j n‖ := by
  have key : ∀ s, ∃ (e : ℤˣ) (m : ℤ), (s ∉ M.box → e = 1) ∧
      |q i s - ((e : ℤ) : ℝ) * q j s - m * M.period s| ≤ |M.rel (M.foldConf q) i j n s| := by
    intro s
    rw [rel_apply]
    by_cases hs : s ∈ M.box
    · obtain ⟨e, m, h⟩ := (abs_fold_sub_fold (M.width s) (M.width_pos hs) (q i s) (q j s)).1
      refine ⟨e, m, fun h => (h hs).elim, ?_⟩
      rw [foldConf_box _ _ _ hs, foldConf_box _ _ _ hs, hn s hs]
      simp only [hs, ite_true, period, Int.cast_zero, zero_mul, sub_zero]
      rw [h]
      refine le_of_eq ?_
      congr 1; ring
    · refine ⟨1, n s, fun _ => rfl, ?_⟩
      rw [foldConf_periodic _ _ _ hs, foldConf_periodic _ _ _ hs]
      simp [hs, period]
  choose e m he hem using key
  exact ⟨e, m, he, norm_le_of_abs_le hem⟩

theorem foldConf_walls (q : Conf ι ν) (i : ι) (s : Fin ν) (hs : s ∈ M.box) :
    0 ≤ M.foldConf q i s ∧ M.foldConf q i s ≤ M.width s := by
  rw [foldConf_box _ _ _ hs]
  exact ⟨fold_nonneg _ _, fold_le_self (M.width_pos hs) _⟩

theorem foldConf_of_walls {q : Conf ι ν} (h : ∀ i, ∀ s ∈ M.box, 0 ≤ q i s ∧ q i s ≤ M.width s) :
    M.foldConf q = q := by
  funext i
  ext s
  by_cases hs : s ∈ M.box
  · rw [foldConf_box _ _ _ hs, fold_of_mem (h i s hs).1 (h i s hs).2]
  · rw [foldConf_periodic _ _ _ hs]

/-- Admissible configurations with strict pair distances; walls may be touched. -/
def PairStrict (q : Conf ι ν) : Prop :=
  (∀ i, ∀ s ∈ M.box, 0 ≤ q i s ∧ q i s ≤ M.width s) ∧
  ∀ i j, i ≠ j → ∀ n, M.IsShift n → 2 * M.radius < ‖M.rel q i j n‖

/-- Lifted unfolded configurations that touch no cylinder. -/
def UAvoids (q : Conf ι ν) : Prop :=
  ∀ i j, i ≠ j → ∀ ε, M.IsParity ε → ∀ n, 2 * M.radius < ‖M.urel q i j ε n‖

theorem pairStrict_foldConf_iff (q : Conf ι ν) : M.PairStrict (M.foldConf q) ↔ M.UAvoids q := by
  constructor
  · intro h i j hij ε hε n
    obtain ⟨n', hn', h1⟩ := M.exists_rel_le q i j hε n
    exact (h.2 i j hij n' hn').trans_le h1
  · intro h
    refine ⟨M.foldConf_walls q, fun i j hij n hn => ?_⟩
    obtain ⟨ε, n', hε, h1⟩ := M.exists_urel_le q i j hn
    exact (h i j hij ε hε n').trans_le h1

theorem pairStrict_iff {q : Conf ι ν} (h : ∀ i, ∀ s ∈ M.box, 0 ≤ q i s ∧ q i s ≤ M.width s) :
    M.PairStrict q ↔ M.UAvoids q := by
  rw [← pairStrict_foldConf_iff, foldConf_of_walls M h]

theorem strict_iff (q : Conf ι ν) : M.Strict q ↔
    (∀ i, ∀ s ∈ M.box, 0 < q i s ∧ q i s < M.width s) ∧ M.PairStrict q :=
  ⟨fun h => ⟨h.1, fun i s hs => ⟨(h.1 i s hs).1.le, (h.1 i s hs).2.le⟩, h.2⟩,
    fun h => ⟨h.1, h.2.2⟩⟩

end Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} (M : Model ι ν)

/-- Corollary 2.2, in lifted coordinates. -/
theorem admissible_foldConf_iff (q : Conf ι ν) :
    M.Admissible (M.foldConf q) ↔ M.UAdmissible q := by
  constructor
  · intro h i j hij ε hε n
    obtain ⟨n', hn', h1⟩ := M.exists_rel_le q i j hε n
    exact (h.2 i j hij n' hn').trans h1
  · intro h
    refine ⟨M.foldConf_walls q, fun i j hij n hn => ?_⟩
    obtain ⟨ε, n', hε, h1⟩ := M.exists_urel_le q i j hn
    exact (h i j hij ε hε n').trans h1

namespace Model

/-! ### Maps that descend to the quotients -/

/-- A continuous family of maps of lifted configurations that respects two groups of translations
descends to the quotients. -/
theorem exists_descend {T : Type*} [TopologicalSpace T] {A B : AddSubgroup (Conf ι ν)}
    (f : T → Conf ι ν → Conf ι ν) (hf : Continuous fun x : T × Conf ι ν => f x.1 x.2)
    (h : ∀ t p q, -p + q ∈ A → -f t p + f t q ∈ B) :
    ∃ F : T × (Conf ι ν ⧸ A) → Conf ι ν ⧸ B, Continuous F ∧
      ∀ t q, F (t, QuotientAddGroup.mk q) = QuotientAddGroup.mk (f t q) := by
  refine ⟨fun x => Quotient.liftOn' x.2 (fun q => (QuotientAddGroup.mk (f x.1 q) : Conf ι ν ⧸ B))
    fun p q hpq => QuotientAddGroup.eq.2 (h _ p q (QuotientAddGroup.leftRel_apply.1 hpq)), ?_,
    fun t q => rfl⟩
  have h1 : IsOpenQuotientMap
      (Prod.map (id : T → T) (QuotientAddGroup.mk : Conf ι ν → Conf ι ν ⧸ A)) :=
    IsOpenQuotientMap.id.prodMap QuotientAddGroup.isOpenQuotientMap_mk
  rw [← h1.continuous_comp_iff]
  exact QuotientAddGroup.continuous_mk.comp hf

theorem exists_descend' {A B : AddSubgroup (Conf ι ν)}
    (f : Conf ι ν → Conf ι ν) (hf : Continuous f)
    (h : ∀ p q, -p + q ∈ A → -f p + f q ∈ B) :
    ∃ F : (Conf ι ν ⧸ A) → Conf ι ν ⧸ B, Continuous F ∧
      ∀ q, F (QuotientAddGroup.mk q) = QuotientAddGroup.mk (f q) := by
  obtain ⟨F, hF, h1⟩ := exists_descend (T := Unit) (fun _ => f) (hf.comp continuous_snd)
    fun _ => h
  exact ⟨fun x => F ((), x), hF.comp (by fun_prop), fun q => h1 () q⟩

theorem continuous_coord (i : ι) (s : Fin ν) : Continuous fun q : Conf ι ν => q i s := by fun_prop

theorem continuous_foldConf : Continuous M.foldConf := by
  refine continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
  by_cases hs : s ∈ M.box
  · simp only [hs, ite_true]
    exact (continuous_fold _).comp (continuous_coord i s)
  · simp only [hs, ite_false]
    exact continuous_coord i s

theorem foldConf_translation (p q : Conf ι ν) (h : -p + q ∈ M.utranslations) :
    -M.foldConf p + M.foldConf q ∈ M.translations := by
  refine ⟨fun s hs i => ?_, fun s hs => ?_⟩
  · obtain ⟨n, hn⟩ := h.1 s hs i
    have h1 : q i s = ((1 : ℤˣ) : ℤ) * p i s + 2 * n * M.width s := by
      simp only [Pi.add_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply] at hn
      simp only [Units.val_one, Int.cast_one]
      linear_combination hn
    simp only [Pi.add_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply]
    rw [foldConf_box _ _ _ hs, foldConf_box _ _ _ hs, h1, fold_units]
    simp
  · obtain ⟨c, hc⟩ := h.2 s hs
    refine ⟨c, fun i => ?_⟩
    obtain ⟨n, hn⟩ := hc i
    refine ⟨n, ?_⟩
    simp only [Pi.add_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply] at hn ⊢
    rw [foldConf_periodic _ _ _ hs, foldConf_periodic _ _ _ hs, hn]

theorem proj_mem_confSpace {q : Conf ι ν} : M.proj q ∈ M.confSpace ↔ M.Admissible q := by
  refine ⟨?_, fun h => ⟨q, h, rfl⟩⟩
  rintro ⟨p, hp, h⟩
  have h1 := M.admissible_add_translation (QuotientAddGroup.eq.1 h) hp
  simpa using h1

end Model

/-- Corollary 2.2, on the quotients: folding descends to a continuous map of the unfolded reduced
torus, and the unfolded configuration space is the full preimage of the configuration space. -/
theorem exists_folding : ∃ Φ : M.UReduced → M.Reduced, Continuous Φ ∧
    (∀ q, Φ (M.uproj q) = M.proj (M.foldConf q)) ∧ Φ ⁻¹' M.confSpace = M.uconfSpace := by
  obtain ⟨Φ, hΦ, h⟩ := Model.exists_descend' M.foldConf (Model.continuous_foldConf M)
    (Model.foldConf_translation M)
  refine ⟨Φ, hΦ, h, ?_⟩
  ext x
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [mem_preimage, h, Model.proj_mem_confSpace, admissible_foldConf_iff]
  refine ⟨fun hq => ⟨q, hq, rfl⟩, ?_⟩
  rintro ⟨p, hp, hpq⟩
  have h1 : M.proj (M.foldConf q) = M.proj (M.foldConf p) :=
    (h q).symm.trans ((congrArg Φ hpq.symm).trans (h p))
  rw [← admissible_foldConf_iff, ← Model.proj_mem_confSpace, h1, Model.proj_mem_confSpace,
    admissible_foldConf_iff]
  exact hp

namespace Model

/-! ### The interior of the unfolded configuration space -/

theorem uproj_mem_uconfSpace {q : Conf ι ν} : M.uproj q ∈ M.uconfSpace ↔ M.UAdmissible q := by
  obtain ⟨Φ, -, h, h1⟩ := exists_folding M
  rw [← h1, mem_preimage, h, proj_mem_confSpace, admissible_foldConf_iff]

/-- Exchanging the balls of a pair changes the relative position by signs only. -/
theorem norm_urel_swap (q : Conf ι ν) (i j : ι) (ε : Fin ν → ℤˣ) (n : Fin ν → ℤ) :
    ‖M.urel q j i ε (fun s => -(ε s * n s))‖ = ‖M.urel q i j ε n‖ := by
  have key : ∀ s, |M.urel q j i ε (fun s => -(ε s * n s)) s| = |M.urel q i j ε n s| := by
    intro s
    have h1 : M.urel q j i ε (fun s => -(ε s * n s)) s =
        -((ε s : ℤ) : ℝ) * M.urel q i j ε n s := by
      rw [urel_apply, urel_apply]
      push_cast
      linear_combination -q j s * units_mul_self (ε s)
    rw [h1, abs_mul, abs_neg, abs_units, one_mul]
  exact le_antisymm (norm_le_of_abs_le fun s => (key s).le) (norm_le_of_abs_le fun s => (key s).ge)

theorem uAvoids_iff_uStrict (q : Conf ι ν) : M.UAvoids q ↔ M.UStrict q := by
  have h0 : ∀ c : M.Contact, c.rel q = M.urel q c.e.i c.e.j c.e.ε c.n := by
    intro c; ext s; rfl
  constructor
  · intro h c
    rw [h0]
    exact h _ _ c.e.ne _ c.e.parity _
  · intro h i j hij ε hε n
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have := h ⟨⟨i, j, ε, hij, hε⟩, n, hlt⟩
      rwa [h0] at this
    · have := h ⟨⟨j, i, ε, hij.symm, hε⟩, fun s => -(ε s * n s), hlt⟩
      rw [h0] at this
      rwa [← norm_urel_swap]

theorem isOpen_uAvoids : IsOpen {q : Conf ι ν | M.UAvoids q} := by
  have h := isOpen_avoid (M := M) ∅
  convert h using 3 with q
  rw [uAvoids_iff_uStrict]
  simp [UStrict]

theorem uAvoids_of_mem_interior {q : Conf ι ν}
    (hq : q ∈ interior {q : Conf ι ν | M.UAdmissible q}) : M.UAvoids q := by
  have hadm : M.UAdmissible q := interior_subset hq
  intro i j hij ε hε n
  refine lt_of_le_of_ne (hadm i j hij ε hε n) fun h => ?_
  set d : Conf ι ν := Pi.single i (-M.urel q i j ε n) with hd
  have hc : Continuous fun t : ℝ => q + t • d := by fun_prop
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, M.UAdmissible (q + t • d) := by
    have h2 : (fun t : ℝ => q + t • d) 0 ∈ interior {q : Conf ι ν | M.UAdmissible q} := by simpa
    filter_upwards [hc.continuousAt.eventually (isOpen_interior.mem_nhds h2)] with t ht
    exact interior_subset ht
  obtain ⟨η, hη, h3⟩ := Metric.eventually_nhds_iff.1 h1
  have ht0 : 0 < min (η / 2) (1 / 2) := by positivity
  have ht1 := min_le_right (η / 2) (1 / 2 : ℝ)
  have ht2 := min_le_left (η / 2) (1 / 2 : ℝ)
  set t : ℝ := min (η / 2) (1 / 2)
  have h4 : M.UAdmissible (q + t • d) := h3 (by
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith)
  have h5 := h4 i j hij ε hε n
  have h6 : M.urel (q + t • d) i j ε n = (1 - t) • M.urel q i j ε n := by
    ext s
    simp [urel_apply, hd, Pi.single_eq_of_ne hij.symm]
    ring
  rw [h6, norm_smul, Real.norm_of_nonneg (by linarith), ← h] at h5
  have := M.radius_pos
  nlinarith

theorem interior_uconfSpace : interior M.uconfSpace = M.uproj '' {q | M.UAvoids q} := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    refine ⟨q, M.uAvoids_of_mem_interior ?_, rfl⟩
    have hc : Continuous (M.uproj) := QuotientAddGroup.continuous_mk
    refine interior_maximal ?_ (isOpen_interior.preimage hc) hx
    intro p hp
    exact (uproj_mem_uconfSpace M).1 (interior_subset hp)
  · refine interior_maximal (Set.image_mono fun q hq i j hij ε hε n => (hq i j hij ε hε n).le) ?_
    exact QuotientAddGroup.isOpenMap_coe _ M.isOpen_uAvoids

/-- Avoiding the cylinders does not depend on the lift. -/
theorem uproj_mem_interior {q : Conf ι ν} : M.uproj q ∈ interior M.uconfSpace ↔ M.UAvoids q := by
  refine ⟨fun h => M.uAvoids_of_mem_interior ?_, fun h => ?_⟩
  · have hc : Continuous (M.uproj) := QuotientAddGroup.continuous_mk
    refine interior_maximal ?_ (isOpen_interior.preimage hc) h
    intro p hp
    exact (uproj_mem_uconfSpace M).1 (interior_subset hp)
  · rw [interior_uconfSpace]; exact ⟨q, h, rfl⟩

/-! ### The set between the interior and its closure -/

/-- The classes of configurations with strict pair distances that may touch walls. -/
def midSpace : Set M.Reduced := M.proj '' {q | M.PairStrict q}

theorem interior_subset_midSpace : interior M.confSpace ⊆ M.midSpace := by
  rw [interior_confSpace]
  exact Set.image_mono fun q hq => ((M.strict_iff q).1 hq).2

/-- Folding maps the unfolded interior onto the intermediate set. -/
theorem image_interior_eq {Φ : M.UReduced → M.Reduced}
    (h : ∀ q, Φ (M.uproj q) = M.proj (M.foldConf q)) :
    Φ '' interior M.uconfSpace = M.midSpace := by
  rw [interior_uconfSpace, image_image]
  ext x
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨_, (M.pairStrict_foldConf_iff q).2 hq, (h q).symm⟩
  · rintro ⟨q, hq, rfl⟩
    refine ⟨q, (M.pairStrict_iff hq.1).1 hq, ?_⟩
    simp only
    rw [h, foldConf_of_walls M hq.1]

/-- The affine contraction of the box coordinates towards the midpoints. -/
noncomputable def shrink (t : ℝ) (q : Conf ι ν) : Conf ι ν := fun i =>
  WithLp.toLp 2 fun s => if s ∈ M.box then (1 - t) * q i s + t * (M.width s / 2) else q i s

/-- The contraction on the quotient: it moves points of the intermediate set into the interior as
long as no pair touches, which is an open condition. -/
theorem exists_shrink : ∃ F : ℝ × M.Reduced → M.Reduced, Continuous F ∧ (∀ x, F (0, x) = x) ∧
    ∃ V : Set M.Reduced, IsOpen V ∧ M.midSpace ⊆ V ∧
      ∀ t, 0 < t → t ≤ 1 → ∀ x ∈ M.midSpace, F (t, x) ∈ V → F (t, x) ∈ interior M.confSpace := by
  obtain ⟨F, hF, hF1⟩ := exists_descend (T := ℝ) (A := M.translations) (B := M.translations)
    M.shrink (by
      refine continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
      by_cases hs : s ∈ M.box
      · simp only [hs, ite_true]; fun_prop
      · simp only [hs, ite_false]; fun_prop) (by
      intro t p q h
      refine ⟨fun s hs i => ?_, fun s hs => ?_⟩
      · have h1 := h.1 s hs i
        simp only [Pi.add_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply] at h1
        simp only [Pi.add_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply, shrink, hs, ite_true]
        linear_combination (1 - t) * h1
      · simpa [shrink, hs] using h.2 s hs)
  obtain ⟨G, hG, hG1⟩ := exists_descend' (A := M.translations) (B := M.utranslations) id
    continuous_id (by
      intro p q h
      exact ⟨fun s hs i => ⟨0, by simpa using h.1 s hs i⟩, h.2⟩)
  refine ⟨F, hF, fun x => ?_, G ⁻¹' interior M.uconfSpace, isOpen_interior.preimage hG, ?_, ?_⟩
  · obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    rw [hF1]
    congr 1
    funext i; ext s
    simp [shrink]
  · rintro _ ⟨q, hq, rfl⟩
    rw [mem_preimage, hG1]
    exact (uproj_mem_interior M).2 ((M.pairStrict_iff hq.1).1 hq)
  · rintro t ht0 ht1 _ ⟨q, hq, rfl⟩ h
    rw [hF1] at h ⊢
    rw [mem_preimage, hG1] at h
    have h1 := (uproj_mem_interior M).1 h
    have hw : ∀ i, ∀ s ∈ M.box, 0 < M.shrink t q i s ∧ M.shrink t q i s < M.width s := by
      intro i s hs
      have h2 := hq.1 i s hs
      have h3 := M.width_pos hs
      have h4 : M.shrink t q i s = (1 - t) * q i s + t * (M.width s / 2) := by simp [shrink, hs]
      rw [h4]
      have h5 := mul_nonneg (sub_nonneg.2 ht1) h2.1
      have h6 := mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 h2.2)
      have h7 := mul_pos ht0 h3
      constructor <;> nlinarith
    rw [interior_confSpace]
    refine ⟨_, (M.strict_iff _).2 ⟨hw, ?_⟩, rfl⟩
    exact (M.pairStrict_iff fun i s hs => ⟨(hw i s hs).1.le, (hw i s hs).2.le⟩).2 h1

theorem midSpace_subset_closure : M.midSpace ⊆ closure (interior M.confSpace) := by
  obtain ⟨F, hF, hF0, V, hV, hWV, h⟩ := M.exists_shrink
  intro x hx
  have hc : Continuous fun t : ℝ => F (t, x) := by fun_prop
  have h1 : Tendsto (fun t : ℝ => F (t, x)) (𝓝[>] 0) (𝓝 x) := by
    have := hc.tendsto 0
    rw [hF0] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine mem_closure_of_tendsto h1 ?_
  have h2 : ∀ᶠ t : ℝ in 𝓝[>] 0, t ≤ 1 :=
    nhdsWithin_le_nhds (Iic_mem_nhds one_pos)
  filter_upwards [h1.eventually (hV.mem_nhds (hWV hx)), h2, self_mem_nhdsWithin] with t ht ht1 ht0
  exact h t ht0 ht1 x hx ht

/-- If the intermediate set is path connected, so is the interior: contract a path. -/
theorem isPathConnected_interior (hne : (interior M.confSpace).Nonempty)
    (hW : IsPathConnected M.midSpace) : IsPathConnected (interior M.confSpace) := by
  obtain ⟨F, hF, hF0, V, hV, hWV, h⟩ := M.exists_shrink
  rw [isPathConnected_iff]
  refine ⟨hne, fun x hx y hy => ?_⟩
  obtain ⟨γ, hγ⟩ := hW.joinedIn x (M.interior_subset_midSpace hx) y (M.interior_subset_midSpace hy)
  have h1 : ∀ᶠ t : ℝ in 𝓝 0, ∀ u ∈ (univ : Set unitInterval), F (t, γ u) ∈ V := by
    refine isCompact_univ.eventually_forall_of_forall_eventually fun u _ => ?_
    have hc : Continuous fun z : ℝ × unitInterval => F (z.1, γ z.2) := by fun_prop
    refine hc.continuousAt.eventually (hV.mem_nhds ?_)
    simp only
    rw [hF0]
    exact hWV (hγ u)
  obtain ⟨η, hη, h2⟩ := Metric.eventually_nhds_iff.1 h1
  set δ : ℝ := min (η / 2) 1 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδ1 : δ ≤ 1 := min_le_right _ _
  have hδη : δ < η := by have := min_le_left (η / 2) (1 : ℝ); linarith
  have h3 : ∀ t, 0 < t → t ≤ δ → ∀ u, F (t, γ u) ∈ interior M.confSpace := by
    intro t ht0 ht u
    refine h t ht0 (ht.trans hδ1) _ (hγ u) (h2 ?_ u trivial)
    rw [Real.dist_eq, sub_zero, abs_of_pos ht0]; linarith
  have h4 : ∀ u, γ u ∈ interior M.confSpace →
      JoinedIn (interior M.confSpace) (γ u) (F (δ, γ u)) := by
    intro u hu
    refine JoinedIn.ofLine (f := fun t : ℝ => F (t * δ, γ u)) (by fun_prop) (by simp [hF0])
      (by simp) ?_
    rintro _ ⟨t, ht, rfl⟩
    rcases ht.1.eq_or_lt with h0 | h0
    · simpa [← h0, hF0] using hu
    · exact h3 _ (by positivity) (by nlinarith [ht.2]) u
  have h5 := h4 0 (by simpa using hx)
  have h6 := h4 1 (by simpa using hy)
  have h7 : JoinedIn (interior M.confSpace) (F (δ, γ 0)) (F (δ, γ 1)) := by
    have hc : Continuous fun z : M.Reduced => F (δ, z) := by fun_prop
    exact ⟨⟨⟨fun u => F (δ, γ u), hc.comp γ.continuous⟩, rfl, rfl⟩,
      fun u => h3 δ hδ0 le_rfl u⟩
  have h8 := (h5.trans h7).trans h6.symm
  simpa using h8

/-! ### Signs -/

/-- The choice of a sign for every ball and every axis with walls. -/
noncomputable def signed (σ : ι × Fin ν → ℤˣ) (q : Conf ι ν) : Conf ι ν := fun i =>
  WithLp.toLp 2 fun s => if s ∈ M.box then ((σ (i, s) : ℤ) : ℝ) * q i s else q i s

theorem foldConf_signed (σ : ι × Fin ν → ℤˣ) (q : Conf ι ν) :
    M.foldConf (M.signed σ q) = M.foldConf q := by
  funext i; ext s
  by_cases hs : s ∈ M.box
  · rw [foldConf_box _ _ _ hs, foldConf_box _ _ _ hs]
    have := fold_units (M.width s) (q i s) (σ (i, s)) 0
    simpa [signed, hs] using this
  · rw [foldConf_periodic _ _ _ hs, foldConf_periodic _ _ _ hs]
    simp [signed, hs]

theorem exists_signed (σ : ι × Fin ν → ℤˣ) : ∃ G : M.Reduced → M.UReduced, Continuous G ∧
    ∀ q, G (M.proj q) = M.uproj (M.signed σ q) := by
  refine exists_descend' (M.signed σ) ?_ ?_
  · refine continuous_pi fun i => (PiLp.continuous_toLp 2 _).comp (continuous_pi fun s => ?_)
    by_cases hs : s ∈ M.box
    · simp only [hs, ite_true]; fun_prop
    · simp only [hs, ite_false]; fun_prop
  · intro p q h
    refine ⟨fun s hs i => ⟨0, ?_⟩, fun s hs => ?_⟩
    · have h1 := h.1 s hs i
      simp only [Pi.add_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply] at h1
      simp only [Pi.add_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply, signed, hs, ite_true]
      push_cast
      linear_combination ((σ (i, s) : ℤ) : ℝ) * h1
    · simpa [signed, hs] using h.2 s hs

/-- The sheet of a choice of signs. -/
noncomputable def sheet (σ : ι × Fin ν → ℤˣ) : Set M.UReduced :=
  (fun q => M.uproj (M.signed σ q)) '' {q | M.PairStrict q}

/-- The sheets cover the unfolded interior. -/
theorem iUnion_sheet : ⋃ σ, M.sheet σ = interior M.uconfSpace := by
  ext x
  rw [mem_iUnion]
  constructor
  · rintro ⟨σ, q, hq, rfl⟩
    refine (uproj_mem_interior M).2 ?_
    rw [← pairStrict_foldConf_iff, foldConf_signed, foldConf_of_walls M hq.1]
    exact hq
  · intro hx
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hq := (uproj_mem_interior M).1 hx
    have key : ∀ a : ι × Fin ν, ∃ (σ : ℤˣ) (n : ℤ), a.2 ∈ M.box →
        q a.1 a.2 = ((σ : ℤ) : ℝ) * fold (M.width a.2) (q a.1 a.2) + 2 * n * M.width a.2 := by
      intro a
      by_cases hs : a.2 ∈ M.box
      · obtain ⟨σ, n, h⟩ := exists_eq_fold (M.width_pos hs) (q a.1 a.2)
        exact ⟨σ, n, fun _ => h⟩
      · exact ⟨1, 0, fun h => (hs h).elim⟩
    choose σ n hσ using key
    refine ⟨σ, M.foldConf q, (M.pairStrict_foldConf_iff q).2 hq, QuotientAddGroup.eq.2 ?_⟩
    refine ⟨fun s hs i => ⟨n (i, s), ?_⟩, fun s hs => ⟨0, fun i => ⟨0, ?_⟩⟩⟩
    · have h1 := hσ (i, s) hs
      simp only [Pi.add_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply, signed, hs, ite_true]
      rw [foldConf_box _ _ _ hs]
      simp only at h1
      linear_combination h1
    · simp only [Pi.add_apply, Pi.neg_apply, PiLp.add_apply, PiLp.neg_apply, signed, hs, ite_false]
      rw [foldConf_periodic _ _ _ hs]
      simp

/-- Some configuration with strict pair distances has the ball `i` on the lower wall of the
axis `s`: translate all balls until one touches the wall, and exchange it with `i`. -/
theorem exists_touching (hne : (interior M.confSpace).Nonempty) (i : ι) {s : Fin ν}
    (hs : s ∈ M.box) : ∃ q, M.PairStrict q ∧ q i s = 0 := by
  rw [interior_confSpace] at hne
  obtain ⟨_, p, hp, -⟩ := hne
  have hp := (M.strict_iff p).1 hp
  have : Nonempty ι := ⟨i⟩
  obtain ⟨k, hk⟩ := Finite.exists_min fun j => p j s
  set τ : ι ≃ ι := Equiv.swap i k with hτ
  refine ⟨fun j => p (τ j) - EuclideanSpace.single s (p k s), ⟨fun j t ht => ?_,
    fun j l hjl n hn => ?_⟩, by simp [hτ]⟩
  · have h1 := hp.2.1 (τ j) t ht
    by_cases hts : t = s
    · subst hts
      have h2 := hk (τ j)
      have h3 := (hp.2.1 k t ht).1
      simp only [PiLp.sub_apply, PiLp.single_apply, ite_true]
      constructor <;> linarith
    · simpa [PiLp.single_apply, hts] using h1
  · have h1 := hp.2.2 (τ j) (τ l) (fun h => hjl (τ.injective h)) n hn
    have h2 : M.rel (fun j => p (τ j) - EuclideanSpace.single s (p k s)) j l n =
        M.rel p (τ j) (τ l) n := by
      ext t
      simp only [rel_apply, PiLp.sub_apply]
      ring
    rwa [h2]

/-- Two choices of signs that differ in one place have intersecting sheets. -/
theorem sheet_inter_update (hne : (interior M.confSpace).Nonempty) (σ : ι × Fin ν → ℤˣ)
    (a : ι × Fin ν) (e : ℤˣ) : (M.sheet σ ∩ M.sheet (Function.update σ a e)).Nonempty := by
  obtain ⟨q, hq, h⟩ : ∃ q, M.PairStrict q ∧
      M.signed (Function.update σ a e) q = M.signed σ q := by
    obtain ⟨i, s⟩ := a
    by_cases hs : s ∈ M.box
    · obtain ⟨q, hq, h0⟩ := M.exists_touching hne i hs
      refine ⟨q, hq, ?_⟩
      funext j; ext t
      by_cases hjt : (j, t) = (i, s)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hjt
        simp [signed, h0]
      · simp [signed, Function.update_of_ne hjt]
    · obtain ⟨_, hx⟩ := hne
      obtain ⟨q, hq, -⟩ := M.interior_subset_midSpace hx
      refine ⟨q, hq, ?_⟩
      funext j; ext t
      by_cases ht : t ∈ M.box
      · have hjt : (j, t) ≠ (i, s) := by
          rintro h; exact hs ((Prod.mk.inj h).2 ▸ ht)
        simp [signed, Function.update_of_ne hjt]
      · simp [signed, ht]
  exact ⟨M.uproj (M.signed σ q), ⟨q, hq, rfl⟩, q, hq, by simp only [h]⟩

theorem sheets_linked (hne : (interior M.confSpace).Nonempty) (σ σ' : ι × Fin ν → ℤˣ) :
    Relation.ReflTransGen (fun σ σ' => (M.sheet σ ∩ M.sheet σ').Nonempty) σ σ' := by
  have key : ∀ A : Finset (ι × Fin ν),
      Relation.ReflTransGen (fun σ σ' => (M.sheet σ ∩ M.sheet σ').Nonempty) σ
        (fun a => if a ∈ A then σ' a else σ a) := by
    intro A
    induction A using Finset.induction_on with
    | empty => simpa using Relation.ReflTransGen.refl
    | insert a A ha ih =>
      refine ih.tail ?_
      convert M.sheet_inter_update hne (fun a => if a ∈ A then σ' a else σ a) a (σ' a) using 3
      funext b
      by_cases hb : b = a
      · subst hb; simp
      · simp [hb]
  simpa using key Finset.univ

end Model

/-- Lemma 2.3. -/
theorem isConnected_interior_unfolded_iff (hne : (interior M.confSpace).Nonempty) :
    IsConnected (interior M.uconfSpace) ↔ IsConnected (interior M.confSpace) := by
  constructor
  · intro h
    obtain ⟨Φ, hΦ, h1, -⟩ := exists_folding M
    have : LocallyPathConnectedSpace M.UReduced := Quotient.locallyPathConnectedSpace
    have h2 := (isOpen_interior.isConnected_iff_isPathConnected.1 h).image hΦ
    rw [M.image_interior_eq h1] at h2
    exact (M.isPathConnected_interior hne h2).isConnected
  · intro h
    have hW : IsConnected M.midSpace :=
      h.subset_closure M.interior_subset_midSpace M.midSpace_subset_closure
    rw [← M.iUnion_sheet]
    refine IsConnected.iUnion_of_reflTransGen (fun σ => ?_) (M.sheets_linked hne)
    obtain ⟨G, hG, hG1⟩ := M.exists_signed σ
    have h2 := hW.image G hG.continuousOn
    rw [Model.midSpace, image_image] at h2
    simp only [hG1] at h2
    exact h2

end HardBallsBox
