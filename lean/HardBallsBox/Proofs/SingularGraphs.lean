-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.WallBase
public import HardBallsBox.Proofs.Components
public import HardBallsBox.Proofs.SimpleCrossings
public import HardBallsBox.Proofs.Conormal

/-!
# The states that run into a singularity soon lie in finitely many Lipschitz graphs

The states of a bounded region that run into a singularity after a bounded number of collisions and
a bounded path form a semialgebraic set: the positions stay in a bounded region, where only finitely
many contacts can be active, and the free flights and the reflections are given by polynomials. This
set has no interior points, because almost every state has a regular trajectory for all times. The
theorem on semialgebraic sets gives the graphs.
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open MeasureTheory Set Filter Topology
open scoped BigOperators ENNReal NNReal

/-! ### Semialgebraic functions and predicates -/

section Semialgebraic

variable {α : Type}

/-- Functions of finitely many real variables with a semialgebraic graph. -/
@[fun_prop]
def SemiFun (f : (α → ℝ) → ℝ) : Prop :=
  letI := FirstOrder.Ring.compatibleRingOfRing ℝ
  (univ : Set ℝ).DefinableFun FirstOrder.Language.ring f

/-- Predicates on finitely many real variables that define a semialgebraic set. -/
def SemiProp (P : (α → ℝ) → Prop) : Prop := IsSemialgebraic {v | P v}

theorem SemiProp.congr {P Q : (α → ℝ) → Prop} (h : SemiProp P) (hPQ : ∀ v, Q v ↔ P v) :
    SemiProp Q := by
  have : Q = P := funext fun v => propext (hPQ v)
  rwa [this]

@[fun_prop]
theorem semiFun_const (a : ℝ) : SemiFun fun _ : α → ℝ => a := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  exact FirstOrder.Language.ring.definableFun_const α (mem_univ a)

@[fun_prop]
theorem semiFun_var (i : α) : SemiFun fun v : α → ℝ => v i := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  exact Set.DefinableFun.proj _

@[fun_prop]
theorem SemiFun.add {f g : (α → ℝ) → ℝ} (hf : SemiFun f) (hg : SemiFun g) :
    SemiFun fun v => f v + g v := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  have h : (univ : Set ℝ).DefinableFun FirstOrder.Language.ring
      (FirstOrder.Language.Structure.funMap (M := ℝ) FirstOrder.Ring.addFunc) :=
    (Set.DefinableFun.fun_symbol _).of_empty
  have hm : (univ : Set ℝ).DefinableMap FirstOrder.Language.ring (fun v => ![f v, g v]) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact h.comp hm

@[fun_prop]
theorem SemiFun.mul {f g : (α → ℝ) → ℝ} (hf : SemiFun f) (hg : SemiFun g) :
    SemiFun fun v => f v * g v := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  have h : (univ : Set ℝ).DefinableFun FirstOrder.Language.ring
      (FirstOrder.Language.Structure.funMap (M := ℝ) FirstOrder.Ring.mulFunc) :=
    (Set.DefinableFun.fun_symbol _).of_empty
  have hm : (univ : Set ℝ).DefinableMap FirstOrder.Language.ring (fun v => ![f v, g v]) := by
    intro i
    fin_cases i
    · exact hf
    · exact hg
  exact h.comp hm

@[fun_prop]
theorem SemiFun.neg {f : (α → ℝ) → ℝ} (hf : SemiFun f) : SemiFun fun v => -f v := by
  have h : (fun v => -f v) = fun v => (-1) * f v := by ext v; ring
  rw [h]
  fun_prop

@[fun_prop]
theorem SemiFun.sub {f g : (α → ℝ) → ℝ} (hf : SemiFun f) (hg : SemiFun g) :
    SemiFun fun v => f v - g v := by
  have h : (fun v => f v - g v) = fun v => f v + -g v := by ext v; ring
  rw [h]
  fun_prop

@[fun_prop]
theorem SemiFun.sum {J : Type*} (A : Finset J) {f : J → (α → ℝ) → ℝ} (hf : ∀ j, SemiFun (f j)) :
    SemiFun fun v => ∑ j ∈ A, f j v := by
  classical
  induction A using Finset.induction_on with
  | empty => simpa using semiFun_const (α := α) 0
  | insert a A ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a).add ih

theorem SemiProp.and {P Q : (α → ℝ) → Prop} (hP : SemiProp P) (hQ : SemiProp Q) :
    SemiProp fun v => P v ∧ Q v := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  exact Set.Definable.inter hP hQ

theorem SemiProp.or {P Q : (α → ℝ) → Prop} (hP : SemiProp P) (hQ : SemiProp Q) :
    SemiProp fun v => P v ∨ Q v := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  exact Set.Definable.union hP hQ

theorem SemiProp.not {P : (α → ℝ) → Prop} (hP : SemiProp P) : SemiProp fun v => ¬ P v := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  exact Set.Definable.compl hP

theorem SemiProp.imp {P Q : (α → ℝ) → Prop} (hP : SemiProp P) (hQ : SemiProp Q) :
    SemiProp fun v => P v → Q v :=
  (hP.not.or hQ).congr fun _ => imp_iff_not_or

theorem semiProp_const (p : Prop) : SemiProp fun _ : α → ℝ => p := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  by_cases hp : p
  · have h : {v : α → ℝ | p} = univ := by ext v; simp [hp]
    unfold SemiProp IsSemialgebraic
    rw [h]
    exact Set.definable_univ
  · have h : {v : α → ℝ | p} = ∅ := by ext v; simp [hp]
    unfold SemiProp IsSemialgebraic
    rw [h]
    exact Set.definable_empty

theorem SemiProp.ball {J : Type*} (A : Finset J) {P : J → (α → ℝ) → Prop}
    (h : ∀ j, SemiProp (P j)) : SemiProp fun v => ∀ j ∈ A, P j v := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  have h1 := Set.definable_biInter_finset (A := (univ : Set ℝ)) (L := FirstOrder.Language.ring)
    (f := fun j => {v | P j v}) h A
  unfold SemiProp IsSemialgebraic
  convert h1 using 1
  ext v
  simp

theorem SemiProp.bex {J : Type*} (A : Finset J) {P : J → (α → ℝ) → Prop}
    (h : ∀ j, SemiProp (P j)) : SemiProp fun v => ∃ j ∈ A, P j v := by
  refine (SemiProp.ball A fun j => (h j).not).not.congr fun v => ?_
  push Not
  rfl

/-- A projection of a semialgebraic set is semialgebraic: quantification over one real variable. -/
theorem SemiProp.ex {P : (α → ℝ) → ℝ → Prop}
    (h : SemiProp fun w : α ⊕ Unit → ℝ => P (w ∘ Sum.inl) (w (Sum.inr ()))) :
    SemiProp fun v => ∃ t, P v t := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  have h1 := Set.Definable.exists_of_finite (A := (univ : Set ℝ)) (L := FirstOrder.Language.ring) h
  unfold SemiProp IsSemialgebraic
  convert h1 using 1
  ext v
  constructor
  · rintro ⟨t, ht⟩
    exact ⟨fun _ => t, ht⟩
  · rintro ⟨u, hu⟩
    exact ⟨u (), hu⟩

theorem SemiProp.all {P : (α → ℝ) → ℝ → Prop}
    (h : SemiProp fun w : α ⊕ Unit → ℝ => P (w ∘ Sum.inl) (w (Sum.inr ()))) :
    SemiProp fun v => ∀ t, P v t := by
  refine (SemiProp.ex (P := fun v t => ¬ P v t) h.not).not.congr fun v => ?_
  push Not
  rfl

/-- A function of some of the variables. -/
theorem SemiFun.left {f : (α → ℝ) → ℝ} [Finite α] (hf : SemiFun f) :
    SemiFun fun w : α ⊕ Unit → ℝ => f (w ∘ Sum.inl) := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  have hm : (univ : Set ℝ).DefinableMap FirstOrder.Language.ring
      (fun w : α ⊕ Unit → ℝ => w ∘ Sum.inl) := fun i => semiFun_var (Sum.inl i)
  exact Set.DefinableFun.comp hm hf

theorem SemiFun.eq {f g : (α → ℝ) → ℝ} (hf : SemiFun f) (hg : SemiFun g) :
    SemiProp fun v => f v = g v := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  exact Set.DefinableFun.ofPred_eq hf hg

theorem SemiFun.nonneg [Finite α] {f : (α → ℝ) → ℝ} (hf : SemiFun f) :
    SemiProp fun v => 0 ≤ f v := by
  have h1 := hf.left
  refine (SemiProp.ex (P := fun v t => f v = t * t) (SemiFun.eq h1 (by fun_prop))).congr
    fun v => ⟨fun h => ⟨√(f v), (Real.mul_self_sqrt h).symm⟩, ?_⟩
  rintro ⟨t, ht⟩
  rw [ht]
  exact mul_self_nonneg t

theorem SemiFun.le [Finite α] {f g : (α → ℝ) → ℝ} (hf : SemiFun f) (hg : SemiFun g) :
    SemiProp fun v => f v ≤ g v :=
  (hg.sub hf).nonneg.congr fun _ => sub_nonneg.symm

theorem SemiFun.lt [Finite α] {f g : (α → ℝ) → ℝ} (hf : SemiFun f) (hg : SemiFun g) :
    SemiProp fun v => f v < g v :=
  (hg.le hf).not.congr fun _ => not_le.symm

/-- A function is semialgebraic if its graph is. -/
theorem SemiProp.semiFun {f : (α → ℝ) → ℝ} {P : (Option α → ℝ) → Prop} (h : SemiProp P)
    (hP : ∀ w, P w ↔ f (w ∘ some) = w none) : SemiFun f := by
  let := FirstOrder.Ring.compatibleRingOfRing ℝ
  have h1 : f.tupleGraph = {w | P w} := by
    ext w
    exact (hP w).symm
  unfold SemiFun Set.DefinableFun
  rw [h1]
  exact h

@[fun_prop]
theorem SemiFun.sqrt [Finite α] {f : (α → ℝ) → ℝ} (hf : SemiFun f) : SemiFun fun v => √(f v) := by
  have h1 : SemiFun fun w : Option α → ℝ => f (w ∘ some) := by
    let := FirstOrder.Ring.compatibleRingOfRing ℝ
    have hm : (univ : Set ℝ).DefinableMap FirstOrder.Language.ring
        (fun w : Option α → ℝ => w ∘ some) := fun i => semiFun_var (some i)
    exact Set.DefinableFun.comp hm hf
  have h2 : SemiProp fun w : Option α → ℝ => (0 ≤ f (w ∘ some) ∧ 0 ≤ w none ∧
      w none * w none = f (w ∘ some)) ∨ (f (w ∘ some) < 0 ∧ w none = 0) :=
    (h1.nonneg.and ((semiFun_var none).nonneg.and
      (SemiFun.eq (by fun_prop) h1))).or ((h1.lt (semiFun_const 0)).and
        (SemiFun.eq (semiFun_var none) (semiFun_const 0)))
  refine h2.semiFun fun w => ?_
  rcases le_or_gt 0 (f (w ∘ some)) with h | h
  · constructor
    · rintro (⟨-, h3, h4⟩ | ⟨h3, -⟩)
      · rw [← h4, Real.sqrt_mul_self h3]
      · exact absurd h3 (not_lt.2 h)
    · intro h3
      exact Or.inl ⟨h, by rw [← h3]; exact Real.sqrt_nonneg _, by rw [← h3, Real.mul_self_sqrt h]⟩
  · rw [Real.sqrt_eq_zero_of_nonpos h.le]
    constructor
    · rintro (⟨h3, -⟩ | ⟨-, h3⟩)
      · exact absurd h3 (not_le.2 h)
      · exact h3.symm
    · exact fun h3 => Or.inr ⟨h, h3.symm⟩

/-- Linear functions are semialgebraic. -/
theorem semiFun_linear [Fintype α] (f : (α → ℝ) →ₗ[ℝ] ℝ) : SemiFun f := by
  classical
  have h : (f : (α → ℝ) → ℝ) = fun v => ∑ i, v i * f (Pi.single i 1) := by
    ext v
    rw [LinearMap.pi_apply_eq_sum_univ f v]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    congr 2
    ext j
    simp [Pi.single_apply, eq_comm]
  rw [h]
  fun_prop

end Semialgebraic

namespace Model

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

namespace Defi

/-! ### Semialgebraic families of configurations -/

section Families

variable {α : Type}

/-- Families of configurations with semialgebraic coordinates. -/
def SemiConf (q : (α → ℝ) → Conf ι ν) : Prop := ∀ i s, SemiFun fun v => q v i s

/-- Families of vectors with semialgebraic coordinates. -/
def SemiVec (y : (α → ℝ) → EuclideanSpace ℝ (Fin ν)) : Prop := ∀ s, SemiFun fun v => y v s

theorem SemiConf.left [Finite α] {q : (α → ℝ) → Conf ι ν} (hq : SemiConf q) :
    SemiConf fun w : α ⊕ Unit → ℝ => q (w ∘ Sum.inl) := fun i s => (hq i s).left

theorem SemiConf.flight {q V : (α → ℝ) → Conf ι ν} {s : (α → ℝ) → ℝ} (hq : SemiConf q)
    (hV : SemiConf V) (hs : SemiFun s) : SemiConf fun v => q v + s v • V v := fun i t =>
  (hq i t).add (hs.mul (hV i t))

theorem SemiConf.relVel {V : (α → ℝ) → Conf ι ν} (hV : SemiConf V) (e : M.Symbol) :
    SemiVec fun v => e.relVel (V v) := fun s =>
  (hV e.i s).sub ((semiFun_const _).mul (hV e.j s))

theorem SemiConf.rel {q : (α → ℝ) → Conf ι ν} (hq : SemiConf q) (c : M.Contact) :
    SemiVec fun v => c.rel (q v) := fun s => (hq.relVel c.e s).sub (semiFun_const _)

theorem SemiVec.dot {y z : (α → ℝ) → EuclideanSpace ℝ (Fin ν)} (hy : SemiVec y)
    (hz : SemiVec z) : SemiFun fun v => inner ℝ (y v) (z v) := by
  have h : (fun v => inner ℝ (y v) (z v)) = fun v => ∑ s, y v s * z v s := by
    ext v
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun s _ => by simp [mul_comm]
  rw [h]
  exact SemiFun.sum _ fun s => (hy s).mul (hz s)

theorem SemiVec.norm [Finite α] {y : (α → ℝ) → EuclideanSpace ℝ (Fin ν)} (hy : SemiVec y) :
    SemiFun fun v => ‖y v‖ := by
  have h : (fun v => ‖y v‖) = fun v => √(inner ℝ (y v) (y v)) := by
    ext v
    rw [real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg _)]
  rw [h]
  exact (hy.dot hy).sqrt

theorem SemiConf.massNorm [Finite α] {V : (α → ℝ) → Conf ι ν} (hV : SemiConf V) :
    SemiFun fun v => M.massNorm (V v) := by
  have h : SemiFun fun v => M.massInner (V v) (V v) :=
    SemiFun.sum _ fun i => (semiFun_const _).mul (SemiVec.dot (hV i) (hV i))
  exact h.sqrt

theorem SemiVec.lift {z : (α → ℝ) → EuclideanSpace ℝ (Fin ν)} (hz : SemiVec z) (e : M.Symbol) :
    SemiConf fun v => e.lift (z v) := by
  intro i t
  have h : (fun v => e.lift (z v) i t) = fun v => e.redMass * ∑ s, z v s * e.gen s i t := by
    ext v
    change (e.redMass • ∑ s, z v s • e.gen s) i t = _
    simp [Finset.sum_apply]
  rw [h]
  exact (semiFun_const _).mul (SemiFun.sum _ fun s => (hz s).mul (semiFun_const _))

theorem SemiConf.out {q V : (α → ℝ) → Conf ι ν} (hq : SemiConf q) (hV : SemiConf V)
    (c : M.Contact) : SemiConf fun v => c.out (q v) (V v) := by
  intro i t
  have h1 := (hq.rel c).lift c.e i t
  have h2 := (hq.rel c).dot (hV.relVel c.e)
  have h : (fun v => c.out (q v) (V v) i t) = fun v => V v i t -
      (2 / (2 * M.radius) ^ 2 * inner ℝ (c.rel (q v)) (c.e.relVel (V v))) *
        c.e.lift (c.rel (q v)) i t := by
    ext v
    rw [c.out_eq]
    rfl
  rw [h]
  exact (hV i t).sub (((semiFun_const _).mul h2).mul h1)

theorem SemiConf.norm_le [Finite α] {q : (α → ℝ) → Conf ι ν} (hq : SemiConf q) (R : ℝ) :
    SemiProp fun v => ‖q v‖ ≤ R := by
  rcases lt_or_ge R 0 with hR | hR
  · exact (semiProp_const False).congr fun v => iff_false_intro
      (not_le.2 (hR.trans_le (norm_nonneg _)))
  · refine (SemiProp.ball (Finset.univ : Finset ι) (P := fun i v => ‖q v i‖ ≤ R) fun i =>
      (SemiVec.norm (hq i)).le (semiFun_const R)).congr fun v => ?_
    rw [pi_norm_le_iff_of_nonneg hR]
    simp

end Families

/-! ### Finitely many contacts in a bounded region -/

variable (M) in
/-- Only finitely many contacts can be active in a bounded region. -/
theorem graphs_finite_contacts (R : ℝ) : ∃ K : Finset M.Contact, ∀ q : Conf ι ν, ‖q‖ ≤ R →
    ∀ c : M.Contact, ‖c.rel q‖ ≤ 2 * M.radius → c ∈ K := by
  classical
  set B : ℝ := 2 * R + 2 * M.radius with hB
  set K : Set M.Contact := {c | ∀ s, |(c.n s : ℝ)| * M.period s ≤ B} with hK
  have hP : ∀ s, 0 < M.period s := fun s => period_pos s
  have hKfin : K.Finite := by
    have hfin : (Set.univ.pi fun s : Fin ν =>
        Set.Icc (-⌈B / M.period s⌉) ⌈B / M.period s⌉).Finite :=
      Set.Finite.pi fun s => Set.finite_Icc _ _
    have h1 : (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ ×ˢ (Set.univ.pi fun s : Fin ν =>
        Set.Icc (-⌈B / M.period s⌉) ⌈B / M.period s⌉))) :
          Set (ι × ι × (Fin ν → ℤˣ) × (Fin ν → ℤ))).Finite :=
      Set.finite_univ.prod (Set.finite_univ.prod (Set.finite_univ.prod hfin))
    refine Set.Finite.of_finite_image (f := fun c : M.Contact => (c.e.i, c.e.j, c.e.ε, c.n))
      (h1.subset ?_) ?_
    · rintro _ ⟨c, hc, rfl⟩
      refine ⟨trivial, trivial, trivial, fun s _ => ?_⟩
      have h3 : |(c.n s : ℝ)| ≤ B / M.period s := (le_div_iff₀ (hP s)).2 (hc s)
      have h4 := abs_le.1 (h3.trans (Int.le_ceil _))
      exact ⟨by exact_mod_cast h4.1, by exact_mod_cast h4.2⟩
    · rintro ⟨⟨i, j, ε, _, _⟩, n, _⟩ _ ⟨⟨i', j', ε', _, _⟩, n', _⟩ _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      rfl
  refine ⟨hKfin.toFinset, fun p hp c hc => ?_⟩
  rw [Set.Finite.mem_toFinset]
  intro s
  have h5 : ∀ i, |p i s| ≤ ‖p‖ := fun i =>
    (PiLp.norm_apply_le (p i) s).trans (norm_le_pi_norm p i)
  have h6 : |((c.e.ε s : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or (c.e.ε s) with h | h <;> simp [h]
  have h7 : c.rel p s = p c.e.i s - ((c.e.ε s : ℤ) : ℝ) * p c.e.j s - c.n s * M.period s := rfl
  have h8 : |(c.n s : ℝ) * M.period s| ≤ |c.rel p s| + |p c.e.i s| + |p c.e.j s| := by
    have h9 : (c.n s : ℝ) * M.period s =
        -c.rel p s + p c.e.i s + -(((c.e.ε s : ℤ) : ℝ) * p c.e.j s) := by rw [h7]; ring
    rw [h9]
    refine (abs_add_three _ _ _).trans ?_
    rw [abs_neg, abs_neg, abs_mul, h6, one_mul]
  rw [abs_mul, abs_of_pos (hP s)] at h8
  have h10 := h5 c.e.i
  have h11 := h5 c.e.j
  have h12 : |c.rel p s| ≤ ‖c.rel p‖ := PiLp.norm_apply_le (c.rel p) s
  linarith

/-! ### Bounded runs into a singularity -/

/-- A free flight for the time `s` in the region `‖q‖ ≤ R`. -/
def GraphsFlight (M : Model ι ν) (R : ℝ) (q V : Conf ι ν) (s : ℝ) : Prop :=
  0 < s ∧ ∀ u, 0 < u ∧ u < s → ‖q + u • V‖ ≤ R ∧ M.UStrict (q + u • V)

/-- The state `(q, V)` flies for the time `s`, then follows at most `N` contacts from the set `K`
and ends in a singular hit. The total time is at most `τ` and all positions stay in the region
`‖q‖ ≤ R`. -/
def GraphsRun (K : Finset M.Contact) (R : ℝ) : ℕ → Conf ι ν → Conf ι ν → ℝ → ℝ → Prop
  | 0, q, V, s, τ => GraphsFlight M R q V s ∧ s ≤ τ ∧ ‖q + s • V‖ ≤ R ∧ M.SingularHit (q + s • V) V
  | N + 1, q, V, s, τ =>
      (GraphsFlight M R q V s ∧ s ≤ τ ∧ ‖q + s • V‖ ≤ R ∧ M.SingularHit (q + s • V) V) ∨
      (GraphsFlight M R q V s ∧ ∃ c ∈ K, (‖q + s • V‖ ≤ R ∧ c.Only (q + s • V)) ∧
        inner ℝ (c.rel (q + s • V)) (c.e.relVel V) < 0 ∧
        ∃ t, GraphsRun K R N (q + s • V) (c.out (q + s • V) V) t (τ - s))

section Definable

variable {α : Type} [Finite α] {K : Finset M.Contact} {R : ℝ}

theorem SemiConf.uStrict (hK : ∀ q : Conf ι ν, ‖q‖ ≤ R → ∀ c : M.Contact,
    ‖c.rel q‖ ≤ 2 * M.radius → c ∈ K) {q : (α → ℝ) → Conf ι ν} (hq : SemiConf q) :
    SemiProp fun v => ‖q v‖ ≤ R ∧ M.UStrict (q v) := by
  refine ((hq.norm_le R).and (SemiProp.ball K (P := fun c v => 2 * M.radius < ‖c.rel (q v)‖)
    fun c => (semiFun_const _).lt (hq.rel c).norm)).congr fun v => and_congr_right fun hv => ?_
  refine ⟨fun h c _ => h c, fun h c => ?_⟩
  by_contra h1
  exact h1 (h c (hK _ hv c (not_lt.1 h1)))

theorem SemiConf.only (hK : ∀ q : Conf ι ν, ‖q‖ ≤ R → ∀ c : M.Contact,
    ‖c.rel q‖ ≤ 2 * M.radius → c ∈ K) {q : (α → ℝ) → Conf ι ν} (hq : SemiConf q)
    (c : M.Contact) : SemiProp fun v => ‖q v‖ ≤ R ∧ c.Only (q v) := by
  classical
  refine ((hq.norm_le R).and (((hq.rel c).norm.eq (semiFun_const (2 * M.radius))).and
    (SemiProp.ball K (P := fun c' v => c' ≠ c → 2 * M.radius < ‖c'.rel (q v)‖)
      fun c' => (semiProp_const _).imp ((semiFun_const _).lt (hq.rel c').norm)))).congr
        fun v => and_congr_right fun hv => and_congr_right fun _ => ?_
  refine ⟨fun h c' _ => h c', fun h c' hc' => ?_⟩
  by_contra h1
  exact h1 (h c' (hK _ hv c' (not_lt.1 h1)) hc')

theorem SemiConf.singularHit (hK : ∀ q : Conf ι ν, ‖q‖ ≤ R → ∀ c : M.Contact,
    ‖c.rel q‖ ≤ 2 * M.radius → c ∈ K) {q V : (α → ℝ) → Conf ι ν} (hq : SemiConf q)
    (hV : SemiConf V) : SemiProp fun v => ‖q v‖ ≤ R ∧ M.SingularHit (q v) (V v) := by
  refine ((hq.norm_le R).and ((SemiProp.bex K (P := fun c v => ‖c.rel (q v)‖ = 2 * M.radius)
    fun c => (hq.rel c).norm.eq (semiFun_const _)).and (SemiProp.bex K
      (P := fun c v => (‖q v‖ ≤ R ∧ c.Only (q v)) ∧ inner ℝ (c.rel (q v)) (c.e.relVel (V v)) < 0)
        fun c => (hq.only hK c).and (((hq.rel c).dot (hV.relVel c.e)).lt
          (semiFun_const 0))).not)).congr fun v => and_congr_right fun hv => ?_
  refine and_congr ⟨?_, ?_⟩ (not_congr ⟨?_, ?_⟩)
  · rintro ⟨c, hc⟩
    exact ⟨c, hK _ hv c hc.le, hc⟩
  · rintro ⟨c, -, hc⟩
    exact ⟨c, hc⟩
  · rintro ⟨c, hc, hin⟩
    exact ⟨c, hK _ hv c hc.1.le, ⟨hv, hc⟩, hin⟩
  · rintro ⟨c, -, hc, hin⟩
    exact ⟨c, hc.2, hin⟩

theorem SemiConf.graphsFlight (hK : ∀ q : Conf ι ν, ‖q‖ ≤ R → ∀ c : M.Contact,
    ‖c.rel q‖ ≤ 2 * M.radius → c ∈ K) {q V : (α → ℝ) → Conf ι ν} {s : (α → ℝ) → ℝ}
    (hq : SemiConf q) (hV : SemiConf V) (hs : SemiFun s) :
    SemiProp fun v => GraphsFlight M R (q v) (V v) (s v) := by
  have h1 := hs.left
  refine ((semiFun_const 0).lt hs).and (SemiProp.all
    (P := fun v u => 0 < u ∧ u < s v → ‖q v + u • V v‖ ≤ R ∧ M.UStrict (q v + u • V v)) ?_)
  exact (((semiFun_const 0).lt (semiFun_var _)).and ((semiFun_var _).lt h1)).imp
    ((hq.left.flight hV.left (semiFun_var _)).uStrict hK)

/-- The states that run into a singularity in a bounded region form a semialgebraic family. -/
theorem semiProp_graphsRun (hK : ∀ q : Conf ι ν, ‖q‖ ≤ R → ∀ c : M.Contact,
    ‖c.rel q‖ ≤ 2 * M.radius → c ∈ K) (N : ℕ) : ∀ {α : Type} [Finite α]
    {q V : (α → ℝ) → Conf ι ν} {s τ : (α → ℝ) → ℝ}, SemiConf q → SemiConf V → SemiFun s →
    SemiFun τ → SemiProp fun v => GraphsRun K R N (q v) (V v) (s v) (τ v) := by
  induction N with
  | zero =>
    intro α _ q V s τ hq hV hs hτ
    exact (hq.graphsFlight hK hV hs).and ((hs.le hτ).and ((hq.flight hV hs).singularHit hK hV))
  | succ N ih =>
    intro α _ q V s τ hq hV hs hτ
    have hq' := hq.flight hV hs
    refine ((hq.graphsFlight hK hV hs).and ((hs.le hτ).and (hq'.singularHit hK hV))).or
      ((hq.graphsFlight hK hV hs).and (SemiProp.bex K fun c => (hq'.only hK c).and
        ((((hq'.rel c).dot (hV.relVel c.e)).lt (semiFun_const 0)).and
          (SemiProp.ex (P := fun v t => GraphsRun K R N (q v + s v • V v)
            (c.out (q v + s v • V v) (V v)) t (τ v - s v)) ?_))))
    exact ih hq'.left (hq'.out hV c).left (semiFun_var _) (hτ.sub hs).left

end Definable

/-! ### Comparison with the runs of the definition -/

theorem graphs_time_le (l : List (M.Contact × ℝ)) : ∀ (q V : Conf ι ν) (s : ℝ),
    EndsSingular q V s l → 0 < s ∧ s ≤ totalTime s l := by
  induction l with
  | nil => intro q V s h; exact ⟨h.1, by simp [totalTime]⟩
  | cons a l ih =>
    intro q V s h
    obtain ⟨h1, h2⟩ := ih _ _ _ h.2.2.2.2
    rw [totalTime_cons]
    exact ⟨h.1, by linarith⟩

theorem GraphsRun.exists_endsSingular {K : Finset M.Contact} {R : ℝ} (N : ℕ) :
    ∀ {q V : Conf ι ν} {s τ : ℝ}, GraphsRun K R N q V s τ →
      ∃ l : List (M.Contact × ℝ), EndsSingular q V s l ∧ l.length ≤ N ∧ totalTime s l ≤ τ := by
  have hlast : ∀ {q V : Conf ι ν} {s τ : ℝ} (N : ℕ), (GraphsFlight M R q V s ∧ s ≤ τ ∧
      ‖q + s • V‖ ≤ R ∧ M.SingularHit (q + s • V) V) →
      ∃ l : List (M.Contact × ℝ), EndsSingular q V s l ∧ l.length ≤ N ∧ totalTime s l ≤ τ :=
    fun N h => ⟨[], ⟨h.1.1, fun u hu => (h.1.2 u hu).2, h.2.2.2⟩, by simp,
      by simpa [totalTime] using h.2.1⟩
  induction N with
  | zero => intro q V s τ h; exact hlast 0 h
  | succ N ih =>
    intro q V s τ h
    rcases h with h | ⟨h1, c, -, ⟨-, h2⟩, h3, t, h4⟩
    · exact hlast _ h
    · obtain ⟨l, h5, h6, h7⟩ := ih h4
      refine ⟨(c, t) :: l, ⟨h1.1, fun u hu => (h1.2 u hu).2, h2, h3, h5⟩, ?_, ?_⟩
      · simpa using h6
      · rw [totalTime_cons]
        simp only
        linarith

theorem graphs_massNorm_out (c : M.Contact) {q : Conf ι ν} (h : ‖c.rel q‖ = 2 * M.radius)
    (V : Conf ι ν) : M.massNorm (c.out q V) = M.massNorm V := by
  unfold massNorm
  rw [mInner_out c q V V h]

theorem graphsRun_of_endsSingular {K : Finset M.Contact} {R C : ℝ} (hC : 0 ≤ C)
    (hK : ∀ q : Conf ι ν, ‖q‖ ≤ R → ∀ c : M.Contact, ‖c.rel q‖ ≤ 2 * M.radius → c ∈ K)
    (hCV : ∀ V : Conf ι ν, ‖V‖ ≤ C * M.massNorm V) (l : List (M.Contact × ℝ)) :
    ∀ (N : ℕ) (q V : Conf ι ν) (s τ : ℝ), EndsSingular q V s l → l.length ≤ N →
      totalTime s l ≤ τ → ‖q‖ + τ * (C * M.massNorm V) ≤ R → GraphsRun K R N q V s τ := by
  have hmove : ∀ {q V : Conf ι ν} {u τ : ℝ}, 0 ≤ u → u ≤ τ → ‖q‖ + τ * (C * M.massNorm V) ≤ R →
      ‖q + u • V‖ + (τ - u) * (C * M.massNorm V) ≤ R := by
    intro q V u τ hu huτ h
    have h1 := norm_add_le q (u • V)
    rw [norm_smul, Real.norm_of_nonneg hu] at h1
    have h2 := mul_le_mul_of_nonneg_left (hCV V) hu
    linarith
  have hin : ∀ {q V : Conf ι ν} {u τ : ℝ}, 0 ≤ u → u ≤ τ → ‖q‖ + τ * (C * M.massNorm V) ≤ R →
      ‖q + u • V‖ ≤ R := by
    intro q V u τ hu huτ h
    have h1 := hmove hu huτ h
    have h2 : 0 ≤ (τ - u) * (C * M.massNorm V) :=
      mul_nonneg (sub_nonneg.2 huτ) (mul_nonneg hC (Real.sqrt_nonneg _))
    linarith
  induction l with
  | nil =>
    intro N q V s τ h _ hτ hR
    have hsτ : s ≤ τ := by simpa [totalTime] using hτ
    have key : GraphsFlight M R q V s ∧ s ≤ τ ∧ ‖q + s • V‖ ≤ R ∧ M.SingularHit (q + s • V) V :=
      ⟨⟨h.1, fun u hu => ⟨hin hu.1.le (hu.2.le.trans hsτ) hR, h.2.1 u hu⟩⟩, hsτ,
        hin h.1.le hsτ hR, h.2.2⟩
    cases N with
    | zero => exact key
    | succ N => exact Or.inl key
  | cons a l ih =>
    intro N q V s τ h hN hτ hR
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    rw [totalTime_cons] at hτ
    obtain ⟨h6, h7⟩ := graphs_time_le l _ _ _ h5
    have hsτ : s ≤ τ := by linarith
    cases N with
    | zero => simp at hN
    | succ N =>
      refine Or.inr ⟨⟨h1, fun u hu => ⟨hin hu.1.le (hu.2.le.trans hsτ) hR, h2 u hu⟩⟩, a.1,
        hK _ (hin h1.le hsτ hR) _ h3.1.le, ⟨hin h1.le hsτ hR, h3⟩, h4, a.2,
        ih N _ _ _ _ h5 (by simpa using hN) (by linarith) ?_⟩
      rw [graphs_massNorm_out a.1 h3.1]
      exact hmove h1.le hsτ hR

/-! ### Regular trajectories do not run into a singularity -/

/-- A translation of the unfolded torus permutes the contacts. -/
theorem graphs_exists_contactEquiv {h : Conf ι ν} (hh : h ∈ M.utranslations) :
    ∃ φ : M.Contact ≃ M.Contact, ∀ (p : Conf ι ν) (c : M.Contact),
      (φ c).rel (p + h) = c.rel p ∧ (φ c).e = c.e := by
  obtain ⟨d, hd, -⟩ := exists_crossLattice hh
  refine ⟨⟨fun c => ⟨c.e, fun s => c.n s + (d c.e.i s - (c.e.ε s : ℤ) * d c.e.j s), c.lt⟩,
    fun c => ⟨c.e, fun s => c.n s - (d c.e.i s - (c.e.ε s : ℤ) * d c.e.j s), c.lt⟩, fun c => ?_,
    fun c => ?_⟩, fun p c => ⟨?_, rfl⟩⟩
  · exact Contact.ext' rfl (funext fun s => by simp)
  · exact Contact.ext' rfl (funext fun s => by simp)
  · ext s
    have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin ν) => y s) (hd c.e)
    have h2 : (h c.e.i s - d c.e.i s * M.period s) -
        ((c.e.ε s : ℤ) : ℝ) * (h c.e.j s - d c.e.j s * M.period s) = 0 := by
      rw [← crossLattice_apply d, ← crossLattice_apply d]
      exact h1
    change (p c.e.i s + h c.e.i s) - ((c.e.ε s : ℤ) : ℝ) * (p c.e.j s + h c.e.j s) -
      ((c.n s + (d c.e.i s - (c.e.ε s : ℤ) * d c.e.j s) : ℤ) : ℝ) * M.period s =
        p c.e.i s - ((c.e.ε s : ℤ) : ℝ) * p c.e.j s - c.n s * M.period s
    push_cast
    linear_combination h2

/-- Translations and changes of the speed carry regular trajectories to regular trajectories. -/
theorem graphs_regularAt_move {q v : ℝ → Conf ι ν} {h : Conf ι ν} {φ : M.Contact ≃ M.Contact}
    (hφ : ∀ (p : Conf ι ν) (c : M.Contact), (φ c).rel (p + h) = c.rel p ∧ (φ c).e = c.e) {a : ℝ}
    (ha : 0 < a) {t : ℝ} (hr : M.RegularAt q v (a * t)) :
    M.RegularAt (fun u => q (a * u) + h) (fun u => a • v (a * u)) t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := hr
  have key : a * (ε / a) = ε := mul_div_cancel₀ ε ha.ne'
  have hφ' : ∀ (p : Conf ι ν) (c : M.Contact), c.rel (p + h) = (φ.symm c).rel p := fun p c => by
    have := (hφ p (φ.symm c)).1
    rwa [φ.apply_symm_apply] at this
  refine ⟨a • vm, ε / a, by positivity, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h4, h5⟩ := h1 (a * u)
      ⟨by have := mul_lt_mul_of_pos_left hu.1 ha; rw [mul_sub, key] at this; exact this,
        mul_lt_mul_of_pos_left hu.2 ha⟩
    simp only [h4, h5, true_and]
    module
  · obtain ⟨h4, h5⟩ := h2 (a * u) ⟨mul_le_mul_of_nonneg_left hu.1 ha.le,
      by have := mul_lt_mul_of_pos_left hu.2 ha; rw [mul_add, key] at this; exact this⟩
    simp only [h4, h5, true_and]
    module
  · rcases h3 with ⟨h4, h5⟩ | ⟨c, ⟨h4, h5⟩, h6, h7⟩
    · refine Or.inl ⟨by simp only [h4], fun c => ?_⟩
      rw [hφ']
      exact h5 _
    · refine Or.inr ⟨φ c, ⟨by rw [(hφ _ c).1]; exact h4, fun c' hc' => ?_⟩, ?_, ?_⟩
      · rw [hφ']
        exact h5 _ fun h8 => hc' (by rw [← h8, φ.apply_symm_apply])
      · rw [(hφ _ c).1, (hφ (q (a * t)) c).2, map_smul, real_inner_smul_right]
        exact mul_neg_of_pos_of_neg ha h6
      · simp only [h7]
        unfold Contact.out
        rw [(hφ _ c).1, (hφ (q (a * t)) c).2, map_smul]

theorem graphs_regularAt_shift {q v : ℝ → Conf ι ν} {t₀ t : ℝ} (hr : M.RegularAt q v (t₀ + t)) :
    M.RegularAt (fun u => q (t₀ + u)) (fun u => v (t₀ + u)) t := by
  obtain ⟨vm, ε, hε, h1, h2, h3⟩ := hr
  refine ⟨vm, ε, hε, fun u hu => ?_, fun u hu => ?_, h3⟩
  · obtain ⟨h4, h5⟩ := h1 (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h4, by simp only [h5]; module⟩
  · obtain ⟨h4, h5⟩ := h2 (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
    exact ⟨h4, by simp only [h5]; module⟩

/-- As long as the free flight touches nothing, a regular trajectory follows it. -/
theorem graphs_flight {q v : ℝ → Conf ι ν} (hreg : ∀ t, M.RegularAt q v t) {t₀ s : ℝ}
    (hs : ∀ u ∈ Ioo 0 s, M.UStrict (q t₀ + u • v t₀)) :
    ∀ u ∈ Ico 0 s, q (t₀ + u) = q t₀ + u • v t₀ ∧ v (t₀ + u) = v t₀ := by
  intro T hT
  set q' : ℝ → Conf ι ν := fun u => if u < 0 then q (t₀ + u) else q t₀ + u • v t₀ with hq'
  set v' : ℝ → Conf ι ν := fun u => if u < 0 then v (t₀ + u) else v t₀ with hv'
  have hneg : ∀ u < 0, q' u = q (t₀ + u) ∧ v' u = v (t₀ + u) := fun u hu => by simp [hq', hv', hu]
  have hpos : ∀ u, 0 ≤ u → q' u = q t₀ + u • v t₀ ∧ v' u = v t₀ := fun u hu => by
    simp [hq', hv', not_lt.2 hu]
  have hreg' : ∀ τ ∈ Icc 0 T, M.RegularAt q' v' τ := by
    intro τ hτ
    obtain ⟨h1, h2⟩ := hpos τ hτ.1
    rcases hτ.1.eq_or_lt with rfl | hτ0
    · obtain ⟨vm, ε, hε, h3, -, h4⟩ := hreg t₀
      rw [zero_smul, add_zero] at h1
      refine ⟨vm, ε, hε, fun u hu => ?_, fun u hu => ?_, by rw [h1, h2]; exact h4⟩
      · obtain ⟨h5, h6⟩ := h3 (t₀ + u) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        obtain ⟨h7, h8⟩ := hneg u hu.2
        exact ⟨h8.trans h5, by rw [h7, h6, h1]; module⟩
      · obtain ⟨h7, h8⟩ := hpos u hu.1
        exact ⟨h8.trans h2.symm, by rw [h7, h1, h2]; module⟩
    · refine ⟨v t₀, τ, hτ0, fun u hu => ?_, fun u hu => ?_, Or.inl ⟨h2, ?_⟩⟩
      · obtain ⟨h7, h8⟩ := hpos u (by linarith [hu.1])
        exact ⟨h8, by rw [h7, h1]; module⟩
      · obtain ⟨h7, h8⟩ := hpos u (hτ0.le.trans hu.1)
        exact ⟨h8.trans h2.symm, by rw [h7, h1, h2]; module⟩
      · rw [h1]
        exact hs τ ⟨hτ0, hτ.2.trans_lt hT.2⟩
  obtain ⟨h0, h0'⟩ := hpos 0 le_rfl
  rw [zero_smul, add_zero] at h0
  obtain ⟨h1, h2⟩ := stab_regular_unique (T := T)
    (fun τ _ => graphs_regularAt_shift (t₀ := t₀) (hreg (t₀ + τ))) hreg'
    (by simp only [add_zero, h0]) (by simp only [add_zero, h0']) T ⟨hT.1, le_rfl⟩
  obtain ⟨h3, h4⟩ := hpos T hT.1
  exact ⟨h1.trans h3, h2.trans h4⟩

/-- The end of a free flight of a regular trajectory. -/
theorem graphs_next {q v : ℝ → Conf ι ν} (hreg : ∀ t, M.RegularAt q v t) {t₀ s : ℝ} (h0 : 0 < s)
    (hs : ∀ u ∈ Ioo 0 s, M.UStrict (q t₀ + u • v t₀)) :
    q (t₀ + s) = q t₀ + s • v t₀ ∧ (M.UStrict (q (t₀ + s)) ∨ ∃ c : M.Contact,
      c.Only (q (t₀ + s)) ∧ inner ℝ (c.rel (q (t₀ + s))) (c.e.relVel (v t₀)) < 0 ∧
        v (t₀ + s) = c.out (q (t₀ + s)) (v t₀)) := by
  obtain ⟨vm, ε, hε, h1, -, h2⟩ := hreg (t₀ + s)
  obtain ⟨u, hu1, hu2⟩ := exists_between (max_lt h0 (sub_lt_self s hε))
  have hu0 : 0 < u := (le_max_left _ _).trans_lt hu1
  have hu3 : s - ε < u := (le_max_right _ _).trans_lt hu1
  obtain ⟨h3, h4⟩ := h1 (t₀ + u) ⟨by linarith, by linarith⟩
  obtain ⟨h5, h6⟩ := graphs_flight hreg hs u ⟨hu0.le, hu2⟩
  have hvm : vm = v t₀ := h3.symm.trans h6
  subst hvm
  have h7 : q (t₀ + s) = q (t₀ + u) - (t₀ + u - (t₀ + s)) • v t₀ := by rw [h4]; module
  refine ⟨by rw [h7, h5]; module, ?_⟩
  rcases h2 with h2 | h2
  · exact Or.inl h2.2
  · exact Or.inr h2

theorem graphs_not_endsSingular {q v : ℝ → Conf ι ν} (hreg : ∀ t, M.RegularAt q v t)
    (l : List (M.Contact × ℝ)) : ∀ t₀ s : ℝ, ¬ EndsSingular (q t₀) (v t₀) s l := by
  induction l with
  | nil =>
    rintro t₀ s ⟨h1, h2, ⟨c, hc⟩, h4⟩
    obtain ⟨h5, h6 | ⟨c', h6, h7, -⟩⟩ := graphs_next hreg h1 h2
    · rw [h5] at h6
      exact (h6 c).ne' hc
    · rw [h5] at h6 h7
      exact h4 ⟨c', h6, h7⟩
  | cons a l ih =>
    rintro t₀ s ⟨h1, h2, h3, h4, h5⟩
    obtain ⟨h6, h7 | ⟨c', h7, h8, h9⟩⟩ := graphs_next hreg h1 h2
    · rw [h6] at h7
      exact (h7 _).ne' h3.1
    · rw [← h6] at h3 h5
      have hc : c' = a.1 := by
        by_contra hne
        exact (h3.2 c' hne).ne' h7.1
      subst hc
      rw [← h9] at h5
      exact ih _ _ h5

/-- Almost every state does not run into a singularity, so the states that do have no interior
point. -/
theorem graphs_interior (hν : 1 ≤ ν) (hN : 2 ≤ Fintype.card ι) {T : ℝ → M.UPhase → M.UPhase}
    (hT : M.IsUBilliardFlow T) (N : ℕ) (ℓ₀ ℓ₁ : ℝ) : interior (M.singularSoon N ℓ₀ ℓ₁) = ∅ := by
  by_contra hne
  have hd := Measure.dense_of_ae (Comp.comp_ae_lift hν hN hT.trajectory)
  obtain ⟨y, hy, hyS⟩ := hd.exists_mem_open isOpen_interior (ne_empty_iff_nonempty.1 hne)
  obtain ⟨hyI, s, l, hs, -⟩ := interior_subset hyS
  obtain ⟨h0, q, v, hreg, h2⟩ := hy hyI
  have hV : y.2.1 ≠ 0 := fun h => hyI.2 (Subtype.ext h)
  have hpos : 0 < M.massNorm y.2.1 := Comp.comp_massNorm_pos hV
  have hq0 : M.uproj (q 0) = M.uproj y.1 := by rw [(h2 0).1, h0]; rfl
  have hv0 : v 0 = (M.massNorm y.2.1)⁻¹ • y.2.1 := by rw [(h2 0).2, h0]; rfl
  obtain ⟨φ, hφ⟩ := graphs_exists_contactEquiv (QuotientAddGroup.eq.1 hq0)
  have h3 := (regularOn_iff univ q v).1 hreg
  refine graphs_not_endsSingular (fun t => graphs_regularAt_move hφ hpos
    (h3 (M.massNorm y.2.1 * t) trivial)) l 0 s ?_
  simp only [mul_zero, hv0, smul_smul, mul_inv_cancel₀ hpos.ne', one_smul, add_neg_cancel_left]
  exact hs

/-! ### The semialgebraic set and the graphs -/

theorem graphs_semialgebraic (N : ℕ) (ℓ₀ ℓ₁ B : ℝ) {n : ℕ} (Λ : (Fin n → ℝ) →ₗ[ℝ] M.LState) :
    IsSemialgebraic {w | Λ w ∈ M.singularSoon N ℓ₀ ℓ₁ ∩ Metric.closedBall 0 B} := by
  obtain ⟨C₀, hC₀, hCx⟩ := stab_norm_sq_le M
  set C : ℝ := √C₀ with hC
  have hC0 : 0 ≤ C := Real.sqrt_nonneg _
  have hCV : ∀ V : Conf ι ν, ‖V‖ ≤ C * M.massNorm V := fun V => by
    rw [hC, massNorm, ← Real.sqrt_mul hC₀.le]
    exact Real.le_sqrt_of_sq_le (hCx V)
  set R : ℝ := B + C * |ℓ₁| with hR
  have hBR : B ≤ R := by have := mul_nonneg hC0 (abs_nonneg ℓ₁); linarith
  obtain ⟨K, hK⟩ := graphs_finite_contacts M R
  have hq : SemiConf fun w => (Λ w).1 := fun i s => semiFun_linear
    { toFun := fun w => (Λ w).1 i s
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  have hV : SemiConf fun w => (Λ w).2.1 := fun i s => semiFun_linear
    { toFun := fun w => (Λ w).2.1 i s
      map_add' := fun _ _ => by simp
      map_smul' := fun _ _ => by simp }
  have hm := hV.massNorm (M := M)
  refine ((hq.norm_le B).and ((hV.norm_le B).and ((hq.uStrict hK).and
    (((semiFun_const 0).lt hm).and (SemiProp.ex (P := fun w s => ∃ τ,
      GraphsRun K R N (Λ w).1 (Λ w).2.1 s τ ∧ ℓ₀ ≤ s * M.massNorm (Λ w).2.1 ∧
        τ * M.massNorm (Λ w).2.1 ≤ ℓ₁) (SemiProp.ex
          (P := fun (w : Fin n ⊕ Unit → ℝ) τ => GraphsRun K R N (Λ (w ∘ Sum.inl)).1
            (Λ (w ∘ Sum.inl)).2.1 (w (Sum.inr ())) τ ∧
              ℓ₀ ≤ w (Sum.inr ()) * M.massNorm (Λ (w ∘ Sum.inl)).2.1 ∧
                τ * M.massNorm (Λ (w ∘ Sum.inl)).2.1 ≤ ℓ₁) ?_)))))).congr fun w => ?_
  · have hm' := hm.left.left
    exact (semiProp_graphsRun hK N hq.left.left hV.left.left (semiFun_var (Sum.inl (Sum.inr ())))
      (semiFun_var (Sum.inr ()))).and (((semiFun_const _).le
        ((semiFun_var (Sum.inl (Sum.inr ()))).mul hm')).and
          (((semiFun_var (Sum.inr ())).mul hm').le (semiFun_const _)))
  · rw [mem_inter_iff, mem_closedBall_zero_iff, Prod.norm_def, max_le_iff]
    constructor
    · rintro ⟨⟨⟨h1, h2⟩, s, l, h3, h4, h5, h6⟩, h7, h8⟩
      refine ⟨h7, h8, ⟨h7.trans hBR, h1⟩, Comp.comp_massNorm_pos fun h => h2 (Subtype.ext h), s,
        totalTime s l, graphsRun_of_endsSingular hC0 hK hCV l N _ _ _ _ h3 h4 le_rfl ?_, h5, h6⟩
      have h9 := mul_le_mul_of_nonneg_left (h6.trans (le_abs_self ℓ₁)) hC0
      have h10 : totalTime s l * (C * M.massNorm (Λ w).2.1) =
          C * (totalTime s l * M.massNorm (Λ w).2.1) := by ring
      rw [h10]
      linarith
    · rintro ⟨h7, h8, ⟨-, h1⟩, h2, s, τ, h3, h5, h6⟩
      obtain ⟨l, h9, h10, h11⟩ := h3.exists_endsSingular
      refine ⟨⟨⟨h1, fun h => ?_⟩, s, l, h9, h10, h5,
        (mul_le_mul_of_nonneg_right h11 h2.le).trans h6⟩, h7, h8⟩
      rw [h] at h2
      simp [massNorm] at h2

set_option linter.unusedVariables false in
/-- The states of a bounded region that run into a singularity soon lie in finitely many Lipschitz
graphs, up to the frontier, which is null. -/
theorem singularSoon_graphs (hν : 2 ≤ ν) (hN : 2 ≤ Fintype.card ι) (hin : SemialgebraicGraphs)
    {T : ℝ → M.UPhase → M.UPhase} (hT : M.IsUBilliardFlow T) (N : ℕ) {ℓ₀ ℓ₁ : ℝ} (hℓ : 0 < ℓ₀)
    (B : ℝ) :
    ∃ (S : Set M.LState) (k : ℕ), Module.finrank ℝ M.LState = k + 1 ∧
      M.singularSoon N ℓ₀ ℓ₁ ∩ Metric.closedBall 0 B ⊆ S ∧ S ⊆ M.singularSoon N ℓ₀ ℓ₁ ∧
      Bornology.IsBounded S ∧ μH[(k : ℝ)] (closure S \ S) = 0 ∧
      ∃ (m : ℕ) (L : ℝ≥0) (e : Fin m → M.LState ≃L[ℝ] (Fin k → ℝ) × ℝ)
        (g : Fin m → (Fin k → ℝ) → ℝ), (∀ i, LipschitzWith L (g i)) ∧
          ∀ x ∈ S, ∃ i, (e i x).2 = g i (e i x).1 := by
  have : Nonempty ι := Fintype.card_pos_iff.1 (by omega)
  have : Nonempty (Fin ν) := ⟨⟨0, by omega⟩⟩
  have : Nontrivial (Conf ι ν) := inferInstance
  have : Nontrivial M.LState := inferInstance
  obtain ⟨k, hk⟩ : ∃ k, Module.finrank ℝ M.LState = k + 1 :=
    Nat.exists_eq_succ_of_ne_zero (Module.finrank_pos (R := ℝ) (M := M.LState)).ne'
  let Λ : M.LState ≃L[ℝ] (Fin (k + 1) → ℝ) :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [hk, Module.finrank_fin_fun])
  set S : Set M.LState := M.singularSoon N ℓ₀ ℓ₁ ∩ Metric.closedBall 0 B with hS
  have hSb : Bornology.IsBounded S := Metric.isBounded_closedBall.subset inter_subset_right
  have hpre : ∀ A : Set M.LState, Λ '' A = Λ.symm ⁻¹' A := fun A =>
    Λ.toEquiv.image_eq_preimage_symm A
  have h1 : IsSemialgebraic (Λ '' S) := by
    rw [hpre]
    exact graphs_semialgebraic N ℓ₀ ℓ₁ B (Λ.symm : (Fin (k + 1) → ℝ) →ₗ[ℝ] M.LState)
  have h2 : Bornology.IsBounded (Λ '' S) :=
    (Λ : M.LState →L[ℝ] (Fin (k + 1) → ℝ)).lipschitzWith.isBounded_image hSb
  have h3 : interior (Λ '' S) = ∅ := by
    have h4 : interior S = ∅ := subset_empty_iff.1
      ((interior_mono inter_subset_left).trans (graphs_interior (by omega) hN hT N ℓ₀ ℓ₁).subset)
    have h5 := Λ.toHomeomorph.image_interior S
    rw [h4, image_empty] at h5
    exact h5.symm
  obtain ⟨h4, m, L, e, g, hg, h5⟩ := hin k _ h1 h2 h3
  refine ⟨S, k, hk, Subset.rfl, inter_subset_left, hSb, ?_, m, L,
    fun i => Λ.trans (e i).toContinuousLinearEquiv, g, hg, fun x hx => h5 _ ⟨x, hx, rfl⟩⟩
  have h6 : closure S \ S = Λ.symm '' (closure (Λ '' S) \ Λ '' S) := by
    have h7 : closure (Λ '' S) = Λ '' closure S := (Λ.toHomeomorph.image_closure S).symm
    rw [h7, ← image_sdiff Λ.injective, image_image]
    simp
  rw [h6]
  have h8 := (Λ.symm : (Fin (k + 1) → ℝ) →L[ℝ] M.LState).lipschitzWith
  refine le_antisymm ((h8.hausdorffMeasure_image_le (Nat.cast_nonneg k) _).trans ?_) bot_le
  rw [h4, mul_zero]

end Defi

alias singularSoon_graphs := Defi.singularSoon_graphs

end Model

end HardBallsBox
