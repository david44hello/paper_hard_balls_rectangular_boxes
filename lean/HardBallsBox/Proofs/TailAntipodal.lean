-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
module

public import HardBallsBox.Proofs.TailBase
public import HardBallsBox.Proofs.Trajectory
public import HardBallsBox.Proofs.Conormal

/-!
# Antipodal pairs of parities, and the hypothesis (H) for the members of the inductive family

Two balls of equal mass with one antipodal pair of parities `±ε₀` in a box whose axes all have walls:
the relative vector `q_i - ε₀ q_j` is reflected at the collisions with the parity `ε₀` and does not
change its velocity at the collisions with the parity `-ε₀`, because the latter change only
`v_i + ε₀ v_j`. Hence it follows a trajectory of two equal balls on the torus.

A member of the inductive family of a member of the inductive family is, up to an increasing change
of the labels of the balls, a member of the original family. An increasing change of the labels
induces a homeomorphism of the reduced configuration spaces and preserves the active constraints and
their normals, so it preserves the two properties in the hypothesis (H).
-/

public section

set_option linter.unusedSectionVars false

namespace HardBallsBox

open Set Filter Topology
open scoped BigOperators

namespace Model

namespace Anti

/-! ### Two equal balls with one antipodal pair of parities -/

section TwoBalls

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem anti_contact_ext {c c' : M.Contact} (hi : c.e.i = c'.e.i) (hj : c.e.j = c'.e.j)
    (hε : c.e.ε = c'.e.ε) (hn : c.n = c'.n) : c = c' := by
  obtain ⟨⟨_, _, _, _, _⟩, _, _⟩ := c
  obtain ⟨⟨_, _, _, _, _⟩, _, _⟩ := c'
  simp_all

/-- Unfolding axes with walls does not change the periods. -/
theorem anti_period (s : Fin ν) : (M.sub Finset.univ M.box subset_rfl).period s = M.period s := by
  by_cases h : s ∈ M.box <;> simp [period, width, sub, h]

/-- The map to half of the relative vector is linear. -/
@[expose] noncomputable def antiHalf (i : ι) (ε : Fin ν → ℤˣ) (j : ι) :
    Conf ι ν →ₗ[ℝ] Conf (Finset.univ : Finset ι) ν where
  toFun := relHalf i ε j
  map_add' u w := by
    ext l s
    simp only [relHalf, Pi.add_apply, PiLp.add_apply]
    ring
  map_smul' c w := by
    ext l s
    simp only [relHalf, Pi.smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

theorem antiHalf_apply (i : ι) (ε : Fin ν → ℤˣ) (j : ι) (w : Conf ι ν)
    (l : (Finset.univ : Finset ι)) (s : Fin ν) :
    antiHalf i ε j w l s =
      (if (l : ι) = i then (1 : ℝ) else -1) * ((w i s - ((ε s : ℤ) : ℝ) * w j s) / 2) := rfl

/-- The lift of a relative vector at the first ball, for equal masses. -/
theorem anti_lift_fst (e : M.Symbol) (hm : M.mass e.i = M.mass e.j) (z : EuclideanSpace ℝ (Fin ν))
    (t : Fin ν) : e.lift z e.i t = z t / 2 := by
  have h1 : ∀ s, e.gen s e.i t = if t = s then (M.mass e.i)⁻¹ else 0 := by
    intro s
    simp [Symbol.gen, Pi.single_eq_of_ne e.ne, PiLp.single_apply]
  have h2 : e.lift z e.i t = e.redMass * ∑ s, z s * e.gen s e.i t := by
    change (e.redMass • ∑ s, z s • e.gen s) e.i t = _
    simp only [Pi.smul_apply, Finset.sum_apply, PiLp.smul_apply, smul_eq_mul]
    congr 1
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    rfl
  have h3 := M.mass_pos e.j
  rw [h2]
  simp only [h1, mul_ite, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  unfold Symbol.redMass
  rw [hm]
  field_simp
  ring

/-- The lift of a relative vector at the second ball, for equal masses. -/
theorem anti_lift_snd (e : M.Symbol) (hm : M.mass e.i = M.mass e.j) (z : EuclideanSpace ℝ (Fin ν))
    (t : Fin ν) : e.lift z e.j t = -(((e.ε t : ℤ) : ℝ) * z t / 2) := by
  have h1 := congrArg (fun y : EuclideanSpace ℝ (Fin ν) => y t) (relVel_lift e z)
  change e.lift z e.i t - ((e.ε t : ℤ) : ℝ) * e.lift z e.j t = z t at h1
  rw [anti_lift_fst e hm] at h1
  linear_combination (-((e.ε t : ℤ) : ℝ)) * h1 - e.lift z e.j t * sign_sq e t

/-- The factor of the relative position in the change of the velocities at a contact. -/
@[expose] noncomputable def antiCoeff (c : M.Contact) (q w : Conf ι ν) : ℝ :=
  2 / (2 * M.radius) ^ 2 * inner ℝ (c.rel q) (c.e.relVel w)

/-- The velocity of the first ball after a collision of equal masses. -/
theorem anti_out_fst (c : M.Contact) (hm : M.mass c.e.i = M.mass c.e.j) (q w : Conf ι ν)
    (t : Fin ν) : c.out q w c.e.i t = w c.e.i t - antiCoeff c q w * (c.rel q t / 2) := by
  rw [c.out_eq, ← anti_lift_fst c.e hm]
  rfl

/-- The velocity of the second ball after a collision of equal masses. -/
theorem anti_out_snd (c : M.Contact) (hm : M.mass c.e.i = M.mass c.e.j) (q w : Conf ι ν)
    (t : Fin ν) : c.out q w c.e.j t =
      w c.e.j t + antiCoeff c q w * (((c.e.ε t : ℤ) : ℝ) * c.rel q t / 2) := by
  have h1 : c.out q w c.e.j t = w c.e.j t - antiCoeff c q w * c.e.lift (c.rel q) c.e.j t := by
    rw [c.out_eq]
    rfl
  rw [h1, anti_lift_snd c.e hm]
  ring

/-- The contact of the small system with a given lattice shift. -/
@[expose] def antiSmall (M : Model ι ν) {i j : ι} (hij : i < j) (n : Fin ν → ℤ) :
    (M.sub Finset.univ M.box subset_rfl).Contact where
  e := ⟨⟨i, Finset.mem_univ i⟩, ⟨j, Finset.mem_univ j⟩, fun _ => 1,
    fun h => hij.ne (congrArg Subtype.val h), fun _ _ => rfl⟩
  n := n
  lt := hij

theorem anti_eq_small {i j : ι} (hij : i < j) (hι : ∀ l, l = i ∨ l = j)
    (c : (M.sub Finset.univ M.box subset_rfl).Contact) : c = antiSmall M hij c.n := by
  have hlt : (c.e.i : ι) < c.e.j := c.lt
  refine anti_contact_ext (Subtype.ext ?_) (Subtype.ext ?_) (funext fun s => ?_) rfl
  · change (c.e.i : ι) = i
    rcases hι c.e.i with h | h
    · exact h
    · rcases hι c.e.j with h' | h'
      · rw [h, h'] at hlt; exact absurd hlt hij.asymm
      · rw [h, h'] at hlt; exact absurd hlt (lt_irrefl _)
  · change (c.e.j : ι) = j
    rcases hι c.e.j with h | h
    · rcases hι c.e.i with h' | h'
      · rw [h, h'] at hlt; exact absurd hlt (lt_irrefl _)
      · rw [h, h'] at hlt; exact absurd hlt hij.asymm
    · exact h
  · refine c.e.parity s ?_
    change s ∉ M.box \ M.box
    simp

variable {i j : ι} {ε₀ : Fin ν → ℤˣ}

theorem anti_relVel (hij : i < j) (n : Fin ν → ℤ) {c : M.Contact} (hi : c.e.i = i) (hj : c.e.j = j)
    (hε : c.e.ε = ε₀) (w : Conf ι ν) :
    (antiSmall M hij n).e.relVel (antiHalf i ε₀ j w) = c.e.relVel w := by
  subst hi hj hε
  ext s
  change antiHalf c.e.i c.e.ε c.e.j w ⟨c.e.i, _⟩ s -
    (((1 : ℤˣ) : ℤ) : ℝ) * antiHalf c.e.i c.e.ε c.e.j w ⟨c.e.j, _⟩ s =
      w c.e.i s - ((c.e.ε s : ℤ) : ℝ) * w c.e.j s
  rw [antiHalf_apply, antiHalf_apply, ite_eq_left rfl, ite_eq_right hij.ne']
  push_cast
  ring

theorem anti_rel (hij : i < j) {c : M.Contact} (hi : c.e.i = i) (hj : c.e.j = j)
    (hε : c.e.ε = ε₀) (q : Conf ι ν) :
    (antiSmall M hij c.n).rel (antiHalf i ε₀ j q) = c.rel q := by
  have h1 : (antiSmall M hij c.n).rel (antiHalf i ε₀ j q) =
    (antiSmall M hij c.n).e.relVel (antiHalf i ε₀ j q) -
      (M.sub Finset.univ M.box subset_rfl).shiftVec c.n := rfl
  rw [h1, anti_relVel hij c.n hi hj hε]
  change _ = c.e.relVel q - M.shiftVec c.n
  congr 1
  ext s
  change (c.n s : ℝ) * (M.sub Finset.univ M.box subset_rfl).period s = c.n s * M.period s
  rw [anti_period]

/-- A collision with the parity `ε₀` is a collision of the small system. -/
theorem anti_out_same (hij : i < j) (hι : ∀ l, l = i ∨ l = j) (hm : ∀ i j, M.mass i = M.mass j)
    {c : M.Contact} (hi : c.e.i = i) (hj : c.e.j = j) (hε : c.e.ε = ε₀) (q w : Conf ι ν) :
    antiHalf i ε₀ j (c.out q w) =
      (antiSmall M hij c.n).out (antiHalf i ε₀ j q) (antiHalf i ε₀ j w) := by
  have hrel := anti_rel hij hi hj hε q
  have hK : antiCoeff (antiSmall M hij c.n) (antiHalf i ε₀ j q) (antiHalf i ε₀ j w) =
      antiCoeff c q w := by
    unfold antiCoeff
    rw [hrel, anti_relVel hij c.n hi hj hε]
    rfl
  subst hi hj hε
  ext l s
  have h1 := sign_sq c.e s
  rw [antiHalf_apply, anti_out_fst c (hm _ _), anti_out_snd c (hm _ _)]
  rcases hι l with h | h
  · obtain rfl : l = (antiSmall M hij c.n).e.i := Subtype.ext h
    rw [anti_out_fst (antiSmall M hij c.n) (hm _ _), hK, hrel, antiHalf_apply, ite_eq_left h]
    linear_combination (-(antiCoeff c q w * c.rel q s / 4)) * h1
  · obtain rfl : l = (antiSmall M hij c.n).e.j := Subtype.ext h
    have h2 : ((((antiSmall M hij c.n).e.ε s : ℤˣ) : ℤ) : ℝ) = 1 := by simp [antiSmall]
    rw [anti_out_snd (antiSmall M hij c.n) (hm _ _), hK, hrel, h2, antiHalf_apply,
      ite_eq_right (h.trans_ne hij.ne')]
    linear_combination (antiCoeff c q w * c.rel q s / 4) * h1

/-- A collision with the parity `-ε₀` does not change the relative velocity for the parity `ε₀`. -/
theorem anti_out_opposite (hm : ∀ i j, M.mass i = M.mass j)
    {c : M.Contact} (hi : c.e.i = i) (hj : c.e.j = j) (hε : c.e.ε = -ε₀) (q w : Conf ι ν) :
    antiHalf i ε₀ j (c.out q w) = antiHalf i ε₀ j w := by
  subst hi hj
  ext l s
  have h1 := sign_sq c.e s
  have h2 : ((ε₀ s : ℤ) : ℝ) = -((c.e.ε s : ℤ) : ℝ) := by
    rw [hε]; simp
  rw [antiHalf_apply, antiHalf_apply, anti_out_fst c (hm _ _), anti_out_snd c (hm _ _), h2]
  linear_combination ((if (l : ι) = c.e.i then (1 : ℝ) else -1) *
    antiCoeff c q w * c.rel q s / 4) * h1

/-- The relative vector for one of the two parities follows a trajectory of the small system. -/
theorem anti_half {q v : ℝ → Conf ι ν} {a : ℝ}
    (h : M.IsURegularTrajectoryOn (Ioi a) q v) (hbox : M.box = Finset.univ)
    (hm : ∀ i j, M.mass i = M.mass j) (hij : i < j) (hι : ∀ l, l = i ∨ l = j)
    (hε : ∀ e ∈ M.symbolsOn (Ioi a) q v, e.ε = ε₀ ∨ e.ε = -ε₀) :
    (M.sub Finset.univ M.box subset_rfl).IsURegularTrajectoryOn (Ioi a)
        (fun t => antiHalf i ε₀ j (q t)) (fun t => antiHalf i ε₀ j (v t)) := by
  -- the contact of the large system with the parity `ε₀`
  set B : (Fin ν → ℤ) → M.Contact := fun n =>
    ⟨⟨i, j, ε₀, hij.ne, fun s hs => absurd (hbox ▸ Finset.mem_univ s) hs⟩, n, hij⟩ with hB
  have hnorm : ∀ (c : (M.sub Finset.univ M.box subset_rfl).Contact) (p : Conf ι ν),
      c.rel (antiHalf i ε₀ j p) = (B c.n).rel p := by
    intro c p
    rw [anti_eq_small hij hι c]
    exact anti_rel hij (c := B c.n) rfl rfl rfl p
  rw [regularOn_iff]
  intro t ht
  obtain ⟨vm, ε, hε0, hl, hr, hc⟩ := (regularOn_iff _ _ _).1 h t ht
  refine ⟨antiHalf i ε₀ j vm, ε, hε0, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · obtain ⟨h1, h2⟩ := hl u hu
    exact ⟨congrArg _ h1, (congrArg (antiHalf i ε₀ j) h2).trans (by rw [map_add, map_smul])⟩
  · obtain ⟨h1, h2⟩ := hr u hu
    exact ⟨congrArg _ h1, (congrArg (antiHalf i ε₀ j) h2).trans (by rw [map_add, map_smul])⟩
  rcases hc with ⟨h1, h2⟩ | ⟨c, h1, h2, h3⟩
  · refine Or.inl ⟨congrArg _ h1, fun c => ?_⟩
    rw [hnorm]
    exact h2 _
  have h0 := (mem_symbolsOn_iff h subset_rfl c.e).2 ⟨t, ht, c, rfl, h1.1⟩
  have hi : c.e.i = i := by
    rcases hι c.e.i with h4 | h4
    · exact h4
    · rcases hι c.e.j with h5 | h5
      · exact absurd (h4 ▸ h5 ▸ c.lt) hij.asymm
      · exact absurd (h4.trans h5.symm) c.e.ne
  have hj : c.e.j = j := (hι c.e.j).resolve_left fun h4 => c.e.ne (hi.trans h4.symm)
  by_cases hεc : c.e.ε = ε₀
  · right
    have hrel := anti_rel hij hi hj hεc (q t)
    have hvel := anti_relVel (c := c) hij c.n hi hj hεc vm
    refine ⟨antiSmall M hij c.n, ⟨?_, fun c' hc' => ?_⟩, ?_, ?_⟩
    · rw [hrel]; exact h1.1
    · rw [hnorm]
      refine h1.2 _ fun h4 => hc' ?_
      rw [anti_eq_small hij hι c', ← h4]
    · rw [hrel, hvel]; exact h2
    · exact (congrArg _ h3).trans (anti_out_same hij hι hm hi hj hεc _ _)
  · left
    have hopp : c.e.ε = -ε₀ := (hε _ h0).resolve_left hεc
    refine ⟨?_, fun c' => ?_⟩
    · exact (congrArg _ h3).trans (anti_out_opposite hm hi hj hopp _ _)
    · rw [hnorm]
      refine h1.2 _ fun h4 => hεc ?_
      rw [← h4]

/-- Two equal balls with one antipodal pair of parities: the relative vector for each of the two
parities follows a regular trajectory of the system of two balls in which all axes are periodic. -/
theorem antipodal_trajectory {q v : ℝ → Conf ι ν} {a : ℝ}
    (h : M.IsURegularTrajectoryOn (Ioi a) q v) (hbox : M.box = Finset.univ)
    (hm : ∀ i j, M.mass i = M.mass j) {i j : ι} (hij : i < j) (hι : ∀ l, l = i ∨ l = j)
    {ε₀ : Fin ν → ℤˣ} (hε : ∀ e ∈ M.symbolsOn (Ioi a) q v, e.ε = ε₀ ∨ e.ε = -ε₀) :
    (M.sub Finset.univ M.box subset_rfl).IsURegularTrajectoryOn (Ioi a)
        (fun t => relHalf i ε₀ j (q t)) (fun t => relHalf i ε₀ j (v t)) ∧
      (M.sub Finset.univ M.box subset_rfl).IsURegularTrajectoryOn (Ioi a)
        (fun t => relHalf i (-ε₀) j (q t)) (fun t => relHalf i (-ε₀) j (v t)) :=
  ⟨anti_half h hbox hm hij hι hε, anti_half h hbox hm hij hι fun e he => by
    rw [neg_neg]; exact (hε e he).symm⟩

end TwoBalls

/-! ### Changes of the labels of the balls -/

section Relabel

variable {ι κ : Type*} {ν : ℕ}

/-- The model with the labels of the balls changed by an equivalence. -/
@[expose] def antiRelabel (M : Model ι ν) (e : κ ≃ ι) : Model κ ν where
  mass k := M.mass (e k)
  radius := M.radius
  box := M.box
  len := M.len
  mass_pos k := M.mass_pos (e k)
  radius_pos := M.radius_pos
  len_pos := M.len_pos
  box_len := M.box_len

/-- The change of the labels of a configuration. -/
@[expose] def antiPull (e : κ ≃ ι) : Conf ι ν ≃ₜ Conf κ ν where
  toFun q k := q (e k)
  invFun q i := q (e.symm i)
  left_inv q := by funext i; simp
  right_inv q := by funext k; simp
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

variable (M : Model ι ν) (e : κ ≃ ι)

theorem antiPull_mem_translations (h : Conf ι ν) :
    antiPull e h ∈ (antiRelabel M e).translations ↔ h ∈ M.translations := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs i => ?_, fun s hs => ?_⟩
    · have h3 : h (e (e.symm i)) s = 0 := h1 s hs (e.symm i)
      rwa [e.apply_symm_apply] at h3
    · obtain ⟨c, hc⟩ := h2 s hs
      refine ⟨c, fun i => ?_⟩
      have h3 : ∃ n : ℤ, h (e (e.symm i)) s = c + n * M.len s := hc (e.symm i)
      rwa [e.apply_symm_apply] at h3
  · rintro ⟨h1, h2⟩
    refine ⟨fun s hs k => h1 s hs (e k), fun s hs => ?_⟩
    obtain ⟨c, hc⟩ := h2 s hs
    exact ⟨c, fun k => hc (e k)⟩

theorem antiPull_admissible (q : Conf ι ν) :
    (antiRelabel M e).Admissible (antiPull e q) ↔ M.Admissible q := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i s hs => ?_, fun i j hij n hn => ?_⟩
    · have h3 : 0 ≤ q (e (e.symm i)) s ∧ q (e (e.symm i)) s ≤ M.width s := h1 (e.symm i) s hs
      rwa [e.apply_symm_apply] at h3
    · have h3 : 2 * M.radius ≤ ‖M.rel q (e (e.symm i)) (e (e.symm j)) n‖ :=
        h2 (e.symm i) (e.symm j) (e.symm.injective.ne hij) n hn
      rwa [e.apply_symm_apply, e.apply_symm_apply] at h3
  · rintro ⟨h1, h2⟩
    exact ⟨fun k s hs => h1 (e k) s hs, fun k l hkl n hn => h2 (e k) (e l) (e.injective.ne hkl) n hn⟩

/-- The homeomorphism of the reduced configurations. -/
@[expose] noncomputable def antiHomeo : M.Reduced ≃ₜ (antiRelabel M e).Reduced :=
  Homeomorph.Quotient.congr (antiPull e) fun p q => by
    rw [QuotientAddGroup.leftRel_apply, QuotientAddGroup.leftRel_apply]
    exact (antiPull_mem_translations M e (-p + q)).symm

theorem antiHomeo_proj (q : Conf ι ν) :
    antiHomeo M e (M.proj q) = (antiRelabel M e).proj (antiPull e q) := rfl

theorem antiHomeo_image : antiHomeo M e '' M.confSpace = (antiRelabel M e).confSpace := by
  ext x
  constructor
  · rintro ⟨_, ⟨q, hq, rfl⟩, rfl⟩
    exact ⟨antiPull e q, (antiPull_admissible M e q).2 hq, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    obtain ⟨q, rfl⟩ := (antiPull (ν := ν) e).surjective p
    exact ⟨_, ⟨q, (antiPull_admissible M e q).1 hp, rfl⟩, rfl⟩

theorem anti_connected (h : IsConnected (interior M.confSpace)) :
    IsConnected (interior (antiRelabel M e).confSpace) := by
  rw [← antiHomeo_image, ← Homeomorph.image_interior]
  exact h.image _ (antiHomeo M e).continuous.continuousOn

theorem anti_frontier (q : Conf ι ν)
    (h : (antiRelabel M e).proj (antiPull e q) ∈ frontier (antiRelabel M e).confSpace) :
    M.proj q ∈ frontier M.confSpace := by
  rw [← antiHomeo_image, ← Homeomorph.image_frontier, ← antiHomeo_proj] at h
  exact (antiHomeo M e).injective.mem_set_image.1 h

/-- The change of the labels of a constraint. -/
@[expose] def antiConstraint : Constraint κ ν ≃ Constraint ι ν where
  toFun
    | .lowerWall i s => .lowerWall (e i) s
    | .upperWall i s => .upperWall (e i) s
    | .pair i j n => .pair (e i) (e j) n
  invFun
    | .lowerWall i s => .lowerWall (e.symm i) s
    | .upperWall i s => .upperWall (e.symm i) s
    | .pair i j n => .pair (e.symm i) (e.symm j) n
  left_inv c := by cases c <;> simp
  right_inv c := by cases c <;> simp

theorem anti_massInner [Fintype ι] [Fintype κ] (u w : Conf ι ν) :
    (antiRelabel M e).massInner (antiPull e u) (antiPull e w) = M.massInner u w :=
  Equiv.sum_comp e fun i => M.mass i * inner ℝ (u i) (w i)

theorem anti_single [DecidableEq ι] [DecidableEq κ] (k l : κ) (x : EuclideanSpace ℝ (Fin ν)) :
    (Pi.single k x : Conf κ ν) l = (Pi.single (e k) x : Conf ι ν) (e l) := by
  rcases eq_or_ne l k with rfl | h
  · rw [Pi.single_eq_same, Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne h, Pi.single_eq_of_ne (e.injective.ne h)]

theorem anti_grad [DecidableEq ι] [DecidableEq κ] (q : Conf ι ν) (c : Constraint κ ν) :
    (antiRelabel M e).grad (antiPull e q) c = antiPull e (M.grad q (antiConstraint e c)) := by
  funext l
  cases c with
  | lowerWall i s => exact anti_single e i l _
  | upperWall i s => exact anti_single e i l _
  | pair i j n => exact congrArg₂ (· - ·) (anti_single e i l _) (anti_single e j l _)

theorem anti_normal [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (q : Conf ι ν)
    (c : Constraint κ ν) :
    (antiRelabel M e).normal (antiPull e q) c = antiPull e (M.normal q (antiConstraint e c)) := by
  unfold normal massNorm
  rw [anti_grad, anti_massInner]
  rfl

theorem anti_active [LinearOrder ι] [LinearOrder κ] (he : StrictMono e) (q : Conf ι ν)
    (c : Constraint κ ν) :
    (antiRelabel M e).Active (antiPull e q) c ↔ M.Active q (antiConstraint e c) := by
  cases c with
  | lowerWall i s => exact Iff.rfl
  | upperWall i s => exact Iff.rfl
  | pair i j n => exact and_congr_left' he.lt_iff_lt.symm

theorem anti_nondegenerate [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]
    (he : StrictMono e) (h : M.Nondegenerate) : (antiRelabel M e).Nondegenerate := by
  intro p hp a ha h0 hs
  obtain ⟨q, rfl⟩ := (antiPull (ν := ν) e).surjective p
  have h1 := h q (anti_frontier M e q hp) (a.equivMapDomain (antiConstraint e)) ?_ ?_ ?_
  · ext c
    have h2 := DFunLike.congr_fun h1 (antiConstraint e c)
    simpa [Finsupp.equivMapDomain_apply] using h2
  · intro c hc
    have h2 : (antiConstraint e).symm c ∈ a.support := by
      rw [Finsupp.mem_support_iff] at hc ⊢
      rwa [Finsupp.equivMapDomain_apply] at hc
    have h3 := (anti_active M e he q _).1 (ha _ h2)
    rwa [Equiv.apply_symm_apply] at h3
  · intro c
    rw [Finsupp.equivMapDomain_apply]
    exact h0 _
  · rw [Finsupp.equivMapDomain_eq_mapDomain, Finsupp.sum_mapDomain_index
      (h := fun c x => x • M.normal q c) (fun c => zero_smul _ _) (fun c x y => add_smul _ _ _)]
    refine (antiPull (ν := ν) e).injective (Eq.trans ?_ hs)
    funext k
    change (∑ c ∈ a.support, a c • M.normal q (antiConstraint e c)) (e k) =
      (∑ c ∈ a.support, a c • (antiRelabel M e).normal (antiPull e q) c) k
    rw [Finset.sum_apply, Finset.sum_apply]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [anti_normal]
    rfl

end Relabel

/-! ### The inductive family -/

section Family

variable {ι : Type*} [Fintype ι] [LinearOrder ι] {ν : ℕ} {M : Model ι ν}

theorem anti_model_ext {M₁ M₂ : Model ι ν} (h1 : M₁.mass = M₂.mass) (h2 : M₁.radius = M₂.radius)
    (h3 : M₁.box = M₂.box) (h4 : M₁.len = M₂.len) : M₁ = M₂ := by
  cases M₁; cases M₂; simp_all

set_option linter.unusedVariables false in
/-- The standing hypothesis (H) passes to the members of the inductive family. -/
theorem hypothesisH_sub (hH : M.HypothesisH) (V : Finset ι) (S : Finset (Fin ν)) (hS : S ⊆ M.box)
    (hV : 2 ≤ V.card) : (M.sub V S hS).HypothesisH := by
  intro V' S' hS' hV'
  have hS'' : S' ⊆ M.box \ S := hS'
  have hU : S ∪ S' ⊆ M.box := Finset.union_subset hS (hS''.trans Finset.sdiff_subset)
  set W : Finset ι := V'.map (Function.Embedding.subtype _) with hW
  have hmem : ∀ x : V', ((x : V) : ι) ∈ W := fun x =>
    Finset.mem_map.2 ⟨x.1, x.2, rfl⟩
  let e : V' ≃ W := Equiv.ofBijective (fun x => ⟨x.1.1, hmem x⟩)
    ⟨fun x y hxy => Subtype.ext (Subtype.ext (Subtype.mk.inj hxy)), fun y => by
      obtain ⟨x, hx, hxy⟩ := Finset.mem_map.1 y.2
      exact ⟨⟨x, hx⟩, Subtype.ext hxy⟩⟩
  have he : StrictMono e := fun x y hxy => hxy
  have hM : (M.sub V S hS).sub V' S' hS' = antiRelabel (M.sub W (S ∪ S') hU) e := by
    refine anti_model_ext rfl rfl ?_ ?_
    · change (M.box \ S) \ S' = M.box \ (S ∪ S')
      exact sdiff_sdiff _ _ _
    · funext s
      change (if s ∈ S' then 2 * ((if s ∈ S then 2 * (M.len s - 2 * M.radius) else M.len s) -
        2 * M.radius) else if s ∈ S then 2 * (M.len s - 2 * M.radius) else M.len s) =
          if s ∈ S ∪ S' then 2 * (M.len s - 2 * M.radius) else M.len s
      by_cases h1 : s ∈ S'
      · have h2 : s ∉ S := (Finset.mem_sdiff.1 (hS'' h1)).2
        simp [h1, h2]
      · by_cases h2 : s ∈ S <;> simp [h1, h2]
  obtain ⟨h1, h2⟩ := hH W (S ∪ S') hU (by rw [hW, Finset.card_map]; exact hV')
  rw [hM]
  exact ⟨anti_nondegenerate _ e he h1, anti_connected _ e h2⟩

end Family

end Anti

alias antipodal_trajectory := Anti.antipodal_trajectory
alias hypothesisH_sub := Anti.hypothesisH_sub

end Model

end HardBallsBox
