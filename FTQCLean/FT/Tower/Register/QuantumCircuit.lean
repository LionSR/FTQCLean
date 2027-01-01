/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Register.Tower
import FTQCLean.FT.Tower.Gadgets.Noiseless.Factor

/-!
# Quantum circuit semantics of register circuits on `Q × κ`

In `FTQCLean.FT.Tower.Register.Circuit`, the outcome distribution `RCirc.out` of a register
circuit `C : RCirc κ Out` with lanes `κ` is defined by the product of the one-lane ideal record
laws shifted lane by lane by the flips of the faults (`RCirc.lawProd`). This file discharges the
product-lane scope restriction of `docs/paper-gaps/yk22_registers.tex` by constructing the genuine
quantum stabilizer circuit `C.toCirc` (`Circ Out`) on the physical qubits `C.Q × κ` and locations
`C.Loc × κ`, where location `(L, i)` applies `C.frag.op L` to the copy `C.Q × {i}` of the
registers, and proving that its `QICLean` outcome distribution (`Circ.out`, evaluated via
`FlatCircuit.toFaultedQICCircuit`) equals `C.out` identically.

The equivalence holds for *every* lane-order-preserving schedule `ord : List (C.Loc × κ)` — in
particular for both the lane-after-lane schedule (`RCirc.toCircByLane`, running copy `i` after
copy `i'`), and the location-by-location schedule (`RCirc.toCircByLoc`, running the transversal
register gate `U^{⊗κ}` at each register location `L` before advancing to the next location).

Two facts give the equality:
1. **Propagated flips decouple across copies (`Frag.flip_liftLanes`)**: operations and faults on
   copy `j ≠ i` act on qubits disjoint from `Q × {i}`, so restricting the propagated symplectic
   error to copy `i` commutes with `errStep` and yields `(P.liftLanes ord …).flip (liftFault F)
   (L, i) = P.flip (F i) L`.
2. **Ideal record laws factor across copies (`Frag.recLaw_liftLanes`)**: a product state
   `prodVecQ ψ` over the copies `Q × {i}` stays a product state under every operator placed on
   one copy (`placeAlong_laneEmb_mulVec_prodVecQ`), and its squared norm is the product of the
   copy squared norms (`vecNormSq_prodVecQ`).

As a corollary, in the Yamasaki–Koashi register tower (`FTQCLean.FT.Tower.regLevelCompile`),
the compiled physical circuit `(regLevelCompile G L C₀).toPhysicalCirc` under genuine `QICLean`
Pauli-noise circuit semantics (`pauliModel`) simulates the genuine `QICLean` ideal quantum circuit
`C₀.toCirc` on `C₀.Q × Lanes μ L` qubits within `|C₀| (2^{2α} p)^{2^L} / 2^{α (L + 2)}` in total
variation distance (`totalVariationDistance_pauliModel_regLevelCompile_toCirc_le`).

Source: Yamasaki, Koashi, *Time-Efficient Constant-Space-Overhead Fault-Tolerant Quantum
Computation*, arXiv:2207.08826v3, registers (eq. `k_Q_l`) and Theorem
`general_logical_error_rate`; Gottesman, *Surviving as a Quantum Computer in a Classical World*,
Section 14.3.

## Main definitions

* `FTQCLean.Tower.laneEmb`: embedding of register qubits `Q` into lane `i` of `Q × κ`.
* `FTQCLean.Tower.projErr`, `FTQCLean.Tower.liftErr`: restricting and lifting Pauli errors on one
  lane of `Q × κ`.
* `FTQCLean.Tower.liftFault`, `FTQCLean.Tower.projFault`: lifting and restricting lane-indexed
  fault assignments.
* `FTQCLean.Tower.laneProj`: projection of a schedule on `Loc × κ` onto lane `i`.
* `FTQCLean.Tower.Frag.liftLanes`: lifting a fragment `Frag Q` to a fragment `Frag (Q × κ)`.
* `FTQCLean.Tower.RCirc.toCirc`, `FTQCLean.Tower.RCirc.toCircByLane`,
  `FTQCLean.Tower.RCirc.toCircByLoc`: a register circuit as a genuine quantum circuit `Circ Out`
  on `Q × κ`.
* `FTQCLean.Tower.RCirc.toPhysicalCirc`: a one-lane register circuit as a genuine `Circ Out`.

## Main statements

* `FTQCLean.Tower.Frag.WellFormed.liftLanes`: lifting preserves well-formedness.
* `FTQCLean.Tower.Frag.flip_liftLanes`: propagated flips on `Q × κ` agree lane by lane.
* `FTQCLean.Tower.Frag.adm_liftFault_iff`: admissible faults on `Φ ×ˢ univ` correspond
  bijectively to lane-wise admissible faults on `Φ`.
* `FTQCLean.Tower.Frag.recLaw_liftLanes`: the ideal record law on `Q × κ` factors as the product
  over lanes.
* `FTQCLean.Tower.RCirc.toCirc_out_eq`, `FTQCLean.Tower.RCirc.toCircByLane_out_eq`,
  `FTQCLean.Tower.RCirc.toCircByLoc_out_eq`: the quantum circuit outcome distribution on `Q × κ`
  equals the product-lane outcome distribution `RCirc.out`.
* `FTQCLean.Tower.totalVariationDistance_pauliModel_regLevelCompile_toCirc_le`,
  `FTQCLean.Tower.exists_level_pauliModel_regLevelCompile_toCirc`: end-to-end Yamasaki–Koashi
  register tower accuracy and threshold comparing genuine `QICLean` physical and logical quantum
  circuits.
-/

open Finset Matrix

namespace FTQCLean.Tower

/-! ### Lane embeddings and symplectic errors on `Q × κ` -/

section LaneSymp

variable {Q κ : Type}

/-- Embedding of the registers `Q` into the `i`-th lane copy `Q × {i}` of `Q × κ`. -/
def laneEmb (i : κ) : Q ↪ Q × κ where
  toFun q := (q, i)
  inj' _ _ h := congrArg Prod.fst h

@[simp] theorem laneEmb_apply (i : κ) (q : Q) : laneEmb i q = (q, i) := rfl

/-- Restrict a Pauli error on `Q × κ` to lane `i`. -/
def projErr (i : κ) (w : Symp (Q × κ) F2) : Symp Q F2 :=
  Symp.comap (laneEmb i) w

@[simp] theorem projErr_x (i : κ) (w : Symp (Q × κ) F2) (q : Q) :
    Symp.x (projErr i w) q = Symp.x w (q, i) := rfl

@[simp] theorem projErr_z (i : κ) (w : Symp (Q × κ) F2) (q : Q) :
    Symp.z (projErr i w) q = Symp.z w (q, i) := rfl

@[simp] theorem projErr_add (i : κ) (w₁ w₂ : Symp (Q × κ) F2) :
    projErr i (w₁ + w₂) = projErr i w₁ + projErr i w₂ :=
  map_add (Symp.comap (laneEmb i)) w₁ w₂

@[simp] theorem projErr_zero (i : κ) : projErr (Q := Q) i 0 = 0 :=
  map_zero (Symp.comap (laneEmb i))

variable [DecidableEq κ]

/-- Lift a Pauli error on `Q` to lane `i` of `Q × κ`, acting trivially on all other lanes. -/
def liftErr (i : κ) (v : Symp Q F2) : Symp (Q × κ) F2 :=
  Symp.mk (fun p => if p.2 = i then Symp.x v p.1 else 0)
    (fun p => if p.2 = i then Symp.z v p.1 else 0)

@[simp] theorem liftErr_x (i : κ) (v : Symp Q F2) (p : Q × κ) :
    Symp.x (liftErr i v) p = if p.2 = i then Symp.x v p.1 else 0 := rfl

@[simp] theorem liftErr_z (i : κ) (v : Symp Q F2) (p : Q × κ) :
    Symp.z (liftErr i v) p = if p.2 = i then Symp.z v p.1 else 0 := rfl

@[simp] theorem liftErr_zero (i : κ) : liftErr (Q := Q) i 0 = 0 := by
  refine Symp.ext_xz ?_ ?_ <;> (funext p; simp [liftErr])

theorem projErr_liftErr (i j : κ) (v : Symp Q F2) :
    projErr i (liftErr j v) = if i = j then v else 0 := by
  split_ifs with h
  · subst h
    refine Symp.ext_xz ?_ ?_ <;> (funext q; simp [projErr, liftErr])
  · refine Symp.ext_xz ?_ ?_ <;> (funext q; simp [projErr, liftErr, h])

@[simp] theorem projErr_liftErr_self (i : κ) (v : Symp Q F2) :
    projErr i (liftErr i v) = v := by
  rw [projErr_liftErr, ite_eq_left rfl]

theorem projErr_liftErr_of_ne {i j : κ} (h : i ≠ j) (v : Symp Q F2) :
    projErr i (liftErr j v) = 0 := by
  rw [projErr_liftErr, ite_eq_right h]

theorem support_liftErr_subset [Fintype Q] [Fintype κ]
    {i : κ} {v : Symp Q F2} {s : Finset Q} (hv : Symp.support v ⊆ s) :
    Symp.support (liftErr i v) ⊆ s.map (laneEmb i) := by
  intro ⟨q, j⟩ hqj
  rw [Symp.mem_support] at hqj
  change Symp.x (liftErr i v) (q, j) ≠ 0 ∨ Symp.z (liftErr i v) (q, j) ≠ 0 at hqj
  by_cases hji : j = i
  · subst hji
    simp only [liftErr_x, liftErr_z, ite_true] at hqj
    exact mem_map.2 ⟨q, hv (Symp.mem_support.2 hqj), rfl⟩
  · exact absurd hqj (by simp [liftErr, hji])

omit [DecidableEq κ] in
theorem support_projErr_subset [Fintype Q] [Fintype κ]
    {i : κ} {w : Symp (Q × κ) F2} {s : Finset Q}
    (hw : Symp.support w ⊆ s.map (laneEmb i)) :
    Symp.support (projErr i w) ⊆ s := by
  intro q hq
  rw [Symp.mem_support] at hq
  have hmem : (q, i) ∈ s.map (laneEmb i) := hw (Symp.mem_support.2 hq)
  obtain ⟨q', hq', heq⟩ := mem_map.1 hmem
  have hqq' : q' = q := congrArg Prod.fst heq
  exact hqq' ▸ hq'

theorem liftErr_projErr_of_support [Fintype Q] [Fintype κ]
    {i : κ} {w : Symp (Q × κ) F2} {s : Finset Q}
    (hw : Symp.support w ⊆ s.map (laneEmb i)) :
    liftErr i (projErr i w) = w := by
  refine Symp.ext_xz ?_ ?_ <;> (funext ⟨q, j⟩; by_cases hji : j = i)
  · subst hji; simp [liftErr, projErr]
  · simp only [liftErr_x, hji, ite_false]
    by_contra hne
    have hmem : (q, j) ∈ s.map (laneEmb i) := hw (Symp.mem_support.2 (Or.inl (Ne.symm hne)))
    obtain ⟨_, _, heq⟩ := mem_map.1 hmem
    exact hji (congrArg Prod.snd heq).symm
  · subst hji; simp [liftErr, projErr]
  · simp only [liftErr_z, hji, ite_false]
    by_contra hne
    have hmem : (q, j) ∈ s.map (laneEmb i) := hw (Symp.mem_support.2 (Or.inr (Ne.symm hne)))
    obtain ⟨_, _, heq⟩ := mem_map.1 hmem
    exact hji (congrArg Prod.snd heq).symm

variable [DecidableEq Q]

theorem projErr_hAct_laneEmb (i j : κ) (q : Q) (w : Symp (Q × κ) F2) :
    projErr i (hAct (laneEmb j q) w) = if i = j then hAct q (projErr i w) else projErr i w := by
  split_ifs with h
  · subst h
    refine Symp.ext_xz ?_ ?_ <;> (funext r; by_cases hr : r = q)
    · subst hr; simp [projErr, hAct]
    · simp [projErr, hAct, hr]
    · subst hr; simp [projErr, hAct]
    · simp [projErr, hAct, hr]
  · refine Symp.ext_xz ?_ ?_ <;> (funext r; simp [projErr, hAct, h])

theorem projErr_sAct_laneEmb (i j : κ) (q : Q) (w : Symp (Q × κ) F2) :
    projErr i (sAct (laneEmb j q) w) = if i = j then sAct q (projErr i w) else projErr i w := by
  split_ifs with h
  · subst h
    refine Symp.ext_xz ?_ ?_
    · funext r; rfl
    · funext r; by_cases hr : r = q
      · subst hr; simp [projErr, sAct]
      · simp [projErr, sAct, hr]
  · refine Symp.ext_xz ?_ ?_
    · funext r; rfl
    · funext r; simp [projErr, sAct, h]

theorem projErr_cnotAct_laneEmb (i j : κ) (c t : Q) (w : Symp (Q × κ) F2) :
    projErr i (Symp.cnotAct (laneEmb j c) (laneEmb j t) w) =
      if i = j then Symp.cnotAct c t (projErr i w) else projErr i w := by
  split_ifs with h
  · subst h
    refine Symp.ext_xz ?_ ?_
    · funext r; by_cases hr : r = t
      · subst hr; simp [projErr, Symp.cnotAct]
      · simp [projErr, Symp.cnotAct, hr]
    · funext r; by_cases hr : r = c
      · subst hr; simp [projErr, Symp.cnotAct]
      · simp [projErr, Symp.cnotAct, hr]
  · refine Symp.ext_xz ?_ ?_ <;> (funext r; simp [projErr, Symp.cnotAct, h])

/-- An operation mapped onto lane `j` acts on lane `i` as `o.act` when `i = j` and trivially
when `i ≠ j`. -/
theorem projErr_act_map (i j : κ) (o : Op Q) (w : Symp (Q × κ) F2) :
    projErr i ((o.map (laneEmb j)).act w) =
      if i = j then o.act (projErr i w) else projErr i w := by
  rcases o with ⟨k, q⟩
  cases k with
  | prep0 | wait | measZ | measX =>
    split_ifs <;> rfl
  | prepPlus | H =>
    simpa [Op.map, Op.act] using projErr_hAct_laneEmb i j (q ⟨0, by decide⟩) w
  | S =>
    simpa [Op.map, Op.act] using projErr_sAct_laneEmb i j (q ⟨0, by decide⟩) w
  | cnot =>
    simpa [Op.map, Op.act] using
      projErr_cnotAct_laneEmb i j (q ⟨0, by decide⟩) (q ⟨1, by decide⟩) w

omit [DecidableEq κ] [DecidableEq Q] in
/-- The measurement bit recorded by an operation on lane `i` depends only on the error projected
to lane `i`. -/
theorem bit_map_laneEmb (i : κ) (o : Op Q) (w : Symp (Q × κ) F2) :
    (o.map (laneEmb i)).bit w = o.bit (projErr i w) := by
  rcases o with ⟨k, q⟩
  cases k <;> rfl

end LaneSymp

/-! ### Lane projections of schedules -/

section Schedule

variable {Loc κ : Type} [DecidableEq κ]

/-- The list of locations on lane `i` appearing in a schedule `ℓ : List (Loc × κ)`, in order. -/
def laneProj (i : κ) (ℓ : List (Loc × κ)) : List Loc :=
  ℓ.filterMap fun p => if p.2 = i then some p.1 else none

@[simp] theorem laneProj_nil (i : κ) : laneProj (Loc := Loc) i [] = [] := rfl

theorem laneProj_cons (i : κ) (p : Loc × κ) (ℓ : List (Loc × κ)) :
    laneProj i (p :: ℓ) = if p.2 = i then p.1 :: laneProj i ℓ else laneProj i ℓ := by
  unfold laneProj
  split_ifs with h <;> simp [h]

theorem laneProj_append (i : κ) (ℓ₁ ℓ₂ : List (Loc × κ)) :
    laneProj i (ℓ₁ ++ ℓ₂) = laneProj i ℓ₁ ++ laneProj i ℓ₂ :=
  List.filterMap_append

theorem laneProj_eq_nil_of_forall_ne {i : κ} {ℓ : List (Loc × κ)}
    (h : ∀ p ∈ ℓ, p.2 ≠ i) : laneProj i ℓ = [] := by
  induction ℓ with
  | nil => rfl
  | cons p ℓ ih =>
    rw [laneProj_cons, ite_eq_right (h p List.mem_cons_self)]
    exact ih fun q hq => h q (List.mem_cons_of_mem _ hq)

theorem laneProj_map_const (i j : κ) (ls : List Loc) :
    laneProj i (ls.map fun L => (L, j)) = if j = i then ls else [] := by
  induction ls with
  | nil => split_ifs <;> rfl
  | cons L ls ih =>
    rw [List.map_cons, laneProj_cons, ih]
    split_ifs <;> rfl

theorem laneProj_takeWhile_ne [DecidableEq Loc] {ℓ : List (Loc × κ)} (hnd : ℓ.Nodup)
    (L : Loc) (i : κ) :
    laneProj i (ℓ.takeWhile (· ≠ (L, i))) = (laneProj i ℓ).takeWhile (· ≠ L) := by
  induction ℓ with
  | nil => rfl
  | cons p ℓ ih =>
    have hnd' : ℓ.Nodup := (List.nodup_cons.1 hnd).2
    by_cases hp : p = (L, i)
    · subst hp
      simp [laneProj_cons]
    · rw [List.takeWhile_cons_of_pos (by simpa using hp), laneProj_cons, laneProj_cons]
      by_cases hpi : p.2 = i
      · have hp1 : p.1 ≠ L := fun h1 => hp (Prod.ext h1 hpi)
        rw [ite_eq_left hpi, ite_eq_left hpi,
          List.takeWhile_cons_of_pos (by simpa using hp1), ih hnd']
      · rw [ite_eq_right hpi, ite_eq_right hpi, ih hnd']

/-- Lane-after-lane schedule on `Loc × κ`: run all locations of lane `i`, then the next lane. -/
def orderByLane (order : List Loc) (lanes : List κ) : List (Loc × κ) :=
  lanes.flatMap fun i => order.map fun L => (L, i)

/-- Location-by-location schedule on `Loc × κ`: run each location across all lanes (the parallel
register gate `U^{⊗κ}`) before advancing to the next location. -/
def orderByLoc (order : List Loc) (lanes : List κ) : List (Loc × κ) :=
  order.flatMap fun L => lanes.map fun i => (L, i)

omit [DecidableEq κ] in
theorem nodup_orderByLane {order : List Loc} {lanes : List κ}
    (ho : order.Nodup) (hl : lanes.Nodup) : (orderByLane order lanes).Nodup := by
  unfold orderByLane
  rw [List.nodup_flatMap]
  refine ⟨fun i _ => ho.map fun _ _ h => congrArg Prod.fst h, hl.imp_of_mem ?_⟩
  intro i _ j _ hij p hpi hpj
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hpi
  obtain ⟨_, _, heq⟩ := List.mem_map.1 hpj
  exact hij (congrArg Prod.snd heq).symm

omit [DecidableEq κ] in
theorem mem_orderByLane {order : List Loc} {lanes : List κ}
    (ho : ∀ L, L ∈ order) (hl : ∀ i, i ∈ lanes) (p : Loc × κ) :
    p ∈ orderByLane order lanes :=
  List.mem_flatMap.2 ⟨p.2, hl p.2, List.mem_map.2 ⟨p.1, ho p.1, rfl⟩⟩

theorem laneProj_orderByLane {order : List Loc} {lanes : List κ}
    (hl : lanes.Nodup) (hmem : ∀ i, i ∈ lanes) (i : κ) :
    laneProj i (orderByLane order lanes) = order := by
  unfold orderByLane
  have hi : i ∈ lanes := hmem i
  clear hmem
  induction lanes with
  | nil => exact absurd hi List.not_mem_nil
  | cons j js ih =>
    rw [List.flatMap_cons, laneProj_append, laneProj_map_const]
    have hnd := List.nodup_cons.1 hl
    by_cases hji : j = i
    · subst hji
      rw [ite_eq_left rfl, laneProj_eq_nil_of_forall_ne, List.append_nil]
      intro p hp
      obtain ⟨k, hk, hpm⟩ := List.mem_flatMap.1 hp
      obtain ⟨_, _, rfl⟩ := List.mem_map.1 hpm
      exact fun heq => hnd.1 (heq ▸ hk)
    · rw [ite_eq_right hji, List.nil_append]
      exact ih hnd.2 ((List.mem_cons.1 hi).resolve_left (Ne.symm hji))

omit [DecidableEq κ] in
theorem nodup_orderByLoc {order : List Loc} {lanes : List κ}
    (ho : order.Nodup) (hl : lanes.Nodup) : (orderByLoc order lanes).Nodup := by
  unfold orderByLoc
  rw [List.nodup_flatMap]
  refine ⟨fun L _ => hl.map fun _ _ h => congrArg Prod.snd h, ho.imp_of_mem ?_⟩
  intro L₁ _ L₂ _ hne p hp₁ hp₂
  obtain ⟨_, _, rfl⟩ := List.mem_map.1 hp₁
  obtain ⟨_, _, heq⟩ := List.mem_map.1 hp₂
  exact hne (congrArg Prod.fst heq).symm

omit [DecidableEq κ] in
theorem mem_orderByLoc {order : List Loc} {lanes : List κ}
    (ho : ∀ L, L ∈ order) (hl : ∀ i, i ∈ lanes) (p : Loc × κ) :
    p ∈ orderByLoc order lanes :=
  List.mem_flatMap.2 ⟨p.1, ho p.1, List.mem_map.2 ⟨p.2, hl p.2, rfl⟩⟩

theorem laneProj_orderByLoc {order : List Loc} {lanes : List κ}
    (hl : lanes.Nodup) (hmem : ∀ i, i ∈ lanes) (i : κ) :
    laneProj i (orderByLoc order lanes) = order := by
  have hsingle : ∀ L : Loc, laneProj i (lanes.map fun j => (L, j)) = [L] := by
    intro L
    have hi : i ∈ lanes := hmem i
    clear hmem
    induction lanes with
    | nil => exact absurd hi List.not_mem_nil
    | cons j js ih =>
      rw [List.map_cons, laneProj_cons]
      have hnd := List.nodup_cons.1 hl
      by_cases hji : j = i
      · subst hji
        rw [ite_eq_left rfl, laneProj_eq_nil_of_forall_ne]
        intro p hp
        obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hp
        exact fun heq => hnd.1 (heq ▸ hk)
      · rw [ite_eq_right hji]
        exact ih hnd.2 ((List.mem_cons.1 hi).resolve_left (Ne.symm hji))
  unfold orderByLoc
  induction order with
  | nil => rfl
  | cons L ls ih =>
    rw [List.flatMap_cons, laneProj_append, hsingle L, ih, List.singleton_append]

end Schedule

/-! ### Lifting fragments, faults, flips, and ideal record laws to `Q × κ` -/

section LiftFrag

variable {Q κ : Type} [Fintype Q] [DecidableEq Q] [Fintype κ] [DecidableEq κ]

/-- Lift a fragment `P : Frag Q` to `κ` parallel copies on qubits `Q × κ` and locations
`P.Loc × κ`, ordered by a schedule `ord`. -/
abbrev Frag.liftLanes (P : Frag Q) (ord : List (P.Loc × κ))
    (hnd : ord.Nodup) (hmem : ∀ p, p ∈ ord) : Frag (Q × κ) where
  Loc := P.Loc × κ
  op p := (P.op p.1).map (laneEmb p.2)
  order := ord
  nodup := hnd
  mem_order := hmem

/-- Lift a lane-indexed fault assignment `F : κ → P.Loc → Symp Q F2` to a fault assignment on
`P.Loc × κ` acting on `Q × κ`. -/
def liftFault {Loc : Type} (F : κ → Loc → Symp Q F2) : Loc × κ → Symp (Q × κ) F2 :=
  fun p => liftErr p.2 (F p.2 p.1)

/-- Restrict a fault assignment on `Loc × κ` acting on `Q × κ` to a lane-indexed fault assignment
on `Q`. -/
def projFault {Loc : Type} (G : Loc × κ → Symp (Q × κ) F2) : κ → Loc → Symp Q F2 :=
  fun i L => projErr i (G (L, i))

omit [Fintype Q] [DecidableEq Q] [Fintype κ] in
@[simp] theorem liftFault_zero {Loc : Type} :
    liftFault (Q := Q) (κ := κ) (Loc := Loc) 0 = 0 := by
  funext p; exact liftErr_zero p.2

omit [Fintype Q] [DecidableEq Q] [Fintype κ] in
@[simp] theorem projFault_liftFault {Loc : Type} (F : κ → Loc → Symp Q F2) :
    projFault (liftFault F) = F := by
  funext i L; exact projErr_liftErr_self i (F i L)

omit [Fintype Q] in
/-- Lifting preserves well-formedness for every lane-order-preserving schedule. -/
theorem Frag.WellFormed.liftLanes {P : Frag Q} (hP : P.WellFormed)
    (ord : List (P.Loc × κ)) (hnd : ord.Nodup) (hmem : ∀ p, p ∈ ord)
    (hproj : ∀ i, laneProj i ord = P.order) :
    (P.liftLanes ord hnd hmem).WellFormed := by
  have htouch : ∀ q i,
      (P.liftLanes ord hnd hmem).touching (q, i) = (P.touching q).map (·, i) := by
    intro q i
    have hstep : ∀ ℓ : List (P.Loc × κ),
        ℓ.filter (fun p => (q, i) ∈ ((P.op p.1).map (laneEmb p.2)).support) =
          ((laneProj i ℓ).filter (fun L => q ∈ (P.op L).support)).map (·, i) := by
      intro ℓ
      induction ℓ with
      | nil => rfl
      | cons p ℓ ih =>
        rw [List.filter_cons, laneProj_cons]
        have hmem_iff : (q, i) ∈ ((P.op p.1).map (laneEmb p.2)).support ↔
            p.2 = i ∧ q ∈ (P.op p.1).support := by
          rw [Op.support_map, mem_map]
          constructor
          · rintro ⟨q', hq', heq⟩
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
            exact ⟨rfl, hq'⟩
          · rintro ⟨rfl, hq⟩
            exact ⟨q, hq, rfl⟩
        by_cases hpi : p.2 = i
        · rw [ite_eq_left hpi, List.filter_cons]
          by_cases hq : q ∈ (P.op p.1).support
          · have h1 : (q, i) ∈ ((P.op p.1).map (laneEmb p.2)).support := hmem_iff.2 ⟨hpi, hq⟩
            simp only [decide_eq_true_eq, h1, hq, ite_true, List.map_cons, ih]
            congr 1
            exact Prod.ext rfl hpi
          · have h1 : (q, i) ∉ ((P.op p.1).map (laneEmb p.2)).support :=
              fun h => hq (hmem_iff.1 h).2
            simp [h1, hq, ih]
        · rw [ite_eq_right hpi]
          have h1 : (q, i) ∉ ((P.op p.1).map (laneEmb p.2)).support :=
            fun h => hpi (hmem_iff.1 h).1
          simp [h1, ih]
    unfold Frag.touching
    change ord.filter (fun p => decide ((q, i) ∈ ((P.op p.1).map (laneEmb p.2)).support)) =
      (P.order.filter (fun L => decide (q ∈ (P.op L).support))).map (·, i)
    rw [hstep ord, hproj i]
  intro ⟨q, i⟩
  obtain ⟨hfirst, hpair⟩ := hP q
  refine ⟨fun hlen => ?_, fun a b ha hb hab => ?_⟩
  · have hlen' : 0 < (P.touching q).length := by
      simpa [htouch q i, List.length_map] using hlen
    have h0 : ((P.liftLanes ord hnd hmem).touching (q, i))[0] = ((P.touching q)[0], i) := by
      simp [htouch q i]
    change (P.op (((P.liftLanes ord hnd hmem).touching (q, i))[0]).1).kind.IsPrep
    rw [h0]
    exact hfirst hlen'
  · have ha' : a < (P.touching q).length := by
      simpa [htouch q i, List.length_map] using ha
    have hb' : b < (P.touching q).length := by
      simpa [htouch q i, List.length_map] using hb
    have hga : ((P.liftLanes ord hnd hmem).touching (q, i))[a] = ((P.touching q)[a], i) := by
      simp [htouch q i]
    have hgb : ((P.liftLanes ord hnd hmem).touching (q, i))[b] = ((P.touching q)[b], i) := by
      simp [htouch q i]
    change ¬ (P.op (((P.liftLanes ord hnd hmem).touching (q, i))[b]).1).kind.IsPrep ∧
      ¬ (P.op (((P.liftLanes ord hnd hmem).touching (q, i))[a]).1).kind.IsMeas
    rw [hga, hgb]
    exact hpair a b ha' hb' hab

/-- Admissible faults on `Φ ×ˢ univ` of a lifted fragment are exactly lifted lane-wise admissible
faults on `Φ`. -/
theorem Frag.adm_liftFault_iff (P : Frag Q) (ord : List (P.Loc × κ))
    (hnd : ord.Nodup) (hmem : ∀ p, p ∈ ord)
    (Φ : Finset P.Loc) (F : κ → P.Loc → Symp Q F2) :
    (P.liftLanes ord hnd hmem).Adm (Φ ×ˢ univ) (liftFault F) ↔ ∀ i, P.Adm Φ (F i) := by
  constructor
  · intro ⟨hΦ, hsupp⟩ i
    refine ⟨fun L hL => ?_, fun L => ?_⟩
    · have h0 : liftFault F (L, i) = 0 := hΦ (L, i) (by simp [hL])
      have h1 := congrArg (projErr i) h0
      simpa [liftFault] using h1
    · have hsub := hsupp (L, i)
      simp only [Op.support_map, liftFault] at hsub
      simpa using support_projErr_subset hsub
  · intro hF
    refine ⟨fun ⟨L, i⟩ hLi => ?_, fun ⟨L, i⟩ => ?_⟩
    · have hL : L ∉ Φ := fun hm => hLi (mem_product.2 ⟨hm, mem_univ i⟩)
      simp [liftFault, (hF i).1 L hL]
    · simp only [Op.support_map, liftFault]
      exact support_liftErr_subset ((hF i).2 L)

/-- Every admissible fault assignment `G` of a lifted fragment on `Φ ×ˢ univ` equals the lift of
its lane projection `projFault G`, which is admissible lane by lane on `Φ`. -/
theorem Frag.eq_liftFault_projFault_of_adm (P : Frag Q) (ord : List (P.Loc × κ))
    (hnd : ord.Nodup) (hmem : ∀ p, p ∈ ord)
    {Φ : Finset P.Loc} {G : P.Loc × κ → Symp (Q × κ) F2}
    (hG : (P.liftLanes ord hnd hmem).Adm (Φ ×ˢ univ) G) :
    G = liftFault (projFault G) ∧ ∀ i, P.Adm Φ (projFault G i) := by
  have heq : G = liftFault (projFault G) := by
    funext ⟨L, i⟩
    have hsub := hG.2 (L, i)
    simp only [Op.support_map] at hsub
    exact (liftErr_projErr_of_support hsub).symm
  refine ⟨heq, (P.adm_liftFault_iff ord hnd hmem Φ (projFault G)).1 (heq ▸ hG)⟩

/-! ### Part 1: Propagated flips decouple across lanes -/

omit [Fintype Q] [Fintype κ] in
private theorem projErr_foldl_errStep (P : Frag Q) (F : κ → P.Loc → Symp Q F2) (i : κ)
    (ℓ : List (P.Loc × κ)) (w : Symp (Q × κ) F2) :
    projErr i (ℓ.foldl (errStep (fun p => (P.op p.1).map (laneEmb p.2)) (liftFault F)) w) =
      (laneProj i ℓ).foldl (errStep P.op (F i)) (projErr i w) := by
  induction ℓ generalizing w with
  | nil => rfl
  | cons p ℓ ih =>
    rw [List.foldl_cons, laneProj_cons, ih]
    simp only [errStep, projErr_add, projErr_act_map, liftFault, projErr_liftErr]
    by_cases hpi : p.2 = i
    · have hip : i = p.2 := hpi.symm
      subst hip
      simp [List.foldl_cons, errStep]
    · have hip : i ≠ p.2 := Ne.symm hpi
      simp [hpi, hip]

/-- **Propagated flips on `Q × κ` agree lane by lane**: in a lifted fragment with any
lane-order-preserving schedule, the flip at location `(L, i)` caused by `liftFault F` equals the
one-lane flip of `F i` at `L`. -/
theorem Frag.flip_liftLanes (P : Frag Q) (ord : List (P.Loc × κ))
    (hnd : ord.Nodup) (hmem : ∀ p, p ∈ ord) (hproj : ∀ i, laneProj i ord = P.order)
    (F : κ → P.Loc → Symp Q F2) (L : P.Loc) (i : κ) :
    (P.liftLanes ord hnd hmem).flip (liftFault F) (L, i) = P.flip (F i) L := by
  rw [← Frag.flipIn_zero, ← Frag.flipIn_zero, Frag.flipIn_eq, Frag.flipIn_eq]
  simp only [Frag.liftLanes, bit_map_laneEmb, projErr_add]
  congr 1
  rw [Frag.errBefore, Frag.errBefore, projErr_foldl_errStep, laneProj_takeWhile_ne hnd, hproj i,
    projErr_zero, liftFault, projErr_liftErr_self]

/-! ### Part 2: Ideal record laws factor across lanes -/

/-- The tensor product over lanes `i : κ` of state vectors `ψ i : (Q → F2) → ℂ`, as a vector on
the combined register `Q × κ → F2`. -/
def prodVecQ (ψ : κ → (Q → F2) → ℂ) : (Q × κ → F2) → ℂ :=
  fun σ => ∏ i, ψ i (fun q => σ (q, i))

/-- An operator placed on lane `j` acts on a product vector over lanes by updating lane `j`
alone. -/
theorem placeAlong_laneEmb_mulVec_prodVecQ (j : κ) (M : Matrix (Q → F2) (Q → F2) ℂ)
    (ψ : κ → (Q → F2) → ℂ) :
    ManyBody.placeAlong (X := fun _ : Q × κ => F2) (laneEmb j) M *ᵥ prodVecQ ψ =
      prodVecQ (Function.update ψ j (M *ᵥ ψ j)) := by
  funext σ
  rw [Matrix.mulVec, dotProduct]
  have hterm : ∀ τ : Q × κ → F2,
      ManyBody.placeAlong (X := fun _ : Q × κ => F2) (laneEmb j) M σ τ * prodVecQ ψ τ =
        if ∀ v, (∀ u, laneEmb j u ≠ v) → σ v = τ v then
          (M (σ ∘ laneEmb j) (τ ∘ laneEmb j) * ψ j (τ ∘ laneEmb j)) *
            ∏ i ∈ univ.erase j, ψ i (fun q => σ (q, i))
        else 0 := by
    intro τ
    rw [ManyBody.placeAlong_apply]
    split_ifs with h
    · rw [prodVecQ, ← Finset.mul_prod_erase univ _ (mem_univ j), mul_assoc]
      congr 2
      refine prod_congr rfl fun i hi => ?_
      have hij : i ≠ j := (mem_erase.1 hi).1
      congr 1
      funext q
      exact (h (q, i) fun u hu => hij (congrArg Prod.snd hu).symm).symm
    · exact zero_mul _
  simp_rw [hterm]
  rw [Noiseless.sum_agree_off (laneEmb j) σ
      (fun z => (M (σ ∘ laneEmb j) z * ψ j z) * ∏ i ∈ univ.erase j, ψ i (fun q => σ (q, i))),
    ← sum_mul, prodVecQ, ← Finset.mul_prod_erase univ _ (mem_univ j)]
  congr 1
  · rw [Function.update_self, Matrix.mulVec, dotProduct]
    rfl
  · refine prod_congr rfl fun i hi => ?_
    rw [Function.update_of_ne (mem_erase.1 hi).1]

private theorem prod_locMat_liftLanes_mulVec (P : Frag Q) (s' : P.Loc × κ → F2)
    (ℓ : List (P.Loc × κ)) (ψ : κ → (Q → F2) → ℂ) :
    (ℓ.map fun p => ((P.op p.1).map (laneEmb p.2)).locMat (s' p)).reverse.prod *ᵥ prodVecQ ψ =
      prodVecQ fun i =>
        ((laneProj i ℓ).map fun L => (P.op L).locMat (s' (L, i))).reverse.prod *ᵥ ψ i := by
  induction ℓ generalizing ψ with
  | nil =>
    simp
  | cons p ℓ ih =>
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_cons, List.prod_nil,
      mul_one, ← Matrix.mulVec_mulVec, Op.locMat_map, placeAlong_laneEmb_mulVec_prodVecQ, ih]
    congr 1
    funext i
    rw [laneProj_cons]
    by_cases hpi : p.2 = i
    · subst hpi
      simp [Function.update_self, Matrix.mulVec_mulVec]
    · have hip : i ≠ p.2 := Ne.symm hpi
      simp [hpi, Function.update_of_ne hip]

omit [DecidableEq Q] [DecidableEq κ] in
theorem single_zero_eq_prodVecQ :
    (Pi.single 0 1 : (Q × κ → F2) → ℂ) = prodVecQ fun _ : κ => (Pi.single 0 1 : (Q → F2) → ℂ) := by
  funext σ
  simp only [prodVecQ, Pi.single_apply]
  by_cases hσ : σ = 0
  · subst hσ
    simp only [↓reduceIte]
    exact (prod_eq_one fun _ _ => ite_eq_left rfl).symm
  · rw [ite_eq_right hσ]
    obtain ⟨p, hp⟩ : ∃ p, σ p ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hσ (funext hc)
    exact (prod_eq_zero (mem_univ p.2) (ite_eq_right fun h => hp (congrFun h p.1))).symm

theorem vecNormSq_prodVecQ (ψ : κ → (Q → F2) → ℂ) :
    vecNormSq (prodVecQ ψ) = ∏ i, vecNormSq (ψ i) := by
  simp only [vecNormSq, prodVecQ, map_prod]
  rw [Fintype.prod_sum]
  let e : (Q × κ → F2) ≃ (κ → Q → F2) :=
    { toFun := fun σ i q => σ (q, i)
      invFun := fun f p => f p.2 p.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- **The ideal record law on `Q × κ` factors as the product over lanes**: for any
lane-order-preserving schedule `ord`, the ideal record probability of `s'` in `P.liftLanes ord`
is `∏ i, P.recLaw (fun L => s' (L, i))`. -/
theorem Frag.recLaw_liftLanes (P : Frag Q) (ord : List (P.Loc × κ))
    (hnd : ord.Nodup) (hmem : ∀ p, p ∈ ord) (hproj : ∀ i, laneProj i ord = P.order)
    (s' : P.Loc × κ → F2) :
    (P.liftLanes ord hnd hmem).recLaw s' = ∏ i, P.recLaw (fun L => s' (L, i)) := by
  rw [Frag.recLaw_eq_vecNormSq, single_zero_eq_prodVecQ]
  have hloc : (P.liftLanes ord hnd hmem).locOp s' =
      (ord.map fun p => ((P.op p.1).map (laneEmb p.2)).locMat (s' p)).reverse.prod := rfl
  rw [hloc, prod_locMat_liftLanes_mulVec, vecNormSq_prodVecQ]
  refine prod_congr rfl fun i _ => ?_
  rw [hproj i, Frag.recLaw_eq_vecNormSq]
  rfl

end LiftFrag

/-! ### Register circuits as genuine quantum circuits on `Q × κ` -/

namespace RCirc

variable {κ Out : Type} [Fintype κ] [DecidableEq κ]

/-- **A register circuit realized as a genuine quantum stabilizer circuit (`Circ Out`)** on the
physical qubits `C.Q × κ` and locations `C.Loc × κ`, with any valid schedule `ord`
(Yamasaki–Koashi, arXiv:2207.08826v3, registers of eq. `k_Q_l`). -/
abbrev toCirc (C : RCirc κ Out) (ord : List (C.Loc × κ))
    (hnd : ord.Nodup) (hmem : ∀ p, p ∈ ord) : Circ Out where
  Q := C.Q × κ
  frag := C.frag.liftLanes ord hnd hmem
  post s' := C.post fun i L => s' (L, i)

/-- **Lane-after-lane realization** of a register circuit as a genuine quantum circuit on
`C.Q × κ`: runs all operations of lane `i`, then the next lane. -/
noncomputable abbrev toCircByLane (C : RCirc κ Out) : Circ Out :=
  C.toCirc (orderByLane C.frag.order (univ : Finset κ).toList)
    (nodup_orderByLane C.frag.nodup (nodup_toList _))
    (mem_orderByLane C.frag.mem_order fun i => mem_toList.2 (mem_univ i))

/-- **Location-by-location realization** of a register circuit as a genuine quantum circuit on
`C.Q × κ`: at each register location `L`, applies the operation across all lanes `κ` (the
parallel register gate `U^{⊗κ}`) before advancing to the next location. -/
noncomputable abbrev toCircByLoc (C : RCirc κ Out) : Circ Out :=
  C.toCirc (orderByLoc C.frag.order (univ : Finset κ).toList)
    (nodup_orderByLoc C.frag.nodup (nodup_toList _))
    (mem_orderByLoc C.frag.mem_order fun i => mem_toList.2 (mem_univ i))

theorem toCircByLane_wellFormed {C : RCirc κ Out} (hC : C.frag.WellFormed) :
    C.toCircByLane.frag.WellFormed :=
  hC.liftLanes _ _ _ (laneProj_orderByLane (nodup_toList _) fun i => mem_toList.2 (mem_univ i))

theorem toCircByLoc_wellFormed {C : RCirc κ Out} (hC : C.frag.WellFormed) :
    C.toCircByLoc.frag.WellFormed :=
  hC.liftLanes _ _ _ (laneProj_orderByLoc (nodup_toList _) fun i => mem_toList.2 (mem_univ i))

/-- **Product-lane semantics equals the quantum circuit semantics on `Q × κ`** (removes
Restriction 1 of `docs/paper-gaps/yk22_registers.tex`; Yamasaki–Koashi, arXiv:2207.08826v3,
eq. `k_Q_l`). For every lane-order-preserving schedule `ord` on `C.Loc × κ` and every fault
assignment `F : κ → C.Loc → Symp C.Q F2`, the genuine `QICLean` outcome distribution of
`C.toCirc ord` with faults `liftFault F` equals `C.out F`. -/
theorem toCirc_out_eq [DecidableEq Out] (C : RCirc κ Out) (ord : List (C.Loc × κ))
    (hnd : ord.Nodup) (hmem : ∀ p, p ∈ ord) (hproj : ∀ i, laneProj i ord = C.frag.order)
    (F : κ → C.Loc → Symp C.Q F2) :
    (C.toCirc ord hnd hmem).out (liftFault F) = C.out F := by
  funext x
  rw [Circ.out_eq, RCirc.out]
  let e : (C.Loc × κ → F2) ≃ (κ → C.Loc → F2) :=
    { toFun := fun s' i L => s' (L, i)
      invFun := fun s p => s p.2 p.1
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  refine Fintype.sum_equiv e _ _ fun s' => ?_
  have hlaw : (C.toCirc ord hnd hmem).frag.recLaw s' = C.lawProd (e s') :=
    C.frag.recLaw_liftLanes ord hnd hmem hproj s'
  have hpost : (C.toCirc ord hnd hmem).post (s' + (C.toCirc ord hnd hmem).frag.flip (liftFault F)) =
      C.post (e s' + fun i => C.frag.flip (F i)) := by
    refine congrArg C.post ?_
    funext i L
    simp only [e, Equiv.coe_fn_mk, Pi.add_apply]
    congr 1
    exact C.frag.flip_liftLanes ord hnd hmem hproj F L i
  rw [hlaw, hpost]

/-- Every admissible fault `G` of `C.toCirc ord` on `Φ ×ˢ univ` has the same quantum outcome
distribution as `C.out (projFault G)`. -/
theorem toCirc_out_eq_of_adm [DecidableEq Out] (C : RCirc κ Out) (ord : List (C.Loc × κ))
    (hnd : ord.Nodup) (hmem : ∀ p, p ∈ ord) (hproj : ∀ i, laneProj i ord = C.frag.order)
    {Φ : Finset C.Loc} {G : C.Loc × κ → Symp (C.Q × κ) F2}
    (hG : (C.toCirc ord hnd hmem).frag.Adm (Φ ×ˢ univ) G) :
    (C.toCirc ord hnd hmem).out G = C.out (projFault G) := by
  have heq := (C.frag.eq_liftFault_projFault_of_adm ord hnd hmem hG).1
  conv_lhs => rw [heq]
  exact C.toCirc_out_eq ord hnd hmem hproj (projFault G)

/-- The ideal quantum output distribution of `C.toCirc ord` equals `(RCirc.regModel C).ideal`. -/
theorem toCirc_out_zero_eq [Fintype Out] [DecidableEq Out] (C : RCirc κ Out)
    (ord : List (C.Loc × κ)) (hnd : ord.Nodup) (hmem : ∀ p, p ∈ ord)
    (hproj : ∀ i, laneProj i ord = C.frag.order) :
    (C.toCirc ord hnd hmem).out 0 = (RCirc.regModel C).ideal := by
  simpa [RCirc.regModel] using C.toCirc_out_eq ord hnd hmem hproj 0

/-- Lane-after-lane quantum circuit realization matches `RCirc.out` identically. -/
theorem toCircByLane_out_eq [DecidableEq Out] (C : RCirc κ Out) (F : κ → C.Loc → Symp C.Q F2) :
    C.toCircByLane.out (liftFault F) = C.out F :=
  C.toCirc_out_eq _ _ _
    (laneProj_orderByLane (nodup_toList _) fun i => mem_toList.2 (mem_univ i)) F

/-- Location-by-location (parallel register gate `U^{⊗κ}`) quantum circuit realization matches
`RCirc.out` identically. -/
theorem toCircByLoc_out_eq [DecidableEq Out] (C : RCirc κ Out) (F : κ → C.Loc → Symp C.Q F2) :
    C.toCircByLoc.out (liftFault F) = C.out F :=
  C.toCirc_out_eq _ _ _
    (laneProj_orderByLoc (nodup_toList _) fun i => mem_toList.2 (mem_univ i)) F

theorem toCircByLane_out_zero_eq [Fintype Out] [DecidableEq Out] (C : RCirc κ Out) :
    C.toCircByLane.out 0 = (RCirc.regModel C).ideal := by
  simpa [RCirc.regModel] using C.toCircByLane_out_eq 0

theorem toCircByLoc_out_zero_eq [Fintype Out] [DecidableEq Out] (C : RCirc κ Out) :
    C.toCircByLoc.out 0 = (RCirc.regModel C).ideal := by
  simpa [RCirc.regModel] using C.toCircByLoc_out_eq 0

/-! ### Physical one-lane circuit (`κ = Unit`) -/

/-- A one-lane register circuit viewed directly as a physical stabilizer circuit `Circ Out`
(with the same qubits, fragment, and classical output). -/
abbrev toPhysicalCirc (C : RCirc Unit Out) : Circ Out where
  Q := C.Q
  frag := C.frag
  post s := C.post fun _ => s

theorem toPhysicalCirc_out_eq [DecidableEq Out] (C : RCirc Unit Out)
    (F : C.Loc → Symp C.Q F2) :
    C.toPhysicalCirc.out F = C.out (fun _ => F) := by
  have h := out_ofCirc (κ := Unit) C.toPhysicalCirc (fun _ => F)
  simpa [toPhysicalCirc, ofCirc] using h.symm

/-- Every `AdvNoise` realization on `pauliModel C.toPhysicalCirc` induces an `AdvNoise` on
`RCirc.regModel C` with the exact same outcome distribution and rates. -/
theorem levelReduces_pauliModel_toPhysicalCirc [Fintype Out] [DecidableEq Out]
    {I : Type*} [Fintype I] (C : RCirc Unit Out) (p : ℝ) :
    LevelReduces I (pauliModel C.toPhysicalCirc) (RCirc.regModel C) p p := fun ν hν =>
  ⟨{ w := ν.w
     w_nonneg := ν.w_nonneg
     w_sum := ν.w_sum
     path := ν.path
     real := fun i => ⟨fun _ => (ν.real i).val, fun _ => (ν.real i).property⟩
     rate := ν.rate
     sum_superset_le := ν.sum_superset_le },
    funext fun x => sum_congr rfl fun i _ =>
      congrArg (ν.w i * ·) (congrFun (C.toPhysicalCirc_out_eq (ν.real i).val) x).symm,
    hν⟩

end RCirc

/-! ### End-to-end quantum-circuit accuracy for the Yamasaki–Koashi register tower -/

section QuantumTower

variable {μ : ℕ → Type} [∀ l, Fintype (μ l)] [∀ l, DecidableEq (μ l)]
  {Out : Type} [Fintype Out] [DecidableEq Out] {I : Type*} [Fintype I]

/-- **End-to-end quantum-circuit accuracy of the Yamasaki–Koashi register tower**
(arXiv:2207.08826v3, Theorem `general_logical_error_rate` for `t = 1`, eqs. `bound` and `p_L`,
with genuine `QICLean` quantum-circuit semantics on both the physical circuit and the logical
multi-lane circuit `C₀.toCirc` on `C₀.Q × Lanes μ L` qubits). Under adversarial local stochastic
Pauli noise `ν` of rates at most `p` on the compiled physical quantum circuit
`(regLevelCompile G L C₀).toPhysicalCirc`, the output distribution `ν.out` is within
`|C₀| (2^{2α} p)^{2^L} / 2^{α (L + 2)}` in total variation distance of the genuine ideal quantum
circuit output `(C₀.toCirc ord).out 0` on `C₀.Q × Lanes μ L` qubits, for every lane-order-preserving
schedule `ord` (including `toCircByLane` and `toCircByLoc`). -/
theorem totalVariationDistance_pauliModel_regLevelCompile_toCirc_le {G : ∀ l, RGadgets (μ l)}
    (hG : ∀ l, (G (l + 1)).IsLaneFT 1) {α : ℝ}
    (hα : ∀ l, ((G (l + 1)).toGadgets.exRecBound.choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ)))
    (L : ℕ) (C₀ : RCirc (Lanes μ L) Out) (hC₀ : C₀.frag.WellFormed)
    (ord : List (C₀.Loc × Lanes μ L)) (hnd : ord.Nodup) (hmem : ∀ p, p ∈ ord)
    (hproj : ∀ i, laneProj i ord = C₀.frag.order)
    {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (pauliModel (regLevelCompile G L C₀).toPhysicalCirc) I)
    (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out ((C₀.toCirc ord hnd hmem).out 0) ≤
      Fintype.card C₀.Loc * (((2 : ℝ) ^ (2 * α) * p) ^ 2 ^ L / (2 : ℝ) ^ (α * (L + 2 : ℕ))) := by
  obtain ⟨ν', hout, hrate⟩ :=
    RCirc.levelReduces_pauliModel_toPhysicalCirc (regLevelCompile G L C₀) p ν hν
  rw [← hout, C₀.toCirc_out_zero_eq ord hnd hmem hproj]
  exact totalVariationDistance_out_ideal_le_reg_of_le_two_rpow hG hα L C₀ hC₀ hp ν' hrate

/-- **End-to-end quantum-circuit threshold `2^{-2α}` of the Yamasaki–Koashi register tower**
comparing the genuine compiled physical circuit `(regLevelCompile G L C₀).toPhysicalCirc` under
`pauliModel` directly against the genuine ideal logical quantum circuit `C₀.toCircByLoc` (and
`C₀.toCircByLane`) on `C₀.Q × Lanes μ L` physical qubits. -/
theorem exists_level_pauliModel_regLevelCompile_toCirc {G : ∀ l, RGadgets (μ l)}
    (hG : ∀ l, (G (l + 1)).IsLaneFT 1) {α : ℝ} (hα0 : 0 ≤ α)
    (hα : ∀ l, ((G (l + 1)).toGadgets.exRecBound.choose 2 : ℝ) ≤ (2 : ℝ) ^ (α * (l + 1 : ℕ)))
    {p : ℝ} (hp : 0 ≤ p) (hpth : p < (2 : ℝ) ^ (-(2 * α))) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L, L₀ ≤ L → ∀ C₀ : RCirc (Lanes μ L) Out, C₀.frag.WellFormed →
      Fintype.card C₀.Loc ≤ T →
      ∀ ν : AdvNoise (pauliModel (regLevelCompile G L C₀).toPhysicalCirc) I,
        (∀ l, ν.rate l ≤ p) →
        statDist ν.out (C₀.toCircByLoc.out 0) ≤ ε ∧
          statDist ν.out (C₀.toCircByLane.out 0) ≤ ε := by
  obtain ⟨L₀, hL₀⟩ :=
    exists_level_reg_of_le_two_rpow (μ := μ) (Out := Out) (I := I) hG hα0 hα hp hpth T hε
  refine ⟨L₀, fun L hL C₀ hC₀ hT ν hν => ?_⟩
  obtain ⟨ν', hout, hrate⟩ :=
    RCirc.levelReduces_pauliModel_toPhysicalCirc (regLevelCompile G L C₀) p ν hν
  have hbound := hL₀ L hL C₀ hC₀ hT ν' hrate
  rw [← hout]
  exact ⟨by rwa [C₀.toCircByLoc_out_zero_eq], by rwa [C₀.toCircByLane_out_zero_eq]⟩

end QuantumTower

end FTQCLean.Tower
