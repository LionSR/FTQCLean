/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Apart
import FTQCLean.FT.Threshold.AGP.Grid.Flow
import FTQCLean.FT.Threshold.ThresholdEstimates
import FTQCLean.FT.Threshold.ThresholdSurface
import FTQCLean.FT.Tower.CSS.Circuits.BornBridge

/-!
# The concatenated simulation on the grid and on two lines

A CSS circuit is placed on the square grid, or on two lines, if every location has a time step and
sites such that a qubit rests or moves by one unit at every time step between its preparation and
its measurement, a `CNOT` acts on neighbours, and the locations at the same time use disjoint sites
(`AGP.Grid.Placed`). The simulation of a placed circuit with the placed gadgets of the
`[[7, 1, 3]]` code is placed again (`AGP.Grid.Placed.ft`), so the levels of the concatenated
simulation (`AGP.Grid.lev`) are all circuits with neighbour interactions.

One level maps the rates of the rests, of the other one-qubit locations and of the `CNOT`s to those
of the level below by `AGP.Grid.flow` (`AGP.Grid.exists_reduce`).

## Main definitions

* `AGP.Grid.Placed`: a CSS circuit placed on the grid or on two lines.
* `AGP.Grid.liftC`, `AGP.Grid.lev`: the schedule of the simulation; the levels of the concatenated
  simulation.
* `AGP.Grid.kindOf`: the kind of a location: a rest, another one-qubit location, a `CNOT`.

## Main statements

* `AGP.Grid.Placed.ft`: **the simulation of a placed circuit is placed.**
* `AGP.Grid.exists_reduce`: **one level of the simulation**, with rates for the three kinds.
* `AGP.Grid.exists_reduce_chain`: several levels, along a list of rates checked by the kernel.
* `AGP.Grid.card_lev_succ_le`: a level has at most `1737` times the locations of the level below.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Theorem 14.6, Section 15.2.2; K. M. Svore, D. P. DiVincenzo and
B. M. Terhal, arXiv:quant-ph/0604090; A. M. Stephens, A. G. Fowler and L. C. L. Hollenberg,
arXiv:quant-ph/0702201.
-/

open Finset

namespace AGP

namespace Grid

open CSSTower (Sch)

variable {Out : Type}

/-! ### Placed circuits -/

/-- **A CSS circuit placed and timed on the square grid** (`tw = false`) **or on two lines**
(`tw = true`) by the schedule `σ` (Gottesman, Definition 10.1 and Section 15.2.2): every qubit has
a location at every time step from its preparation to its measurement, which finds it at the site
where the last one has left it; a wait location with a direction is a move by one unit; a `CNOT`
acts on neighbours; locations at the same time use disjoint sites. The first condition is the
convention that a `CNOT` has the basis bit `false`. A preparation with a direction is the place at
which a state arrives. -/
def PlacedA (tw : Bool) (C : CSSTower.Circuit Out) (σ : C.L → Sch) : Prop :=
  (∀ l a c h, (l, CSSTower.Op.cnot a c h) ∈ C.prog → C.basis l = false) ∧
    CSSTower.Walk σ (fun _ => none) C.prog ∧ Apart σ ∧ (tw = true → OnLines σ)

/-- **A CSS circuit placed and timed on the square grid or on two lines without arriving states**:
every preparation is one of `|0⟩` or `|+⟩` in place. -/
def Placed (tw : Bool) (C : CSSTower.Circuit Out) (σ : C.L → Sch) : Prop :=
  PlacedA tw C σ ∧ ∀ l q, (l, CSSTower.Op.prep q) ∈ C.prog → (σ l).1 = none

variable {tw : Bool} {C : CSSTower.Circuit Out} {σ : C.L → Sch}

theorem PlacedA.not_isLink (h : PlacedA tw C σ) :
    ∀ l q, (l, CSSTower.Op.meas q) ∈ C.prog → ¬ BitTower.IsLink (CSSTower.skel C.prog) (l, q) :=
  fun _ _ hx => not_isLink_of_walk C.nodup h.2.1 hx

theorem Placed.not_isLink (h : Placed tw C σ) :
    ∀ l q, (l, CSSTower.Op.meas q) ∈ C.prog → ¬ BitTower.IsLink (CSSTower.skel C.prog) (l, q) :=
  h.1.not_isLink

theorem Placed.arrives (h : Placed tw C σ) {l : C.L} {op : CSSTower.Op C.Q}
    (hx : (l, op) ∈ C.prog) : arrives (tags σ l).1 op = false := by
  cases op with
  | prep q => simp [Grid.arrives, tags, h.2 l q hx]
  | _ => rfl

/-- The location of a site of the program of `FT(C)`. -/
theorem eq_siteLoc {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
    {β : L → Bool} {g : L → Option (Fin 4) × Bool} {s : Site P β g tw}
    {op : CSSTower.Op (CSSTower.FQ P)} (h : (s, op) ∈ ftProg P β g tw) :
    op = siteLoc P β g tw s := by
  obtain ⟨x, -, h⟩ := List.mem_flatMap.mp h
  rcases List.mem_append.mp h with h | h
  · obtain ⟨i, -, h⟩ := List.mem_map.mp h
    cases h
    rfl
  · obtain ⟨q, -, h⟩ := List.mem_flatMap.mp h
    split_ifs at h with hk
    · obtain ⟨i, -, h⟩ := List.mem_map.mp h
      cases h
      rfl
    · exact absurd h (by simp)

/-- **The schedule of `FT(C)`** for the schedule `σ` of `C`. -/
def liftC (tw : Bool) (C : CSSTower.Circuit Out) (σ : C.L → Sch) : (ft C (tags σ) tw).L → Sch :=
  lift C.prog C.basis (tags σ) tw σ

/-- **The simulation of a placed circuit is placed**, also with arriving states. -/
theorem PlacedA.ft (h : PlacedA tw C σ) : PlacedA tw (ft C (tags σ) tw) (liftC tw C σ) := by
  refine ⟨fun s a c hac hs => ?_, walk_ft C.nodup (fun _ => rfl) h.2.1,
    apart_lift C.nodup C.complete h.2.1 h.2.2.1 h.2.2.2, fun htw => ?_⟩
  · have h1 : CSSTower.Op.cnot a c hac = (siteEnt C.prog C.basis (tags σ) tw s).1.place
        (Compile.at7 (siteBlk C.prog C.basis (tags σ) tw s)) := eq_siteLoc hs
    change (siteEnt C.prog C.basis (tags σ) tw s).1.basis = false
    revert h1
    cases (siteEnt C.prog C.basis (tags σ) tw s).1 <;> simp [Op.place, Op.basis]
  · subst htw
    exact onLines_lift C.nodup C.complete h.2.1

/-- A location of a gadget is not the arrival of a state. -/
def inPlace (e : Ent) : Bool :=
  match e.1 with
  | .prep0 _ | .prepP _ => e.2.2.1.isNone
  | _ => true

theorem inPlace_check : (∀ tw : Bool, (ecL tw).all inPlace = true) ∧
    (∀ tw b : Bool, (prepL tw b).all inPlace = true ∧ (measL tw b).all inPlace = true) ∧
    (∀ tw u : Bool, ∀ d, (goL tw d u).all inPlace = true) ∧
    ∀ tw u : Bool, ∀ d, (cnotL tw d u).all inPlace = true := by
  decide +kernel

/-- No state arrives in the gadget of a location which is not the arrival of a state. -/
theorem all_inPlace {Q : Type} (tw b : Bool) {g : Option (Fin 4) × Bool} {op : CSSTower.Op Q}
    (hg : Grid.arrives g.1 op = false) : (gadE tw b g op).all inPlace = true := by
  obtain ⟨-, h1, h2, h3⟩ := inPlace_check
  cases op with
  | prep q =>
    rw [show gadE tw b g (.prep q) = prepL tw b from
      ite_eq_left (by simpa [Grid.arrives] using hg)]
    exact (h1 tw b).1
  | meas q => exact (h1 tw b).2
  | wait q => exact h2 tw _ _
  | cnot a c h => exact h3 tw _ _

/-- **The simulation of a placed circuit is placed.** -/
theorem Placed.ft (h : Placed tw C σ) : Placed tw (ft C (tags σ) tw) (liftC tw C σ) := by
  refine ⟨h.1.ft, fun s q hs => ?_⟩
  have h1 : CSSTower.Op.prep q = (siteEnt C.prog C.basis (tags σ) tw s).1.place
      (Compile.at7 (siteBlk C.prog C.basis (tags σ) tw s)) := eq_siteLoc hs
  have h2 : inPlace (siteEnt C.prog C.basis (tags σ) tw s) = true := by
    rcases s with ⟨k, e⟩ | ⟨j, i⟩
    · exact List.all_eq_true.mp (inPlace_check.1 tw) _ (List.get_mem _ e)
    · obtain ⟨⟨l, op'⟩, hj, rfl⟩ := List.mem_map.mp (C.complete j)
      refine List.all_eq_true.mp (all_inPlace tw (C.basis l) (h.arrives hj)) _ ?_
      rw [← gadAt_eq C.nodup hj]
      exact List.get_mem _ i
  have h3 : (liftC tw C σ s).1 = (siteEnt C.prog C.basis (tags σ) tw s).2.2.1 := by
    rcases s with ⟨k, e⟩ | ⟨j, i⟩ <;> rfl
  rw [h3]
  clear h3
  revert h1 h2
  obtain ⟨o, m, d, t, p⟩ := siteEnt C.prog C.basis (tags σ) tw s
  cases o with
  | cnot c a =>
    intro h1
    simp only [Op.place] at h1
    split_ifs at h1
  | prep0 q | prepP q => simp [inPlace]
  | _ => simp [Op.place]

/-! ### The kinds of the locations -/

/-- **The kind of a location** of a scheduled circuit: `0` for a rest, `1` for a preparation, a
measurement and a move, `2` for a `CNOT`. -/
def kindOf (C : CSSTower.Circuit Out) (σ : C.L → Sch) (l : C.L) : ℕ :=
  match C.prog.lookup l with
  | some op => opKind (σ l).1 op
  | none => 0

theorem kindOf_eq {l : C.L} {op : CSSTower.Op C.Q} (hx : (l, op) ∈ C.prog) :
    kindOf C σ l = opKind (σ l).1 op := by
  rw [kindOf, Compile.lookup_eq_of_mem C.nodup hx]

theorem opKind_place {X : Type} [DecidableEq X] {ι : ℕ → X} {n : ℕ}
    (hι : Set.InjOn ι (Set.Iio n)) {e : Ent} (he : e.1.IsCSSOn n) :
    opKind e.2.2.1 (e.1.place ι) = lkind e := by
  obtain ⟨o, m, d, t, p⟩ := e
  cases o with
  | cnot c a =>
    obtain ⟨h1, h2⟩ := he
    simp only [Op.qubits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      List.nodup_cons, not_false_eq_true, List.nodup_nil, and_self, and_true] at h1 h2
    have hne : ι c ≠ ι a := fun h => h2 (hι h1.1 h1.2 h)
    simp only [Op.place, dite_eq_right hne]
    rfl
  | _ => rfl

/-- **The kind of a location of the simulation** is that of its entry in the gadget. -/
theorem kindOf_ft (h : PlacedA tw C σ) (s : (ft C (tags σ) tw).L) :
    kindOf (ft C (tags σ) tw) (liftC tw C σ) s =
      lkind (siteEnt C.prog C.basis (tags σ) tw s) := by
  obtain ⟨⟨s', op⟩, hx, rfl⟩ := List.mem_map.mp ((ft C (tags σ) tw).complete s)
  refine (kindOf_eq hx).trans ?_
  rw [eq_siteLoc hx]
  rcases s' with ⟨k, e⟩ | ⟨j, i⟩
  · exact opKind_place (at7_injOn (ecBlk_injOn k.val.2 k))
      (of_decide_eq_true (List.all_eq_true.mp (ec_check tw).1 _ (List.get_mem _ e)))
  · obtain ⟨⟨l, op'⟩, hj, rfl⟩ := List.mem_map.mp (C.complete j)
    obtain ⟨s₀, h₀⟩ := exists_wpre h.2.1 hj
    have hB : gadBlkAt C.prog l = gadBlk op' := gadBlkAt_eq C.nodup hj
    have hm : (gadAt C.prog C.basis (tags σ) tw l).get i ∈
        gadE tw (C.basis l) (tags σ l) op' := by
      rw [← gadAt_eq C.nodup hj]
      exact List.get_mem _ i
    have one : ∀ {l' : List Ent} (_ : onQ 7 l' = true),
        (gadAt C.prog C.basis (tags σ) tw l).get i ∈ l' →
        opKind ((gadAt C.prog C.basis (tags σ) tw l).get i).2.2.1
          (((gadAt C.prog C.basis (tags σ) tw l).get i).1.place
            (Compile.at7 (gadBlkAt C.prog l))) =
          lkind ((gadAt C.prog C.basis (tags σ) tw l).get i) := fun h1 h2 =>
      opKind_place (at7_injOn (injOn_one _)) (of_decide_eq_true (List.all_eq_true.mp h1 _ h2))
    cases op' with
    | prep q => exact one (prep_check tw _ _).1 hm
    | meas q => exact one (meas_check tw _).1 hm
    | wait q => exact one (wait_check tw _ _).1 hm
    | cnot a c hac =>
      exact opKind_place (at7_injOn (hB ▸ gadBlk_cnot_injOn hac))
        (of_decide_eq_true (List.all_eq_true.mp (cnot_check tw _ _).1 _ hm))

/-! ### One level -/

variable [Fintype Out] [DecidableEq Out]

/-- **One level of the simulation** (Gottesman, Theorem 14.6, with a rate per kind of location):
adversarial local stochastic noise on `FT(C)` with rates at most `R` of the kinds of the locations
has the outcome distribution of adversarial local stochastic noise on `C` with the rates `R'`, if
the polynomials `AGP.Grid.flow` of `R` are at most `R'`. -/
theorem exists_reduce (h : Placed tw C σ) {R R' : ℕ → ℝ} (h0 : 0 ≤ R 0) (h01 : R 0 ≤ R 1)
    (h2 : 0 ≤ R 2) (hR : ∀ j < 3, flow tw j R ≤ R' j) (I : Type*) [Fintype I] :
    ProfileReduces I (CSSTower.noisy (ft C (tags σ) tw)) (CSSTower.noisy C)
      (kindOf (ft C (tags σ) tw) (liftC tw C σ)) (kindOf C σ) R R' := by
  refine (levelReduction C (tags σ) tw h.1.1 h.not_isLink).profileReduces fun l => ?_
  obtain ⟨⟨l, op⟩, hx, rfl⟩ := List.mem_map.mp (C.complete l)
  rw [kindOf_eq hx]
  refine (levelReduction_rate_le C (tags σ) tw h.1.1 h.not_isLink hx (h.arrives hx) h0 h01 h2
    (fun s => ?_) fun s => ?_).trans (hR _ (opKind_lt _ op))
  · rw [kindOf_ft h.1]
    have h3 := lkind_lt (siteEnt C.prog C.basis (tags σ) tw s)
    generalize lkind _ = k at h3
    interval_cases k
    · exact h0
    · exact h0.trans h01
    · exact h2
  · rw [kindOf_ft h.1]

/-! ### The levels -/

omit [Fintype Out] [DecidableEq Out] in
/-- **The levels of the concatenated simulation** of a scheduled circuit, with their schedules. -/
def lev (tw : Bool) (x : (C : CSSTower.Circuit Out) × (C.L → Sch)) :
    ℕ → (C : CSSTower.Circuit Out) × (C.L → Sch)
  | 0 => x
  | k + 1 => ⟨ft (lev tw x k).1 (tags (lev tw x k).2) tw, liftC tw (lev tw x k).1 (lev tw x k).2⟩

variable {x : (C : CSSTower.Circuit Out) × (C.L → Sch)}

omit [Fintype Out] [DecidableEq Out] in
/-- **Every level of the simulation of a placed circuit is placed.** -/
theorem Placed.lev (h : Placed tw x.1 x.2) : ∀ k, Placed tw (lev tw x k).1 (lev tw x k).2
  | 0 => h
  | k + 1 => (Placed.lev h k).ft

/-- The kinds of the locations of a level. -/
abbrev kindL (tw : Bool) (x : (C : CSSTower.Circuit Out) × (C.L → Sch)) (k : ℕ) :
    (lev tw x k).1.L → ℕ :=
  kindOf (lev tw x k).1 (lev tw x k).2

omit [Fintype Out] [DecidableEq Out] in
theorem kindOf_lt (C : CSSTower.Circuit Out) (σ : C.L → Sch) (l : C.L) : kindOf C σ l < 3 := by
  obtain ⟨⟨l, op⟩, hx, rfl⟩ := List.mem_map.mp (C.complete l)
  rw [kindOf_eq hx]
  exact opKind_lt _ op

/-- **Several levels of the simulation**, along a list of rates checked by the kernel: from the
rates `a` to the rates at most `AGP.Grid.small tw`. -/
theorem exists_reduce_chain (h : Placed tw x.1 x.2) {I : Type*} [Fintype I] (k : ℕ) :
    ∀ (l : List (ℕ × ℕ × ℕ)) (a : ℕ × ℕ × ℕ), chain tw a l = true →
      ∀ ν : AdvNoise (CSSTower.noisy (lev tw x (k + l.length)).1) I,
        (∀ s, ν.rate s ≤ prof a (kindL tw x (k + l.length) s)) →
        ∃ ν' : AdvNoise (CSSTower.noisy (lev tw x k).1) I, ν'.out = ν.out ∧
          ∀ s, ν'.rate s ≤ small tw
  | [], a, ha, ν, hν => by
    refine ⟨ν, rfl, fun s => (hν s).trans ?_⟩
    simp only [chain, Bool.and_eq_true, Nat.ble_eq] at ha
    have hd := den_pos
    have key : ∀ n : ℕ, n ≤ den / (if tw then 10 ^ 7 else 10 ^ 6) → (n : ℝ) / den ≤ small tw := by
      intro n hn
      rw [div_le_iff₀ hd]
      refine (Nat.cast_le (α := ℝ).mpr hn).trans ?_
      cases tw <;> norm_num [small, den]
    unfold prof
    split
    · exact key _ ha.1.1
    · exact key _ ha.1.2
    · exact key _ ha.2
  | b :: l, a, ha, ν, hν => by
    rw [chain, Bool.and_eq_true] at ha
    obtain ⟨ν₁, h1, h2⟩ := exists_reduce (h.lev (k + l.length)) (prof_nonneg a 0)
      (prof_le_of_stepOK ha.1) (prof_nonneg a 2) (R' := prof b)
      (fun j hj => flow_le_of_stepOK ha.1 hj (prof_nonneg a 0) (prof_le_of_stepOK ha.1)
        (prof_nonneg a 2) fun _ => le_rfl) I ν hν
    obtain ⟨ν₂, h3, h4⟩ := exists_reduce_chain h k l b ha.2 ν₁ h2
    exact ⟨ν₂, h3.trans h1, h4⟩

/-- **One level for small rates**: the rate `q` of all locations becomes at most `c q ^ 2`. -/
theorem levelReduces_small (h : Placed tw x.1 x.2) (k : ℕ) {q : ℝ} (hq0 : 0 ≤ q)
    (hq : q ≤ small tw) (I : Type*) [Fintype I] :
    LevelReduces I (CSSTower.noisy (lev tw x (k + 1)).1) (CSSTower.noisy (lev tw x k).1) q
      (sqC tw * q ^ 2) := fun ν hν =>
  exists_reduce (h.lev k) (R := fun _ => q) (R' := fun _ => sqC tw * q ^ 2) hq0 le_rfl hq0
    (fun _ hj => flow_le_sq tw hj hq0 le_rfl hq0 hq fun _ => le_rfl) I ν hν

/-! ### The number of locations -/

theorem full_length : (∀ tw b : Bool, (∀ d, (full tw (prepG tw b d) [0]).length ≤ 1737) ∧
    (full tw (measL tw b) []).length ≤ 1737) ∧
    (∀ tw u : Bool, ∀ d, (full tw (goL tw d u) [cellOff tw d]).length ≤ 1737) ∧
    ∀ tw u : Bool, ∀ d, (full tw (cnotL tw d u) [0, cellOff tw (some d)]).length ≤ 1737 := by
  decide +kernel

omit [Fintype Out] [DecidableEq Out] in
/-- **A level of the simulation has at most `1737` times the locations of the level below.** -/
theorem card_ft_le (h : PlacedA tw C σ) :
    Fintype.card (ft C (tags σ) tw).L ≤ 1737 * Fintype.card C.L := by
  rw [← CSSTower.Circuit.length_prog, ← CSSTower.Circuit.length_prog]
  change (C.prog.flatMap (blkProg C.prog C.basis (tags σ) tw)).length ≤ _
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ 1737 fun n hn => ?_).trans_eq (by
    rw [List.length_map, smul_eq_mul, mul_comm])
  obtain ⟨⟨l, op⟩, hx, rfl⟩ := List.mem_map.mp hn
  have h1 := (sublist_full (β := C.basis) (g := tags σ) (tw := tw) C.nodup (fun _ => rfl)
    h.not_isLink hx).length_le
  rw [List.length_map, List.length_map, List.length_map] at h1
  refine h1.trans ?_
  obtain ⟨s₀, h₀⟩ := exists_wpre h.2.1 hx
  cases op with
  | prep q => exact (full_length.1 tw _).1 _
  | meas q => exact (full_length.1 tw _).2
  | wait q => exact full_length.2.1 tw _ _
  | cnot a c hac =>
    obtain ⟨d, hd⟩ := Option.ne_none_iff_exists'.mp h₀.1
    have hd' : (tags σ l).1 = some d := hd
    rw [gadE, ecOffs, hd']
    exact full_length.2.2 tw _ d

omit [Fintype Out] [DecidableEq Out] in
theorem card_lev_succ_le (h : Placed tw x.1 x.2) (k : ℕ) :
    Fintype.card (lev tw x (k + 1)).1.L ≤ 1737 * Fintype.card (lev tw x k).1.L :=
  card_ft_le (h.lev k).1

end Grid

end AGP
