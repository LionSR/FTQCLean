/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.MagicTower.WordLevel

/-!
# The number of locations of the circuit of a word arranged in time steps

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1 (a circuit is
arranged in time steps and its waits are locations), Theorem 10.4 and Theorem 15.5 (p. 309):
the overhead of a fault-tolerant simulation is measured against the number `T` of locations of
the simulated circuit.

The circuit of a word of `k` gates on `m` qubits is the level `0` of its scheduled tower with no
round of distillation (`QHam.wlev gl 0 0`): the Clifford circuit with feed-forward of the word on
its register, one ancilla per gate and the magic states of its `T` gates, one location per time
step, with a wait on every qubit at every step between its first and its last location. This
file counts its waits from below: the ancilla of a gate waits during the gadgets of the gates
before it, and a qubit of the register waits during the final measurements before its own. So
the circuit has at least `(k + 2 m)² / 12` locations.

## Main definitions

* `QHam.wcirc gl`: the circuit of a word before its waits are added.
* `QHam.IsWaitAt D y q`: the location `y` leaves the qubit `q` waiting.
* `QHam.wordSize gl`: the number of locations of the circuit of a word, waits included.

## Main statements

* `QHam.card_le_card_wcell_seqTime`: a family of waiting cells of a circuit with one location
  per time step.
* `QHam.isWaitAt_gadLoc_ancQ`, `QHam.isWaitAt_measLoc_regQ`: the waits of the ancillas and of the
  register.
* `QHam.card_wcell_wlev_zero_ge`: the waiting cells of the circuit of a word.
* `QHam.sq_le_card_wlev_zero`: `(k + 2 m)² ≤ 12 |L|` for the circuit of a word.
* `QHam.sq_le_wordSize`, `QHam.wordSize_le`: the size of the circuit of a word is between
  `(k + 2 m)² / 12` and `3 (5 k + 2 m)²`.
* `QHam.quadBound_le_polyBound`: a bound quadratic in `k + 2 m` is linear in the size of the
  circuit.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower ATower MTower MInj DistillTower CDist MagicRealize

/-- The sequential schedule is injective. -/
theorem seqTime_injective {Out : Type} (D : STower.Circuit Out) :
    Function.Injective (seqTime D) := fun l _ h =>
  (List.idxOf_inj (D.complete l)).mp h

/-- Two locations of a circuit with the same label are equal. -/
theorem eq_of_mem_prog {Out : Type} (D : STower.Circuit Out) {x y : D.L × Op D.Q}
    (hx : x ∈ D.prog) (hy : y ∈ D.prog) (h : x.1 = y.1) : x = y :=
  List.inj_on_of_nodup_map D.nodup hx hy h

/-- **A location listed before another is performed at an earlier time step** of the sequential
schedule. -/
theorem seqTime_lt_of_sublist {Out : Type} (D : STower.Circuit Out) {x y : D.L × Op D.Q}
    (h : [x, y].Sublist D.prog) : seqTime D x.1 < seqTime D y.1 := by
  obtain ⟨r₁, r₂, he, hx, hy⟩ := List.cons_sublist_iff.mp h
  have hnd := D.nodup
  rw [he, List.map_append] at hnd
  have hx' : x.1 ∈ r₁.map Prod.fst := List.mem_map_of_mem hx
  have hy' : y.1 ∉ r₁.map Prod.fst := fun h' =>
    List.disjoint_of_nodup_append hnd h' (List.mem_map_of_mem (List.singleton_sublist.mp hy))
  unfold seqTime
  rw [he, List.map_append, List.idxOf_append_of_mem hx', List.idxOf_append_of_notMem hy']
  exact (List.idxOf_lt_length_iff.mpr hx').trans_le (Nat.le_add_right _ _)

/-- In a list pairwise related by `R`, two distinct members `a` and `b` with `¬ R b a` appear in
the order `a`, `b`. -/
theorem pair_sublist_of_pairwise {α : Type*} {R : α → α → Prop} {l : List α}
    (hl : l.Pairwise R) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) (hba : ¬ R b a) :
    [a, b].Sublist l := by
  induction l with
  | nil => simp at ha
  | cons c l ih =>
    rw [List.pairwise_cons] at hl
    rcases List.mem_cons.mp ha with rfl | ha'
    · exact (List.singleton_sublist.mpr ((List.mem_cons.mp hb).resolve_left hab.symm)).cons_cons _
    · rcases List.mem_cons.mp hb with rfl | hb'
      · exact absurd (hl.1 a ha') hba
      · exact (ih hl.2 ha' hb').cons c

/-- A location moved along an injective map of qubits acts on the image of a qubit exactly when
the original location acts on the qubit. -/
theorem mem_opSupp_map {Q₁ Q₂ : Type} [DecidableEq Q₁] [DecidableEq Q₂] {f : Q₁ → Q₂}
    (hf : Function.Injective f) (op : Op Q₁) (q : Q₁) :
    f q ∈ opSupp (op.map f hf) ↔ q ∈ opSupp op := by
  cases op <;> simp [Op.map, opSupp, hf.eq_iff]

/-- **Ordered pairs**: for an injective map `f` into a linear order, the pairs `(a, b)` with
`f a < f b` are half of the pairs of distinct elements, so twice their number plus `n` is `n²`. -/
theorem two_mul_card_lt_add_card {α β : Type*} [Fintype α] [LinearOrder β]
    {f : α → β} (hf : Function.Injective f) :
    2 * Fintype.card {p : α × α // f p.1 < f p.2} + Fintype.card α =
      Fintype.card α * Fintype.card α := by
  classical
  have hswap : (univ.filter fun p : α × α => f p.1 < f p.2).card =
      (univ.filter fun p : α × α => f p.2 < f p.1).card :=
    card_bij (fun p _ => p.swap) (by simp) (by simp)
      fun p hp => ⟨p.swap, by simpa using hp, by simp⟩
  have hoff : (univ : Finset α).offDiag = (univ.filter fun p : α × α => f p.1 < f p.2) ∪
      univ.filter fun p : α × α => f p.2 < f p.1 := by
    ext ⟨a, b⟩
    simp [lt_or_lt_iff_ne, hf.ne_iff]
  have hdisj : Disjoint (univ.filter fun p : α × α => f p.1 < f p.2)
      (univ.filter fun p : α × α => f p.2 < f p.1) :=
    disjoint_filter.mpr fun _ _ h h' => lt_asymm h h'
  have hc := offDiag_card (univ : Finset α)
  rw [hoff, card_union_of_disjoint hdisj, ← hswap, card_univ] at hc
  rw [Fintype.card_subtype]
  have := Nat.le_mul_self (Fintype.card α)
  omega

/-- **The location `y` leaves the qubit `q` waiting** in a circuit with one location per time
step: `y` does not act on `q`, a location acting on `q` is performed before `y` and another
after it. -/
def IsWaitAt {Out : Type} (D : STower.Circuit Out) (y : D.L) (q : D.Q) : Prop :=
  (∃ x ∈ D.prog, q ∈ opSupp x.2 ∧ seqTime D x.1 < seqTime D y) ∧
    (∃ z ∈ D.prog, q ∈ opSupp z.2 ∧ seqTime D y < seqTime D z.1) ∧
    ∀ w ∈ D.prog, w.1 = y → q ∉ opSupp w.2

/-- **A family of waiting cells of a circuit with one location per time step.** If the location
`y i` leaves the qubit `q i` waiting for every `i` and the pairs `(y i, q i)` are distinct, the
circuit has at least as many waiting cells as there are indices. -/
theorem card_le_card_wcell_seqTime {Out : Type} (D : STower.Circuit Out) {I : Type} [Fintype I]
    (y : I → D.L) (q : I → D.Q) (hinj : Function.Injective fun i => (y i, q i))
    (h : ∀ i, IsWaitAt D (y i) (q i)) :
    Fintype.card I ≤ Fintype.card (WCell D.prog (seqTime D)) := by
  refine Fintype.card_le_of_injective (fun i => ⟨(⟨seqTime D (y i), lt_wsteps _ _⟩, q i), ?_, ?_⟩)
    fun i i' hii => hinj ?_
  · obtain ⟨⟨x, hx, hq, hlt⟩, ⟨z, hz, hq', hlt'⟩, -⟩ := h i
    exact ⟨⟨x, hx, hq, hlt.le⟩, z, hz, hq', hlt'.le⟩
  · rintro ⟨w, hw, hτ, hq⟩
    exact (h i).2.2 w hw (seqTime_injective D hτ) hq
  · have h1 := congrArg (fun c : WCell D.prog (seqTime D) => (c.val.1 : ℕ)) hii
    have h2 := congrArg (fun c : WCell D.prog (seqTime D) => c.val.2) hii
    exact Prod.ext (seqTime_injective D h1) h2

section Words

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The circuit of a word before its waits are added**: the Clifford circuit with
feed-forward of the word on its register, one ancilla per gate and one magic state per `T` gate,
with no round of distillation. -/
noncomputable abbrev wcirc (gl : List (RGate ι)) :
    STower.Circuit ((compW (ccirc gl.get) (cmag gl.get) (Fac.depth 0)).C.L → Bool) :=
  (jlevel0 (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth 0))).B

/-- The location `j` of the gadget of the gate `i` of a word. -/
def gadLoc (gl : List (RGate ι)) (i : Fin gl.length) (j : Fin 3) : (wcirc gl).L :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inl (i, j)))))

/-- The final measurement of the qubit `q` of the register. -/
def measLoc (gl : List (RGate ι)) (q : ι) : (wcirc gl).L :=
  Sum.inr (Sum.inr (Sum.inr (Sum.inr (Sum.inr q))))

/-- The ancilla of the gate `i` of a word: the magic state of a `T` gate, an idle qubit
otherwise. -/
def ancQ (gl : List (RGate ι)) (i : Fin gl.length) : (wcirc gl).Q :=
  Sum.inl (Sum.inr i)

/-- The qubit `q` of the register. -/
def regQ (gl : List (RGate ι)) (q : ι) : (wcirc gl).Q :=
  Sum.inl (Sum.inl q)

omit [Fintype ι] in
/-- The second location of the gadget of a gate acts on its ancilla. -/
theorem mem_opSupp_ops_one {α : Type} [DecidableEq α] (g : RGate ι) (i : α) :
    Sum.inr i ∈ opSupp (g.ops i 1) := by
  cases g <;> simp [RGate.ops, opSupp]

omit [Fintype ι] in
/-- The gadget of a gate with the ancilla `i` acts on no other ancilla. -/
theorem eq_of_inr_mem_opSupp_ops {α : Type} [DecidableEq α] (g : RGate ι) {i a : α} (j : Fin 3)
    (h : Sum.inr a ∈ opSupp (g.ops i j)) : a = i := by
  cases g <;> fin_cases j <;> simp_all [RGate.ops, opSupp]

omit [Fintype ι] [DecidableEq ι] in
/-- **The gadgets of a word are performed in the order of the gates**: a location of the gadget
of the gate `i'` is listed before every location of the gadget of a later gate `i`. -/
theorem sublist_progG {k : ℕ} (g : Fin k → RGate ι) {i' i : Fin k} (h : i' < i) (j j' : Fin 3) :
    [((Sum.inl (i', j) : Fin k × Fin 3 ⊕ ι), (g i').ops i' j),
      (Sum.inl (i, j'), (g i).ops i j')].Sublist (progG g) := by
  have hp : (List.finRange k ×ˢ List.finRange 3).Pairwise
      fun p q : Fin k × Fin 3 => p.1 ≤ q.1 := by
    refine List.pairwise_flatMap.mpr ⟨fun a _ => ?_, (List.pairwise_lt_finRange k).imp
      fun h' x hx y hy => ?_⟩
    · exact List.pairwise_map.mpr (List.pairwise_of_forall fun _ _ => le_rfl)
    · obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact h'.le
  exact (pair_sublist_of_pairwise (a := (i', j)) (b := (i, j')) hp (by simp) (by simp)
    (by simp [h.ne]) (by simpa using h)).map
      fun p => ((Sum.inl p : Fin k × Fin 3 ⊕ ι), (g p.1).ops p.1 p.2)

/-- A location of the consumer `ccirc gl.get` as a location of the circuit of the word. -/
def consLoc (gl : List (RGate ι)) (x : (ccirc gl.get).C.L × Op (ccirc gl.get).C.Q) :
    (wcirc gl).L × Op (wcirc gl).Q :=
  (Sum.inr (Sum.inr x.1), x.2.map Sum.inl Sum.inl_injective)

/-- The locations of the consumer appear, in their order, in the circuit of the word. -/
theorem map_consLoc_sublist (gl : List (RGate ι)) :
    ((ccirc gl.get).C.prog.map (consLoc gl)).Sublist (wcirc gl).prog := by
  have e : (ccirc gl.get).C.prog.map (consLoc gl) =
      (consBlk (Rm := TIdx gl.get) (ccirc gl.get) (Fac.depth 0)).map
        (fun x => ((Sum.inr x.1 : (wcirc gl).L), x.2)) := by
    rw [consBlk, List.map_map]
    rfl
  rw [e]
  exact ((List.sublist_append_right _ _).map _).trans (List.sublist_append_right _ _)

/-- A location of the circuit `circ gl.get` of the gadgets and the final measurements as a
location of the circuit of the word. -/
def wordLoc (gl : List (RGate ι)) (x : (circ gl.get).C.L × Op (circ gl.get).C.Q) :
    (wcirc gl).L × Op (wcirc gl).Q :=
  consLoc gl (Sum.inr (Sum.inr x.1), x.2)

/-- The locations of the gadgets and of the final measurements appear, in their order, in the
circuit of the word. -/
theorem map_wordLoc_sublist (gl : List (RGate ι)) :
    ((circ gl.get).C.prog.map (wordLoc gl)).Sublist (wcirc gl).prog := by
  let f : (circ gl.get).C.L × Op (circ gl.get).C.Q → (pcirc gl.get).C.L × Op (pcirc gl.get).C.Q :=
    fun x => (Sum.inr x.1, x.2)
  let f' : (pcirc gl.get).C.L × Op (pcirc gl.get).C.Q →
      (ccirc gl.get).C.L × Op (ccirc gl.get).C.Q := fun x => (Sum.inr x.1, x.2)
  have h := ((((List.sublist_append_right _ _ : ((circ gl.get).C.prog.map f).Sublist
    (pcirc gl.get).C.prog).map f').trans (List.sublist_append_right _ _ :
      ((pcirc gl.get).C.prog.map f').Sublist (ccirc gl.get).C.prog)).map (consLoc gl)).trans
        (map_consLoc_sublist gl)
  rwa [List.map_map, List.map_map] at h

/-- The input wait of a magic state is performed before the gadgets and the final
measurements. -/
theorem sublist_wait_wordLoc (gl : List (RGate ι)) (r : TIdx gl.get)
    {y : (circ gl.get).C.L × Op (circ gl.get).C.Q} (hy : y ∈ (circ gl.get).C.prog) :
    [consLoc gl (Sum.inl r, .wait (tQ gl.get r)), wordLoc gl y].Sublist (wcirc gl).prog := by
  have ha : ((Sum.inl r : (ccirc gl.get).C.L), Op.wait (tQ gl.get r)) ∈
      (waitPre (tQ gl.get)).prog.map fun x => (Sum.inl x.1, x.2) :=
    List.mem_map.mpr ⟨(r, .wait (tQ gl.get r)),
      List.mem_map.mpr ⟨r, mem_toList.mpr (mem_univ r), rfl⟩, rfl⟩
  have hb : ((Sum.inr (Sum.inr y.1) : (ccirc gl.get).C.L), y.2) ∈
      (pcirc gl.get).C.prog.map fun x => (Sum.inr x.1, x.2) :=
    List.mem_map.mpr ⟨(Sum.inr y.1, y.2), List.mem_append_right _
      (List.mem_map.mpr ⟨y, hy, rfl⟩), rfl⟩
  exact ((List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hb)
    |>.map (consLoc gl)).trans (map_consLoc_sublist gl)

/-- The preparations of the register and of the idle ancillas are performed before the gadgets
and the final measurements. -/
theorem sublist_prep_wordLoc (gl : List (RGate ι)) (p : ι ⊕ CIdx gl.get)
    {y : (circ gl.get).C.L × Op (circ gl.get).C.Q} (hy : y ∈ (circ gl.get).C.prog) :
    [consLoc gl (Sum.inr (Sum.inl p), .prep (pQ gl.get p)), wordLoc gl y].Sublist
      (wcirc gl).prog := by
  have ha : ((Sum.inl p : (pcirc gl.get).C.L), Op.prep (pQ gl.get p)) ∈
      (prepPre (pQ gl.get)).prog.map fun x => (Sum.inl x.1, x.2) :=
    List.mem_map.mpr ⟨(p, .prep (pQ gl.get p)),
      List.mem_map.mpr ⟨p, mem_toList.mpr (mem_univ p), rfl⟩, rfl⟩
  have hb : ((Sum.inr y.1 : (pcirc gl.get).C.L), y.2) ∈
      (circ gl.get).C.prog.map fun x => (Sum.inr x.1, x.2) :=
    List.mem_map.mpr ⟨y, hy, rfl⟩
  have h := (List.singleton_sublist.mpr ha).append (List.singleton_sublist.mpr hb)
  have h' : (((Sum.inr (Sum.inl p) : (ccirc gl.get).C.L), Op.prep (pQ gl.get p)) ::
      [((Sum.inr (Sum.inr y.1) : (ccirc gl.get).C.L), y.2)]).Sublist (ccirc gl.get).C.prog :=
    (h.map fun x : (pcirc gl.get).C.L × Op (pcirc gl.get).C.Q =>
      ((Sum.inr x.1 : (ccirc gl.get).C.L), x.2)).trans (List.sublist_append_right _ _)
  exact (h'.map (consLoc gl)).trans (map_consLoc_sublist gl)

/-- **The ancilla of a gate waits during the gadgets of the gates before it**: it is prepared,
or present as a magic state, before the first gadget, and the second location of its own gadget
acts on it. -/
theorem isWaitAt_gadLoc_ancQ (gl : List (RGate ι)) {i' i : Fin gl.length} (h : i' < i)
    (j : Fin 3) : IsWaitAt (wcirc gl) (gadLoc gl i' j) (ancQ gl i) := by
  have hxy : [wordLoc gl (Sum.inl (i', j), (gl.get i').ops i' j),
      wordLoc gl (Sum.inl (i, 1), (gl.get i).ops i 1)].Sublist (wcirc gl).prog :=
    ((sublist_progG gl.get h j 1).trans (List.sublist_append_left _ _)).map
      (wordLoc gl) |>.trans (map_wordLoc_sublist gl)
  have hy : ((Sum.inl (i', j) : (circ gl.get).C.L), (gl.get i').ops i' j) ∈
      (circ gl.get).C.prog :=
    List.mem_append_left _ (List.mem_map.mpr ⟨(i', j), by simp, rfl⟩)
  refine ⟨?_, ⟨_, hxy.subset (List.mem_cons_of_mem _ (List.mem_singleton_self _)),
    (mem_opSupp_map Sum.inl_injective _ _).mpr (mem_opSupp_ops_one _ _),
    seqTime_lt_of_sublist _ hxy⟩, fun w hw hwl hq => ?_⟩
  · by_cases hT : (gl.get i).isT = true
    · have h' := sublist_wait_wordLoc gl ⟨i, hT⟩ hy
      exact ⟨_, h'.subset List.mem_cons_self, mem_singleton_self _, seqTime_lt_of_sublist _ h'⟩
    · have h' := sublist_prep_wordLoc gl (Sum.inr ⟨i, hT⟩) hy
      exact ⟨_, h'.subset List.mem_cons_self, mem_singleton_self _, seqTime_lt_of_sublist _ h'⟩
  · obtain rfl := eq_of_mem_prog _ hw (hxy.subset List.mem_cons_self) hwl
    exact h.ne' (eq_of_inr_mem_opSupp_ops _ j ((mem_opSupp_map Sum.inl_injective _ _).mp hq))

/-- **A qubit of the register waits during the final measurements performed before its own.** -/
theorem isWaitAt_measLoc_regQ (gl : List (RGate ι)) {q' q : ι}
    (h : seqTime (wcirc gl) (measLoc gl q') < seqTime (wcirc gl) (measLoc gl q)) :
    IsWaitAt (wcirc gl) (measLoc gl q') (regQ gl q) := by
  have hy : ∀ q : ι, ((Sum.inr q : (circ gl.get).C.L), Op.meas (Sum.inl q)) ∈
      (circ gl.get).C.prog := fun q =>
    List.mem_append_right _ (List.mem_map.mpr ⟨q, mem_toList.mpr (mem_univ q), rfl⟩)
  have hm : ∀ q : ι, wordLoc gl (Sum.inr q, .meas (Sum.inl q)) ∈ (wcirc gl).prog := fun q =>
    (map_wordLoc_sublist gl).subset (List.mem_map_of_mem (hy q))
  have h' := sublist_prep_wordLoc gl (Sum.inl q) (hy q')
  refine ⟨⟨_, h'.subset List.mem_cons_self, mem_singleton_self _, seqTime_lt_of_sublist _ h'⟩,
    ⟨_, hm q, mem_singleton_self _, h⟩, fun w hw hwl hq => ?_⟩
  obtain rfl := eq_of_mem_prog _ hw (hm q') hwl
  obtain rfl : q = q' := Sum.inl_injective (Sum.inl_injective (mem_singleton.mp hq))
  exact lt_irrefl _ h

/-- **The waits of the circuit of a word**: the circuit of a word of `k` gates on `m` qubits,
one location per time step, has at least `(k (k - 1) + m (m - 1)) / 2` waiting cells. -/
theorem card_wcell_wlev_zero_ge (gl : List (RGate ι)) :
    gl.length * (gl.length - 1) + Fintype.card ι * (Fintype.card ι - 1) ≤
      2 * Fintype.card (WCell (wcirc gl).prog (seqTime (wcirc gl))) := by
  have hf : Function.Injective fun q => seqTime (wcirc gl) (measLoc gl q) := fun q q' h' =>
    Sum.inr_injective (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective
      (Sum.inr_injective (seqTime_injective _ h')))))
  have hI := card_le_card_wcell_seqTime (wcirc gl)
    (I := {p : Fin gl.length × Fin gl.length // p.1 < p.2} ⊕
      {p : ι × ι // seqTime (wcirc gl) (measLoc gl p.1) < seqTime (wcirc gl) (measLoc gl p.2)})
    (Sum.elim (fun p => gadLoc gl p.val.1 0) fun p => measLoc gl p.val.1)
    (Sum.elim (fun p => ancQ gl p.val.2) fun p => regQ gl p.val.2) ?_ ?_
  · have h1 : 2 * Fintype.card {p : Fin gl.length × Fin gl.length // p.1 < p.2} + gl.length =
        gl.length * gl.length := by
      simpa using two_mul_card_lt_add_card (f := fun x : Fin gl.length => x) Function.injective_id
    have h2 := two_mul_card_lt_add_card hf
    rw [Fintype.card_sum] at hI
    rw [Nat.mul_sub_one, Nat.mul_sub_one]
    omega
  · rintro (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩) (⟨⟨c, d⟩, hcd⟩ | ⟨⟨c, d⟩, hcd⟩) h'
    all_goals simp only [Sum.elim_inl, Sum.elim_inr, Prod.mk.injEq] at h'
    · obtain ⟨h1, h2⟩ := h'
      obtain rfl : a = c := (Prod.mk.inj (Sum.inl_injective (Sum.inr_injective
        (Sum.inr_injective (Sum.inr_injective (Sum.inr_injective h1)))))).1
      obtain rfl : b = d := Sum.inr_injective (Sum.inl_injective h2)
      rfl
    · exact absurd (Sum.inl_injective h'.2) Sum.inr_ne_inl
    · exact absurd (Sum.inl_injective h'.2) Sum.inl_ne_inr
    · obtain ⟨h1, h2⟩ := h'
      obtain rfl : a = c := Sum.inr_injective (Sum.inr_injective (Sum.inr_injective
        (Sum.inr_injective (Sum.inr_injective h1))))
      obtain rfl : b = d := Sum.inl_injective (Sum.inl_injective h2)
      rfl
  · rintro (⟨⟨a, b⟩, hab⟩ | ⟨⟨a, b⟩, hab⟩)
    · exact isWaitAt_gadLoc_ancQ gl hab 0
    · exact isWaitAt_measLoc_regQ gl hab

/-- The circuit of a word of `k` gates on `m` qubits has its `4 k + 2 m` locations of the
consumer, a wait on every magic state, and its waiting cells. -/
theorem card_wlev_zero (gl : List (RGate ι)) :
    Fintype.card (wlev gl 0 0).B.L = 4 * gl.length + 2 * Fintype.card ι +
      Fintype.card (TIdx gl.get) +
      Fintype.card (WCell (wcirc gl).prog (seqTime (wcirc gl))) := by
  have h : Fintype.card (compW (ccirc gl.get) (cmag gl.get) (Fac.depth 0)).C.L =
      4 * gl.length + 2 * Fintype.card ι + Fintype.card (TIdx gl.get) := by
    have hL0 : Fintype.card (Fac.depth 0).L = 0 := Fintype.card_eq_zero_iff.mpr ⟨Empty.elim⟩
    rw [card_compW, card_ccirc_L, card_Lv_depth, hL0]
    ring
  rw [← h]
  exact Fintype.card_sum

/-- **The circuit of a word has at least `(k + 2 m)² / 12` locations**, `k` the number of gates
and `m` the number of qubits: with one location per time step, the ancillas of the gates and the
qubits of the register wait. -/
theorem sq_le_card_wlev_zero (gl : List (RGate ι)) :
    (gl.length + 2 * Fintype.card ι) ^ 2 ≤ 12 * Fintype.card (wlev gl 0 0).B.L := by
  have h1 := card_wcell_wlev_zero_ge gl
  rw [card_wlev_zero]
  set k := gl.length
  set m := Fintype.card ι
  have hsq : ∀ n : ℕ, n * n ≤ n * (n - 1) + n := fun n => by
    cases n with
    | zero => simp
    | succ j => simp only [Nat.add_sub_cancel]; nlinarith
  have hk := hsq k
  have hm := hsq m
  nlinarith [sq_nonneg (k : ℤ), Nat.zero_le (k * m)]

/-- The circuit of a word of `k` gates on `m` qubits has at least `k + 2 m` locations. -/
theorem le_card_wlev_zero (gl : List (RGate ι)) :
    gl.length + 2 * Fintype.card ι ≤ Fintype.card (wlev gl 0 0).B.L := by
  rw [card_wlev_zero]
  omega

end Words

section Size

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The size of the circuit of a word**: the number of locations, waits included, of the
Clifford circuit with feed-forward of the word on its register, one ancilla per gate and the
magic states of its `T` gates, arranged with one location per time step. It is the level `0` of
the scheduled tower of the word with no round of distillation. -/
noncomputable def wordSize (gl : List (RGate ι)) : ℕ :=
  Fintype.card (wlev gl 0 0).B.L

/-- The circuit of a word of `k` gates on `m` qubits has at least `(k + 2 m)² / 12` locations. -/
theorem sq_le_wordSize (gl : List (RGate ι)) :
    (gl.length + 2 * Fintype.card ι) ^ 2 ≤ 12 * wordSize gl :=
  sq_le_card_wlev_zero gl

/-- The circuit of a word of `k` gates on `m` qubits has at least `k + 2 m` locations. -/
theorem le_wordSize (gl : List (RGate ι)) : gl.length + 2 * Fintype.card ι ≤ wordSize gl :=
  le_card_wlev_zero gl

/-- The circuit of a word of `k` gates on `m` qubits has at most `3 (5 k + 2 m)²` locations. -/
theorem wordSize_le (gl : List (RGate ι)) :
    wordSize gl ≤ 3 * (5 * gl.length + 2 * Fintype.card ι) ^ 2 := by
  have h := card_jlevelW_le (compMagic (ccirc gl.get) (cmag gl.get) (Fac.depth 0)) 0
  rw [pow_zero, one_mul] at h
  refine h.trans (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left ?_ 2))
  have hL0 : Fintype.card (Fac.depth 0).L = 0 := Fintype.card_eq_zero_iff.mpr ⟨Empty.elim⟩
  have ht := card_TIdx_le gl.get
  rw [card_compW, card_ccirc_L, card_Lv_depth, hL0]
  omega

end Size

open HilbertMB.MemTower in
/-- **A bound quadratic in `T` is linear in `V`** when `T ≤ V` and `T² ≤ 12 V`. -/
theorem quadBound_le_polyBound {K : ℝ} (hK : 0 ≤ K) (a : ℕ) {T V : ℕ} (h1 : T ≤ V)
    (h2 : T ^ 2 ≤ 12 * V) {ε : ℝ} (hε : 0 < ε) :
    quadBound K a T ε ≤ FProg.polyBound (12 * K) a V ε := by
  have hT : (1 : ℝ) ≤ 2 + T / ε := by
    have : (0 : ℝ) ≤ T / ε := by positivity
    linarith
  have hlog : Real.log (2 + T / ε) ≤ Real.log (2 + V / ε) :=
    Real.log_le_log (by linarith) (by
      have : (T : ℝ) / ε ≤ V / ε := div_le_div_of_nonneg_right (by exact_mod_cast h1) hε.le
      linarith)
  have h2' : (T : ℝ) ^ 2 ≤ 12 * V := by exact_mod_cast h2
  unfold quadBound FProg.polyBound
  calc K * (T : ℝ) ^ 2 * Real.log (2 + T / ε) ^ a
      ≤ K * (12 * V) * Real.log (2 + V / ε) ^ a :=
        mul_le_mul (mul_le_mul_of_nonneg_left h2' hK)
          (pow_le_pow_left₀ (Real.log_nonneg hT) hlog a)
          (pow_nonneg (Real.log_nonneg hT) a) (by positivity)
    _ = 12 * K * V * Real.log (2 + V / ε) ^ a := by ring

end QHam
