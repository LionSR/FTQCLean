/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Universal.Program.InputWord

/-!
# Programs with a wait location on every idle qubit

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definition 10.1: a circuit runs
in time steps, and a qubit that takes part in no gate during a step has a wait location in this
step. The program of a circuit with feed-forward (`FProg.prog`) lists its locations one after
another. Its version with waits (`FProg.waitProg`) has, after every location of the body, a wait
location on every qubit outside that location; the resets at its beginning act on different qubits
and form one time step. The locations of the program are among those of the version with waits, in
the same order, and the other locations are waits.

A fault run of the version with waits whose inserted waits are not faulty performs the operators of
a fault run of the program: a wait that is not faulty performs a multiple of the identity and does
not change the memory.

## Main definitions

* `MemTower.tagWaits`: a list of locations with a wait on every other qubit after each of them.
* `MemTower.QSpec.selPos`: the positions of the locations of a circuit in a longer circuit.
* `MemTower.FProg.waitProg`: the program of a circuit with feed-forward with waits.
* `MemTower.FProg.uProgW`: the program of a Clifford + `T` word with waits, on an input register.

## Main statements

* `MemTower.QSpec.RunsIn.of_waits`: **the fault runs of a circuit with inserted waits that are not
  faulty.**
* `MemTower.FProg.runsIn_uProgW`: the fault runs on good fault paths of the program of a word with
  waits record the outcome of the word.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 13.3-13.5.
-/

open Finset Matrix

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode

/-! ### Lists with inserted waits -/

section Lists

variable {α : Type*}

/-- The entries `l.getD j d`, `j < l.length`, form the list `l`. -/
theorem map_getD_range (l : List α) (d : α) : (List.range l.length).map (l.getD · d) = l :=
  List.ext_getElem (by simp) fun j h1 h2 => by
    rw [List.getElem_map, List.getElem_range, List.getD_eq_getElem l d h2]

/-- **The tagged entries of a list, selected by their positions**, followed by two default
entries: the positions run over the list and two more positions, which count as tagged. -/
theorem map_filter_range_getD (w : List (α × Bool)) (d : α) :
    ((List.range (w.length + 2)).filter fun j => (w.getD j (d, true)).2).map
        (fun j => (w.map Prod.fst).getD j d) =
      (w.filter (·.2)).map Prod.fst ++ [d, d] := by
  have h2 : ∀ j, w.length ≤ j → (w.getD j (d, true)).2 = true := fun j hj => by
    rw [List.getD_eq_default w (d, true) hj]
  have h3 : ∀ j, w.length ≤ j → (w.map Prod.fst).getD j d = d := fun j hj =>
    List.getD_eq_default (w.map Prod.fst) d (by rw [List.length_map]; exact hj)
  rw [List.range_add, List.filter_append, List.map_append]
  congr 1
  · conv_rhs => rw [← map_getD_range w (d, true)]
    rw [List.filter_map, List.map_map]
    refine List.map_congr_left fun j hj => ?_
    have hj' : j < w.length := List.mem_range.1 (List.mem_filter.1 hj).1
    rw [Function.comp_apply, List.getD_eq_getElem w (d, true) hj',
      List.getD_eq_getElem (w.map Prod.fst) d (by rw [List.length_map]; exact hj'),
      List.getElem_map]
  · change (List.filter _ [w.length + 0, w.length + 1]).map _ = _
    rw [List.filter_eq_self.2 fun j hj => h2 j (by simp at hj; omega), List.map_cons,
      List.map_cons, List.map_nil, h3 (w.length + 0) (by omega), h3 (w.length + 1) (by omega)]

/-- The entries `l.getD j d` at the positions of `l` and two more positions. -/
theorem map_range_getD (l : List α) (d : α) :
    (List.range (l.length + 2)).map (l.getD · d) = l ++ [d, d] := by
  rw [List.range_add, List.map_append, map_getD_range]
  congr 1
  change [l.getD (l.length + 0) d, l.getD (l.length + 1) d] = [d, d]
  rw [List.getD_eq_default l d (Nat.le_add_right _ 0), List.getD_eq_default l d (Nat.le_succ _)]

/-- The positions `0, …, m - 1` as the values of `Fin m`. -/
theorem map_val_finRange (m : ℕ) : (List.finRange m).map Fin.val = List.range m :=
  List.ext_getElem (by simp) fun j h1 h2 => by simp

end Lists

section Waits

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The wait locations on the qubits outside the location `a`. -/
noncomputable def waitsOf (a : QK Q) : List (QK Q) :=
  ((univ : Finset Q).toList.filter fun q => q ∉ a.supp).map QK.idle

/-- **A list of locations with a wait on every other qubit after each of them** (Gottesman,
Definition 10.1): the locations of the list are tagged `true`, the waits `false`. -/
noncomputable def tagWaits (ks : List (QK Q)) : List (QK Q × Bool) :=
  ks.flatMap fun a => (a, true) :: (waitsOf a).map (·, false)

/-- The tagged locations of a list with waits are the locations of the list. -/
theorem filter_tagWaits (ks : List (QK Q)) :
    ((tagWaits ks).filter (·.2)).map Prod.fst = ks := by
  induction ks with
  | nil => rfl
  | cons a ks ih =>
    rw [tagWaits, List.flatMap_cons, ← tagWaits, List.filter_append, List.map_append, ih]
    simp [List.filter_map, Function.comp_def]

/-- The locations of a list with waits that are not tagged are waits. -/
theorem eq_idle_of_mem_tagWaits {ks : List (QK Q)} {x : QK Q × Bool} (hx : x ∈ tagWaits ks)
    (h : x.2 = false) : ∃ q, x.1 = QK.idle q := by
  obtain ⟨a, -, hx⟩ := List.mem_flatMap.1 hx
  rcases List.mem_cons.1 hx with rfl | hx
  · exact absurd h (by simp)
  · obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.1 hb
    exact ⟨q, rfl⟩

/-- Every location of a list with waits is a location of the list or a wait. -/
theorem mem_or_idle_of_mem_tagWaits {ks : List (QK Q)} {x : QK Q × Bool}
    (hx : x ∈ tagWaits ks) : x.1 ∈ ks ∨ ∃ q, x.1 = QK.idle q := by
  cases h : x.2
  · exact .inr (eq_idle_of_mem_tagWaits hx h)
  · obtain ⟨a, ha, hx⟩ := List.mem_flatMap.1 hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl ha
    · obtain ⟨b, -, rfl⟩ := List.mem_map.1 hx
      exact absurd h (by simp)

end Waits

/-! ### Circuits with inserted waits -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n n' : ℕ} {Out : Type}

/-- **The positions of the locations of a circuit in a circuit with more locations**: the `i`-th of
the positions `j` with `p j`. -/
def selPos (p : Fin (n' + 2) → Bool) (h : ((List.finRange (n' + 2)).filter p).length = n + 2)
    (i : Fin (n + 2)) : Fin (n' + 2) :=
  ((List.finRange (n' + 2)).filter p)[i.val]'(by rw [h]; exact i.isLt)

variable (p : Fin (n' + 2) → Bool) (h : ((List.finRange (n' + 2)).filter p).length = n + 2)

/-- The selected positions satisfy `p`. -/
theorem selPos_spec (i : Fin (n + 2)) : p (selPos p h i) = true := by
  unfold selPos
  exact (List.mem_filter.1 (List.getElem_mem _)).2

/-- Different locations of `S` sit at different positions. -/
theorem selPos_injective : Function.Injective (selPos p h) := fun _ _ e =>
  Fin.ext (((List.nodup_finRange _).filter p).getElem_inj_iff.1 e)

/-- Every position with `p` is selected. -/
theorem exists_selPos {j : Fin (n' + 2)} (hj : p j = true) : ∃ i, selPos p h i = j := by
  obtain ⟨k, hk, e⟩ := List.mem_iff_getElem.1 (List.mem_filter.2 ⟨List.mem_finRange j, hj⟩)
  exact ⟨⟨k, h ▸ hk⟩, e⟩

/-- The positions with `p` are the selected positions, in order. -/
theorem filter_eq_map_selPos :
    (List.finRange (n' + 2)).filter p = (List.finRange (n + 2)).map (selPos p h) :=
  List.ext_getElem (by rw [h, List.length_map, List.length_finRange]) fun k h1 h2 => by
    simp only [List.getElem_map, List.getElem_finRange]
    rfl

omit [Fintype Q] in
/-- A location read through an equation of the kinds. -/
theorem step_eq_of_eq {a b : QK Q} (e : a = b) (P : Prop) (o : a.op.O) :
    (a.op, P, a.op.bit o) = (b.op, P, b.op.bit (cast (congrArg (fun c : QK Q => c.op.O) e) o)) := by
  subst e
  rfl

/-- **Removing trivial steps from a run**: the steps of `l` outside `p` keep the memory and perform
multiples of the identity, so the run through all steps performs operators of the run through the
steps with `p`, and ends with the same memory. -/
theorem runOps_le_filter {ι V R : Type} [Fintype V] [DecidableEq V] (g : ι → Step V R)
    (p : ι → Bool) : ∀ (l : List ι), (∀ j ∈ l, p j = false →
      (g j).1.NoMeas ∧ ∀ r, (g j).1.sp (g j).2.1 r (g j).2.2 ≤ 1) → ∀ r,
        runOps (l.map g) r ≤ runOps ((l.filter p).map g) r ∧
          runMem (l.map g) r = runMem ((l.filter p).map g) r
  | [], _, _ => ⟨le_rfl, rfl⟩
  | j :: l, hl, r => by
    have ih := runOps_le_filter g p l fun j' hj' => hl j' (List.mem_cons_of_mem _ hj')
    cases hp : p j
    · obtain ⟨hm, hs⟩ := hl j List.mem_cons_self hp
      have e : (j :: l).filter p = l.filter p := by simp [hp]
      rw [e, List.map_cons, runOps_cons, runMem_cons, QOp.next_of_noMeas hm]
      obtain ⟨h1, h2⟩ := ih r
      exact ⟨(mul_le_mul' h1 (hs r)).trans (mul_one _).le, h2⟩
    · have e : (j :: l).filter p = j :: l.filter p := by simp [hp]
      rw [e, List.map_cons, List.map_cons, runOps_cons, runOps_cons, runMem_cons, runMem_cons]
      obtain ⟨h1, h2⟩ := ih ((g j).1.next r (g j).2.2)
      exact ⟨mul_le_mul' h1 le_rfl, h2⟩

/-- A wait that is not faulty performs multiples of the identity. -/
theorem sp_idle_le_one {F : Prop} (hF : ¬ F) (q : Q) (r : Q → F2) (x : F2) :
    (QK.idle q).op.sp F r x ≤ 1 := fun M hM => by
  obtain ⟨c, rfl⟩ := eq_smul_one_of_mem_sp hF hM
  exact Submodule.mem_one.2 ⟨c, Algebra.algebraMap_eq_smul_one c⟩

/-- The kinds at the selected positions, read from an equation of the lists of kinds. -/
theorem kind_selPos {S : QSpec Q n Out} {S' : QSpec Q n' Out}
    (hk : ((List.finRange (n' + 2)).filter p).map S'.kind = (List.finRange (n + 2)).map S.kind)
    (i : Fin (n + 2)) : S'.kind (selPos p h i) = S.kind i := by
  have e := List.getElem_of_eq hk (i := i.val) (by rw [List.length_map, h]; exact i.isLt)
  simp only [List.getElem_map, List.getElem_finRange] at e
  exact e

/-- **The fault runs of a circuit with inserted waits that are not faulty** (Gottesman,
Definition 10.1): let the locations of `S` be those of `S'` at the positions `p`, in order, let the
other locations of `S'` be waits, and let `S'` have the input of `S`. If the fault runs of `S` on
the locations whose positions are in `Φ'` end in the subspaces `E`, so do the fault runs of `S'` on
`Φ'`, for `Φ'` without inserted waits. -/
theorem RunsIn.of_waits {S : QSpec Q n Out} {S' : QSpec Q n' Out}
    (hk : ((List.finRange (n' + 2)).filter p).map S'.kind = (List.finRange (n + 2)).map S.kind)
    (hw : ∀ j, p j = false → ∃ q, S'.kind j = QK.idle q) (hin : S'.input = S.input)
    {Φ' : Finset (Fin (n' + 2))} (hΦ' : ∀ j ∈ Φ', p j = true)
    {E : (Q → F2) → Submodule ℂ ((Q → F2) → ℂ)}
    (hS : S.RunsIn (univ.filter fun i => selPos p h i ∈ Φ') E) : S'.RunsIn Φ' E := by
  intro oo' N hN
  set Φ := univ.filter fun i => selPos p h i ∈ Φ' with hΦ
  let oo : ∀ i, (S.kind i).op.O := fun i =>
    cast (congrArg (fun a : QK Q => a.op.O) (kind_selPos p h hk i)) (oo' (selPos p h i))
  let g : Fin (n' + 2) → Step Q (Q → F2) := fun j =>
    ((S'.kind j).op, j ∈ Φ', (S'.kind j).op.bit (oo' j))
  have hst : ((List.finRange (n' + 2)).filter p).map g = S.steps Φ oo := by
    rw [filter_eq_map_selPos p h, List.map_map, steps]
    refine List.map_congr_left fun i _ => ?_
    have e : (selPos p h i ∈ Φ') = (i ∈ Φ) := propext (by simp [hΦ])
    change ((S'.kind (selPos p h i)).op, selPos p h i ∈ Φ',
      (S'.kind (selPos p h i)).op.bit (oo' (selPos p h i))) = _
    rw [e]
    exact step_eq_of_eq (kind_selPos p h hk i) _ _
  obtain ⟨h1, h2⟩ := runOps_le_filter g p (List.finRange (n' + 2)) (fun j _ hj => by
    obtain ⟨q, hq⟩ := hw j hj
    have hF : j ∉ Φ' := fun hj' => by simp [hΦ' j hj'] at hj
    change (S'.kind j).op.NoMeas ∧
      ∀ r, (S'.kind j).op.sp (j ∈ Φ') r ((S'.kind j).op.bit (oo' j)) ≤ 1
    generalize (S'.kind j).op.bit (oo' j) = x
    rw [hq]
    exact ⟨trivial, fun r => sp_idle_le_one hF q r x⟩) 0
  change N ∈ runOps ((List.finRange (n' + 2)).map g) 0 at hN
  change N *ᵥ S'.input ∈ E (runMem ((List.finRange (n' + 2)).map g) 0)
  rw [hin, h2, hst]
  rw [hst] at h1
  exact hS oo N (h1 hN)

end QSpec

/-! ### The program with waits -/

namespace FProg

open CSSTower MTower

variable {Out : Type} (B : FCircuit Out) (J : Finset B.C.Q)

/-- **The locations of the program with waits** (Gottesman, Definition 10.1): the resets of all
qubits, which act on different qubits, then the body with a wait on every other qubit after each of
its locations. -/
noncomputable def waitProgKs : List (QK (UQ B)) :=
  resetKs (J.map ⟨Sum.inl, Sum.inl_injective⟩) ++ (tagWaits (bodyKs B)).map Prod.fst

/-- The locations of the program with waits, tagged `true` at the locations of the program. -/
noncomputable def waitTags : List (QK (UQ B) × Bool) :=
  (resetKs (J.map ⟨Sum.inl, Sum.inl_injective⟩)).map (·, true) ++ tagWaits (bodyKs B)

/-- The locations of the program with waits are the first components of the tagged ones. -/
theorem waitProgKs_eq : waitProgKs B J = (waitTags B J).map Prod.fst := by
  simp [waitProgKs, waitTags, Function.comp_def]

/-- The locations tagged `true` are the locations of the program. -/
theorem filter_waitTags : ((waitTags B J).filter (·.2)).map Prod.fst = progKs B J := by
  rw [waitTags, List.filter_append, List.map_append, filter_tagWaits, progKs,
    List.filter_map]
  simp [Function.comp_def]

/-- The locations of the program with waits are valid. -/
theorem valid_waitProgKs : ∀ a ∈ waitProgKs B J, a.Valid := by
  intro a ha
  rcases List.mem_append.1 ha with h | h
  · exact valid_resetKs _ a h
  · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 h
    rcases mem_or_idle_of_mem_tagWaits hx with h' | ⟨q, hq⟩
    · exact valid_bodyKs B x.1 h'
    · rw [hq]
      exact QK.valid_phase _ _

/-- **The program of a circuit with feed-forward with a wait location on every idle qubit**
(Gottesman, Definition 10.1): the program `FProg.prog B J` with a wait on every other qubit after
each location of its body. -/
noncomputable def waitProg : QSpec (UQ B) (waitProgKs B J).length Out :=
  QSpec.ofList (.inr none) (waitProgKs B J) (valid_waitProgKs B J) fun m _ =>
    B.C.readout (recOf B m)

/-- The positions of the locations of the program among those of the program with waits. -/
noncomputable def waitSel (j : Fin ((waitProgKs B J).length + 2)) : Bool :=
  ((waitTags B J).getD j (QK.idle (.inr none), true)).2

/-- The kinds at the selected positions are the kinds of the program. -/
theorem map_filter_waitSel :
    ((List.finRange ((waitProgKs B J).length + 2)).filter (waitSel B J)).map
        (fun j : Fin _ => kindOfList (.inr none) (waitProgKs B J) j) =
      (List.finRange ((progKs B J).length + 2)).map
        (fun i : Fin _ => kindOfList (.inr none) (progKs B J) i) := by
  have hl : (waitProgKs B J).length = (waitTags B J).length := by
    rw [waitProgKs_eq, List.length_map]
  have h1 := map_filter_range_getD (waitTags B J) (QK.idle (.inr none))
  rw [← waitProgKs_eq, filter_waitTags, ← map_range_getD (progKs B J) (QK.idle (.inr none)),
    ← hl, ← map_val_finRange, ← map_val_finRange, List.filter_map, List.map_map,
    List.map_map] at h1
  exact h1

/-- There are as many selected positions as positions of the program. -/
theorem length_filter_waitSel :
    ((List.finRange ((waitProgKs B J).length + 2)).filter (waitSel B J)).length =
      (progKs B J).length + 2 := by
  have h := congrArg List.length (map_filter_waitSel B J)
  rwa [List.length_map, List.length_map, List.length_finRange] at h

/-- The positions that are not selected carry waits. -/
theorem kindOfList_of_waitSel {j : Fin ((waitProgKs B J).length + 2)} (hj : waitSel B J j = false) :
    ∃ q, kindOfList (.inr none) (waitProgKs B J) j = QK.idle q := by
  have hl : (waitProgKs B J).length = (waitTags B J).length := by
    rw [waitProgKs_eq, List.length_map]
  have hlt : j.val < (waitTags B J).length := by
    by_contra h
    rw [waitSel, List.getD_eq_default _ _ (not_lt.1 h)] at hj
    exact absurd hj (by simp)
  rw [waitSel, List.getD_eq_getElem _ _ hlt] at hj
  have hmem := List.getElem_mem hlt
  have hk : kindOfList (.inr none) (waitProgKs B J) j = ((waitTags B J)[j.val]'hlt).1 := by
    rw [kindOfList, List.getD_eq_getElem (waitProgKs B J) _ (lt_of_lt_of_eq hlt hl.symm),
      List.getElem_of_eq (waitProgKs_eq B J), List.getElem_map]
  rw [hk]
  rcases List.mem_append.1 hmem with h | h
  · obtain ⟨a, -, e⟩ := List.mem_map.1 h
    rw [← e] at hj
    exact absurd hj (by simp)
  · exact eq_idle_of_mem_tagWaits h hj

/-- A location of a list without injections, or the default location, is not an injection. -/
theorem not_isInj_getD {Q : Type} {l : List (QK Q)} (hl : ∀ a ∈ l, ¬ a.IsInj) {d : QK Q}
    (hd : ¬ d.IsInj) (k : ℕ) : ¬ (l.getD k d).IsInj := by
  by_cases hk : k < l.length
  · rw [List.getD_eq_getElem l d hk]
    exact hl _ (List.getElem_mem hk)
  · rw [List.getD_eq_default l d (not_lt.1 hk)]
    exact hd

/-- The injections of the program with waits are among its resets. -/
theorem lt_card_of_isInj_waitProgKs {j : ℕ}
    (hj : (kindOfList (.inr none) (waitProgKs B J) j).IsInj) : j < Fintype.card (UQ B) := by
  by_contra h
  have hn : ∀ a ∈ (tagWaits (bodyKs B)).map Prod.fst, ¬ a.IsInj := fun a ha => by
    obtain ⟨x, hx, rfl⟩ := List.mem_map.1 ha
    rcases mem_or_idle_of_mem_tagWaits hx with h' | ⟨q, hq⟩
    · exact not_isInj_bodyKs B _ h'
    · rw [hq]
      exact id
  rw [kindOfList, waitProgKs,
    List.getD_append_right _ _ _ _ (by rw [length_resetKs]; exact not_lt.1 h)] at hj
  exact not_isInj_getD hn id _ hj

end FProg

/-! ### The program of a word with waits -/

namespace FProg

open HilbertStrip MemEC CSSTower HTower STower MTower MInj DistillTower MagicRealize CDist

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **The program of a Clifford + `T` word with waits on an input register** (Gottesman,
Definition 10.1 with Sections 13.3-13.5): the program with waits of `wordCirc gl r`, the raw magic
states prepared by injections, without its preparations on the register, which starts in the state
`φ`. -/
noncomputable def uProgW (gl : List (RGate ι)) (r : ℕ) (φ : (ι → F2) → ℂ)
    (hφ : star φ ⬝ᵥ φ = 1) :
    QSpec (WQ gl r)
      (waitProgKs (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length
      (ι → F2) :=
  (waitProg (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).withRegister
    (wordRegQ_injective gl r) φ hφ

/-- The kinds of the program of a word with waits at the positions of the locations of the
program. -/
theorem map_filter_kind_uProgW (gl : List (RGate ι)) (r : ℕ) (φ : (ι → F2) → ℂ)
    (hφ : star φ ⬝ᵥ φ = 1) :
    ((List.finRange _).filter (waitSel (wordCirc gl r)
        (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r)))).map (uProgW gl r φ hφ).kind =
      (List.finRange _).map (uProgIn gl r φ hφ).kind := by
  have h := congrArg (List.map (unK (univ.image fun i => (Sum.inl (wordReg gl r i) : WQ gl r))))
    (map_filter_waitSel (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r)))
  rw [List.map_map, List.map_map] at h
  exact h

/-- The positions of the program of a word with waits that are not selected carry waits. -/
theorem kind_uProgW_of_waitSel (gl : List (RGate ι)) (r : ℕ) (φ : (ι → F2) → ℂ)
    (hφ : star φ ⬝ᵥ φ = 1) {j}
    (hj : waitSel (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r)) j = false) :
    ∃ q, (uProgW gl r φ hφ).kind j = QK.idle q := by
  obtain ⟨q, hq⟩ := kindOfList_of_waitSel _ _ hj
  refine ⟨q, ?_⟩
  change unK _ (kindOfList _ _ _) = _
  rw [hq]
  rfl

/-- **The fault runs on good fault paths of the program of a word with waits record the outcome of
the word** (Gottesman, Definition 10.1 with Sections 13.3-13.5): on the input that the word maps to
`|o⟩`, every fault run whose faults are at locations of the program, on a good fault path of the
program, that does not record the outcome `o` ends in the zero vector. -/
theorem runsIn_uProgW (gl : List (RGate ι)) (r : ℕ) (o : ι → F2)
    {Φ : Finset (Fin ((waitProgKs (wordCirc gl r)
      (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r))).length + 2))}
    (hΦ : ∀ j ∈ Φ,
      waitSel (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get) (Fac.depth r)) j = true)
    (hg : (univ.filter fun i => QSpec.selPos _
      (length_filter_waitSel (wordCirc gl r) (leafSet (ccirc gl.get) (cmag gl.get)
        (Fac.depth r))) i ∈ Φ) ∈ goodPaths (ccirc gl.get) (cmag gl.get) (Fac.depth r)) :
    (uProgW gl r (wordIn gl o) (wordIn_norm gl o)).RunsIn Φ (outSub gl r o) :=
  QSpec.RunsIn.of_waits _ _ (map_filter_kind_uProgW gl r _ _)
    (fun _ hj => kind_uProgW_of_waitSel gl r _ _ hj) rfl hΦ (runsIn_uProgIn gl r o hg)

end FProg

end MemTower

end HilbertMB
