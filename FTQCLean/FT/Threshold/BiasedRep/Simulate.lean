/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.BiasedRep.Moves

/-!
# The encoded circuit simulates the circuit

The run of the encoded circuit (`BiasedRep.enc`) at fixed choices, compared with the run of the
circuit `D` itself. An error of the qubits of a block is an error of the wire of `D` that the block
carries (`BiasedRep.wireErr`): the `Z` flips made by the gadget that puts out the block, and an
operator `ch` that is counted for this gadget. The fault of the simulated location `l`
(`BiasedRep.logFault`) consists of the errors of the parities of its gadget, the majority of the
errors that the `X` measurements of an input find on it, the logical `X` flips of the outputs and
the operators `ch` on the outputs. The operators `ch` are free: with `ch w` the majority of the
errors on the wire `w` the error is counted for the location that puts out `w`, with `ch w = 0` for
the location that uses it.

With the fault `BiasedRep.logFault` and a fresh bit made from the tape of the gadgets
(`BiasedRep.logTape`) the circuit `D` has the decoded record of the encoded circuit
(`BiasedRep.recordWith_tests`).

## Main definitions

* `BiasedRep.wireErr`, `BiasedRep.logFault`, `BiasedRep.logTape`.

## Main statements

* `BiasedRep.inv_run`: the logical bits of the encoded circuit are those of `D`.
* `BiasedRep.recordWith_tests`: the decoded record is the record of `D` with the faults
  `BiasedRep.logFault`.

Source: P. Aliferis and J. Preskill, *Fault-tolerant quantum computation against biased noise*,
arXiv:0710.1301, Sections III, IV; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §3.4; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Definition 14.2, Section 15.5.
-/

open Finset

namespace BiasedRep

open CSSTower (Op PF Fault PSt SelectCircuit Select Choice step_v_of_notMem step_r_of_ne
  run_v_of_notMem)

variable {Out : Type} {D : SelectCircuit Out} {t u : ℕ}

/-! ### The faults of the simulated circuit -/

/-- **The errors of a wire of `D`**: the `Z` flips of the qubits of its block made by the gadget
that puts it out, and the operator `ch`. -/
noncomputable def wireErr (F : D.L × Lab t u → Fault) (ch : D.L × Bool → Bool) :
    Option (D.L × Bool) → Fin (2 * t + 1) → Bool
  | none, _ => 0
  | some w, i => ch w + outErr w.1 (D.basis w.1) (D.opAt w.1) F w.2 i

variable (D) in
/-- The locations of `D` before `l`. -/
def before (l : D.L) : List (D.L × Op D.Q) :=
  D.prog.takeWhile fun x => decide (x.1 ≠ l)

theorem before_eq {pre rest : List (D.L × Op D.Q)} {x : D.L × Op D.Q}
    (h : D.prog = pre ++ x :: rest) : before D x.1 = pre := by
  rw [before, h]
  exact (CSSTower.takeWhile_split (h ▸ D.nodup)).1

/-- The wire at the position `j` of the location `l`, at fixed choices. -/
noncomputable def inWire (c : Choice D.Q D.L) (l : D.L) (j : Bool) : Option (D.L × Bool) :=
  D.wires c (before D l) (fun _ => none) ((D.opAt l).qubit j)

/-- **The fault of a simulated location** at fixed choices. -/
noncomputable def logFault (c : Choice D.Q D.L) (F : D.L × Lab t u → Fault)
    (ch : D.L × Bool → Bool) (l : D.L) : Fault :=
  gadFault l (D.basis l) (D.opAt l) F (fun j => wireErr F ch (inWire c l j)) fun j => ch (l, j)

/-- The state of the encoded circuit before the gadget of `l`, at fixed choices. -/
noncomputable def stBefore (c' : Choice (Qb D.Q t) (D.L × Lab t u)) (F : D.L × Lab t u → Fault)
    (ω : D.L × Lab t u → Bool) (l : D.L) :
    PSt (Qb D.Q t) (D.L × Lab t u) × PSt (Qb D.Q t) (D.L × Lab t u) :=
  encRun c' F ω (before D l)

/-- **The fresh bit of a simulated location**, from the tape of the encoded circuit. -/
noncomputable def logTape (c : Choice D.Q D.L) (c' : Choice (Qb D.Q t) (D.L × Lab t u))
    (F : D.L × Lab t u → Fault) (ch : D.L × Bool → Bool) (ω : D.L × Lab t u → Bool) (l : D.L) :
    Bool :=
  gadTape l (D.basis l) (D.opAt l) ω
    (∑ i, (stBefore c' F ω l).1.v (.data ((D.opAt l).qubit false) i))
    ((stBefore c' F ω l).2.v (.data ((D.opAt l).qubit false) 0) +
      wireErr F ch (inWire c l false) 0)

/-! ### The invariant -/

/-- **The logical bits of the encoded circuit are those of `D`**: the parity of a block in the X
picture is the bit of its qubit, in the Z picture every qubit of the block has the bit of its qubit
up to the error of the wire; and `D` records zero. -/
structure Inv (F : D.L × Lab t u → Fault) (ch : D.L × Bool → Bool)
    (st : PSt (Qb D.Q t) (D.L × Lab t u) × PSt (Qb D.Q t) (D.L × Lab t u))
    (S : PSt D.Q D.L × PSt D.Q D.L) (h : D.Q → Option (D.L × Bool)) : Prop where
  /-- The X picture. -/
  x : ∀ q, ∑ i, st.1.v (.data q i) = S.1.v q
  /-- The Z picture. -/
  z : ∀ q i, st.2.v (.data q i) = S.2.v q + wireErr F ch (h q) i
  /-- The record of the X picture. -/
  rx : ∀ l, S.1.r l = 0
  /-- The record of the Z picture. -/
  rz : ∀ l, S.2.r l = 0

variable {F : D.L × Lab t u → Fault} {ch : D.L × Bool → Bool}

/-- **The moves of the choices keep the invariant.** -/
theorem Inv.moves {st : PSt (Qb D.Q t) (D.L × Lab t u) × PSt (Qb D.Q t) (D.L × Lab t u)}
    {S : PSt D.Q D.L × PSt D.Q D.L} {h : D.Q → Option (D.L × Bool)} (hI : Inv F ch st S h)
    (c : Choice D.Q D.L) (c' : Choice (Qb D.Q t) (D.L × Lab t u)) (l : D.L)
    (gs : List (Select D.Q D.L)) (hc : ∀ g ∈ gs, c' (encSel D t u l g) = c g) :
    Inv F ch ((gs.map (encSel D t u l)).foldl
        (fun st g => (enc D t u).moveBoth g (c' g) st) st)
      (gs.foldl (fun st g => D.moveBoth g (c g) st) S) (gs.foldl (D.moveOf c) h) := by
  induction gs generalizing st S h with
  | nil => exact hI
  | cons g gs ih =>
    refine ih (?_ : Inv F ch ((enc D t u).moveBoth (encSel D t u l g) (c' (encSel D t u l g)) st)
      (D.moveBoth g (c g) S) (D.moveOf c h g)) fun g' hg' => hc g' (List.mem_cons_of_mem _ hg')
    have hcg : c' (encSel D t u l g) = c g := hc g List.mem_cons_self
    set ps := g.slot.zip (g.blk (c g)) with hps
    have hv : ∀ (v : Qb D.Q t → Bool) (q : D.Q) (i : Fin (2 * t + 1)),
        Select.moveV ((g.slot.flatMap (block t)).zip ((g.blk (c' (encSel D t u l g))).flatMap
          (block t))) v v (.data q i) = v (.data (Select.moveV ps id id q) i) := by
      intro v q i
      rw [moveV_blocks, moveV_eq_comp, hcg]
    have hS : ∀ v : D.Q → Bool, ∀ q, Select.moveV ps v v q = v (Select.moveV ps id id q) :=
      moveV_eq_comp ps
    exact ⟨fun q => (sum_congr rfl fun i _ => hv st.1.v q i).trans
        ((hI.x _).trans (hS S.1.v q).symm),
      fun q i => (hv st.2.v q i).trans ((hI.z _ i).trans (congrArg₂ (· + ·) (hS S.2.v q).symm
        (congrArg (fun w => wireErr F ch w i) (moveV_eq_comp ps h q).symm))),
      hI.rx, hI.rz⟩

/-- **A gadget keeps the invariant.** -/
theorem Inv.gadget {st : PSt (Qb D.Q t) (D.L × Lab t u) × PSt (Qb D.Q t) (D.L × Lab t u)}
    {S : PSt D.Q D.L × PSt D.Q D.L} {h : D.Q → Option (D.L × Bool)} (hI : Inv F ch st S h)
    (ω : D.L × Lab t u → Bool) (c' : Choice (Qb D.Q t) (D.L × Lab t u)) (x : D.L × Op D.Q)
    (G : D.L → Fault) (τ : D.L → Bool)
    (hG : G x.1 = testFault (D.basis x.1) x.2
      (fun z => BitTower.maj u fun k =>
        (gadRun st x.1 (D.basis x.1) x.2 F ω).1.r (x.1, .read z k))
      (fun j => BitTower.maj t fun i =>
        (gadRun st x.1 (D.basis x.1) x.2 F ω).2.r (x.1, .mx j i)) +
          gadFault x.1 (D.basis x.1) x.2 F (fun j => wireErr F ch (h (x.2.qubit j)))
            fun j => ch (x.1, j))
    (hτ : τ x.1 = gadTape x.1 (D.basis x.1) x.2 ω (S.1.v (x.2.qubit false))
      (S.2.v (x.2.qubit false))) (hop : D.opAt x.1 = x.2) :
    Inv F ch ((enc D t u).moveBoth (relabel t (D.L × Lab t u) x.2) (c' (relabel t _ x.2))
        (gadRun st x.1 (D.basis x.1) x.2 F ω)) (D.stepPair G τ S x)
      fun q => ((x.2.port q).map (Prod.mk x.1)).or (h q) := by
  obtain ⟨h1, h2, h3⟩ := gadget_sim (l := x.1) (b := D.basis x.1) (op := x.2) (F := F) (ω := ω) st S
    (fun j => wireErr F ch (h (x.2.qubit j))) (fun j => ch (x.1, j)) (fun j => hI.x _)
    (fun j i => hI.z _ i) ⟨hI.rx _, hI.rz _⟩ (G x.1) hG (τ x.1) hτ
  have hv : ∀ (v : Qb D.Q t → Bool) (q : D.Q) (i : Fin (2 * t + 1)), _ = _ :=
    fun v q i => moveV_relabel x.2 v q i
  refine ⟨fun q => ?_, fun q i => ?_, fun l => ?_, fun l => ?_⟩
  · refine (sum_congr rfl fun i _ => hv _ q i).trans ?_
    cases hq : x.2.port q with
    | some j => exact (h1 q j hq).1
    | none =>
      have hs := Op.port_eq_none.mp hq
      refine (sum_congr rfl fun i _ => ?_).trans ((hI.x q).trans (step_v_of_notMem hs).symm)
      exact run_v_of_notMem (notMem_supp_gadget hs i _) _
  · refine (hv _ q i).trans ?_
    cases hq : x.2.port q with
    | some j =>
      refine ((h1 q j hq).2 i).trans ?_
      change _ = _ + (ch (x.1, j) + outErr x.1 (D.basis x.1) (D.opAt x.1) F j i)
      rw [hop]
      rfl
    | none =>
      have hs := Op.port_eq_none.mp hq
      refine (run_v_of_notMem (notMem_supp_gadget hs i _) _).trans ((hI.z q i).trans ?_)
      exact congrArg (· + _) (step_v_of_notMem hs).symm
  · by_cases hl : l = x.1
    · rw [hl]
      exact h2
    · exact (step_r_of_ne hl).trans (hI.rx l)
  · by_cases hl : l = x.1
    · rw [hl]
      exact h3
    · exact (step_r_of_ne hl).trans (hI.rz l)

/-! ### The simulation at fixed choices -/

variable {c : Choice D.Q D.L} {c' : Choice (Qb D.Q t) (D.L × Lab t u)}

/-- The records of a gadget are kept by its moves and by the later gadgets. -/
theorem recordWith_gad (ω : D.L × Lab t u → Bool) {pre rest : List (D.L × Op D.Q)}
    {x : D.L × Op D.Q} (h : D.prog = pre ++ x :: rest) (a : Lab t u) :
    (enc D t u).recordWith c' F ω (x.1, a) = (enc D t u).recOf
      (gadRun (encRun c' F ω pre) x.1 (D.basis x.1) x.2 F ω) (x.1, a) := by
  have hx : x ∈ D.prog := by rw [h]; simp
  have hrun : (enc D t u).runWith c' F ω = (rest.flatMap (gad D t u)).foldl
      ((enc D t u).stepWith c' F ω)
        (movesAt c' x (gadRun (encRun c' F ω pre) x.1 (D.basis x.1) x.2 F ω)) := by
    rw [← encRun_snoc c' F ω pre hx, ← encRun_append, List.append_assoc]
    change encRun c' F ω D.prog = _
    rw [h]
    rfl
  change (enc D t u).recOf ((enc D t u).runWith c' F ω) (x.1, a) = _
  rw [hrun]
  refine ((enc D t u).recOf_foldl_stepWith_of_notMem c' F ω _ _ fun hm => ?_).trans ?_
  · obtain ⟨z, hz, hz1⟩ := List.mem_map.mp hm
    obtain ⟨y, hy, hz⟩ := List.mem_flatMap.mp hz
    have he : z.1.1 = y.1 := fst_gad (List.mem_map_of_mem hz)
    rw [hz1] at he
    have hnd := D.nodup
    rw [h, List.map_append, List.nodup_append, List.map_cons, List.nodup_cons] at hnd
    exact hnd.2.1.1 (List.mem_map.mpr ⟨y, hy, he.symm⟩)
  · exact congrFun ((enc D t u).recOf_foldl_moveBoth (fun g _ => c' g) _ _) _

/-- **The logical bits of the encoded circuit are those of `D`** with the tests and
`BiasedRep.logFault` as faults, at fixed choices that agree. -/
theorem inv_run (hc : ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1, c' (encSel D t u x.1 g) = c g)
    (F : D.L × Lab t u → Fault) (ch : D.L × Bool → Bool) (ω : D.L × Lab t u → Bool)
    (pre rest : List (D.L × Op D.Q)) (h : D.prog = pre ++ rest) :
    Inv F ch (encRun c' F ω pre)
      (pre.foldl (D.stepWith c (tests D ((enc D t u).recordWith c' F ω) + logFault c F ch)
        (logTape c c' F ch ω)) (0, 0)) (D.wires c pre fun _ => none) := by
  induction pre using List.reverseRecOn generalizing rest with
  | nil => exact ⟨fun _ => sum_const_zero, fun _ _ => rfl, fun _ => rfl, fun _ => rfl⟩
  | append_singleton pre x ih =>
    have h' : D.prog = pre ++ x :: rest := by rw [h]; simp
    have hx : x ∈ D.prog := by rw [h']; simp
    have hop : D.opAt x.1 = x.2 := D.opAt_eq hx
    have hI := ih (x :: rest) h'
    rw [encRun_snoc c' F ω pre hx, List.foldl_append, List.foldl_cons, List.foldl_nil,
      SelectCircuit.wires_append]
    refine Inv.moves ?_ c c' x.1 (D.sel x.1) (hc x hx)
    refine hI.gadget ω c' x _ _ ?_ ?_ hop
    · change testFault (D.basis x.1) (D.opAt x.1) _ _ + gadFault x.1 (D.basis x.1) (D.opAt x.1) F
        (fun j => wireErr F ch (D.wires c (before D x.1) (fun _ => none)
          ((D.opAt x.1).qubit j))) (fun j => ch (x.1, j)) = _
      rw [hop, before_eq h']
      refine congrArg (· + _) ?_
      congr 1
      · exact funext fun z => congrArg (BitTower.maj u) (funext fun k => recordWith_gad ω h' _)
      · exact funext fun j => congrArg (BitTower.maj t) (funext fun i => recordWith_gad ω h' _)
    · rw [logTape, stBefore, inWire, before_eq h', hop, hI.x, hI.z, add_assoc]
      refine congrArg _ ?_
      grind

/-- **The decoded record is the record of `D`** with the faults `BiasedRep.logFault` and the fresh
bits `BiasedRep.logTape`, at fixed choices that agree. -/
theorem recordWith_tests (hc : ∀ x ∈ D.prog, ∀ g ∈ D.sel x.1, c' (encSel D t u x.1 g) = c g)
    (F : D.L × Lab t u → Fault) (ch : D.L × Bool → Bool) (ω : D.L × Lab t u → Bool) :
    D.recordWith c (tests D ((enc D t u).recordWith c' F ω)) 0 =
      D.recordWith c (logFault c F ch) (logTape c c' F ch ω) := by
  have hI := inv_run hc F ch ω D.prog [] (List.append_nil _).symm
  have h0 : D.recordWith c (tests D ((enc D t u).recordWith c' F ω) + logFault c F ch)
      (0 + logTape c c' F ch ω) = 0 := by
    rw [zero_add]
    funext l
    change (if D.basis l then _ else _) = _
    split_ifs
    · exact hI.rz l
    · exact hI.rx l
  rw [D.recordWith_add] at h0
  funext l
  have := congrFun h0 l
  simp only [Pi.add_apply, Pi.zero_apply] at this
  grind

end BiasedRep
