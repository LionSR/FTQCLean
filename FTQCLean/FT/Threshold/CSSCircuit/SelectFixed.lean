/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.CSSCircuit.SelectRunLift

/-!
# A circuit with selected attempts at fixed choices is a circuit without choices

At fixed choices `c` a circuit with selected attempts (`CSSTower.SelectCircuit`) moves, after some
locations, the block of a chosen attempt into a slot. This file shows that it is then a CSS circuit
without choices (`CSSTower.SelectCircuit.fix`), with the same locations, bases and readout: every
location acts on the qubits that its qubits are moved to by the later moves
(`CSSTower.SelectCircuit.fixAux`), so the chosen attempt is prepared directly in its slot. The
records are the same (`CSSTower.SelectCircuit.recordWith_eq_fix`).

The renaming at a location is a product of transpositions, one for each pair of a slot qubit and
the qubit of the chosen attempt at its position, in the order of the moves
(`CSSTower.renSwaps`). It is a bijection, so the renamed locations are again locations. The two
runs agree off the *dead* qubits: once an attempt has been chosen or discarded its qubits are dead,
and later only waits act on them (the placeholders of `CSSTower.SelectCircuit.IsSwitched`). The
conditions are collected in `CSSTower.SelectCircuit.MoveShape`.

## Main definitions

* `CSSTower.renSwaps`: the renaming along a list of moves.
* `CSSTower.SelectCircuit.movesOf`, `CSSTower.SelectCircuit.fixAux`: the moves after locations,
  and the locations renamed along them.
* `CSSTower.SelectCircuit.MoveShape`: the shape of the choices.
* `CSSTower.SelectCircuit.fix`: **the circuit at fixed choices**.

## Main statements

* `CSSTower.SelectCircuit.recordWith_eq_fix`: the record at fixed choices is the record of the
  circuit at those choices.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 12.3.
-/

namespace CSSTower

/-! ### The renaming along moves -/

section Swaps

variable {Q : Type} [DecidableEq Q]

/-- **The renaming along a list of moves**: each pair `(s, a)` of a slot qubit `s` and the qubit
`a` moved into it exchanges `a` and `s`, in the order of the list. -/
def renSwaps : List (Q × Q) → Equiv.Perm Q
  | [] => Equiv.refl Q
  | p :: ps => (Equiv.swap p.2 p.1).trans (renSwaps ps)

theorem renSwaps_cons (p : Q × Q) (ps : List (Q × Q)) :
    renSwaps (p :: ps) = (Equiv.swap p.2 p.1).trans (renSwaps ps) :=
  rfl

theorem renSwaps_append (ps ps' : List (Q × Q)) :
    renSwaps (ps ++ ps') = (renSwaps ps).trans (renSwaps ps') := by
  induction ps with
  | nil => rfl
  | cons p ps ih => rw [List.cons_append, renSwaps_cons, renSwaps_cons, ih, Equiv.trans_assoc]

/-- A qubit of no pair is fixed. -/
theorem renSwaps_of_notMem {ps : List (Q × Q)} {q : Q} (h1 : q ∉ ps.map Prod.fst)
    (h2 : q ∉ ps.map Prod.snd) : renSwaps ps q = q := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h1 h2
    rw [renSwaps_cons, Equiv.trans_apply, Equiv.swap_apply_of_ne_of_ne h2.1 h1.1, ih h1.2 h2.2]

/-- **The qubit moved into a slot goes to the slot**, when the qubits of the pairs are
distinct. -/
theorem renSwaps_snd {ps : List (Q × Q)} (hnd : (ps.map Prod.fst ++ ps.map Prod.snd).Nodup)
    {p : Q × Q} (hp : p ∈ ps) : renSwaps ps p.2 = p.1 := by
  induction ps with
  | nil => exact absurd hp List.not_mem_nil
  | cons x ps ih =>
    obtain ⟨h1, h2, h12⟩ := List.nodup_append.mp hnd
    simp only [List.map_cons, List.nodup_cons] at h1 h2
    have h12' : ∀ a ∈ ps.map Prod.fst, ∀ b ∈ ps.map Prod.snd, a ≠ b := fun a ha b hb =>
      h12 a (by simp only [List.map_cons, List.mem_cons]; exact Or.inr ha) b
        (by simp only [List.map_cons, List.mem_cons]; exact Or.inr hb)
    have hx2 : x.1 ∉ ps.map Prod.snd := fun h =>
      h12 x.1 (by simp) x.1 (by simp only [List.map_cons, List.mem_cons]; exact Or.inr h) rfl
    rw [renSwaps_cons, Equiv.trans_apply]
    rcases List.mem_cons.mp hp with rfl | hp
    · rw [Equiv.swap_apply_left, renSwaps_of_notMem h1.1 hx2]
    · have hm1 : p.2 ∈ ps.map Prod.snd := List.mem_map_of_mem hp
      have hne1 : p.2 ≠ x.2 := fun e => h2.1 (e ▸ hm1)
      have hne2 : p.2 ≠ x.1 := fun e => hx2 (e ▸ hm1)
      rw [Equiv.swap_apply_of_ne_of_ne hne1 hne2]
      exact ih (List.nodup_append.mpr ⟨h1.2, h2.2, h12'⟩) hp

end Swaps

/-! ### Agreement through a renaming -/

section Rel

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **Two states agree through the renaming `e`** off the dead qubits `d`, and on the records. -/
def FixRel (e : Equiv.Perm Q) (d : Q → Prop) (s s' : PSt Q L) : Prop :=
  (∀ q, ¬ d q → s.v q = s'.v (e q)) ∧ s.r = s'.r

omit [DecidableEq Q] [DecidableEq L] in
/-- More dead qubits make a weaker agreement. -/
theorem FixRel.mono {e : Equiv.Perm Q} {d d' : Q → Prop} {s s' : PSt Q L} (h : FixRel e d s s')
    (hd : ∀ q, d q → d' q) : FixRel e d' s s' :=
  ⟨fun q hq => h.1 q fun h' => hq (hd q h'), h.2⟩

/-- **A location and its renamed copy keep the agreement**, when the location acts on a dead
qubit only if it waits on it. -/
theorem fixRel_step (e : Equiv.Perm Q) (d : Q → Prop) (b : Bool) (l : L) (op : Op Q) (f : PF)
    (w : Bool) (hop : ∀ q ∈ op.supp, d q → op = .wait q) {s s' : PSt Q L}
    (h : FixRel e d s s') :
    FixRel e d (step b l op f w s) (step b l (op.map e e.injective) f w s') := by
  by_cases hall : ∀ q ∈ op.reads, ¬ d q
  · obtain ⟨hv, hr⟩ := step_map_agree (L₂ := L) e e.injective id b l op f w
      (s₁ := s) (s₂ := s') (fun q hq => h.1 q (hall q hq)) (by rw [h.2]; rfl)
    refine ⟨fun q hq => ?_, ?_⟩
    · by_cases hqs : q ∈ op.supp
      · exact hv q hqs
      · rw [step_v_of_notMem hqs, step_v_of_notMem (notMem_supp_map e e.injective op hqs)]
        exact h.1 q hq
    · funext l'
      by_cases hl : l' = l
      · subst hl
        exact hr
      · rw [step_r_of_ne hl, step_r_of_ne hl, h.2]
  · push Not at hall
    obtain ⟨q, hq, hdq⟩ := hall
    obtain rfl := hop q (op.reads_subset_supp hq) hdq
    refine ⟨fun q' hq' => ?_, h.2⟩
    have hne : q' ≠ q := fun e' => hq' (e' ▸ hdq)
    have hne' : e q' ≠ e q := fun e' => hne (e.injective e')
    change Function.update s.v q (s.v q + f.1.1) q' =
      Function.update s'.v (e q) (s'.v (e q) + f.1.1) (e q')
    rw [Function.update_of_ne hne, Function.update_of_ne hne']
    exact h.1 q' hq'

omit [DecidableEq L] in
/-- **A move keeps the agreement**, through the renaming without its pairs: the slot takes the
bits of the chosen block, whose qubits become dead. -/
theorem fixRel_move (g : Select Q L) (i : Fin (g.N + 1))
    (hlen : (g.blk i).length = g.slot.length) (hnd : (g.slot ++ g.blk i).Nodup)
    (e : Equiv.Perm Q) (d : Q → Prop) (hsrc : ∀ a ∈ g.blk i, ¬ d a) {s s' : PSt Q L}
    (h : FixRel ((renSwaps (g.slot.zip (g.blk i))).trans e) d s s') :
    FixRel e (fun q => q ∈ g.blk i ∨ d q) (g.move i s) s' := by
  have h1 : (g.slot.zip (g.blk i)).map Prod.fst = g.slot := List.map_fst_zip (by omega)
  have h2 : (g.slot.zip (g.blk i)).map Prod.snd = g.blk i := List.map_snd_zip (by omega)
  have hnd' : ((g.slot.zip (g.blk i)).map Prod.fst ++
      (g.slot.zip (g.blk i)).map Prod.snd).Nodup := by
    rw [h1, h2]
    exact hnd
  refine ⟨fun q hq => ?_, h.2⟩
  simp only [not_or] at hq
  change Select.moveV (g.slot.zip (g.blk i)) s.v s.v q = s'.v (e q)
  by_cases hqs : q ∈ g.slot
  · rw [← h1] at hqs
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hqs
    rw [Select.moveV_of_mem _ _ _ (by rw [h1]; exact (List.nodup_append.mp hnd).1) hp]
    have ha : p.2 ∈ g.blk i := by
      rw [← h2]
      exact List.mem_map_of_mem hp
    rw [h.1 p.2 (hsrc _ ha), Equiv.trans_apply, renSwaps_snd hnd' hp]
  · rw [Select.moveV_of_notMem _ _ _ (by rwa [h1]), h.1 q hq.2, Equiv.trans_apply,
      renSwaps_of_notMem (by rwa [h1]) (by rw [h2]; exact hq.1)]

end Rel

/-! ### The circuit at fixed choices -/

namespace Select

variable {Q L : Type} (g : Select Q L)

/-- The qubits of the blocks of the attempts. -/
def blocks : List Q :=
  (List.finRange (g.N + 1)).flatMap g.blk

/-- The qubits of a choice: its slot and the blocks of its attempts. -/
def qubits : List Q :=
  g.slot ++ g.blocks

theorem blk_subset_blocks (i : Fin (g.N + 1)) {q : Q} (h : q ∈ g.blk i) : q ∈ g.blocks :=
  List.mem_flatMap.mpr ⟨i, List.mem_finRange i, h⟩

/-- The slot and the block of one attempt, inside the qubits of the choice. -/
theorem sublist_qubits (i : Fin (g.N + 1)) : (g.slot ++ g.blk i).Sublist g.qubits := by
  have h : g.blk i ∈ (List.finRange (g.N + 1)).map g.blk :=
    List.mem_map_of_mem (List.mem_finRange i)
  have h' := (List.sublist_flatten_of_mem h).append_left g.slot
  rwa [← List.flatMap_def] at h'

end Select

namespace SelectCircuit

variable {Out : Type} (C : SelectCircuit Out) (c : Choice C.Q C.L)

/-- **The moves made at the fixed choices `c` right after the location `x`**, in order: the pairs
of a slot qubit and the qubit of the chosen block at its position. -/
def movesAt (x : C.L × Op C.Q) : List (C.Q × C.Q) :=
  (C.sel x.1).flatMap fun g => g.slot.zip (g.blk (c g))

/-- **The moves made at the fixed choices `c` after the locations `xs`**, in order. -/
def movesOf (xs : List (C.L × Op C.Q)) : List (C.Q × C.Q) :=
  xs.flatMap (C.movesAt c)

theorem movesOf_cons (x : C.L × Op C.Q) (xs : List (C.L × Op C.Q)) :
    C.movesOf c (x :: xs) = C.movesAt c x ++ C.movesOf c xs :=
  List.flatMap_cons ..

/-- **The locations `xs` renamed along the moves after them**: every location acts on the qubits
that its qubits are moved to by the moves made after it, its own included. -/
def fixAux : List (C.L × Op C.Q) → List (C.L × Op C.Q)
  | [] => []
  | x :: xs =>
    (x.1, x.2.map (renSwaps (C.movesOf c (x :: xs))) (Equiv.injective _)) :: fixAux xs

theorem map_fst_fixAux (xs : List (C.L × Op C.Q)) :
    (C.fixAux c xs).map Prod.fst = xs.map Prod.fst := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [fixAux, List.map_cons, ih]

/-- **The circuit at the fixed choices `c`**: the locations renamed along the moves after them,
with the bases and the readout of `C`. -/
def fix : Circuit Out :=
  { C.toCircuit with
    prog := C.fixAux c C.prog
    nodup := by rw [map_fst_fixAux]; exact C.nodup
    complete := fun l => by rw [map_fst_fixAux]; exact C.complete l }

theorem fix_prog : (C.fix c).prog = C.fixAux c C.prog :=
  rfl

/-! ### Next uses at fixed choices -/

/-- **The next use of a qubit followed along the moves**: the first location of `ys` acting on
`q`, where after every location that does not act on it `q` is replaced by its image under the
moves made there. -/
def trackUse : List (C.L × Op C.Q) → C.Q → Option C.L
  | [], _ => none
  | y :: ys, q => if q ∈ y.2.supp then some y.1 else trackUse ys (renSwaps (C.movesAt c y) q)

theorem trackUse_cons_of_mem {y : C.L × Op C.Q} {q : C.Q} (hq : q ∈ y.2.supp)
    (ys : List (C.L × Op C.Q)) : C.trackUse c (y :: ys) q = some y.1 := by
  simp [trackUse, hq]

theorem trackUse_cons_of_notMem {y : C.L × Op C.Q} {q : C.Q} (hq : q ∉ y.2.supp)
    (ys : List (C.L × Op C.Q)) :
    C.trackUse c (y :: ys) q = C.trackUse c ys (renSwaps (C.movesAt c y) q) := by
  simp [trackUse, hq]

/-- **A qubit that is never moved is followed to its first use.** -/
theorem trackUse_eq_firstUse {ys : List (C.L × Op C.Q)} {q : C.Q}
    (h : ∀ y ∈ ys, q ∉ (C.movesAt c y).map Prod.fst ∧ q ∉ (C.movesAt c y).map Prod.snd) :
    C.trackUse c ys q = BitTower.firstUse (skel ys) q := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    rw [skel_cons, BitTower.firstUse_cons, Op.supp_toBit]
    by_cases hq : q ∈ y.2.supp
    · rw [C.trackUse_cons_of_mem c hq]
      simp only [hq, ↓reduceIte]
    · obtain ⟨h1, h2⟩ := h y List.mem_cons_self
      rw [C.trackUse_cons_of_notMem c hq, renSwaps_of_notMem h1 h2]
      simp only [hq, ↓reduceIte]
      exact ih fun y' hy' => h y' (List.mem_cons_of_mem _ hy')

/-- Locations that neither act on a qubit nor move it are skipped. -/
theorem trackUse_append_of_notMem {pre : List (C.L × Op C.Q)} {q : C.Q}
    (h : ∀ y ∈ pre, q ∉ y.2.supp ∧ q ∉ (C.movesAt c y).map Prod.fst ∧
      q ∉ (C.movesAt c y).map Prod.snd) (ys : List (C.L × Op C.Q)) :
    C.trackUse c (pre ++ ys) q = C.trackUse c ys q := by
  induction pre with
  | nil => rfl
  | cons y pre ih =>
    obtain ⟨h0, h1, h2⟩ := h y List.mem_cons_self
    rw [List.cons_append, C.trackUse_cons_of_notMem c h0, renSwaps_of_notMem h1 h2]
    exact ih fun y' hy' => h y' (List.mem_cons_of_mem _ hy')

/-- The locations renamed along the moves, after a prefix. -/
theorem exists_fixAux_append (pre ys : List (C.L × Op C.Q)) :
    ∃ pre', C.fixAux c (pre ++ ys) = pre' ++ C.fixAux c ys ∧
      pre'.map Prod.fst = pre.map Prod.fst := by
  induction pre with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons p pre ih =>
    obtain ⟨pre', h1, h2⟩ := ih
    refine ⟨(p.1, p.2.map (renSwaps (C.movesOf c (p :: (pre ++ ys)))) (Equiv.injective _)) ::
      pre', ?_, by simp [h2]⟩
    rw [List.cons_append, fixAux, h1]
    rfl

/-- **The first use of a qubit at fixed choices** is its use followed along the moves. -/
theorem firstUse_fixAux (ys : List (C.L × Op C.Q)) (q : C.Q) :
    BitTower.firstUse (skel (C.fixAux c ys)) (renSwaps (C.movesOf c ys) q) =
      C.trackUse c ys q := by
  induction ys generalizing q with
  | nil => rfl
  | cons y ys ih =>
    rw [fixAux, skel_cons, BitTower.firstUse_cons, Op.supp_toBit, CSSTower.Op.supp_map]
    have e : renSwaps (C.movesOf c (y :: ys)) q =
        renSwaps (C.movesOf c ys) (renSwaps (C.movesAt c y) q) := by
      rw [movesOf_cons, renSwaps_append, Equiv.trans_apply]
    by_cases hq : q ∈ y.2.supp
    · have hm : renSwaps (C.movesOf c (y :: ys)) q ∈
          y.2.supp.map (renSwaps (C.movesOf c (y :: ys))) := List.mem_map_of_mem hq
      rw [C.trackUse_cons_of_mem c hq]
      simp only [hm, ↓reduceIte]
    · have hm : renSwaps (C.movesOf c (y :: ys)) q ∉
          y.2.supp.map (renSwaps (C.movesOf c (y :: ys))) := by
        rw [List.mem_map]
        rintro ⟨q', hq', e'⟩
        exact hq (Equiv.injective _ e' ▸ hq')
      rw [C.trackUse_cons_of_notMem c hq]
      simp only [hm, ↓reduceIte]
      rw [e, ih]

/-- **The first use of a qubit in the circuit at fixed choices.** -/
theorem firstUse_fix (q : C.Q) :
    BitTower.firstUse (skel (C.fixAux c C.prog)) (renSwaps (C.movesOf c C.prog) q) =
      C.trackUse c C.prog q :=
  C.firstUse_fixAux c C.prog q

/-- **The next use of a qubit in the circuit at fixed choices**: after the location `x`, its
qubit `q` renamed along the moves after `x` is next used where `q`, moved by the moves right after
`x`, is next used when followed along the later moves. -/
theorem nextUse_fix {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q}
    (hsplit : C.prog = pre ++ x :: rest) (q : C.Q) :
    BitTower.nextUse (skel (C.fixAux c C.prog)) x.1 (renSwaps (C.movesOf c (x :: rest)) q) =
      C.trackUse c rest (renSwaps (C.movesAt c x) q) := by
  obtain ⟨pre', h1, h2⟩ := C.exists_fixAux_append c pre (x :: rest)
  have hx : x.1 ∉ (skel pre').map Prod.fst := by
    have hnd := C.nodup
    rw [hsplit, List.map_append, List.nodup_append] at hnd
    rw [map_fst_skel, h2]
    exact fun hm => hnd.2.2 x.1 hm x.1 (by simp) rfl
  rw [hsplit, h1, fixAux, skel_append, skel_cons, BitTower.nextUse_append _ hx,
    movesOf_cons, renSwaps_append, Equiv.trans_apply]
  exact C.firstUse_fixAux c rest _

/-- **The qubits of a location of the circuit at fixed choices**: those of the location, renamed
along the moves after it. -/
theorem outs_fix {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q}
    (hsplit : C.prog = pre ++ x :: rest) :
    BitTower.outs (skel (C.fixAux c C.prog)) x.1 =
      x.2.supp.map (renSwaps (C.movesOf c (x :: rest))) := by
  obtain ⟨pre', h1, h2⟩ := C.exists_fixAux_append c pre (x :: rest)
  have hx : x.1 ∉ (skel pre').map Prod.fst := by
    have hnd := C.nodup
    rw [hsplit, List.map_append, List.nodup_append] at hnd
    rw [map_fst_skel, h2]
    exact fun hm => hnd.2.2 x.1 hm x.1 (by simp) rfl
  rw [hsplit, h1, fixAux, skel_append, skel_cons, BitTower.outs_append _ hx]
  change BitTower.HasSupp.supp (Op.toBit _) = _
  rw [Op.supp_toBit, CSSTower.Op.supp_map]

/-- The qubits that are dead after the locations `pre`: those of the blocks of the attempts of
the choices made there. -/
def deadOf (pre : List (C.L × Op C.Q)) (q : C.Q) : Prop :=
  ∃ y ∈ pre, ∃ g ∈ C.sel y.1, q ∈ g.blocks

/-- **The shape of the choices**: the qubits of the choices made after a location are distinct,
the attempts have the length of the slot, and after a choice only waits act on the qubits of its
attempts, which belong to no later choice. -/
def MoveShape : Prop :=
  ∀ (pre : List (C.L × Op C.Q)) (x : C.L × Op C.Q) (rest : List (C.L × Op C.Q)),
    C.prog = pre ++ x :: rest →
    ((C.sel x.1).flatMap Select.qubits).Nodup ∧
    (∀ g ∈ C.sel x.1, ∀ i, (g.blk i).length = g.slot.length) ∧
    ∀ g ∈ C.sel x.1, ∀ a ∈ g.blocks, (∀ y ∈ rest, a ∈ y.2.supp → y.2 = .wait a) ∧
      ∀ y ∈ rest, ∀ g' ∈ C.sel y.1, a ∉ g'.qubits

/-- One picture at the fixed choices: a location, then the moves made after it. -/
def picWith (β : C.L → Bool) (F : C.L → PF) (ω : C.L → Bool) (s : PSt C.Q C.L)
    (x : C.L × Op C.Q) : PSt C.Q C.L :=
  (C.sel x.1).foldl (fun s g => g.move (c g) s) (step (β x.1) x.1 x.2 (F x.1) (ω x.1) s)

/-- At fixed choices the two pictures run separately. -/
theorem foldl_stepWith (F : C.L → Fault) (ω : C.L → Bool) (xs : List (C.L × Op C.Q))
    (st : PSt C.Q C.L × PSt C.Q C.L) :
    xs.foldl (C.stepWith c F ω) st =
      (xs.foldl (C.picWith c C.basis (fun l => (F l).1) ω) st.1,
        xs.foldl (C.picWith c (fun l => !C.basis l) (fun l => (F l).2) ω) st.2) := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons, ih, List.foldl_cons, List.foldl_cons]
    unfold stepWith
    rw [C.foldl_moveBoth_fst, C.foldl_moveBoth_snd]
    rfl

/-- **The moves of the choices made after one location keep the agreement**, through the renaming
without their pairs. -/
theorem fixRel_foldl_move (gs : List (Select C.Q C.L)) (hnd : (gs.flatMap Select.qubits).Nodup)
    (hlen : ∀ g ∈ gs, ∀ i, (g.blk i).length = g.slot.length) (ps : List (C.Q × C.Q))
    (d : C.Q → Prop) (hd : ∀ g ∈ gs, ∀ q ∈ g.qubits, ¬ d q) {s s' : PSt C.Q C.L}
    (h : FixRel (renSwaps (gs.flatMap (fun g => g.slot.zip (g.blk (c g))) ++ ps)) d s s') :
    FixRel (renSwaps ps) (fun q => (∃ g ∈ gs, q ∈ g.blocks) ∨ d q)
      (gs.foldl (fun s g => g.move (c g) s) s) s' := by
  induction gs generalizing d s with
  | nil => exact h.mono fun q hq => Or.inr hq
  | cons g gs ih =>
    rw [List.flatMap_cons, List.nodup_append] at hnd
    rw [List.flatMap_cons, List.append_assoc, renSwaps_append] at h
    have hg := fixRel_move g (c g) (hlen g List.mem_cons_self (c g))
      ((g.sublist_qubits (c g)).nodup hnd.1) _ d
      (fun a ha => hd g List.mem_cons_self a (List.mem_append_right _ (g.blk_subset_blocks _ ha)))
      h
    have hg' := hg.mono (d' := fun q => q ∈ g.blocks ∨ d q) fun q hq =>
      hq.imp_left (g.blk_subset_blocks _)
    have := ih hnd.2.1 (fun g' hg' => hlen g' (List.mem_cons_of_mem _ hg'))
      (fun q => q ∈ g.blocks ∨ d q) (fun g' hg' q hq hq' => by
        rcases hq' with hq' | hq'
        · exact hnd.2.2 q (List.mem_append_right _ hq') q
            (List.mem_flatMap.mpr ⟨g', hg', hq⟩) rfl
        · exact hd g' (List.mem_cons_of_mem _ hg') q hq hq') hg'
    rw [List.foldl_cons]
    refine this.mono fun q hq => ?_
    rcases hq with ⟨g', hg', hq⟩ | hq | hq
    · exact Or.inl ⟨g', List.mem_cons_of_mem _ hg', hq⟩
    · exact Or.inl ⟨g, List.mem_cons_self, hq⟩
    · exact Or.inr hq

/-- The dead qubits before a location are acted on only by waits, and belong to no choice made
after it. -/
theorem deadOf_cons (hC : C.MoveShape) {pre xs : List (C.L × Op C.Q)} {x : C.L × Op C.Q}
    (hsplit : C.prog = pre ++ x :: xs) {q : C.Q} (hq : C.deadOf pre q) :
    (q ∈ x.2.supp → x.2 = .wait q) ∧ ∀ g ∈ C.sel x.1, q ∉ g.qubits := by
  obtain ⟨y, hy, g, hg, hqg⟩ := hq
  obtain ⟨pre₀, rest₀, hy'⟩ := List.append_of_mem hy
  have hsplit' : C.prog = pre₀ ++ y :: (rest₀ ++ x :: xs) := by
    rw [hsplit, hy']
    simp
  obtain ⟨-, -, h3⟩ := hC pre₀ y (rest₀ ++ x :: xs) hsplit'
  obtain ⟨hw, hn⟩ := h3 g hg q hqg
  have hx : x ∈ rest₀ ++ x :: xs := by simp
  exact ⟨hw x hx, hn x hx⟩

/-- **The run at fixed choices agrees with the run of the circuit at those choices**, location by
location, in one picture. -/
theorem fixRel_foldl (hC : C.MoveShape) (β : C.L → Bool) (F : C.L → PF) (ω : C.L → Bool) :
    ∀ (xs pre : List (C.L × Op C.Q)), C.prog = pre ++ xs → ∀ s s' : PSt C.Q C.L,
      FixRel (renSwaps (C.movesOf c xs)) (C.deadOf pre) s s' →
        (xs.foldl (C.picWith c β F ω) s).r = (CSSTower.run β (C.fixAux c xs) F ω s').r := by
  intro xs
  induction xs with
  | nil => intro _ _ _ _ h; exact h.2
  | cons x xs ih =>
    intro pre hsplit s s' h
    rw [List.foldl_cons, fixAux, CSSTower.run_cons]
    obtain ⟨hnd, hlen, -⟩ := hC pre x xs hsplit
    have h1 := fixRel_step (L := C.L) (renSwaps (C.movesOf c (x :: xs))) (C.deadOf pre) (β x.1)
      x.1 x.2 (F x.1) (ω x.1) (fun q hqs hq => (C.deadOf_cons hC hsplit hq).1 hqs) h
    rw [movesOf_cons] at h1
    have h2 := C.fixRel_foldl_move c (C.sel x.1) hnd hlen (C.movesOf c xs) (C.deadOf pre)
      (fun g hg q hq hd => (C.deadOf_cons hC hsplit hd).2 g hg hq) h1
    refine ih (pre ++ [x]) (by rw [hsplit]; simp) _ _ (h2.mono fun q hq => ?_)
    rcases hq with ⟨g, hg, hq⟩ | ⟨y, hy, g, hg, hq⟩
    · exact ⟨x, by simp, g, hg, hq⟩
    · exact ⟨y, by simp [hy], g, hg, hq⟩

/-- **The record at fixed choices is the record of the circuit at those choices.** -/
theorem recordWith_eq_fix (hC : C.MoveShape) (F : C.L → Fault) (ω : C.L → Bool) :
    C.recordWith c F ω = (C.fix c).record F ω := by
  have h0 : FixRel (renSwaps (C.movesOf c C.prog)) (C.deadOf [])
      (0 : PSt C.Q C.L) (0 : PSt C.Q C.L) :=
    ⟨fun _ _ => rfl, rfl⟩
  have hX := C.fixRel_foldl c hC C.basis (fun l => (F l).1) ω C.prog [] rfl 0 0 h0
  have hZ := C.fixRel_foldl c hC (fun l => !C.basis l) (fun l => (F l).2) ω C.prog [] rfl 0 0 h0
  have e := C.foldl_stepWith c F ω C.prog (0, 0)
  funext l
  change (if C.basis l then (C.prog.foldl (C.stepWith c F ω) (0, 0)).2.r l
      else (C.prog.foldl (C.stepWith c F ω) (0, 0)).1.r l) =
    if C.basis l then
      (CSSTower.run (fun l => !C.basis l) (C.fixAux c C.prog) (fun l => (F l).2) ω 0).r l
    else (CSSTower.run C.basis (C.fixAux c C.prog) (fun l => (F l).1) ω 0).r l
  rw [e, ← hX, ← hZ]

end SelectCircuit

end CSSTower
