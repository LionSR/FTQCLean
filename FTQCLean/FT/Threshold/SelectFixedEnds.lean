/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.SelectFixedMoves

/-!
# The wires and ends of a circuit with selected attempts at fixed choices

At fixed choices `c` a circuit with selected attempts `D` (`CSSTower.SelectCircuit`) is the CSS
circuit `D^c = D.fix c` (`CSSTower.SelectCircuit.fix`). For the circuits of the simulation of
Aliferis, Gottesman and Preskill (arXiv:quant-ph/0504218, §8.3), whose choices are switched
(`CSSTower.SelectCircuit.IsSwitched`) and hold a qubit only between its uses
(`CSSTower.SelectCircuit.ChoiceGap`), this file compares the wires of `D^c` with the wiring of the
switches of `D` (`CSSTower.SelectCircuit.wiringS`), and reads the ends of the qubits of `D^c` from
those of `D`.

A wire of `D^c` follows a qubit of `D` along the moves (`CSSTower.SelectCircuit.trackUse`). It is
the wire of `D`, except that the wire of a qubit of the chosen attempt into its placeholder enters
the switch of its position instead: the chosen attempt is prepared directly in its slot. So:

* the links of `D` and of `D^c` correspond, each leaving the same location
  (`CSSTower.SelectCircuit.fixLink`);
* a link of `D^c` into a location that is not a placeholder enters it in the wiring of the switches
  (`CSSTower.SelectCircuit.consS_eq_of_cons_fixLink`);
* no link leaves a placeholder (`CSSTower.SelectCircuit.prod_ne_of_isPlaceholder`).

When the attempts are used before their choice (`CSSTower.SelectCircuit.AttemptsUsed`), every
qubit begins with a preparation or a fresh slot (`CSSTower.SelectCircuit.PrepInitOrSlot`), ends
with a measurement or a placeholder (`CSSTower.SelectCircuit.MeasFinalOrPlaceholder`), and is not
used after a measurement (`CSSTower.SelectCircuit.MeasLast`), the qubits of `D^c` begin with a
preparation and end with a measurement at every location that is not a placeholder
(`CSSTower.SelectCircuit.isPrepAt_fix_of_firstUse`,
`CSSTower.SelectCircuit.isMeasAt_fix_of_nextUse`), its
measurements are destructive (`CSSTower.SelectCircuit.isMeasDestructive_fix`), and its
placeholders are waits without links out (`CSSTower.SelectCircuit.idle_fix`). The moves of `D`
have the shape under which `D` runs as `D^c` (`CSSTower.SelectCircuit.moveShape`).

## Main definitions

* `CSSTower.SelectCircuit.fixLink`: the links of `D^c`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §2 (source lines 182,
315), §5, §8.3; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 14.2, 14.3.
-/

namespace CSSTower

open BitTower

/-! ### Lists -/

/-- An entry before a cut of a list with distinct labels has another label than an entry after
it. -/
theorem fst_ne_of_split {α β : Type*} {P A B : List (α × β)} (hP : (P.map Prod.fst).Nodup)
    (h : P = A ++ B) {a b : α × β} (ha : a ∈ A) (hb : b ∈ B) : a.1 ≠ b.1 := by
  rw [h, List.map_append, List.nodup_append] at hP
  exact hP.2.2 a.1 (List.mem_map_of_mem ha) b.1 (List.mem_map_of_mem hb)

theorem mem_of_mem_append_singleton {α : Type*} {A A₁ A₂ : List α} {y z : α}
    (h : A = A₁ ++ y :: A₂) (hz : z ∈ A₁ ++ [y]) : z ∈ A := by
  rw [h]
  rcases List.mem_append.mp hz with hz | hz
  · exact List.mem_append_left _ hz
  · rw [List.mem_singleton.mp hz]
    exact List.mem_append_right _ List.mem_cons_self

theorem mem_tail_of_eq_append_cons {α : Type*} {b y z : α} {B B₁ B₂ : List α}
    (h : b :: B = B₁ ++ y :: B₂) (hz : z ∈ B₂) : z ∈ B := by
  cases B₁ with
  | nil =>
    obtain ⟨-, rfl⟩ := List.cons.inj h
    exact hz
  | cons b' B₁ =>
    obtain ⟨-, rfl⟩ := List.cons.inj h
    exact List.mem_append_right _ (List.mem_cons_of_mem _ hz)

theorem Op.isMeas_map {Q₁ Q₂ : Type} (ι : Q₁ → Q₂) (hι : Function.Injective ι) (op : Op Q₁) :
    (op.map ι hι).isMeas = op.isMeas := by
  cases op <;> rfl

theorem Op.isPrep_map {Q₁ Q₂ : Type} (ι : Q₁ → Q₂) (hι : Function.Injective ι) (op : Op Q₁) :
    (op.map ι hι).isPrep = op.isPrep := by
  cases op <;> rfl

namespace SelectCircuit

variable {Out : Type} {C : SelectCircuit Out} (c : Choice C.Q C.L)

/-! ### The circuit at fixed choices location by location -/

/-- The location of a label in the circuit at fixed choices. -/
theorem exists_fix_split {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q}
    (hsplit : C.prog = pre ++ x :: rest) :
    ∃ pre', C.fixAux c C.prog = pre' ++ (x.1, x.2.map (renSwaps (C.movesOf c (x :: rest)))
      (Equiv.injective _)) :: C.fixAux c rest := by
  obtain ⟨pre', h1, -⟩ := C.exists_fixAux_append c pre (x :: rest)
  exact ⟨pre', by rw [hsplit, h1]; rfl⟩

theorem isMeasAt_fix (j : C.L) : (C.fix c).isMeasAt j = C.isMeasAt j := by
  obtain ⟨pre, x, rest, hsplit, rfl⟩ := exists_split (C := C) j
  obtain ⟨pre', h⟩ := exists_fix_split c hsplit
  rw [Circuit.isMeasAt_eq (C := C.fix c) h, Circuit.isMeasAt_eq hsplit]
  exact Op.isMeas_map _ _ x.2

theorem isPrepAt_fix (j : C.L) : (C.fix c).isPrepAt j = C.isPrepAt j := by
  obtain ⟨pre, x, rest, hsplit, rfl⟩ := exists_split (C := C) j
  obtain ⟨pre', h⟩ := exists_fix_split c hsplit
  unfold Circuit.isPrepAt
  simp only [Circuit.locProg_eq (C := C.fix c) h, Circuit.locProg_eq hsplit, List.any_cons,
    List.any_nil, Bool.or_false]
  exact Op.isPrep_map _ _ x.2

/-! ### Placeholders -/

/-- **A placeholder**: the next use, after a choice, of a qubit of one of its attempts. -/
theorem isPlaceholder_of_nextUse {x : C.L × Op C.Q} (hx : x ∈ C.prog) {g : Select C.Q C.L}
    (hg : g ∈ C.sel x.1) {i : Fin (g.N + 1)} {a : C.Q} (ha : a ∈ g.blk i) {j : C.L}
    (h : nextUse (skel C.prog) x.1 a = some j) : C.isPlaceholder j = true := by
  unfold isPlaceholder
  simp only [List.any_eq_true, decide_eq_true_eq]
  exact ⟨x, hx, g, hg, i, List.mem_finRange i, a, ha, h⟩

/-- A placeholder of a switched circuit is a wait on a qubit that is not used after it. -/
theorem exists_wait_of_isPlaceholder (hS : C.IsSwitched) {j : C.L}
    (hj : C.isPlaceholder j = true) :
    ∃ a, (j, Op.wait a) ∈ C.prog ∧ nextUse (skel C.prog) j a = none := by
  unfold isPlaceholder at hj
  simp only [List.any_eq_true, decide_eq_true_eq] at hj
  obtain ⟨x, hx, g, hg, i, -, a, ha, e⟩ := hj
  obtain ⟨j', h1, h2, h3⟩ := (hS x hx g hg).2.2.1 i a ha
  rw [h1, Option.some_inj] at e
  subst e
  exact ⟨a, h2, h3⟩

/-- **No link leaves a placeholder.** -/
theorem prod_ne_of_isPlaceholder (hS : C.IsSwitched) {j : C.L} (hj : C.isPlaceholder j = true)
    (k : C.Link) : k.val.1 ≠ j := by
  intro e
  obtain ⟨a, h1, h2⟩ := exists_wait_of_isPlaceholder hS hj
  obtain ⟨h3, h4⟩ := k.property
  rw [e, outs_eq_of_mem C.toCircuit.nodup_skel (Circuit.mem_skel h1), Op.hasSupp_toBit] at h3
  have h5 : k.val.2 = a := List.mem_singleton.mp h3
  rw [e, h5, h2] at h4
  simp only [Option.isSome_none, Bool.false_eq_true] at h4

/-! ### The life of a qubit of an attempt -/

/-- **The life of a qubit of an attempt after its choice**: it is not used until its placeholder,
a wait on it, and not used after. -/
theorem exists_attempt_split (hS : C.IsSwitched) {pre rest : List (C.L × Op C.Q)}
    {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest) {g : Select C.Q C.L}
    (hg : g ∈ C.sel x.1) {a : C.Q} (ha : a ∈ g.blocks) :
    ∃ p A B, rest = A ++ (p, Op.wait a) :: B ∧ nextUse (skel C.prog) x.1 a = some p ∧
      C.isPlaceholder p = true ∧ (∀ z ∈ A, a ∉ z.2.supp) ∧ (∀ z ∈ B, a ∉ z.2.supp) ∧
      nextUse (skel C.prog) p a = none := by
  have hx := mem_prog_of_split hsplit
  obtain ⟨i, -, hai⟩ := List.mem_flatMap.mp ha
  obtain ⟨p, h1, h2, h3⟩ := (hS x hx g hg).2.2.1 i a hai
  have h1' := h1
  rw [nextUse_skel_of_split C.nodup hsplit] at h1'
  obtain ⟨A, op, B, e, -, hA⟩ := exists_of_firstUse_skel h1'
  have hsplit' : C.prog = (pre ++ x :: A) ++ (p, op) :: B := by
    rw [hsplit, e, List.append_assoc, List.cons_append]
  have hop : op = Op.wait a := by
    have hm := Circuit.mem_locProg h2
    rw [Circuit.locProg_eq hsplit', List.mem_singleton, Prod.mk.injEq] at hm
    exact hm.2.symm
  subst hop
  refine ⟨p, A, B, e, h1, isPlaceholder_of_nextUse hx hg hai h1, hA, ?_, h3⟩
  have h4 := nextUse_skel_of_split C.nodup hsplit' a
  dsimp only at h4
  rw [h3] at h4
  exact firstUse_skel_eq_none_iff.mp h4.symm

/-- After its choice, a qubit of an attempt is acted on only by its placeholder. -/
theorem eq_wait_of_mem_blocks (hS : C.IsSwitched) {pre rest : List (C.L × Op C.Q)}
    {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest) {g : Select C.Q C.L}
    (hg : g ∈ C.sel x.1) {a : C.Q} (ha : a ∈ g.blocks) :
    ∀ y ∈ rest, a ∈ y.2.supp → y.2 = Op.wait a := by
  obtain ⟨p, A, B, e, -, -, hA, hB, -⟩ := exists_attempt_split hS hsplit hg ha
  intro y hy hay
  rw [e, List.mem_append, List.mem_cons] at hy
  rcases hy with hy | rfl | hy
  · exact absurd hay (hA y hy)
  · rfl
  · exact absurd hay (hB y hy)

/-- **A qubit of an attempt belongs to no later choice.** -/
theorem notMem_qubits_of_mem_blocks (hS : C.IsSwitched) (hG : C.ChoiceGap)
    {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest)
    {g : Select C.Q C.L} (hg : g ∈ C.sel x.1) {a : C.Q} (ha : a ∈ g.blocks) :
    ∀ y ∈ rest, ∀ g' ∈ C.sel y.1, a ∉ g'.qubits := by
  obtain ⟨p, A, B, e, -, -, hA, hB, -⟩ := exists_attempt_split hS hsplit hg ha
  intro y hy g' hg' hag'
  rw [e, List.mem_append] at hy
  rcases hy with hy | hy
  · obtain ⟨A₁, A₂, hA'⟩ := List.append_of_mem hy
    refine (hG pre x rest hsplit).2 g hg a (List.mem_append_right _ ha) A₁ y
      (A₂ ++ (p, Op.wait a) :: B) ?_ (fun z hz => hA z (mem_of_mem_append_singleton hA' hz))
      g' hg' hag'
    rw [e, hA', List.append_assoc, List.cons_append]
  · obtain ⟨B₁, B₂, hB'⟩ := List.append_of_mem hy
    have hsplit' : C.prog = (pre ++ x :: (A ++ B₁)) ++ y :: B₂ := by
      rw [hsplit, e, hB']
      simp only [List.append_assoc, List.cons_append]
    have hs := isSome_nextUse_of_mem_qubits hS (mem_prog_of_split hsplit') hg' hag'
    rw [nextUse_skel_of_split C.nodup hsplit', firstUse_skel_eq_none_iff.mpr
      fun z hz => hB z (mem_tail_of_eq_append_cons hB' hz)] at hs
    simp only [Option.isSome_none, Bool.false_eq_true] at hs

/-- **A qubit of an attempt belongs to no earlier attempt.** -/
theorem notMem_blocks_of_mem_blocks (hS : C.IsSwitched) (hG : C.ChoiceGap)
    {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest)
    {g : Select C.Q C.L} (hg : g ∈ C.sel x.1) {a : C.Q} (ha : a ∈ g.blocks) :
    ∀ y ∈ pre, ∀ g' ∈ C.sel y.1, a ∉ g'.blocks := by
  intro y hy g' hg' hag'
  obtain ⟨P₁, P₂, e⟩ := List.append_of_mem hy
  have hsplit' : C.prog = P₁ ++ y :: (P₂ ++ x :: rest) := by
    rw [hsplit, e, List.append_assoc, List.cons_append]
  exact notMem_qubits_of_mem_blocks hS hG hsplit' hg' hag' x
    (List.mem_append_right _ List.mem_cons_self) g hg (List.mem_append_right _ ha)

/-- **The shape of the moves**: the choices of a switched circuit holding qubits only between
their uses are made as `CSSTower.SelectCircuit.recordWith_eq_fix` needs. -/
theorem moveShape (hS : C.IsSwitched) (hG : C.ChoiceGap) : C.MoveShape := by
  intro pre x rest hsplit
  have hx := mem_prog_of_split hsplit
  exact ⟨List.nodup_flatMap.mpr ⟨fun g hg => nodup_qubits hS hx hg, (hG pre x rest hsplit).1⟩,
    fun g hg => (hS x hx g hg).1, fun g hg a ha =>
      ⟨eq_wait_of_mem_blocks hS hsplit hg ha, notMem_qubits_of_mem_blocks hS hG hsplit hg ha⟩⟩

/-- **Where a qubit of an attempt is routed**: into the next use, after its choice, of the slot
qubit at its position, and nowhere else. -/
theorem mem_routedIn_iff (hS : C.IsSwitched) (hG : C.ChoiceGap) {pre rest : List (C.L × Op C.Q)}
    {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest) {g : Select C.Q C.L}
    (hg : g ∈ C.sel x.1) {i : Fin (g.N + 1)} {s a : C.Q} (hsa : (s, a) ∈ g.slot.zip (g.blk i))
    (l : C.L) : a ∈ C.routedIn l ↔ nextUse (skel C.prog) x.1 s = some l := by
  have hx := mem_prog_of_split hsplit
  have ha : a ∈ g.blocks := Select.blk_subset_blocks g i (List.of_mem_zip hsa).2
  constructor
  · intro h
    unfold routedIn at h
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
    obtain ⟨x', hx', g', hg', i', -, ⟨s', a'⟩, ⟨hp, hnu⟩, hpa⟩ := h
    dsimp only at hpa hnu
    subst hpa
    have ha' : a' ∈ g'.blocks := Select.blk_subset_blocks g' i' (List.of_mem_zip hp).2
    rw [hsplit, List.mem_append, List.mem_cons] at hx'
    rcases hx' with hx' | rfl | hx'
    · exact absurd ha' (notMem_blocks_of_mem_blocks hS hG hsplit hg ha x' hx' g' hg')
    · obtain rfl := eq_of_mem_qubits hG hsplit hg' hg (List.mem_append_right _ ha')
        (List.mem_append_right _ ha)
      have hb : g'.blocks.Nodup := (List.nodup_append.mp (nodup_qubits hS hx hg')).2.1
      obtain rfl : i' = i := eq_of_pairwise_disjoint (List.nodup_flatMap.mp hb).2
        (List.mem_finRange _) (List.mem_finRange _) (List.of_mem_zip hp).2 (List.of_mem_zip hsa).2
      obtain rfl := eq_of_mem_zip_of_nodup ((List.nodup_flatMap.mp hb).1 i' (List.mem_finRange _))
        hp hsa
      exact hnu
    · exact absurd (List.mem_append_right _ ha')
        (notMem_qubits_of_mem_blocks hS hG hsplit hg ha x' hx' g' hg')
  · intro h
    unfold routedIn
    simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq]
    exact ⟨x, hx, g, hg, i, List.mem_finRange i, (s, a), ⟨hsa, h⟩, rfl⟩

/-! ### The skeleton of the switches after a location -/

theorem mem_suppS_iff {z : C.L × Op C.Q} {q : C.Q} :
    q ∈ C.suppS z ↔ C.isPlaceholder z.1 = false ∧ (q ∈ z.2.supp ∨ q ∈ C.routedIn z.1) := by
  unfold suppS
  cases C.isPlaceholder z.1
  · simp only [Bool.false_eq_true, ↓reduceIte, List.mem_append, true_and]
  · simp only [↓reduceIte, List.not_mem_nil, Bool.true_eq_false, false_and]

/-- The next use of a qubit after a location in the skeleton of the switches. -/
theorem nextUse_skelS_of_split {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q}
    (hsplit : C.prog = pre ++ x :: rest) (q : C.Q) :
    nextUse C.skelS x.1 q = firstUse (rest.map fun z => (z.1, C.suppS z)) q := by
  have hx : x.1 ∉ (pre.map fun z => (z.1, C.suppS z)).map Prod.fst := by
    rw [List.map_map]
    exact (fst_notMem_of_split C.nodup hsplit).1
  unfold skelS
  rw [hsplit, List.map_append, List.map_cons]
  exact nextUse_append _ hx q

theorem firstUse_suppS_append_of {A : List (C.L × Op C.Q)} {q : C.Q}
    (hA : ∀ z ∈ A, q ∉ C.suppS z) (B : List (C.L × Op C.Q)) :
    firstUse ((A ++ B).map fun z => (z.1, C.suppS z)) q =
      firstUse (B.map fun z => (z.1, C.suppS z)) q := by
  rw [List.map_append, firstUse_append, firstUse_eq_none_iff.mpr ?_, Option.none_or]
  intro z hz
  obtain ⟨z', hz', rfl⟩ := List.mem_map.mp hz
  exact hA z' hz'

theorem firstUse_suppS_append_cons {A B : List (C.L × Op C.Q)} {q : C.Q} {w : C.L × Op C.Q}
    (hA : ∀ z ∈ A, q ∉ C.suppS z) (hw : q ∈ C.suppS w) :
    firstUse ((A ++ w :: B).map fun z => (z.1, C.suppS z)) q = some w.1 := by
  rw [firstUse_suppS_append_of hA, List.map_cons, firstUse_cons]
  simp only [supp_list, hw, ↓reduceIte]

/-- **The wire of the chosen attempt in the skeleton of the switches**: after its choice, a qubit
of an attempt is next used by the switch of its position, when that is not a placeholder. -/
theorem firstUse_suppS_of_mem_zip (hS : C.IsSwitched) (hG : C.ChoiceGap)
    {pre post : List (C.L × Op C.Q)} {y : C.L × Op C.Q} (hsplit : C.prog = pre ++ y :: post)
    {g : Select C.Q C.L} (hg : g ∈ C.sel y.1) {i : Fin (g.N + 1)} {s a : C.Q}
    (hsa : (s, a) ∈ g.slot.zip (g.blk i)) {j : C.L} (hs : nextUse (skel C.prog) y.1 s = some j)
    (hj : C.isPlaceholder j = false) :
    firstUse (post.map fun z => (z.1, C.suppS z)) a = some j := by
  have ha : a ∈ g.blocks := Select.blk_subset_blocks g i (List.of_mem_zip hsa).2
  have hs' := hs
  rw [nextUse_skel_of_split C.nodup hsplit] at hs'
  obtain ⟨A, op, B, e, -, -⟩ := exists_of_firstUse_skel hs'
  have hsplit' : C.prog = (pre ++ y :: A) ++ (j, op) :: B := by
    rw [hsplit, e, List.append_assoc, List.cons_append]
  obtain ⟨p, A', B', e', -, hp, hA', hB', -⟩ := exists_attempt_split hS hsplit hg ha
  rw [e]
  refine firstUse_suppS_append_cons (fun z hz => ?_)
    (mem_suppS_iff.mpr ⟨hj, Or.inr ((mem_routedIn_iff hS hG hsplit hg hsa j).mpr hs)⟩)
  rw [mem_suppS_iff]
  rintro ⟨hz1, hz2 | hz2⟩
  · have hzp : z ∈ post := by
      rw [e]
      exact List.mem_append_left _ hz
    rw [e', List.mem_append, List.mem_cons] at hzp
    rcases hzp with h | rfl | h
    · exact hA' z h hz2
    · exact Bool.false_ne_true (hz1.symm.trans hp)
    · exact hB' z h hz2
  · rw [mem_routedIn_iff hS hG hsplit hg hsa, hs, Option.some_inj] at hz2
    exact fst_ne_of_split C.nodup hsplit' (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
      List.mem_cons_self hz2.symm

/-- **A qubit held by no choice until its next use is not routed before it.** -/
theorem notMem_routedIn_of_gap (hS : C.IsSwitched)
    {pre A B : List (C.L × Op C.Q)} {x w : C.L × Op C.Q}
    (hsplit : C.prog = pre ++ x :: (A ++ w :: B)) {q : C.Q} (hqx : q ∈ x.2.supp)
    (hlink : (nextUse (skel C.prog) x.1 q).isSome) (hc : ∀ g ∈ C.sel x.1, q ∉ g.qubits)
    (hA : ∀ z ∈ A, q ∉ z.2.supp)
    (hgap : ∀ (A₁ : List (C.L × Op C.Q)) (y : C.L × Op C.Q) (A₂ : List (C.L × Op C.Q)),
      A ++ w :: B = A₁ ++ y :: A₂ → (∀ z ∈ A₁ ++ [y], q ∉ z.2.supp) →
        ∀ g ∈ C.sel y.1, q ∉ g.qubits) :
    ∀ z ∈ A, q ∉ C.routedIn z.1 := by
  intro z hz hr
  unfold routedIn at hr
  simp only [List.mem_flatMap, List.mem_map, List.mem_filter, decide_eq_true_eq] at hr
  obtain ⟨x', hx', g', hg', i', -, ⟨s', a'⟩, ⟨hp, hnu⟩, hpa⟩ := hr
  dsimp only at hpa hnu
  subst hpa
  have hqb : a' ∈ g'.blocks := Select.blk_subset_blocks g' i' (List.of_mem_zip hp).2
  rw [hsplit, List.mem_append, List.mem_cons] at hx'
  rcases hx' with hx' | rfl | hx'
  · obtain ⟨P₁, P₂, e₁⟩ := List.append_of_mem hx'
    have hs₁ : C.prog = P₁ ++ x' :: (P₂ ++ x :: (A ++ w :: B)) := by
      rw [hsplit, e₁, List.append_assoc, List.cons_append]
    obtain ⟨p, A', B', e', -, -, hA', hB', hp0⟩ := exists_attempt_split hS hs₁ hg' hqb
    have hxm : x ∈ P₂ ++ x :: (A ++ w :: B) := List.mem_append_right _ List.mem_cons_self
    rw [e', List.mem_append, List.mem_cons] at hxm
    rcases hxm with h | rfl | h
    · exact hA' _ h hqx
    · simp only [hp0, Option.isSome_none, Bool.false_eq_true] at hlink
    · exact hB' _ h hqx
  · exact hc g' hg' (List.mem_append_right _ hqb)
  · rw [List.mem_append] at hx'
    rcases hx' with hx' | hx'
    · obtain ⟨A₁, A₂, e₁⟩ := List.append_of_mem hx'
      exact hgap A₁ x' (A₂ ++ w :: B) (by rw [e₁, List.append_assoc, List.cons_append])
        (fun z hz => hA z (mem_of_mem_append_singleton e₁ hz)) g' hg' (List.mem_append_right _ hqb)
    · obtain ⟨B₁, B₂, e₁⟩ := List.append_of_mem hx'
      have hs₁ : C.prog = (pre ++ x :: (A ++ B₁)) ++ x' :: B₂ := by
        rw [hsplit, e₁]
        simp only [List.append_assoc, List.cons_append]
      rw [nextUse_skel_of_split C.nodup hs₁] at hnu
      have hl := mem_of_firstUse hnu
      rw [map_fst_skel] at hl
      obtain ⟨u, hu, hue⟩ := List.mem_map.mp hl
      have hsplit' : C.prog = (pre ++ x :: A) ++ (w :: B) := by
        rw [hsplit, List.append_assoc, List.cons_append]
      exact fst_ne_of_split C.nodup hsplit' (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
        (by rw [e₁]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hu)) hue.symm

/-- **The next use at fixed choices in the skeleton of the switches**: a qubit of a location that
has a next use, followed along the moves to a location that is not a placeholder, is next used
there in the skeleton of the switches. -/
theorem firstUse_suppS_of_trackUse (hS : C.IsSwitched) (hG : C.ChoiceGap)
    {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest)
    {q : C.Q} (hqx : q ∈ x.2.supp) (hlink : (nextUse (skel C.prog) x.1 q).isSome) {j : C.L}
    (hj : C.isPlaceholder j = false)
    (ht : C.trackUse c rest (renSwaps (C.movesAt c x) q) = some j) :
    firstUse (rest.map fun z => (z.1, C.suppS z)) q = some j := by
  have hxp := mem_prog_of_split hsplit
  by_cases hc : ∃ g ∈ C.sel x.1, q ∈ g.qubits
  · obtain ⟨g, hg, hq⟩ := hc
    have hm := renSwaps_movesAt_mem c hS hG hsplit hg hq
    rw [trackUse_of_mem_qubits c hG hsplit hg hm.1] at ht
    rcases hm.2 with ⟨-, hsa⟩ | hsa | ⟨⟨i, -, hqi⟩, he⟩
    · exact absurd (hj.symm.trans (isPlaceholder_of_nextUse hxp hg (List.of_mem_zip hsa).2 ht))
        Bool.false_ne_true
    · exact firstUse_suppS_of_mem_zip hS hG hsplit hg hsa ht hj
    · rw [he] at ht
      exact absurd (hj.symm.trans (isPlaceholder_of_nextUse hxp hg hqi ht)) Bool.false_ne_true
  · push Not at hc
    rw [renSwaps_movesAt_of_notMem c hc] at ht
    rcases gap_or_choice (C := C) rest q with hgap | ⟨mid, y, post, e, h1, h2, g, hg, hq⟩
    · rw [trackUse_eq_firstUse_of_gap c hgap] at ht
      obtain ⟨A, op, B, e, hqop, hA⟩ := exists_of_firstUse_skel ht
      rw [e] at hgap hsplit ⊢
      exact firstUse_suppS_append_cons (fun z hz => by
          rw [mem_suppS_iff]
          rintro ⟨-, hz2 | hz2⟩
          · exact hA z hz hz2
          · exact notMem_routedIn_of_gap hS hsplit hqx hlink hc hA hgap z hz hz2)
        (mem_suppS_iff.mpr ⟨hj, Or.inl hqop⟩)
    · have hsy : C.prog = (pre ++ x :: mid) ++ y :: post := by
        rw [hsplit, e, List.append_assoc, List.cons_append]
      have hy := mem_prog_of_split hsy
      have hm := renSwaps_movesAt_mem c hS hG hsy hg hq
      rw [e, trackUse_append_of_gap c (fun z hz => h1 z (List.mem_append_left _ hz)) h2,
        C.trackUse_cons_of_notMem c (h1 y (List.mem_append_right _ (List.mem_singleton_self y))),
        trackUse_of_mem_qubits c hG hsy hg hm.1] at ht
      rcases hm.2 with ⟨-, hsa⟩ | hsa | ⟨⟨i, -, hqi⟩, he⟩
      · exact absurd (hj.symm.trans (isPlaceholder_of_nextUse hy hg (List.of_mem_zip hsa).2 ht))
          Bool.false_ne_true
      · have hj' : j ∈ post.map Prod.fst := by
          rw [nextUse_skel_of_split C.nodup hsy] at ht
          have := mem_of_firstUse ht
          rwa [map_fst_skel] at this
        obtain ⟨u, hu, hue⟩ := List.mem_map.mp hj'
        have hsy' : C.prog = (pre ++ x :: (mid ++ [y])) ++ post := by
          rw [hsy]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        rw [e, List.append_cons, firstUse_suppS_append_of (fun z hz => ?_)]
        · exact firstUse_suppS_of_mem_zip hS hG hsy hg hsa ht hj
        rw [mem_suppS_iff]
        rintro ⟨-, hz2 | hz2⟩
        · exact h1 z hz hz2
        · rw [mem_routedIn_iff hS hG hsy hg hsa, ht, Option.some_inj] at hz2
          exact fst_ne_of_split C.nodup hsy' (List.mem_append_right _ (List.mem_cons_of_mem _ hz))
            hu (hue.trans hz2).symm
      · rw [he] at ht
        exact absurd (hj.symm.trans (isPlaceholder_of_nextUse hy hg hqi ht)) Bool.false_ne_true

/-! ### The links at fixed choices -/

/-- **The links of the circuit at fixed choices**: a link of `C` leaving a location becomes the
link of its renamed qubit leaving the same location. -/
def fixLink (hS : C.IsSwitched) (hG : C.ChoiceGap) :
    C.Link ≃ (C.fix c).Link :=
  Equiv.subtypeEquiv (Equiv.prodShear (Equiv.refl C.L) (C.renAt c)) fun p =>
    isLink_fix_iff c hS hG p.1 p.2

theorem fixLink_val (hS : C.IsSwitched) (hG : C.ChoiceGap) (k : C.Link) :
    (fixLink c hS hG k).val = (k.val.1, C.renAt c k.val.1 k.val.2) :=
  rfl

/-- **The location a link enters at fixed choices**: where its qubit, moved by the moves after
the location it leaves, is next used when followed along the later moves. -/
theorem trackUse_fixLink (hS : C.IsSwitched) (hG : C.ChoiceGap) (k : C.Link)
    {pre rest : List (C.L × Op C.Q)} {x : C.L × Op C.Q} (hsplit : C.prog = pre ++ x :: rest)
    (hx : x.1 = k.val.1) :
    C.trackUse c rest (renSwaps (C.movesAt c x) k.val.2) = some (fixLink c hS hG k).cons := by
  have h : nextUse (skel (C.fixAux c C.prog)) (fixLink c hS hG k).val.1
      (fixLink c hS hG k).val.2 = some (fixLink c hS hG k).cons :=
    (fixLink c hS hG k).nextUse_eq
  rw [fixLink_val] at h
  rw [← C.nextUse_fix c hsplit, ← renAt_of_split c hsplit, hx]
  exact h


/-- **The wire of a link at fixed choices in the wiring of the switches**: when it enters a
location that is not a placeholder, a link of the circuit at fixed choices enters it in the wiring
of the switches. -/
theorem consS_eq_of_cons_fixLink (hS : C.IsSwitched) (hG : C.ChoiceGap) (k : C.Link) {j : C.L}
    (hj : C.isPlaceholder j = false) (hk : (fixLink c hS hG k).cons = j) : C.consS k = j := by
  obtain ⟨pre, x, rest, hsplit, hx⟩ := exists_split (C := C) k.val.1
  have ht := trackUse_fixLink c hS hG k hsplit hx
  rw [hk] at ht
  have hqx : k.val.2 ∈ x.2.supp := by
    have h := k.property.1
    rw [← hx, outs_skel_of_split C.nodup hsplit] at h
    exact h
  have hlink : (nextUse (skel C.prog) x.1 k.val.2).isSome := by
    rw [hx]
    exact k.property.2
  have h := firstUse_suppS_of_trackUse c hS hG hsplit hqx hlink hj ht
  rw [← nextUse_skelS_of_split hsplit, hx] at h
  unfold consS
  rw [h]
  rfl

/-- The form of `CSSTower.SelectCircuit.consS_eq_of_cons_fixLink` read on the links of the
circuit at fixed choices. -/
theorem consS_symm_fixLink (hS : C.IsSwitched) (hG : C.ChoiceGap) {j : C.L}
    (hj : C.isPlaceholder j = false) (k : (C.fix c).Link)
    (hk : k.cons = j) : C.consS ((fixLink c hS hG).symm k) = j :=
  consS_eq_of_cons_fixLink c hS hG _ hj (by rw [Equiv.apply_symm_apply]; exact hk)

/-! ### The ends of the qubits at fixed choices -/

/-- **The qubits at fixed choices begin with a preparation** at every location that is not a
placeholder (the condition `CSSTower.Circuit.PrepInitAt` there). -/
theorem isPrepAt_fix_of_firstUse (hS : C.IsSwitched) (hG : C.ChoiceGap) (hU : C.AttemptsUsed)
    (hPI : C.PrepInitOrSlot) {j : C.L} (hj : C.isPlaceholder j = false) :
    ∀ q, firstUse (skel (C.fix c).prog) q = some j → (C.fix c).isPrepAt j = true := by
  intro q' hq'
  rw [isPrepAt_fix]
  obtain ⟨q, rfl⟩ := (renSwaps (C.movesOf c C.prog)).surjective q'
  change firstUse (skel (C.fixAux c C.prog)) (renSwaps (C.movesOf c C.prog) q) = some j at hq'
  rw [C.firstUse_fix c q] at hq'
  rcases gap_or_choice (C := C) C.prog q with hgap | ⟨mid, y, post, e, h1, h2, g, hg, hq⟩
  · rw [trackUse_eq_firstUse_of_gap c hgap] at hq'
    rcases hPI q j hq' with h | ⟨pre, x, rest, hs, ⟨g, hg, hqs⟩, hfresh⟩
    · exact h
    · exact absurd (List.mem_append_left _ hqs) (hgap pre x rest hs hfresh g hg)
  · have hm := renSwaps_movesAt_mem c hS hG e hg hq
    have hy := mem_prog_of_split e
    rw [e, trackUse_append_of_gap c (fun z hz => h1 z (List.mem_append_left _ hz)) h2,
      C.trackUse_cons_of_notMem c (h1 y (List.mem_append_right _ (List.mem_singleton_self y))),
      trackUse_of_mem_qubits c hG e hg hm.1] at hq'
    rcases hm.2 with ⟨-, hsa⟩ | hsa | ⟨⟨i, -, hqi⟩, he⟩
    · exact absurd (hj.symm.trans (isPlaceholder_of_nextUse hy hg (List.of_mem_zip hsa).2 hq'))
        Bool.false_ne_true
    · obtain ⟨z, hz, hqz⟩ :=
        hU mid y post e g hg q (Select.blk_subset_blocks g _ (List.of_mem_zip hsa).2)
      exact absurd hqz (h1 z hz)
    · rw [he] at hq'
      exact absurd (hj.symm.trans (isPlaceholder_of_nextUse hy hg hqi hq')) Bool.false_ne_true

/-- **The qubits at fixed choices end with a measurement** at every location that is not a
placeholder (the condition `CSSTower.Circuit.MeasFinalAt` there). -/
theorem isMeasAt_fix_of_nextUse (hS : C.IsSwitched) (hG : C.ChoiceGap)
    (hMF : C.MeasFinalOrPlaceholder) {j : C.L} (hj : C.isPlaceholder j = false) :
    ∀ q, q ∈ outs (skel (C.fix c).prog) j → nextUse (skel (C.fix c).prog) j q = none →
      (C.fix c).isMeasAt j = true := by
  intro q' hq' hnu
  rw [isMeasAt_fix]
  change q' ∈ outs (skel (C.fixAux c C.prog)) j at hq'
  obtain ⟨pre, x, rest, hsplit, rfl⟩ := exists_split (C := C) j
  rw [C.outs_fix c hsplit] at hq'
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hq'
  change nextUse (skel (C.fixAux c C.prog)) x.1 (renSwaps (C.movesOf c (x :: rest)) q) = none
    at hnu
  rw [C.nextUse_fix c hsplit] at hnu
  have h2 : nextUse (skel C.prog) x.1 q = none := by
    cases h : nextUse (skel C.prog) x.1 q with
    | none => rfl
    | some _ =>
      have h3 := (isSome_trackUse_iff c hS hG hsplit q).mpr (by rw [h]; rfl)
      simp only [hnu, Option.isSome_none, Bool.false_eq_true] at h3
  have hout : q ∈ outs (skel C.prog) x.1 := by
    rw [outs_skel_of_split C.nodup hsplit]
    exact hq
  rcases hMF x.1 q hout h2 with h | h
  · exact h
  · exact absurd (hj.symm.trans h) Bool.false_ne_true

/-- **The measurements at fixed choices are destructive**: no link leaves them, since no qubit is
used after a measurement. -/
theorem isMeasDestructive_fix (hS : C.IsSwitched) (hG : C.ChoiceGap) (hML : C.MeasLast) :
    (C.fix c).IsMeasDestructive := by
  intro k hk
  obtain ⟨k₀, rfl⟩ := (fixLink c hS hG).surjective k
  have hk' : C.isMeasAt k₀.val.1 = true := (isMeasAt_fix c _).symm.trans hk
  have h := k₀.property.2
  rw [hML k₀.val.1 k₀.val.2 hk' k₀.property.1] at h
  simp only [Option.isSome_none, Bool.false_eq_true] at h

/-- **The placeholders at fixed choices are idle**: they measure nothing and no link leaves
them. -/
theorem idle_fix (hS : C.IsSwitched) (hG : C.ChoiceGap) {j : C.L}
    (hj : C.isPlaceholder j = true) :
    (C.fix c).isMeasAt j = false ∧ ∀ k : (C.fix c).Link, k.val.1 ≠ j := by
  refine ⟨?_, fun k => ?_⟩
  · rw [isMeasAt_fix]
    obtain ⟨a, h1, -⟩ := exists_wait_of_isPlaceholder hS hj
    obtain ⟨pre, rest, h⟩ := List.append_of_mem h1
    rw [Circuit.isMeasAt_eq h]
    rfl
  · obtain ⟨k₀, rfl⟩ := (fixLink c hS hG).surjective k
    exact prod_ne_of_isPlaceholder hS hj k₀

end SelectCircuit

end CSSTower
