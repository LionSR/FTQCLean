/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Compiled.PieceChecks
import FTQCLean.FT.Threshold.AGP.Compiled.TrackLive

/-!
# The gadgets of `FT(C)` on the words of the data blocks

In one picture of the run of `FT(C)` (`AGP.Compile.ft`, every EC gadget coupling its `|0̄⟩`
ancilla first) with no faults and a tape, each gadget acts on the words of the data blocks of
the qubits of its location (`AGP.Compile.blockWord`) as follows, whatever the bits of its
ancillas before it:

* **the EC gadget of a link** adds the word of its tape to its data block, and its syndrome
  measurement read in the picture records the word of the data block plus the word of its tape
  (`AGP.Compile.ec_words`);
* **the gadget of a preparation** puts the word of its tape on its data block
  (`AGP.Compile.prep_words`);
* **the gadget of a `CNOT`** adds the word of one block to the other, as the `CNOT` does in the
  picture (`AGP.Compile.cnot_words`);
* **the gadget of a measurement** records the word of its block in the picture that sees its
  basis (`AGP.Compile.meas_words`);
* **the gadget of a wait** keeps its block (`AGP.Compile.wait_words`);

and no gadget changes the data blocks of other qubits (`AGP.Compile.gadProg_blockWord`,
`AGP.Compile.ecProg_blockWord`). These are the statements of
`FTQCLean.FT.Threshold.AGP.Compiled.PieceChecks` read in `FT(C)` through `AGP.run_piece`.

## Main definitions

* `AGP.Compile.pBasis`: the bases of a picture at the sites of `FT(C)`.
* `AGP.Compile.ecLab`, `AGP.Compile.gadLab`: the sites of the local locations of a gadget.

## Main statements

* `AGP.run_piece_wd`, `AGP.run_piece_rec`: the words of a placed list of locations.
* `AGP.Compile.ec_words`, `AGP.Compile.prep_words`, `AGP.Compile.cnot_words`,
  `AGP.Compile.meas_words`, `AGP.Compile.wait_words`: the gadgets on words.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§6.2, 7.2.2, 8.1,
Figs. 7, 12; D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.1, Definition 10.6.
-/

namespace AGP

open FrameCircuit

/-! ### Words of a placed list of locations -/

section Piece

variable {X L' : Type} [DecidableEq X] [DecidableEq L'] (m : ℕ) [NeZero m] (os : List Op)
  (hok : ∀ o ∈ os, o.IsCSSOn m) (u : ℕ → Bool) (hum : ∀ q, u q = true → q < m)
  (hU : ∀ o ∈ os, ∀ q ∈ o.qubits, u q = true) {ι : ℕ → X} (hι : Set.InjOn ι {q | u q = true})
  {lab : ℕ → L'} (hlab : Set.InjOn lab {a | a < os.length}) (p : Pic) {β : L' → Bool}
  (hβ : ∀ a < os.length, β (lab a) = p.basis (os.getD a (.restG 0)).basis) (ω : L' → Bool)
  (s : CSSTower.PSt X L')

include hok hum hU hι hlab hβ

/-- **The words of a placed list of locations**: the bits of the run on seven qubits from `b` are
the word from `b` of the frame run from the bits of the state on the qubits of `u`. -/
theorem run_piece_wd {b : ℕ} (hb : ∀ i < 7, u (b + i) = true) :
    (fun i : Fin 7 => (CSSTower.run β ((List.range os.length).map fun a =>
        (lab a, (os.getD a (.restG 0)).place ι)) 0 ω s).v (ι (b + i))) =
      wd (pieceRun os p (fun a => ω (lab a)) (ofBits (fun q => u q && s.v (ι q)) m)) b := by
  funext i
  refine (run_piece m os hok (U := {q | u q = true}) hum hU hι hlab p hβ ω
    (x := ofBits (fun q => u q && s.v (ι q)) m) (fun q hq => ?_)).1 (b + i) (hb i i.isLt)
  have hq' : u q = true := hq
  rw [testBit_ofBits, hq', decide_eq_true (hum q hq')]
  rfl

/-- **The records of a placed list of locations**: when no location acts on a qubit after
measuring it, seven measurements from the number `a₀` read in the picture, of the qubits from
`b`, record the word from `b` of the frame run. -/
theorem run_piece_rec (hlast : IsMeasuredLast os) {a₀ b : ℕ} (ha : a₀ + 7 ≤ os.length)
    (hm : ∀ i < 7, (os.getD (a₀ + i) (.restG 0)).measuredIn p = some (b + i)) :
    (fun i : Fin 7 => (CSSTower.run β ((List.range os.length).map fun a =>
        (lab a, (os.getD a (.restG 0)).place ι)) 0 ω s).r (lab (a₀ + i))) =
      wd (pieceRun os p (fun a => ω (lab a)) (ofBits (fun q => u q && s.v (ι q)) m)) b := by
  funext i
  refine (run_piece m os hok (U := {q | u q = true}) hum hU hι hlab p hβ ω
    (x := ofBits (fun q => u q && s.v (ι q)) m) (fun q hq => ?_)).2 hlast (a₀ + i) (by omega)
    (b + i) (hm i i.isLt)
  have hq' : u q = true := hq
  rw [testBit_ofBits, hq', decide_eq_true (hum q hq')]
  rfl

end Piece

namespace Compile

open CSSTower (PSt)

/-- The qubit `7 t + i` of local blocks is the position `i` of the block `t`. -/
theorem at7_add {X : Type} (B : ℕ → X) (t : ℕ) (i : Fin 7) : at7 B (7 * t + i) = (B t, i) := by
  simp only [at7, Prod.mk.injEq]
  refine ⟨congrArg B (by omega), Fin.ext ?_⟩
  simp only [Fin.val_ofNat]
  omega

/-- The bits of the local block `t` of a state with all bits of `u` from `7 t` are its bits. -/
theorem ofBits_and_apply (u : ℕ → Bool) (g : ℕ → Bool) {t : ℕ}
    (hu : ∀ i < 7, u (7 * t + i) = true) :
    (fun i : Fin 7 => u (7 * t + i) && g (7 * t + i)) = fun i : Fin 7 => g (7 * t + i) := by
  funext i
  rw [hu i i.isLt, Bool.true_and]

/-- The word of a data block, as a function. -/
theorem blockWord_eq {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × CSSTower.Op Q)}
    {L' : Type} (s : PSt (CSSTower.FQ P) L') (q : Q) :
    blockWord P s q = fun i => s.v (Sum.inl q, i) :=
  rfl

variable {Out : Type} (C : CSSTower.Circuit Out)

/-- **The bases of the picture `p`** at the sites of `FT(C)`. -/
def pBasis (p : Pic) (s : Site C.prog) : Bool :=
  p.basis (siteOp C.prog C.basis (fun _ => true) s).basis

/-! ### The EC gadget of a link -/

/-- The site of the local location `a` of the EC gadget of `k`. -/
def ecLab (k : CSSTower.Lnk C.prog) (a : ℕ) : Site C.prog :=
  DagExRec.Site.ec k (Fin.ofNat 142 a)

/-- The local qubits of the EC gadget: its data block and its four ancilla blocks. -/
def ecU (n : ℕ) : Bool :=
  decide (n < 7) || (decide (14 ≤ n) && decide (n < 42))

/-- The blocks of the EC gadget are distinct. -/
theorem injOn_ecBlk {Q L Lk : Type} (q : Q) (k : Lk) :
    Set.InjOn (ecBlk (L := L) q k) {c | c = 0 ∨ (2 ≤ c ∧ c < 6)} := by
  intro c hc c' hc' h
  simp only [Set.mem_ofPred_eq] at hc hc'
  rcases hc with rfl | ⟨h1, h2⟩ <;> rcases hc' with rfl | ⟨h1', h2'⟩
  · rfl
  · interval_cases c' <;> simp [ecBlk, CSSTower.eb] at h
  · interval_cases c <;> simp [ecBlk, CSSTower.eb] at h
  · interval_cases c <;> interval_cases c' <;> first | rfl | simp [ecBlk, CSSTower.eb] at h

/-- **The EC gadget of `k` as a placed list of locations.** -/
theorem ecProg_eq_piece (k : CSSTower.Lnk C.prog) :
    ecProg C.prog C.basis (fun _ => true) k =
      (List.range (ec 0 0 true).length).map fun a =>
        (ecLab C k a, ((ec 0 0 true).getD a (.restG 0)).place (at7 (ecBlk k.val.2 k))) := by
  rw [length_ec]
  refine ecProg_eq_map k _ fun i hi => ?_
  rw [List.getD_eq_getElem _ _ (by rw [length_ec]; exact hi)]
  refine Prod.ext ?_ rfl
  simp only [ecLab]
  congr 1
  exact Fin.ext (by simp [Nat.mod_eq_of_lt hi])

/-- **The EC gadget of a link on the word of its data block** in the picture `p`, with the tape
`ω`: the data block holds its word plus the word of the tape, and the syndrome measurement read
in the picture records the word of the data block plus the word of the tape. -/
theorem ec_words (p : Pic) (k : CSSTower.Lnk C.prog) (ω : Site C.prog → Bool)
    (s : PSt (CSSTower.FQ C.prog) (Site C.prog)) :
    blockWord C.prog (CSSTower.run (pBasis C p) (ecProg C.prog C.basis (fun _ => true) k) 0 ω s)
        k.val.2 =
      blockWord C.prog s k.val.2 + wd (ecTape p fun a => ω (ecLab C k a)) 0 ∧
    ecWord p (CSSTower.run (pBasis C p) (ecProg C.prog C.basis (fun _ => true) k) 0 ω s).r k =
      blockWord C.prog s k.val.2 + wd (ecTape p fun a => ω (ecLab C k a)) (synPos p) := by
  have hum : ∀ q, ecU q = true → q < 42 := fun q hq => by
    simp only [ecU, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hq
    omega
  have hU : ∀ o ∈ ec 0 0 true, ∀ q ∈ o.qubits, ecU q = true := fun o ho q hq => by
    have := qubits_ec true o ho q hq
    simp only [ecU, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    omega
  have hι : Set.InjOn (at7 (ecBlk (L := C.L) k.val.2 k)) {q | ecU q = true} :=
    (injOn_at7 (injOn_ecBlk k.val.2 k)).mono fun q hq => by
      simp only [Set.mem_ofPred_eq, ecU, Bool.or_eq_true, Bool.and_eq_true,
        decide_eq_true_eq] at hq ⊢
      omega
  have hlab : Set.InjOn (ecLab C k) {a | a < (ec 0 0 true).length} := fun a ha a' ha' h => by
    simp only [Set.mem_ofPred_eq, length_ec] at ha ha'
    simp only [ecLab, DagExRec.Site.ec, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
    have := congrArg Fin.val h
    simpa [Fin.val_ofNat, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] using this
  have hβ : ∀ a < (ec 0 0 true).length, pBasis C p (ecLab C k a) =
      p.basis ((ec 0 0 true).getD a (.restG 0)).basis := fun a ha => by
    rw [length_ec] at ha
    simp only [pBasis, ecLab, DagExRec.Site.ec, siteOp, ecOpAt, Fin.val_ofNat,
      Nat.mod_eq_of_lt ha]
  have hf : ∀ q, 7 ≤ q → q < 14 →
      (ecU q && s.v (at7 (ecBlk k.val.2 k) q)) = false := fun q h1 h2 => by
    simp [ecU, show ¬ q < 7 by omega, show ¬ 14 ≤ q by omega]
  have h0 : ∀ i < 7, ecU (7 * 0 + i) = true := fun i hi => by
    simp [ecU, hi]
  have hin : (fun i : Fin 7 => ecU i && s.v (at7 (ecBlk k.val.2 k) i)) =
      blockWord C.prog s k.val.2 := by
    funext i
    have := at7_add (ecBlk (L := C.L) k.val.2 k) 0 i
    rw [Nat.mul_zero, Nat.zero_add] at this
    rw [show ecU i = true by simp [ecU, i.isLt], Bool.true_and, this]
    rfl
  rw [ecProg_eq_piece]
  refine ⟨?_, ?_⟩
  · have h := run_piece_wd 42 _ isCSSOn_ec ecU hum hU hι hlab p hβ ω s (b := 7 * 0) h0
    have e0 : ecBlk (L := C.L) k.val.2 k 0 = Sum.inl k.val.2 := rfl
    simp only [at7_add, e0] at h
    rw [Nat.mul_zero, wd_ec p _ _ hf (Or.inl rfl), hin] at h
    rw [blockWord_eq]
    with_reducible_and_instances exact h
  · have hw : ∀ r : Site C.prog → Bool,
        ecWord p r k = fun i : Fin 7 => r (ecLab C k (synBase p + i)) := fun r => by
      funext i
      have hi : synBase p + i < 142 := by
        have := i.isLt
        have : synBase p ≤ 135 := by cases p <;> decide
        omega
      simp only [ecWord, ecRec, hi, ↓reduceDIte, ecLab]
      congr 2
      exact Fin.ext (Nat.mod_eq_of_lt hi).symm
    have h := run_piece_rec 42 _ isCSSOn_ec ecU hum hU hι hlab p hβ ω s isMeasuredLast_ec
      (a₀ := synBase p) (b := synPos p) (by cases p <;> simp [synBase, length_ec])
      (measuredIn_ec p)
    rw [wd_ec p _ _ hf (Or.inr rfl), hin] at h
    rw [hw, ← h]

/-- **The EC gadget of `k` keeps the data blocks of the other qubits.** -/
theorem ecProg_blockWord (p : Pic) (k : CSSTower.Lnk C.prog) (ω : Site C.prog → Bool)
    (s : PSt (CSSTower.FQ C.prog) (Site C.prog)) {q : C.Q} (hq : q ≠ k.val.2) :
    blockWord C.prog (CSSTower.run (pBasis C p) (ecProg C.prog C.basis (fun _ => true) k) 0 ω s)
      q = blockWord C.prog s q := by
  rw [blockWord_eq, blockWord_eq]
  funext i
  refine CSSTower.run_v_of_notMem (fun y hy ha => ?_) s
  rcases ecProg_footprint C.basis (fun _ => true) hy ha with h | ⟨b, c, h⟩
  · exact hq (Sum.inl.inj h)
  · simp [CSSTower.eb] at h

/-! ### The gadget of a location -/

/-- A location of `C` has a gadget of at least one location. -/
theorem gadLen_pos {j : C.L} {op : CSSTower.Op C.Q} (hl : C.prog.lookup j = some op) :
    0 < gadLen (C.prog.lookup j) := by
  rw [hl]
  cases op <;> simp [gadLen]

/-- The site of the local location `a` of the gadget of `j` (taken modulo its length). -/
def gadLab (j : C.L) (hn : 0 < gadLen (C.prog.lookup j)) (a : ℕ) : Site C.prog :=
  DagExRec.Site.gad j ⟨a % gadLen (C.prog.lookup j), Nat.mod_lt _ hn⟩

variable {C}

/-- **The gadget of `j` as a placed list of locations.** -/
theorem gadProg_eq_piece {j : C.L} {op : CSSTower.Op C.Q} (hl : C.prog.lookup j = some op) :
    gadProg C.prog C.basis (fun _ => true) j =
      (List.range (gadOps (C.basis j) op).length).map fun a =>
        (gadLab C j (gadLen_pos C hl) a,
          ((gadOps (C.basis j) op).getD a (.restG 0)).place (at7 (gadBlk j (C.basis j) op))) := by
  have hlen : (gadOps (C.basis j) op).length = gadLen (C.prog.lookup j) := by
    rw [hl, length_gadOps]
  rw [hlen]
  refine gadProg_eq_map hl _ fun i hi => ?_
  refine Prod.ext ?_ rfl
  simp only [gadLab, Nat.mod_eq_of_lt hi]

/-- The sites of the local locations of the gadget of `j` are distinct. -/
theorem injOn_gadLab {j : C.L} {op : CSSTower.Op C.Q} (hl : C.prog.lookup j = some op) :
    Set.InjOn (gadLab C j (gadLen_pos C hl)) {a | a < (gadOps (C.basis j) op).length} :=
  fun a ha a' ha' h => by
    simp only [Set.mem_ofPred_eq, length_gadOps] at ha ha'
    simp only [gadLab, DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.injEq, heq_eq_eq, true_and,
      Fin.mk.injEq, hl] at h
    rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt ha'] at h

/-- The bases of the sites of the gadget of `j` are those of its local locations. -/
theorem pBasis_gadLab (p : Pic) {j : C.L} {op : CSSTower.Op C.Q}
    (hl : C.prog.lookup j = some op) :
    ∀ a < (gadOps (C.basis j) op).length, pBasis C p (gadLab C j (gadLen_pos C hl) a) =
      p.basis ((gadOps (C.basis j) op).getD a (.restG 0)).basis := fun a ha => by
  have ha' : a < gadLen (some op) := by rwa [← length_gadOps (C.basis j)]
  simp only [pBasis, gadLab, DagExRec.Site.gad, siteOp, gadOpAt, hl]
  rw [Nat.mod_eq_of_lt ha']

/-- **The words of the gadget of `j`**: the bits of its run on the local block `t` are the word
from `7 t` of the frame run of its locations. -/
theorem gad_piece_wd (p : Pic) {j : C.L} {op : CSSTower.Op C.Q} (hl : C.prog.lookup j = some op)
    (m : ℕ) [NeZero m] (hok : ∀ o ∈ gadOps (C.basis j) op, o.IsCSSOn m) (u : ℕ → Bool)
    (hum : ∀ q, u q = true → q < m) (hU : ∀ o ∈ gadOps (C.basis j) op, ∀ q ∈ o.qubits, u q = true)
    (hι : Set.InjOn (at7 (gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) op)) {q | u q = true})
    (ω : Site C.prog → Bool)
    (s : PSt (CSSTower.FQ C.prog) (Site C.prog)) {t : ℕ} (ht : ∀ i < 7, u (7 * t + i) = true) :
    (fun i : Fin 7 => (CSSTower.run (pBasis C p) (gadProg C.prog C.basis (fun _ => true) j) 0 ω
        s).v (gadBlk j (C.basis j) op t, i)) =
      wd (pieceRun (gadOps (C.basis j) op) p (fun a => ω (gadLab C j (gadLen_pos C hl) a))
        (ofBits (fun q => u q && s.v (at7 (gadBlk j (C.basis j) op) q)) m)) (7 * t) := by
  have h := run_piece_wd m _ hok u hum hU hι (injOn_gadLab hl) p (pBasis_gadLab p hl) ω s ht
  simp only [at7_add] at h
  rw [gadProg_eq_piece hl]
  with_reducible_and_instances exact h

/-- The bits of a state on the local block `t` of a gadget. -/
theorem ofBits_block {X : Type} (B : ℕ → X) (u : ℕ → Bool) (g : X × Fin 7 → Bool) {t : ℕ}
    (hu : ∀ i < 7, u (7 * t + i) = true) :
    (fun i : Fin 7 => u (7 * t + i) && g (at7 B (7 * t + i))) = fun i : Fin 7 => g (B t, i) := by
  funext i
  rw [hu i i.isLt, Bool.true_and, at7_add]

/-- **The gadget of a preparation puts the word of its tape on its data block.** -/
theorem prep_words (p : Pic) {j : C.L} {q : C.Q} (hl : C.prog.lookup j = some (.prep q))
    (ω : Site C.prog → Bool) (s : PSt (CSSTower.FQ C.prog) (Site C.prog)) :
    blockWord C.prog (CSSTower.run (pBasis C p) (gadProg C.prog C.basis (fun _ => true) j) 0 ω s)
      q = wd (gTape (prepOps (C.basis j)) p fun a => ω (gadLab C j (gadLen_pos C hl) a)) 0 := by
  have hι : Set.InjOn (at7 (gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j)
      (CSSTower.Op.prep q))) {n | decide (n < 14) = true} :=
    (injOn_at7 (A := {0, 1}) fun c hc c' hc' h => by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hc hc'
      rcases hc with rfl | rfl <;> rcases hc' with rfl | rfl <;>
        simp_all [gadBlk, CSSTower.gb]).mono
      fun n hn => by
        simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hn
        simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
        omega
  have h := gad_piece_wd p hl 14 (isCSSOn_prepOps (C.basis j)) (fun n => decide (n < 14))
    (fun n hn => by simpa using hn)
    (fun o ho n hn => by simpa using qubits_gadOps (C.basis j) (.prep q) o ho n hn) hι ω s
    (t := 0) (fun i hi => by simp; omega)
  have e0 : gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) (CSSTower.Op.prep q) 0 =
      Sum.inl q := rfl
  rw [show gadOps (C.basis j) (CSSTower.Op.prep q) = prepOps (C.basis j) from rfl, Nat.mul_zero,
    wd_prep] at h
  simp only [e0] at h
  rw [blockWord_eq]
  with_reducible_and_instances exact h

/-- The local blocks `0` and `1` of the gadget of a `CNOT` are distinct. -/
theorem injOn_at7_gadBlk_cnot {Lk : Type} (j : C.L) (b : Bool) {a c : C.Q} (hac : a ≠ c) :
    Set.InjOn (at7 (gadBlk (Lk := Lk) j b (CSSTower.Op.cnot a c hac)))
      {n | decide (n < 14) = true} :=
  (injOn_at7 (A := {0, 1}) fun x hx x' hx' h => by
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hx'
    rcases hx with rfl | rfl <;> rcases hx' with rfl | rfl <;> cases b <;>
      simp_all [gadBlk, Ne.symm hac]).mono
    fun n hn => by
      simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hn
      simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      omega

/-- **The gadget of a `CNOT` adds the word of one block to the other**, as the `CNOT` does in
the picture: the word of its control to its target in the picture of its basis, the other way in
the other picture. -/
theorem cnot_words (p : Pic) {j : C.L} {a c : C.Q} {hac : a ≠ c}
    (hl : C.prog.lookup j = some (.cnot a c hac)) (ω : Site C.prog → Bool)
    (s : PSt (CSSTower.FQ C.prog) (Site C.prog)) :
    blockWord C.prog (CSSTower.run (pBasis C p) (gadProg C.prog C.basis (fun _ => true) j) 0 ω s)
        a = blockWord C.prog s a + (if p.basis (C.basis j) then blockWord C.prog s c else 0) ∧
    blockWord C.prog (CSSTower.run (pBasis C p) (gadProg C.prog C.basis (fun _ => true) j) 0 ω s)
        c = blockWord C.prog s c + (if p.basis (C.basis j) then 0 else blockWord C.prog s a) := by
  have hum : ∀ n, decide (n < 14) = true → n < 14 := fun n hn => by simpa using hn
  have hU : ∀ o ∈ gadOps (C.basis j) (CSSTower.Op.cnot a c hac), ∀ n ∈ o.qubits,
      decide (n < 14) = true := fun o ho n hn => by
    simpa using qubits_gadOps (C.basis j) _ o ho n hn
  have h0 := gad_piece_wd p hl 14 isCSSOn_cnotOps _ hum hU (injOn_at7_gadBlk_cnot j _ hac) ω s
    (t := 0) (fun i hi => by simp; omega)
  have h1 := gad_piece_wd p hl 14 isCSSOn_cnotOps _ hum hU (injOn_at7_gadBlk_cnot j _ hac) ω s
    (t := 1) (fun i hi => by simp; omega)
  have hg : gadOps (C.basis j) (CSSTower.Op.cnot a c hac) = cnotOps := rfl
  rw [hg, Nat.mul_zero, wd_cnot0] at h0
  rw [hg, Nat.mul_one, wd_cnot7] at h1
  have hin0 : (fun i : Fin 7 => decide ((i : ℕ) < 14) &&
      s.v (at7 (gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.cnot a c hac)) i)) =
      fun i : Fin 7 => s.v (gadBlk j (C.basis j) (.cnot a c hac) 0, i) := by
    have := ofBits_block (gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.cnot a c hac))
      (fun n => decide (n < 14)) s.v (t := 0) (fun i hi => by simp; omega)
    simpa using this
  have hin1 : (fun i : Fin 7 => decide (7 + (i : ℕ) < 14) &&
      s.v (at7 (gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.cnot a c hac)) (7 + i))) =
      fun i : Fin 7 => s.v (gadBlk j (C.basis j) (.cnot a c hac) 1, i) := by
    have := ofBits_block (gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.cnot a c hac))
      (fun n => decide (n < 14)) s.v (t := 1) (fun i hi => by simp; omega)
    simpa using this
  rw [hin0, hin1] at h0 h1
  rw [blockWord_eq, blockWord_eq, blockWord_eq, blockWord_eq]
  generalize CSSTower.run (pBasis C p) (gadProg C.prog C.basis (fun _ => true) j) 0 ω s = Z
    at h0 h1 ⊢
  have e0 : gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.cnot a c hac) 0 =
      Sum.inl (if C.basis j then c else a) := rfl
  have e1 : gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.cnot a c hac) 1 =
      Sum.inl (if C.basis j then a else c) := rfl
  rw [e0, e1] at h0 h1
  cases hb : C.basis j <;> cases p <;>
    simp only [hb, Bool.false_eq_true, ↓reduceIte, Pic.basis, Bool.not_false, Bool.not_true,
      reduceCtorEq, add_zero] at h0 h1 ⊢ <;>
    exact ⟨by assumption, by assumption⟩

/-- The only local block of the gadget of a one-qubit location. -/
theorem injOn_at7_gadBlk_one {Lk : Type} (j : C.L) (b : Bool) (op : CSSTower.Op C.Q) :
    Set.InjOn (at7 (gadBlk (Lk := Lk) j b op)) {n | decide (n < 7) = true} :=
  (injOn_at7 (A := {0}) (Set.injOn_singleton _ _)).mono fun n hn => by
    simp only [Set.mem_ofPred_eq, decide_eq_true_eq] at hn
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    omega

/-- **The gadget of a measurement records the word of its block** in the picture that sees its
basis. -/
theorem meas_words (p : Pic) {j : C.L} {q : C.Q} (hl : C.prog.lookup j = some (.meas q))
    (hb : p.basis (C.basis j) = false) (ω : Site C.prog → Bool)
    (s : PSt (CSSTower.FQ C.prog) (Site C.prog)) :
    measWord (CSSTower.run (pBasis C p) (gadProg C.prog C.basis (fun _ => true) j) 0 ω s).r j =
      blockWord C.prog s q := by
  have hg : gadOps (C.basis j) (CSSTower.Op.meas q) = measOps (C.basis j) := rfl
  have hum : ∀ n, decide (n < 7) = true → n < 7 := fun n hn => by simpa using hn
  have hU : ∀ o ∈ gadOps (C.basis j) (CSSTower.Op.meas q), ∀ n ∈ o.qubits,
      decide (n < 7) = true := fun o ho n hn => by
    rw [hg] at ho
    have := (isCSSOn_measOps (C.basis j) o ho).1 n hn
    simpa using this
  have h := run_piece_rec 7 _ (hg ▸ isCSSOn_measOps (C.basis j)) _ hum hU
    (injOn_at7_gadBlk_one (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.meas q)) (injOn_gadLab hl)
    p (pBasis_gadLab p hl) ω s (hg ▸ isMeasuredLast_measOps (C.basis j)) (a₀ := 0) (b := 0)
    (by rw [hg]; rfl) (by rw [hg]; simpa using measuredIn_measOps (C.basis j) p hb)
  rw [hg, wd_meas _ p hb] at h
  have hin : (fun i : Fin 7 => decide ((0 + i : ℕ) < 7) &&
      s.v (at7 (gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.meas q)) (0 + i))) =
      blockWord C.prog s q := by
    rw [blockWord_eq]
    have e0 : gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.meas q) 0 = Sum.inl q := rfl
    have := ofBits_block (gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.meas q))
      (fun n => decide (n < 7)) s.v (t := 0) (fun i hi => by simp; omega)
    simpa [e0] using this
  have hw : ∀ r : Site C.prog → Bool,
      measWord r j = fun i : Fin 7 => r (gadLab C j (gadLen_pos C hl) i) := fun r => by
    funext i
    have hi : (i : ℕ) < gadLen (C.prog.lookup j) := by
      rw [hl]
      exact i.isLt
    simp only [measWord, gadRec, hi, ↓reduceDIte, gadLab, Nat.mod_eq_of_lt hi]
  rw [hw, gadProg_eq_piece hl, hg]
  simp only [Nat.zero_add] at hin h
  rw [← hin]
  with_reducible_and_instances exact h

/-- **The gadget of a wait keeps its block.** -/
theorem wait_words (p : Pic) {j : C.L} {q : C.Q} (hl : C.prog.lookup j = some (.wait q))
    (ω : Site C.prog → Bool) (s : PSt (CSSTower.FQ C.prog) (Site C.prog)) :
    blockWord C.prog (CSSTower.run (pBasis C p) (gadProg C.prog C.basis (fun _ => true) j) 0 ω s)
      q = blockWord C.prog s q := by
  have hg : gadOps (C.basis j) (CSSTower.Op.wait q) = waitOps := rfl
  have h := gad_piece_wd p hl 7 (hg ▸ isCSSOn_waitOps) (fun n => decide (n < 7))
    (fun n hn => by simpa using hn)
    (fun o ho n hn => by
      rw [hg] at ho
      have := (isCSSOn_waitOps o ho).1 n hn
      simpa using this)
    (injOn_at7_gadBlk_one (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.wait q)) ω s
    (t := 0) (fun i hi => by simp; omega)
  rw [hg, Nat.mul_zero, wd_wait] at h
  have e0 : gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.wait q) 0 = Sum.inl q := rfl
  have hin : (fun i : Fin 7 => decide ((i : ℕ) < 7) &&
      s.v (at7 (gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.wait q)) i)) =
      blockWord C.prog s q := by
    rw [blockWord_eq]
    have := ofBits_block (gadBlk (Lk := CSSTower.Lnk C.prog) j (C.basis j) (.wait q))
      (fun n => decide (n < 7)) s.v (t := 0) (fun i hi => by simp; omega)
    simpa [e0] using this
  rw [hin] at h
  simp only [e0] at h
  rw [blockWord_eq]
  with_reducible_and_instances exact h

/-- **The gadget of `j` keeps the data blocks of the qubits off `j`.** -/
theorem gadProg_blockWord (p : Pic) {j : C.L} {op : CSSTower.Op C.Q}
    (hl : C.prog.lookup j = some op) (ω : Site C.prog → Bool)
    (s : PSt (CSSTower.FQ C.prog) (Site C.prog)) {q : C.Q} (hq : q ∉ op.supp) :
    blockWord C.prog (CSSTower.run (pBasis C p) (gadProg C.prog C.basis (fun _ => true) j) 0 ω s)
      q = blockWord C.prog s q := by
  rw [blockWord_eq, blockWord_eq]
  funext i
  refine CSSTower.run_v_of_notMem (fun y hy ha => ?_) s
  rcases gadProg_footprint C.basis (fun _ => true) hl hy ha with ⟨c, h⟩ | ⟨q', hq', h⟩
  · simp [CSSTower.gb] at h
  · exact hq (Sum.inl.inj h ▸ hq')

end Compile

end AGP
