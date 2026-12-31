/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryReorder

/-!
# Lemma 14.5 in the memory model: the rectangles on the decoded memory

The level reduction `HilbertMB.CMLevelV.sim` for the compiler `HilbertMB.MemTower.QSpec.compile`
must produce a realization of `C` whose memory is the memory of `C` (faults seeing the selected
gate have no realization memory). The memory of the compiled circuit holds the raw records: seven
raw bits per measured block and the records of every EC gadget and verified preparation. This
file shows that, after the reordering of `FTQCLean.FT.ExRec.HilbertMemoryReorder`, **the raw
records are dead outside their rectangle**: summed over the raw memories with the same decoded
memory, the state of every realization of the compiled circuit evolves by one memory-controlled
instrument per location of `C`, on the decoded memory, in the class of faults seeing the selected
gate.

## Main definitions

* `QSpec.PathIdx`, `QSpec.pathOp`, `QSpec.pathNxt`: the Kraus index, Kraus operator and memory
  update of a path through a list of locations of a realization with faults seeing the selected
  gate (`QSpec.listComp_eq_uni`).
* `fibreSum proj`: a classical-quantum state summed over the fibres of `proj`.
* `RelE E W`: two raw memories agreeing on the slots `W` written so far, with decoded memories
  related by `E` while no data slot has been written.
* `QSpec.rectOp`, `QSpec.rectOut`, `QSpec.rectK` (**the simulated location of a rectangle**): the
  Kraus operators of the paths of the rectangle of `j` run from a raw memory with the decoded
  memory `d` (`canon d`), the decoded outcome of a path, and the memory-controlled instrument on
  the decoded memory updating it by `C.upd j` with the decoded outcome.
* `QSpec.procCut`: the truncation of Procedure 14.1 for the bad locations of `CMLevelV`
  (`procCut_iff`).

## Main results

* `fibreSum_step_uni`: an instrument reading the memory through `proj` acts on the fibre sums.
* `QSpec.path_rel`, `QSpec.respects_of_sorted`: relations on the memory carried along a path.
* `ecK_reads_before`, `vK_reads_before` (**the gadgets read only records they wrote**): every
  correction of the EC gadget and of the verified preparation reads records measured earlier in
  the same gadget.
* `segOp_gate_of_rel`, `QSpec.rect_respects`: every location of a rectangle reads the memory
  through `RelE` for "the same instrument is selected at `j`".
* `QSpec.pathOp_rect_eq`, `QSpec.rectOp_congr` (**closure of the noise class**): the Kraus
  operators of a rectangle depend on the raw memory only through the instrument its location
  selects from the decoded memory.
* `QSpec.memDecQ_pathNxt_rect`: the decoded memory after a rectangle is the ideal update with the
  decoded outcome (for a measurement, the Hamming decoding of the seven column outcomes).
* `QSpec.isBlockLocal_rectOp`: the simulated location acts on the blocks of its location.
* `QSpec.fibreSum_rect`, `QSpec.fibreSum_state_final`, `QSpec.out_eq_fibreSum`,
  `QSpec.out_eq_rect` (**Lemma 14.5 in the memory model, classical part**): for every
  realization of the compiled circuit with block-local faults seeing the selected gate and every
  truncation, the outcome distribution is that of the rectangles `rectK` applied in order to the
  initial state on the decoded memory, read out through the Hamming decoder.
* `QSpec.out_eq_rect_feedQ`: non-vacuity, on the compiled measurement-controlled Pauli.

## What remains for `CMLevelV.sim` of `QSpec.compile` (the quantum part)

`rectK cut j` acts on the raw register of the compiled circuit (seven data qubits and the
workspace of every block, an environment per qubit). Still missing: the decoding of the register
into the logical qubit of every block times a syndrome register (syndrome, workspace,
environments), and in decoded coordinates, for `cut = procCut F'`: (i) for a good location, every
Kraus operator of the rectangle, restricted to the inputs left by the preceding EC gadgets with
their fault counts (at most one fault per good exRec), is the ideal Kraus operator of the
decoded outcome times a syndrome operator (the ECRP/ECCP of `QSpec.ec_isECb`, the verified
preparation `QSpec.v_mem`, and the transversal gadgets with one faulty column), so that the
completion `goodFamCh` is an ideal location; (ii) the invariant that the state before every
rectangle lies in that filtered subspace; (iii) the encoded input and the decoding of the
readout. With these, `rectK` decoded is a `CMCircuit.ViewLocalRealization` of `C` with faults on
the bad locations (its locations are block-local by `isBlockLocal_rectOp` and see the memory
only through the selected instrument by `rectOp_congr`), `CMLevelV` holds at every level of
`towerSpec`, and `toleratesRate_cmTowerV` with `QSpec.card_exRec_le` gives the threshold.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1 (item 5), Definitions 10.2, 10.3, 14.2, 14.3, Procedure 14.1,
Lemma 14.5, Section 12.3.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode SteaneCh PauliFrame.TInjection

/-! ### Reindexing a memory-controlled instrument -/

theorem CKFam.step_uni_congr {X M I J : Type} [Fintype X] [Fintype M] [DecidableEq M]
    [Fintype I] [Fintype J] (e : I ≃ J) {op : M → I → Matrix X X ℂ} {nxt : M → I → M}
    {op' : M → J → Matrix X X ℂ} {nxt' : M → J → M} (hop : ∀ m i, op' m (e i) = op m i)
    (hnxt : ∀ m i, nxt' m (e i) = nxt m i) :
    (CKFam.uni I op nxt).step = (CKFam.uni J op' nxt').step := by
  funext ρ m''
  simp only [CKFam.step]
  refine Finset.sum_congr rfl fun m _ => ?_
  change ∑ i : I, (if nxt m i = m'' then op m i * ρ m * (op m i)ᴴ else 0) =
    ∑ i : J, (if nxt' m i = m'' then op' m i * ρ m * (op' m i)ᴴ else 0)
  rw [← e.sum_comp]
  simp only [hop, hnxt]

/-! ### Summing the memory over the fibres of a projection -/

section Fibre

variable {X M D : Type} [Fintype X] [Fintype M] [DecidableEq M] [Fintype D] [DecidableEq D]

/-- The classical-quantum state summed over the fibres of `proj`. -/
def fibreSum (proj : M → D) (ρ : M → Matrix X X ℂ) : D → Matrix X X ℂ :=
  fun d => ∑ m with proj m = d, ρ m

omit [Fintype X] [DecidableEq M] [Fintype D] in
theorem fibreSum_apply_re (proj : M → D) (ρ : M → Matrix X X ℂ) (d : D) (x : X) :
    (fibreSum proj ρ d x x).re = ∑ m with proj m = d, (ρ m x x).re := by
  simp only [fibreSum, Matrix.sum_apply, Complex.re_sum]

/-- **A memory-controlled instrument whose operators read the memory through `proj`, and whose
memory updates are seen through `proj`, acts on the states summed over the fibres of `proj`.** -/
theorem fibreSum_step_uni {I : Type} [Fintype I] (proj : M → D) {op : M → I → Matrix X X ℂ}
    {nxt : M → I → M} {opD : D → I → Matrix X X ℂ} {nxtD : D → I → D}
    (hop : ∀ m, op m = opD (proj m)) (hnxt : ∀ m i, proj (nxt m i) = nxtD (proj m) i)
    (ρ : M → Matrix X X ℂ) :
    fibreSum proj ((CKFam.uni I op nxt).step ρ) =
      (CKFam.uni I opD nxtD).step (fibreSum proj ρ) := by
  funext d
  simp only [fibreSum, CKFam.step]
  change ∑ m' with proj m' = d, ∑ m, ∑ i : I,
      (if nxt m i = m' then op m i * ρ m * (op m i)ᴴ else 0) =
    ∑ d', ∑ i : I, (if nxtD d' i = d then opD d' i * (∑ m with proj m = d', ρ m) *
      (opD d' i)ᴴ else 0)
  calc ∑ m' with proj m' = d, ∑ m, ∑ i : I,
        (if nxt m i = m' then op m i * ρ m * (op m i)ᴴ else 0)
      = ∑ m, ∑ i : I, ∑ m' with proj m' = d,
          (if nxt m i = m' then op m i * ρ m * (op m i)ᴴ else 0) := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun m _ => Finset.sum_comm
    _ = ∑ m, ∑ i : I, (if nxtD (proj m) i = d then
          opD (proj m) i * ρ m * (opD (proj m) i)ᴴ else 0) := by
        refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.sum_ite_eq (univ.filter fun m' => proj m' = d), ← hnxt, hop]
        simp only [mem_filter, mem_univ, true_and]
    _ = _ := by
        rw [← Finset.sum_fiberwise univ proj]
        refine Finset.sum_congr rfl fun d' _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs with h
        · rw [Matrix.mul_sum, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun m hm => ?_
          rw [(mem_filter.1 hm).2, ite_eq_left h]
        · exact Finset.sum_eq_zero fun m hm => by rw [(mem_filter.1 hm).2, ite_eq_right h]

end Fibre

/-! ### Paths through a list of locations -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
  (r : A.circuit.ViewRealization R F)

/-- The next memory after the Kraus operator `k` of the location `y`. -/
noncomputable def vnxt (y : Fin (n + 2)) (m : Q → F2) (k : r.I y) : Q → F2 :=
  (A.kind y).op.upd m (r.outc y ((A.kind y).op.gate m) k)

/-- **The Kraus indices of a path through the locations `ys`**: one Kraus index per location. -/
def PathIdx : List (Fin (n + 2)) → Type
  | [] => Unit
  | y :: ys => r.I y × PathIdx ys

instance PathIdx.instFintype : ∀ ys, Fintype (A.PathIdx r ys)
  | [] => inferInstanceAs (Fintype Unit)
  | y :: ys =>
    letI := PathIdx.instFintype ys
    inferInstanceAs (Fintype (r.I y × A.PathIdx r ys))

/-- **The Kraus operator of a path**, the memory being `m` before the first location. -/
noncomputable def pathOp : ∀ ys : List (Fin (n + 2)), (Q → F2) → A.PathIdx r ys →
    Matrix ((Q → F2) × R) ((Q → F2) × R) ℂ
  | [], _, _ => 1
  | y :: ys, m, p => pathOp ys (A.vnxt r y m p.1) p.2 * r.op y ((A.kind y).op.gate m) p.1

/-- **The memory after a path.** -/
noncomputable def pathNxt : ∀ ys : List (Fin (n + 2)), (Q → F2) → A.PathIdx r ys → (Q → F2)
  | [], m, _ => m
  | y :: ys, m, p => pathNxt ys (A.vnxt r y m p.1) p.2

/-- **The locations `ys` applied in order are the memory-controlled instrument of their paths.** -/
theorem listComp_eq_uni (ys : List (Fin (n + 2))) :
    listComp (fun y => (r.loc y).step) ys =
      (CKFam.uni (A.PathIdx r ys) (A.pathOp r ys) (A.pathNxt r ys)).step := by
  induction ys with
  | nil =>
    funext ρ m''
    change ρ m'' = ∑ m, ∑ _p : Unit, (if m = m'' then
      (1 : Matrix ((Q → F2) × R) ((Q → F2) × R) ℂ) * ρ m * (1 : Matrix _ _ ℂ)ᴴ else 0)
    simp
  | cons y ys ih =>
    rw [listComp_cons, ih]
    funext ρ m''
    rw [Function.comp_apply, ← CKFam.step_comp]
    simp only [CKFam.step]
    refine Finset.sum_congr rfl fun m _ => ?_
    change ∑ p : (Σ _ : r.I y, A.PathIdx r ys),
        (if A.pathNxt r ys (A.vnxt r y m p.1) p.2 = m'' then
          (A.pathOp r ys (A.vnxt r y m p.1) p.2 * r.op y ((A.kind y).op.gate m) p.1) * ρ m *
            (A.pathOp r ys (A.vnxt r y m p.1) p.2 * r.op y ((A.kind y).op.gate m) p.1)ᴴ
          else 0) =
      ∑ p : r.I y × A.PathIdx r ys, (if A.pathNxt r (y :: ys) m p = m'' then
        A.pathOp r (y :: ys) m p * ρ m * (A.pathOp r (y :: ys) m p)ᴴ else 0)
    rw [Fintype.sum_sigma, Fintype.sum_prod_type]
    rfl

/-! ### Relations on the memory carried along a path -/

/-- The slots written by the locations `ys`, after the slots `W`. -/
def wrAll : Finset Q → List (Fin (n + 2)) → Finset Q
  | W, [] => W
  | W, y :: ys => wrAll (W ∪ (A.kind y).wr) ys

theorem mem_wrAll {x : Q} : ∀ (W : Finset Q) (ys : List (Fin (n + 2))),
    x ∈ A.wrAll W ys ↔ x ∈ W ∨ ∃ y ∈ ys, x ∈ (A.kind y).wr
  | W, [] => by simp [wrAll]
  | W, y :: ys => by
    rw [wrAll, mem_wrAll, mem_union]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

/-- **A list of locations respecting a family of relations** on the memory, indexed by the slots
written so far: every location reads the memory through the relation of the slots written by
the locations before it. -/
def Respects (Rel : Finset Q → (Q → F2) → (Q → F2) → Prop) :
    Finset Q → List (Fin (n + 2)) → Prop
  | _, [] => True
  | W, y :: ys => (∀ a b, Rel W a b → (A.kind y).op.gate a = (A.kind y).op.gate b) ∧
      Respects Rel (W ∪ (A.kind y).wr) ys

variable {A r}

/-- **Relations carried along a path.** If the relation of the slots written so far is preserved
by every memory update (with the same outcome) and read through by every location, two related
memories give the same Kraus operator for every path, and related memories after it. -/
theorem path_rel {Rel : Finset Q → (Q → F2) → (Q → F2) → Prop}
    (hpres : ∀ W y a b (o : (A.kind y).op.O), Rel W a b →
      Rel (W ∪ (A.kind y).wr) ((A.kind y).op.upd a o) ((A.kind y).op.upd b o)) :
    ∀ (ys : List (Fin (n + 2))) (W : Finset Q) (a b : Q → F2), Rel W a b → A.Respects Rel W ys →
      ∀ p, A.pathOp r ys a p = A.pathOp r ys b p ∧
        Rel (A.wrAll W ys) (A.pathNxt r ys a p) (A.pathNxt r ys b p)
  | [], W, a, b, h, _, _ => ⟨rfl, h⟩
  | y :: ys, W, a, b, h, hr, p => by
    have hg := hr.1 a b h
    have hn : A.vnxt r y a p.1 = (A.kind y).op.upd a (r.outc y ((A.kind y).op.gate b) p.1) := by
      rw [vnxt, hg]
    have ih := path_rel hpres ys (W ∪ (A.kind y).wr) _ _
      (hpres W y a b (r.outc y ((A.kind y).op.gate b) p.1) h) hr.2 p.2
    rw [← hn] at ih
    refine ⟨?_, ih.2⟩
    change A.pathOp r ys (A.vnxt r y a p.1) p.2 * r.op y ((A.kind y).op.gate a) p.1 =
      A.pathOp r ys (A.vnxt r y b p.1) p.2 * r.op y ((A.kind y).op.gate b) p.1
    rw [ih.1, hg]
    rfl

/-- **A path changes only the slots its locations write.** -/
theorem pathNxt_apply_of_notMem {x : Q} :
    ∀ (ys : List (Fin (n + 2))) (W : Finset Q) (a : Q → F2) (p : A.PathIdx r ys),
      x ∉ A.wrAll W ys → A.pathNxt r ys a p x = a x
  | [], _, _, _, _ => rfl
  | y :: ys, W, a, p, hx => by
    have hx' : x ∉ (A.kind y).wr := fun h =>
      hx ((A.mem_wrAll _ _).2 (Or.inr ⟨y, List.mem_cons_self, h⟩))
    change A.pathNxt r ys (A.vnxt r y a p.1) p.2 x = a x
    rw [pathNxt_apply_of_notMem ys (W ∪ (A.kind y).wr) _ p.2 (by rwa [← wrAll])]
    exact QK.upd_apply_of_notMem (A.kind y) a _ hx'

variable (A)

/-- The slots written by the locations of `l` before `y`. -/
def wrBefore (l : List (Fin (n + 2))) (y : Fin (n + 2)) : Finset Q :=
  (l.toFinset.filter (· < y)).biUnion fun y' => (A.kind y').wr

theorem mem_wrBefore {l : List (Fin (n + 2))} {y : Fin (n + 2)} {x : Q} :
    x ∈ A.wrBefore l y ↔ ∃ y' ∈ l, y' < y ∧ x ∈ (A.kind y').wr := by
  simp [wrBefore, and_assoc]

variable {A}

/-- **A list in time order respects a family of relations** when every location reads the memory
through the relation of the slots written by the earlier locations of the list. -/
theorem respects_of_sorted {Rel : Finset Q → (Q → F2) → (Q → F2) → Prop} :
    ∀ (l : List (Fin (n + 2))) (pre : List (Fin (n + 2))), (pre ++ l).Pairwise (· < ·) →
      (∀ y ∈ l, ∀ a b, Rel (A.wrBefore (pre ++ l) y) a b →
        (A.kind y).op.gate a = (A.kind y).op.gate b) →
      A.Respects Rel (A.wrAll ∅ pre) l
  | [], _, _, _ => trivial
  | y :: l, pre, hs, h => by
    refine ⟨fun a b hab => h y List.mem_cons_self a b ?_, ?_⟩
    · have he : A.wrAll ∅ pre = A.wrBefore (pre ++ y :: l) y := by
        ext x
        rw [mem_wrAll, mem_wrBefore]
        simp only [notMem_empty, false_or]
        constructor
        · rintro ⟨y', hy', hx⟩
          refine ⟨y', List.mem_append_left _ hy', ?_, hx⟩
          exact (List.pairwise_append.1 hs).2.2 y' hy' y List.mem_cons_self
        · rintro ⟨y', hy', hlt, hx⟩
          rcases List.mem_append.1 hy' with hy' | hy'
          · exact ⟨y', hy', hx⟩
          · exfalso
            rcases List.mem_cons.1 hy' with rfl | hy'
            · exact lt_irrefl _ hlt
            · have := (List.pairwise_append.1 hs).2.1
              exact lt_asymm hlt (List.rel_of_pairwise_cons this hy')
      rwa [← he]
    · have := respects_of_sorted l (pre ++ [y]) (by simpa using hs) (fun y' hy' a b hab =>
        h y' (List.mem_cons_of_mem _ hy') a b (by simpa using hab))
      have he : A.wrAll ∅ (pre ++ [y]) = A.wrAll ∅ pre ∪ (A.kind y).wr := by
        ext x
        simp only [mem_wrAll, mem_union, notMem_empty, false_or, List.mem_append,
          List.mem_singleton]
        constructor
        · rintro ⟨y', hy' | rfl, hx⟩
          · exact Or.inl ⟨y', hy', hx⟩
          · exact Or.inr hx
        · rintro (⟨y', hy', hx⟩ | hx)
          · exact ⟨y', Or.inl hy', hx⟩
          · exact ⟨y, Or.inr rfl, hx⟩
      rwa [he] at this

/-- **A path through locations acting on the blocks `S` acts on `S`** and its environments. -/
theorem isBlockLocal_pathOp {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (r : A.circuit.ViewLocalRealization A.blk Eb F) (S : Finset Q) :
    ∀ ys : List (Fin (n + 2)), (∀ y ∈ ys, A.blk y ⊆ S) → ∀ m p,
      IsBlockLocal (A.pathOp r.toViewRealization ys m p) S
  | [], _, _, _ => by
    unfold IsBlockLocal regroupOp
    change Matrix.IsSupportedOn ((1 : Matrix _ _ ℂ).submatrix _ _) S
    rw [Matrix.submatrix_one_equiv]
    exact Matrix.isSupportedOn_one S
  | y :: ys, h, m, p =>
    (isBlockLocal_pathOp r S ys (fun y' hy' => h y' (List.mem_cons_of_mem _ hy')) _ p.2).mul
      (Matrix.IsSupportedOn.mono (r.loc_local y m p.1) (h y List.mem_cons_self))

end QSpec

/-! ### The records of the gadgets are written before they are read -/

section Records

/-- A gadget location which is not a classically controlled Pauli. -/
def NoCtl {α R : Type} (a : QOp α R) : Prop :=
  (∀ x f, a ≠ .pauli x f) ∧ ∀ x f, a ≠ .phase x f

theorem noCtl_map {α β R : Type} (j : α → β) {a : QOp α R} (h : NoCtl a) : NoCtl (a.map j) := by
  refine ⟨fun x f e => ?_, fun x f e => ?_⟩ <;> cases a <;>
    first | exact h.1 _ _ rfl | exact h.2 _ _ rfl | cases e

theorem noCtl_mapMem {α R R' : Type} (get : R' → R) (set : R' → R → R') {a : QOp α R}
    (h : NoCtl a) : NoCtl (a.mapMem get set) := by
  refine ⟨fun x f e => ?_, fun x f e => ?_⟩ <;> cases a <;>
    first | exact h.1 _ _ rfl | exact h.2 _ _ rfl | cases e

theorem encOp_noCtl {R : Type} (s : ℕ) : NoCtl (encOp s : QOp (Fin 7) R) := by
  constructor <;> intro x f e <;> unfold encOp at e <;> split at e <;> cases e

/-- The encoder of an injected state has no classically controlled location. -/
theorem injOp_noCtl {R : Type} (s : ℕ) : NoCtl (injOp s : QOp (Fin 7) R) := by
  unfold injOp
  split
  all_goals first
    | exact encOp_noCtl _
    | exact ⟨fun x f e => (by cases e), fun x f e => (by cases e)⟩

/-- The encoder of an injected state has no measurement. -/
theorem injOp_noMeas {R : Type} (s : ℕ) : (injOp s : QOp (Fin 7) R).NoMeas := by
  unfold injOp
  split
  all_goals first
    | exact encOp_noMeas _
    | exact trivial

theorem vOp_noCtl {l : ℕ} (hl : l < 85) : NoCtl (vOp l) := by
  unfold vOp
  split_ifs with h
  · exact noCtl_map _ (encOp_noCtl _)
  · unfold vTail
    split_ifs <;> first | omega | exact ⟨fun x f e => (by cases e), fun x f e => (by cases e)⟩

theorem eTail_noCtl {t : ℕ} (ht : t < 35) : NoCtl (eTail t) := by
  rw [eTail]
  split_ifs <;> first | omega | exact ⟨fun x f e => (by cases e), fun x f e => (by cases e)⟩

variable {Q' : Type} {α R R' : Type}

theorem conv_wr_meas (ι : α → Q') (rd : (Q' → F2) → R) {a : QOp α R} {y : α}
    {w : R → F2 → R} (h : a = .meas y w ∨ a = .measX y w) : ι y ∈ (conv ι rd a).wr := by
  rcases h with rfl | rfl <;> simp [conv, QK.wr]

variable [Fintype Q'] [DecidableEq Q']

theorem conv_reads_of_noCtl (ι : α → Q') (rd : (Q' → F2) → R) {a : QOp α R} (h : NoCtl a)
    (S : Set Q') : (conv ι rd a).ReadsOn S := by
  cases a with
  | prep _ => exact QK.readsOn_prep _ _
  | had _ => exact QK.readsOn_had _ _
  | cx _ _ => exact QK.readsOn_cx _ _ _
  | meas _ _ => exact QK.readsOn_measZ _ _
  | measX _ _ => exact QK.readsOn_measX _ _
  | pauli y g => exact absurd rfl (h.1 y g)
  | phase y g => exact absurd rfl (h.2 y g)
  | inj _ => exact QK.readsOn_inj _ _

/-- A gadget location reading its memory through a lens reads the memory of the circuit through
the lens. -/
theorem conv_mapMem_reads (ι : α → Q') (rd : (Q' → F2) → R') (get : R' → R)
    (set : R' → R → R') {S : Set Q'}
    (h : ∀ m m' : Q' → F2, (∀ x ∈ S, m x = m' x) → get (rd m) = get (rd m')) :
    ∀ a : QOp α R, (conv ι rd (a.mapMem get set)).ReadsOn S
  | .prep _ => QK.readsOn_prep _ _
  | .had _ => QK.readsOn_had _ _
  | .cx _ _ => QK.readsOn_cx _ _ _
  | .meas _ _ => QK.readsOn_measZ _ _
  | .measX _ _ => QK.readsOn_measX _ _
  | .pauli _ f => QK.readsOn_pauli _ fun m m' hm => by
      change f (get (rd m)) = f (get (rd m'))
      rw [h m m' hm]
  | .phase _ f => QK.readsOn_phase _ fun m m' hm => by
      change f (get (rd m)) = f (get (rd m'))
      rw [h m m' hm]
  | .inj _ => QK.readsOn_inj _ _

theorem vOp_meas_pos {u : ℕ} (hu : u < 14) :
    vOp (71 + u) = .meas (sV u) fun r o => Function.update r (vSlot u) o := by
  rw [vOp, ite_eq_right (by omega), vTail, ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega)]
  have : 71 + u - 57 - 14 = u := by omega
  rw [this]

theorem eTail_meas_pos {u : ℕ} (hu : u < 14) :
    ∃ w, eTail (21 + u) = .meas (sV u) w ∨ eTail (21 + u) = .measX (sV u) w := by
  have h : 21 + u - 21 = u := by omega
  rw [eTail, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  split_ifs
  · exact ⟨_, Or.inr (by rw [h])⟩
  · exact ⟨_, Or.inl (by rw [h])⟩
  · omega

theorem vSlot_surj (p : Fin 2 × Fin 7) : vSlot (7 * p.1.val + p.2.val) = p := by
  revert p
  decide

theorem lt_14 (p : Fin 2 × Fin 7) : 7 * p.1.val + p.2.val < 14 := by
  have := p.1.isLt
  have := p.2.isLt
  omega

variable {Q : Type}

/-- The record slot `p` of the verification `κ` of the EC gadget of `q` is written by the location
`92 κ + 71 + u` of the gadget. -/
theorem ecK_wr_ver (q : Q) (κ : Fin 2) {u : ℕ} (hu : u < 14) :
    (q, ecSlot κ.castSucc (vSlot u)) ∈ (ecK q (92 * κ.val + (71 + u))).wr := by
  have he : ecOp (92 * κ.val + (71 + u)) = ((vOp (71 + u)).map (jV κ)).mapMem
      (fun r => r κ.castSucc) (fun r s => Function.update r κ.castSucc s) := by
    fin_cases κ
    · exact ecOp_ver0 (by omega)
    · exact ecOp_ver1 (by omega)
  have hslot : jV κ (sV u) = ecSlot κ.castSucc (vSlot u) := by
    rw [sV_eq, jV_succ]
    fin_cases κ <;> rfl
  rw [ecK, he, vOp_meas_pos hu, ← hslot]
  exact conv_wr_meas (ιB q) (ecRd q) (Or.inl rfl)

/-- The record slot `p` of the syndrome extraction of the EC gadget of `q` is written by the
location `184 + 21 + u` of the gadget. -/
theorem ecK_wr_ext (q : Q) {u : ℕ} (hu : u < 14) :
    (q, ecSlot 2 (vSlot u)) ∈ (ecK q (184 + (21 + u))).wr := by
  obtain ⟨w, hw⟩ := eTail_meas_pos hu
  rw [ecK, ecOp_ec (by omega)]
  have hslot : (Sum.inl (sV u) : MQ) = ecSlot 2 (vSlot u) := by
    rw [sV_eq]
    rfl
  rw [← hslot]
  rcases hw with hw | hw <;> rw [hw] <;> simp [conv, QK.wr, QOp.map, QOp.mapMem, ιB]

/-- **The EC gadget reads only records it has written**: every location of the EC gadget of the
block `q` reads the memory only on slots written by earlier locations of the gadget (the
corrections of the verifications and of the syndrome extraction read the records just measured).
So the records left by earlier gadgets are never read. -/
theorem ecK_reads_before [Fintype Q] [DecidableEq Q] (q : Q) {l : ℕ} (hl : l < 226) :
    (ecK q l).ReadsOn {x | ∃ l' < l, x ∈ (ecK q l').wr} := by
  by_cases h1 : l < 184
  · have hκ : ∃ κ : Fin 2, 92 * κ.val ≤ l ∧ l < 92 * κ.val + 92 := by
      by_cases h2 : l < 92
      · exact ⟨0, by simp, by simpa using h2⟩
      · exact ⟨1, by simp; omega, by simp; omega⟩
    obtain ⟨κ, hκ1, hκ2⟩ := hκ
    have he : ecOp l = ((vOp (l - 92 * κ.val)).map (jV κ)).mapMem
        (fun r => r κ.castSucc) (fun r s => Function.update r κ.castSucc s) := by
      fin_cases κ
      · simpa using ecOp_ver0 (m := l) (by simpa using hκ2)
      · have h92 : 92 ≤ l := by simpa using hκ1
        have := ecOp_ver1 (m := l - 92) (by simp at hκ2; omega)
        rw [Nat.add_sub_cancel' h92] at this
        simpa using this
    rw [ecK, he]
    by_cases h3 : l - 92 * κ.val < 85
    · exact conv_reads_of_noCtl _ _ (noCtl_mapMem _ _ (noCtl_map _ (vOp_noCtl h3))) _
    · refine conv_mapMem_reads (ιB q) (ecRd q) (fun r => r κ.castSucc) _ (fun m m' hm => ?_) _
      funext p
      refine hm (q, ecSlot κ.castSucc p) ⟨92 * κ.val + (71 + (7 * p.1.val + p.2.val)), ?_, ?_⟩
      · have := lt_14 p
        omega
      · have := ecK_wr_ver q κ (lt_14 p)
        rwa [vSlot_surj] at this
  · rw [ecK, ecOp, ite_eq_right (by omega), ite_eq_right (by omega)]
    by_cases h3 : l - 184 < 35
    · exact conv_reads_of_noCtl _ _ (noCtl_mapMem _ _ (noCtl_map _ (eTail_noCtl h3))) _
    · refine conv_mapMem_reads (ιB q) (ecRd q) (fun r => r 2) _ (fun m m' hm => ?_) _
      funext p
      refine hm (q, ecSlot 2 p) ⟨184 + (21 + (7 * p.1.val + p.2.val)), ?_, ?_⟩
      · have := lt_14 p
        omega
      · have := ecK_wr_ext q (lt_14 p)
        rwa [vSlot_surj] at this

/-- **The verified preparation reads only records it has written.** -/
theorem vK_reads_before [Fintype Q] [DecidableEq Q] (q : Q) {l : ℕ} (hl : l < 92) :
    (vK q l).ReadsOn {x | ∃ l' < l, x ∈ (vK q l').wr} := by
  rw [vK]
  by_cases h3 : l < 85
  · exact conv_reads_of_noCtl _ _ (vOp_noCtl h3) _
  · refine conv_reads (ιP q) (fun m m' hm => ?_) _
    funext p
    refine hm (q, .inl (p.1.succ, p.2)) ⟨71 + (7 * p.1.val + p.2.val), ?_, ?_⟩
    · have := lt_14 p
      omega
    · rw [vK, vOp_meas_pos (lt_14 p)]
      have hs : ((q, .inl (p.1.succ, p.2)) : Q × MQ) = ιP q (sV (7 * p.1.val + p.2.val)) := by
        rw [ιP, sV_eq, vSlot_surj]
      rw [hs]
      exact conv_wr_meas _ _ (Or.inl rfl)

end Records

/-! ### The relation carried through a rectangle -/

section RelE

variable {Q : Type}

/-- **The relation of two raw memories of the compiled circuit, the slots `W` being written**:
they agree on `W`, and as long as no data slot has been written their decoded memories are
related by `E`. -/
def RelE (E : (Q → F2) → (Q → F2) → Prop) (W : Finset (Q × MQ)) (a b : Q × MQ → F2) : Prop :=
  (∀ x ∈ W, a x = b x) ∧ ((∀ x ∈ W, ∀ i, x.2 ≠ dq i) → E (memDecQ a) (memDecQ b))

/-- **The relation is carried by every memory update** with the same outcome. -/
theorem relE_upd [DecidableEq Q] {E : (Q → F2) → (Q → F2) → Prop} {W : Finset (Q × MQ)}
    (c : QK (Q × MQ)) {a b : Q × MQ → F2} (o : c.op.O) (h : RelE E W a b) :
    RelE E (W ∪ c.wr) (c.op.upd a o) (c.op.upd b o) := by
  refine ⟨fun x hx => ?_, fun hW => ?_⟩
  · rw [QK.upd_eq, QK.upd_eq]
    by_cases hc : x ∈ c.wr
    · simp only [hc, ite_true]
    · simp only [hc, ite_false]
      exact h.1 x ((mem_union.1 hx).resolve_right hc)
  · have hd : ∀ m : Q × MQ → F2, memDecQ (c.op.upd m o) = memDecQ m := fun m =>
      memDecQ_congr fun x ⟨i, hi⟩ => QK.upd_apply_of_notMem c m o fun hx =>
        hW x (mem_union_right _ hx) i hi
    rw [hd, hd]
    exact h.2 fun x hx => hW x (mem_union_left _ hx)

/-- The verified preparation writes no data slot. -/
theorem vK_wr (q : Q) (l : ℕ) : ∀ x ∈ (vK q l).wr, x.1 = q ∧ ∀ i, x.2 ≠ dq i := by
  intro x hx
  obtain ⟨y, w, hy, rfl⟩ := conv_wr (ιP q) (vRd q) (vOp l) hx
  obtain ⟨u, -, rfl, -⟩ := vOp_meas l hy
  refine ⟨rfl, fun i h => sV_fst_ne_zero u ?_⟩
  simp only [ιP, dq, Sum.inl.injEq] at h
  exact congrArg Prod.fst h

/-- The injection encoder writes no slot. -/
theorem iK_wr (q : Q) (l : ℕ) : (iK q l).wr = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨y, w, hy, -⟩ := conv_wr (ιD q) (fun _ => ()) (injOp l) hx
  have h := injOp_noMeas (R := Unit) l
  rcases hy with hy | hy <;> rw [hy] at h <;> exact h

/-- **Only the column measurements of a measurement segment write data slots.** -/
theorem segOp_wr_data {a : QK Q} {t : ℕ} {x : Q × MQ} (hx : x ∈ (segOp a t).wr) {i : Fin 7}
    (hi : x.2 = dq i) : t < 7 ∧ (a = .measZ x.1 ∨ a = .measX x.1) := by
  have hec : ∀ q l, x ∈ (ecK q l).wr → False := fun q l h => (ecK_wr q l x h).2 i hi
  have hv : ∀ q l, x ∈ (vK q l).wr → False := fun q l h => (vK_wr q l x h).2 i hi
  cases a with
  | prep q =>
    simp only [segOp, segPrep] at hx
    split_ifs at hx
    · exact (hv q t hx).elim
    · exact (hec q _ hx).elim
  | had q =>
    simp only [segOp, seg1] at hx
    split_ifs at hx
    · simp [QK.wr] at hx
    · exact (hec q _ hx).elim
  | cx q q' =>
    simp only [segOp, segCx] at hx
    split_ifs at hx
    · simp [QK.wr] at hx
    · exact (hec q _ hx).elim
    · generalize t - 233 = u at hx
      exact (hec q' u hx).elim
  | measZ q =>
    simp only [segOp, segMeas] at hx
    split_ifs at hx with h1
    · simp only [QK.wr, mem_singleton] at hx
      subst hx
      exact ⟨h1, Or.inl rfl⟩
    · exact (hv q _ hx).elim
    · simp [QK.wr] at hx
    · exact (hec q _ hx).elim
  | measX q =>
    simp only [segOp, segMeas] at hx
    split_ifs at hx with h1
    · simp only [QK.wr, mem_singleton] at hx
      subst hx
      exact ⟨h1, Or.inr rfl⟩
    · exact (hv q _ hx).elim
    · simp [QK.wr] at hx
    · exact (hec q _ hx).elim
  | pauli q f =>
    simp only [segOp, seg1] at hx
    split_ifs at hx
    · simp [QK.wr] at hx
    · exact (hec q _ hx).elim
  | phase q f =>
    simp only [segOp, seg1] at hx
    split_ifs at hx
    · simp [QK.wr] at hx
    · exact (hec q _ hx).elim
  | inj q =>
    simp only [segOp, segInj] at hx
    split_ifs at hx
    · rw [iK_wr] at hx
      exact absurd hx (notMem_empty _)
    · exact (hec q _ hx).elim

/-- **The positions of an EC gadget in a segment**: the location `l' ≤ l` of the EC gadget at
the position `t` of the location `l` is at the position `t - (l - l')`. -/
theorem ecPos_shift {a : QK Q} {t : ℕ} {x : Q × Fin 226} (h : ecPos a t = some x) {l' : ℕ}
    (hl : l' ≤ x.2.val) : ecPos a (t - (x.2.val - l')) = some (x.1, ⟨l', by omega⟩) := by
  cases a with
  | cx q q' =>
    simp only [ecPos] at h ⊢
    split_ifs at h with hh hh'
    · cases h
      simp only at hl ⊢
      rw [dite_eq_left ⟨by omega, by omega⟩]
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]
      omega
    · cases h
      simp only at hl ⊢
      rw [dite_eq_right (by omega), dite_eq_left ⟨by omega, by omega⟩]
      simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]
      omega
  | _ =>
    simp only [ecPos] at h ⊢
    split_ifs at h with hh
    cases h
    simp only at hl ⊢
    rw [dite_eq_left ⟨by omega, by omega⟩]
    simp only [Option.some.injEq, Prod.mk.injEq, Fin.mk.injEq, true_and]
    omega

theorem ecPos_none_of_le {a : QK Q} {t t' : ℕ} (h : ecPos a t = none) (ht : t' ≤ t)
    (hlen : t < a.len) : ecPos a t' = none := by
  rcases hx : ecPos a t' with _ | x
  · rfl
  · obtain ⟨x', hx'⟩ := ecPos_some_of_le hx ht hlen
    rw [h] at hx'
    cases hx'

theorem eq_meas_of_mem_wr : ∀ {a : QK Q} {q : Q}, q ∈ a.wr → a = .measZ q ∨ a = .measX q
  | .measZ _, _, h => Or.inl (by rw [mem_singleton.1 h])
  | .measX _, _, h => Or.inr (by rw [mem_singleton.1 h])
  | .prep _, _, h => absurd h (notMem_empty _)
  | .had _, _, h => absurd h (notMem_empty _)
  | .cx _ _, _, h => absurd h (notMem_empty _)
  | .pauli _ _, _, h => absurd h (notMem_empty _)
  | .phase _ _, _, h => absurd h (notMem_empty _)
  | .inj _, _, h => absurd h (notMem_empty _)

variable [DecidableEq Q]

/-- The value of the decoded outcome of a location, read from the decoded memory. -/
def decOut : (a : QK Q) → (Q × MQ → F2) → a.op.O
  | .measZ q, M => memDecQ M q
  | .measX q, M => memDecQ M q
  | .prep _, _ => (0 : F2)
  | .had _, _ => ()
  | .cx _ _, _ => ()
  | .pauli _ _, _ => ()
  | .phase _ _, _ => ()
  | .inj _, _ => (0 : F2)

theorem wv_decOut : ∀ (a : QK Q) (M : Q × MQ → F2) {q : Q}, q ∈ a.wr →
    a.wv (decOut a M) = memDecQ M q
  | .measZ _, _, _, h => by rw [mem_singleton.1 h]; rfl
  | .measX _, _, _, h => by rw [mem_singleton.1 h]; rfl
  | .prep _, _, _, h => absurd h (notMem_empty _)
  | .had _, _, _, h => absurd h (notMem_empty _)
  | .cx _ _, _, _, h => absurd h (notMem_empty _)
  | .pauli _ _, _, _, h => absurd h (notMem_empty _)
  | .phase _ _, _, _, h => absurd h (notMem_empty _)
  | .inj _, _, _, h => absurd h (notMem_empty _)

variable [Fintype Q]

theorem readsOn_of_mem_wr {a : QK Q} {q : Q} (h : q ∈ a.wr) (S : Set Q) : a.ReadsOn S := by
  rcases eq_meas_of_mem_wr h with rfl | rfl
  · exact QK.readsOn_measZ _ _
  · exact QK.readsOn_measX _ _

omit [Fintype Q] [DecidableEq Q] in
theorem pauliM_inj {x z x' z' : F2} (h : pauliM x z = pauliM x' z') : x = x' ∧ z = z' := by
  have h1 := congrFun (congrFun h x) 0
  have h2 := congrFun (congrFun h (1 + x)) 1
  clear h
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one x' with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one z with rfl | rfl <;> rcases F2.eq_zero_or_eq_one z' with rfl | rfl
      <;>
    simp [pauliM, (F2.add_self 1), (ZMod.val_one 2)] at h1 h2 ⊢ <;> norm_num at h1 h2

/-- **A classically controlled Pauli placed on a qubit determines its Pauli.** -/
theorem pauli_eq_of_gate_eq {a : QK Q} {q : Q} {f : (Q → F2) → F2 × F2} (ha : a = .pauli q f)
    {d d' : Q → F2} (h : a.op.gate d = a.op.gate d') : f d = f d' := by
  subst ha
  have h1 := congrFun h ()
  change place1 q (pauliM (f d).1 (f d).2) = place1 q (pauliM (f d').1 (f d').2) at h1
  have h2 : pauliM (f d).1 (f d).2 = pauliM (f d').1 (f d').2 := by
    ext u v
    rw [← AdaptiveCM.AKind.place1_apply_update q (pauliM (f d).1 (f d).2) (fun _ => 0) u v, h1,
      AdaptiveCM.AKind.place1_apply_update]
  obtain ⟨hx, hz⟩ := pauliM_inj h2
  exact Prod.ext hx hz

omit [Fintype Q] [DecidableEq Q] in
/-- The phase gate `diag(1, i ^ c)` determines its exponent `c`. -/
theorem phaseM_inj {c c' : ZMod 4} (h : phaseM c = phaseM c') : c = c' := by
  have h1 := congrFun (congrFun h 1) 1
  simp only [phaseM, Matrix.diagonal_apply_eq] at h1
  rw [ite_eq_right (by decide), ite_eq_right (by decide)] at h1
  apply ZMod.val_injective 4
  have hc := ZMod.val_lt c
  have hc' := ZMod.val_lt c'
  generalize c.val = a at h1 hc ⊢
  generalize c'.val = b at h1 hc' ⊢
  interval_cases a <;> interval_cases b <;> first
    | rfl
    | (exfalso; norm_num [Complex.ext_iff, pow_succ] at h1)

/-- **A classically controlled phase placed on a qubit determines its exponent.** -/
theorem phase_eq_of_gate_eq {a : QK Q} {q : Q} {f : (Q → F2) → ZMod 4} (ha : a = .phase q f)
    {d d' : Q → F2} (h : a.op.gate d = a.op.gate d') : f d = f d' := by
  subst ha
  have h1 := congrFun h ()
  change place1 q (phaseM (f d)) = place1 q (phaseM (f d')) at h1
  have h2 : phaseM (f d) = phaseM (f d') := by
    ext u v
    rw [← AdaptiveCM.AKind.place1_apply_update q (phaseM (f d)) (fun _ => 0) u v, h1,
      AdaptiveCM.AKind.place1_apply_update]
  exact phaseM_inj h2

/-- **The gadget part of a segment reads the memory through the relation**: its locations read
only the records written before them in the segment, the data slots of the measured block after
the column measurements, and (for a classically controlled Pauli) the decoded memory before any
data slot is written. -/
theorem segOp_gate_of_rel {a : QK Q} {t : ℕ} (ht : t < a.len) (hnone : ecPos a t = none)
    {E : (Q → F2) → (Q → F2) → Prop} {W : Finset (Q × MQ)}
    (hW : ∀ t' < t, (segOp a t').wr ⊆ W)
    (hP : ∀ q f, a = .pauli q f → (∀ x ∈ W, ∀ i, x.2 ≠ dq i) ∧ ∀ d d', E d d' → f d = f d')
    (hS : ∀ q f, a = .phase q f → (∀ x ∈ W, ∀ i, x.2 ≠ dq i) ∧ ∀ d d', E d d' → f d = f d')
    {m m' : Q × MQ → F2} (h : RelE E W m m') :
    (segOp a t).op.gate m = (segOp a t).op.gate m' := by
  have hvK : ∀ q (s : ℕ), (∀ l < 92, segOp a (s + l) = vK q l) → ∀ l, l < 92 → s + l = t →
      (vK q l).op.gate m = (vK q l).op.gate m' := by
    intro q s hs l hl hst
    refine vK_reads_before q hl m m' fun x ⟨l', hl', hx⟩ => h.1 x (hW (s + l') (by omega) ?_)
    rw [hs l' (by omega)]
    exact hx
  have hmeasData : ∀ (q : Q) (mk : Q × MQ → QK (Q × MQ)), (∀ y, (mk y).wr = {y}) →
      7 ≤ t → (∀ s < 7, segOp a s = mk (q, dq (fin7 s))) →
      memDecQ m q = memDecQ m' q := by
    intro q mk hmk ht7 hs
    simp only [memDecQ]
    congr 1
    funext i
    have hi : i.val < 7 := i.isLt
    refine h.1 (q, dq i) (hW i.val (by omega) ?_)
    rw [hs i.val hi, hmk]
    have : fin7 i.val = i := Fin.ext (fin7_val_of_lt hi)
    rw [this]
    exact mem_singleton_self _
  cases a with
  | prep q =>
    simp only [ecPos, QK.len] at hnone ht
    have h92 : t < 92 := by
      by_contra hc
      rw [dite_eq_left ⟨by omega, ht⟩] at hnone
      cases hnone
    have := hvK q 0 (fun l hl => segOp_prep_v q hl) t h92 (by omega)
    change (segPrep q t).op.gate m = (segPrep q t).op.gate m'
    rw [segPrep, ite_eq_left h92]
    exact this
  | had q =>
    simp only [ecPos, QK.len] at hnone ht
    have h7 : t < 7 := by
      by_contra hc
      rw [dite_eq_left ⟨by omega, ht⟩] at hnone
      cases hnone
    change (seg1 QK.had q t).op.gate m = (seg1 QK.had q t).op.gate m'
    rw [seg1, ite_eq_left h7]
    rfl
  | cx q q' =>
    simp only [ecPos, QK.len] at hnone ht
    have h7 : t < 7 := by
      by_contra hc
      by_cases h233 : t < 233
      · rw [dite_eq_left ⟨by omega, h233⟩] at hnone
        cases hnone
      · rw [dite_eq_right (by omega), dite_eq_left ⟨by omega, ht⟩] at hnone
        cases hnone
    change (segCx q q' t).op.gate m = (segCx q q' t).op.gate m'
    rw [segCx, ite_eq_left h7]
    rfl
  | measZ q =>
    simp only [ecPos, QK.len] at hnone ht
    have h106 : t < 106 := by
      by_contra hc
      rw [dite_eq_left ⟨by omega, ht⟩] at hnone
      cases hnone
    change (segMeas QK.measZ q t).op.gate m = (segMeas QK.measZ q t).op.gate m'
    by_cases h1 : t < 7
    · rw [segMeas, ite_eq_left h1]
      rfl
    by_cases h2 : t < 99
    · rw [segMeas, ite_eq_right h1, ite_eq_left h2]
      exact hvK q 7 (fun l hl => by rw [segOp_measZ]; exact segMeas_v _ q hl) (t - 7)
        (by omega) (by omega)
    · rw [segMeas, ite_eq_right h1, ite_eq_right h2, ite_eq_left h106]
      have hd := hmeasData q QK.measZ (fun _ => rfl) (by omega) (fun s hs => by
        rw [segOp_measZ, segMeas, ite_eq_left hs])
      funext o
      change place1 (q, dq (fin7 (t - 99))) (pauliM (memDecQ m q) 0) =
        place1 (q, dq (fin7 (t - 99))) (pauliM (memDecQ m' q) 0)
      rw [hd]
  | measX q =>
    simp only [ecPos, QK.len] at hnone ht
    have h106 : t < 106 := by
      by_contra hc
      rw [dite_eq_left ⟨by omega, ht⟩] at hnone
      cases hnone
    change (segMeas QK.measX q t).op.gate m = (segMeas QK.measX q t).op.gate m'
    by_cases h1 : t < 7
    · rw [segMeas, ite_eq_left h1]
      rfl
    by_cases h2 : t < 99
    · rw [segMeas, ite_eq_right h1, ite_eq_left h2]
      exact hvK q 7 (fun l hl => by rw [segOp_measX]; exact segMeas_v _ q hl) (t - 7)
        (by omega) (by omega)
    · rw [segMeas, ite_eq_right h1, ite_eq_right h2, ite_eq_left h106]
      have hd := hmeasData q QK.measX (fun _ => rfl) (by omega) (fun s hs => by
        rw [segOp_measX, segMeas, ite_eq_left hs])
      funext o
      change place1 (q, dq (fin7 (t - 99))) (pauliM (memDecQ m q) 0) =
        place1 (q, dq (fin7 (t - 99))) (pauliM (memDecQ m' q) 0)
      rw [hd]
  | pauli q f =>
    simp only [ecPos, QK.len] at hnone ht
    have h7 : t < 7 := by
      by_contra hc
      rw [dite_eq_left ⟨by omega, ht⟩] at hnone
      cases hnone
    obtain ⟨hWd, hE⟩ := hP q f rfl
    change (seg1 (fun x => .pauli x (f ∘ memDecQ)) q t).op.gate m =
      (seg1 (fun x => .pauli x (f ∘ memDecQ)) q t).op.gate m'
    rw [seg1, ite_eq_left h7]
    funext o
    change place1 (q, dq (fin7 t)) (pauliM (f (memDecQ m)).1 (f (memDecQ m)).2) =
      place1 (q, dq (fin7 t)) (pauliM (f (memDecQ m')).1 (f (memDecQ m')).2)
    rw [hE _ _ (h.2 hWd)]
  | phase q f =>
    simp only [ecPos, QK.len] at hnone ht
    have h7 : t < 7 := by
      by_contra hc
      rw [dite_eq_left ⟨by omega, ht⟩] at hnone
      cases hnone
    obtain ⟨hWd, hE⟩ := hS q f rfl
    change (seg1 (fun x => .phase x (fun m => -f (memDecQ m))) q t).op.gate m =
      (seg1 (fun x => .phase x (fun m => -f (memDecQ m))) q t).op.gate m'
    rw [seg1, ite_eq_left h7]
    funext o
    change place1 (q, dq (fin7 t)) (phaseM (-f (memDecQ m))) =
      place1 (q, dq (fin7 t)) (phaseM (-f (memDecQ m')))
    rw [hE _ _ (h.2 hWd)]
  | inj q =>
    simp only [ecPos, QK.len] at hnone ht
    have h21 : t < 21 := by
      by_contra hc
      rw [dite_eq_left ⟨by omega, ht⟩] at hnone
      cases hnone
    change (segInj q t).op.gate m = (segInj q t).op.gate m'
    rw [segInj, ite_eq_left h21]
    exact iK_reads q t ∅ m m' fun _ hx => absurd hx (Set.notMem_empty _)

omit [DecidableEq Q] [Fintype Q] in
theorem ecPos_val_le {a : QK Q} {t : ℕ} {x : Q × Fin 226} (h : ecPos a t = some x) :
    x.2.val ≤ t := by
  cases a with
  | cx q q' =>
    simp only [ecPos] at h
    split_ifs at h with hh hh' <;> cases h <;> simp only <;> omega
  | _ =>
    simp only [ecPos] at h
    split_ifs at h with hh
    cases h
    simp only
    omega

omit [DecidableEq Q] [Fintype Q] in
theorem ecPos_none_of_meas {a : QK Q} {q : Q} (h : a = .measZ q ∨ a = .measX q) {t : ℕ}
    (ht : t < 7) : ecPos a t = none := by
  rcases h with rfl | rfl <;> simp only [ecPos] <;> exact dite_eq_right (by omega)

omit [DecidableEq Q] [Fintype Q] in
theorem decodeBit_const : ∀ b : F2, decodeBit (fun _ => b) = b := by
  decide

/-- **A raw memory with the decoded memory `d`**: every data slot of the block `q` holding `d q`,
the records `0`. -/
def canon (d : Q → F2) : Q × MQ → F2 :=
  fun x => Sum.elim (fun c => if c.1 = 0 then d x.1 else 0) (fun _ => 0) x.2

omit [DecidableEq Q] [Fintype Q] in
theorem memDecQ_canon (d : Q → F2) : memDecQ (canon d) = d := by
  funext q
  simp only [memDecQ, canon, dq, Sum.elim_inl, ite_true]
  exact decodeBit_const (d q)

end RelE

/-! ### The rectangles read the memory through the decoded memory -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  (cut : Fin (n + 2) → Q → Prop) [∀ j q, Decidable (cut j q)]

set_option synthInstance.maxSize 256

theorem rkey_locEq (p : Σ j : Fin (n + 2), Fin (A.kind j).len) :
    A.rkey cut (A.locEq p) = A.tgt cut p.1 p.2 := by
  unfold rkey
  rw [Equiv.symm_apply_apply]

theorem mem_rectL {j : ℕ} {y : Fin (A.nc + 2)} : y ∈ A.rectL cut j ↔ A.rkey cut y / 2 = j := by
  simp [rectL]

theorem rectL_sorted (j : ℕ) : (A.rectL cut j).Pairwise (· < ·) :=
  (List.pairwise_lt_finRange _).filter _

theorem locEq_lt_same {j : Fin (n + 2)} {t t' : Fin (A.kind j).len} (h : t'.val < t.val) :
    A.locEq ⟨j, t'⟩ < A.locEq ⟨j, t⟩ := by
  rw [Fin.lt_def, locEq_val, locEq_val]
  simpa using h

theorem tgt_of_none {j : Fin (n + 2)} {t : ℕ} (h : ecPos (A.kind j) t = none) :
    A.tgt cut j t = 2 * j.val + 1 := by
  unfold tgt
  rw [h]

theorem tgt_eq_of_fst {j : Fin (n + 2)} {t t' : ℕ} {x x' : Q × Fin 226}
    (hx : ecPos (A.kind j) t = some x) (hx' : ecPos (A.kind j) t' = some x') (h : x.1 = x'.1) :
    A.tgt cut j t = A.tgt cut j t' := by
  unfold tgt
  rw [hx, hx']
  obtain ⟨q, l⟩ := x
  obtain ⟨q', l'⟩ := x'
  simp only at h
  subst h
  rfl

/-- **Every rectangle reads the memory through the decoded memory, seen through its gate**: the
rectangle of `j` respects the relation `RelE` for the relation `E` of two decoded memories
selecting the same instrument at `j`. Its EC gadgets and verified preparations read only the
records they wrote themselves, its corrections of a measured block only the data slots just
measured, its classically controlled Paulis only the decoded memory before any data slot is
written. -/
theorem rect_respects (j : Fin (n + 2)) :
    A.compile.Respects (RelE fun d d' => A.circuit.gate j d = A.circuit.gate j d') ∅
      (A.rectL cut j) := by
  have key := A.compile.respects_of_sorted
    (Rel := RelE fun d d' => A.circuit.gate j d = A.circuit.gate j d') (A.rectL cut j) []
    (by simpa using A.rectL_sorted cut j) ?_
  · exact key
  intro y hy a b hab
  simp only [List.nil_append] at hab
  obtain ⟨⟨j', t⟩, rfl⟩ := A.locEq.surjective y
  have hy' := (A.mem_rectL cut).1 hy
  rw [rkey_locEq] at hy'
  simp only at hy'
  rw [compile_kind]
  rcases hx : ecPos (A.kind j') t with _ | x
  · rw [A.tgt_of_none cut hx] at hy'
    have hj : j' = j := Fin.ext (by omega)
    subst hj
    refine segOp_gate_of_rel t.isLt hx
      (W := A.compile.wrBefore (A.rectL cut j') (A.locEq ⟨j', t⟩)) ?_ ?_ ?_ hab
    · intro t' ht' z hz
      rw [mem_wrBefore]
      refine ⟨A.locEq ⟨j', ⟨t', by omega⟩⟩, ?_, A.locEq_lt_same (t' := ⟨t', _⟩) ht', ?_⟩
      · rw [mem_rectL, rkey_locEq]
        simp only
        rw [A.tgt_of_none cut (ecPos_none_of_le hx ht'.le t.isLt)]
        omega
      · rw [compile_kind]
        exact hz
    · intro q f hk
      refine ⟨fun z hz i hi => ?_, fun d d' hdd => pauli_eq_of_gate_eq hk hdd⟩
      obtain ⟨y'', hy'', -, hz''⟩ := (A.compile.mem_wrBefore).1 hz
      obtain ⟨⟨j'', t''⟩, rfl⟩ := A.locEq.surjective y''
      rw [compile_kind] at hz''
      obtain ⟨ht7, hmeas⟩ := segOp_wr_data hz'' hi
      have hnone'' : ecPos (A.kind j'') t'' = none := ecPos_none_of_meas hmeas ht7
      have h3 := (A.mem_rectL cut).1 hy''
      rw [rkey_locEq] at h3
      simp only at h3
      rw [A.tgt_of_none cut hnone''] at h3
      have hj'' : j'' = j' := Fin.ext (by omega)
      subst hj''
      rw [hk] at hmeas
      rcases hmeas with h | h <;> cases h
    · intro q f hk
      refine ⟨fun z hz i hi => ?_, fun d d' hdd => phase_eq_of_gate_eq hk hdd⟩
      obtain ⟨y'', hy'', -, hz''⟩ := (A.compile.mem_wrBefore).1 hz
      obtain ⟨⟨j'', t''⟩, rfl⟩ := A.locEq.surjective y''
      rw [compile_kind] at hz''
      obtain ⟨ht7, hmeas⟩ := segOp_wr_data hz'' hi
      have hnone'' : ecPos (A.kind j'') t'' = none := ecPos_none_of_meas hmeas ht7
      have h3 := (A.mem_rectL cut).1 hy''
      rw [rkey_locEq] at h3
      simp only at h3
      rw [A.tgt_of_none cut hnone''] at h3
      have hj'' : j'' = j' := Fin.ext (by omega)
      subst hj''
      rw [hk] at hmeas
      rcases hmeas with h | h <;> cases h
  · rw [segOp_of_ecPos hx]
    refine ecK_reads_before x.1 x.2.isLt a b fun z ⟨l', hl', hz⟩ => hab.1 z ?_
    rw [mem_wrBefore]
    have hsh := ecPos_shift hx (l' := l') hl'.le
    have hle := ecPos_val_le hx
    have hlt : t.val - (x.2.val - l') < (A.kind j').len := by omega
    refine ⟨A.locEq ⟨j', ⟨t.val - (x.2.val - l'), hlt⟩⟩, ?_, ?_, ?_⟩
    · rw [mem_rectL, rkey_locEq]
      simp only
      rw [A.tgt_eq_of_fst cut hsh hx rfl]
      exact hy'
    · exact A.locEq_lt_same (t' := ⟨_, hlt⟩) (by simp only; omega)
    · rw [compile_kind]
      simp only
      rw [segOp_of_ecPos hsh]
      exact hz

variable {R : Type} [Fintype R] [DecidableEq R] {F' : Finset (Fin (A.nc + 2))}
  (r : A.compile.circuit.ViewRealization R F')

/-- **The Kraus operators of a rectangle depend on the raw memory only through the instrument its
location selects from the decoded memory** (Lemma 14.5, the classical part). -/
theorem pathOp_rect_eq (j : Fin (n + 2)) {a b : Q × MQ → F2}
    (h : A.circuit.gate j (memDecQ a) = A.circuit.gate j (memDecQ b))
    (p : A.compile.PathIdx r (A.rectL cut j)) :
    A.compile.pathOp r (A.rectL cut j) a p = A.compile.pathOp r (A.rectL cut j) b p :=
  (path_rel (A := A.compile) (r := r) (fun _ y _ _ o h => relE_upd (A.compile.kind y) o h)
    (A.rectL cut j) ∅ a b ⟨fun _ hx => absurd hx (notMem_empty _), fun _ => h⟩
    (A.rect_respects cut j) p).1

/-- **A rectangle updates the decoded memory as its location, with the decoded outcome**: the
decoded memory after the rectangle is the ideal update of the decoded memory before it, with the
outcome decoded from the raw records the path wrote (for a measurement, the Hamming decoding of
the seven column outcomes; the other locations leave the decoded memory unchanged). -/
theorem memDecQ_pathNxt_rect (j : Fin (n + 2)) (a : Q × MQ → F2)
    (p : A.compile.PathIdx r (A.rectL cut j)) :
    memDecQ (A.compile.pathNxt r (A.rectL cut j) a p) =
      (A.kind j).op.upd (memDecQ a)
        (decOut (A.kind j) (A.compile.pathNxt r (A.rectL cut j) 0 p)) := by
  funext q'
  rw [QK.upd_eq]
  by_cases hq : q' ∈ (A.kind j).wr
  · simp only [hq, ite_true]
    rw [wv_decOut _ _ hq]
    have hrel := (path_rel (A := A.compile) (r := r)
      (fun _ y _ _ o h => relE_upd (A.compile.kind y) o h) (A.rectL cut j) ∅ a 0
      ⟨fun _ hx => absurd hx (notMem_empty _),
        fun _ => readsOn_of_mem_wr hq ∅ _ _ fun _ h => absurd h id⟩
      (A.rect_respects cut j) p).2.1
    simp only [memDecQ]
    congr 1
    funext i
    apply hrel
    rw [mem_wrAll]
    right
    have hmeas := eq_meas_of_mem_wr hq
    have hlen : i.val < (A.kind j).len := by
      have := i.isLt
      rcases hmeas with h | h <;> rw [h] <;> simp only [QK.len] <;> omega
    refine ⟨A.locEq ⟨j, ⟨i.val, hlen⟩⟩, ?_, ?_⟩
    · rw [mem_rectL, rkey_locEq]
      simp only
      have hnone : ecPos (A.kind j) i.val = none := ecPos_none_of_meas hmeas i.isLt
      rw [A.tgt_of_none cut hnone]
      omega
    · rw [compile_kind]
      simp only
      have hfin : fin7 i.val = i := Fin.ext (fin7_val_of_lt i.isLt)
      rcases hmeas with h | h <;> rw [h] <;>
        simp [segOp, segMeas, QK.wr, i.isLt, hfin]
  · simp only [hq, ite_false]
    simp only [memDecQ]
    congr 1
    funext i
    refine pathNxt_apply_of_notMem _ ∅ _ _ ?_
    rw [mem_wrAll]
    rintro (h | ⟨y', hy', hz⟩)
    · exact notMem_empty _ h
    obtain ⟨⟨j'', t''⟩, rfl⟩ := A.locEq.surjective y'
    rw [compile_kind] at hz
    obtain ⟨ht7, hmeas⟩ := segOp_wr_data hz (i := i) rfl
    have hnone'' : ecPos (A.kind j'') t'' = none := ecPos_none_of_meas hmeas ht7
    have h3 := (A.mem_rectL cut).1 hy'
    rw [rkey_locEq] at h3
    simp only at h3
    rw [A.tgt_of_none cut hnone''] at h3
    have hj'' : j'' = j := Fin.ext (by omega)
    subst hj''
    apply hq
    rcases hmeas with h | h <;> rw [h] <;> simp [QK.wr]

/-- **The simulated location of a rectangle**: the Kraus operator of a path at the decoded memory
`d`, the rectangle being run from a raw memory with decoded memory `d`. -/
noncomputable def rectOp (j : Fin (n + 2)) (d : Q → F2) (p : A.compile.PathIdx r (A.rectL cut j)) :
    Matrix ((Q × MQ → F2) × R) ((Q × MQ → F2) × R) ℂ :=
  A.compile.pathOp r (A.rectL cut j) (canon d) p

/-- **The decoded outcome of a path of a rectangle.** -/
noncomputable def rectOut (j : Fin (n + 2)) (p : A.compile.PathIdx r (A.rectL cut j)) :
    (A.kind j).op.O :=
  decOut (A.kind j) (A.compile.pathNxt r (A.rectL cut j) 0 p)

/-- **The rectangle as a memory-controlled instrument on the decoded memory.** -/
noncomputable def rectK (j : Fin (n + 2)) : CKFam ((Q × MQ → F2) × R) (Q → F2) :=
  CKFam.uni (A.compile.PathIdx r (A.rectL cut j)) (A.rectOp cut r j)
    fun d p => (A.kind j).op.upd d (A.rectOut cut r j p)

/-- **The simulated locations see the decoded memory only through the instrument it selects**
(the closure of the class of faults seeing the selected gate under the level reduction): two
decoded memories selecting the same instrument at `j` give the same Kraus operators. -/
theorem rectOp_congr (j : Fin (n + 2)) {d d' : Q → F2}
    (h : A.circuit.gate j d = A.circuit.gate j d') : A.rectOp cut r j d = A.rectOp cut r j d' :=
  funext fun p => A.pathOp_rect_eq cut r j (by rwa [memDecQ_canon, memDecQ_canon]) p

/-- **A rectangle acts on the states summed over the decoded memory as `rectK`.** -/
theorem fibreSum_rect (j : Fin (n + 2)) (ρ : (Q × MQ → F2) → Matrix ((Q × MQ → F2) × R)
    ((Q × MQ → F2) × R) ℂ) :
    fibreSum memDecQ (listComp (fun y => (r.loc y).step) (A.rectL cut j) ρ) =
      (A.rectK cut r j).step (fibreSum memDecQ ρ) := by
  rw [listComp_eq_uni]
  exact fibreSum_step_uni (memDecQ (Q := Q))
    (fun m => funext fun p => A.pathOp_rect_eq cut r j (by rw [memDecQ_canon]) p)
    (fun m p => A.memDecQ_pathNxt_rect cut r j m p) ρ

/-- **The outcome distribution of a realization of the compiled circuit, read on the decoded
memory**: the readout of the compiled circuit decodes the final memory and the final readout, so
the outcome distribution depends on the final state only through its sum over the raw memories
with the same decoded memory. -/
theorem out_eq_fibreSum [DecidableEq Out] (o : Out) :
    r.out o = ∑ d, ∑ σ with A.read d (fun q => decodeBit fun i => σ (q, dq i)) = o,
      ∑ e, (fibreSum memDecQ (r.toRealization.state (A.nc + 2)) d (σ, e) (σ, e)).re := by
  change ∑ m, ∑ σ with A.read (memDecQ m) (fun q => decodeBit fun i => σ (q, dq i)) = o,
      ∑ e, (r.toRealization.state (A.nc + 2) m (σ, e) (σ, e)).re = _
  rw [← Finset.sum_fiberwise univ memDecQ]
  refine Finset.sum_congr rfl fun d _ => ?_
  calc ∑ m with memDecQ m = d, ∑ σ with A.read (memDecQ m) (fun q => decodeBit fun i =>
        σ (q, dq i)) = o, ∑ e, (r.toRealization.state (A.nc + 2) m (σ, e) (σ, e)).re
      = ∑ m with memDecQ m = d, ∑ σ with A.read d (fun q => decodeBit fun i =>
          σ (q, dq i)) = o, ∑ e, (r.toRealization.state (A.nc + 2) m (σ, e) (σ, e)).re :=
        Finset.sum_congr rfl fun m hm => by rw [(mem_filter.1 hm).2]
    _ = ∑ σ with A.read d (fun q => decodeBit fun i => σ (q, dq i)) = o, ∑ e,
          ∑ m with memDecQ m = d, (r.toRealization.state (A.nc + 2) m (σ, e) (σ, e)).re := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun σ _ => Finset.sum_comm
    _ = _ := Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun e _ =>
        (fibreSum_apply_re _ _ _ _).symm

/-- The qubits of the blocks of the location `j`. -/
def rectQ (j : Fin (n + 2)) : Finset (Q × MQ) :=
  univ.filter fun x => x.1 ∈ A.blk j

/-- **A rectangle acts on the blocks of its location**: its moved EC gadgets act on blocks entering
`j`, its segment on the blocks of `j`. -/
theorem blk_subset_rectQ (j : Fin (n + 2)) : ∀ y ∈ A.rectL cut j, A.compile.blk y ⊆ A.rectQ j := by
  intro y hy x hx
  obtain ⟨⟨j', t⟩, rfl⟩ := A.locEq.surjective y
  have hy' := (A.mem_rectL cut).1 hy
  rw [rkey_locEq] at hy'
  simp only at hy'
  change x ∈ (A.compile.kind (A.locEq ⟨j', t⟩)).supp at hx
  rw [compile_kind] at hx
  refine mem_filter.2 ⟨mem_univ _, ?_⟩
  rcases hx' : ecPos (A.kind j') t with _ | z
  · rw [A.tgt_of_none cut hx'] at hy'
    have hj : j' = j := Fin.ext (by omega)
    subst hj
    exact segOp_supp _ _ x hx
  · rw [segOp_of_ecPos hx'] at hx
    rw [ecK_supp _ _ x hx]
    rcases A.tgt_cases cut j' t with h | ⟨z', hz', hn, -, h⟩
    · rw [h] at hy'
      have hj : j' = j := Fin.ext (by omega)
      subst hj
      exact ecPos_mem hx'
    · rw [hx'] at hz'
      cases hz'
      rw [h] at hy'
      obtain ⟨-, hlt, hmem⟩ := Layout.nextUse_spec A.blk j'.val z.1 hn
      have hj : (⟨Layout.nextUse A.blk j'.val z.1 hn, hlt⟩ : Fin (n + 2)) = j := Fin.ext (by
        simp only
        omega)
      rw [← hj]
      exact hmem

/-- **The simulated location of a rectangle is block-local**: it acts on the blocks of its
location and their environments only. -/
theorem isBlockLocal_rectOp {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') (j : Fin (n + 2))
    (d : Q → F2) (p : A.compile.PathIdx r.toViewRealization (A.rectL cut j)) :
    IsBlockLocal (A.rectOp cut r.toViewRealization j d p) (A.rectQ j) :=
  A.compile.isBlockLocal_pathOp r (A.rectQ j) _ (A.blk_subset_rectQ cut j) _ p

omit [Fintype Q] [DecidableEq Q] in
theorem listComp_intertwine {ι α β : Type*} (π : α → β) (T : ι → α → α) (T' : ι → β → β) :
    ∀ l : List ι, (∀ i ∈ l, ∀ x, π (T i x) = T' i (π x)) →
      ∀ x, π (listComp T l x) = listComp T' l (π x)
  | [], _, _ => rfl
  | i :: l, h, x => by
    rw [listComp_cons, listComp_cons, Function.comp_apply, Function.comp_apply,
      listComp_intertwine π T T' l (fun i' hi' => h i' (List.mem_cons_of_mem _ hi')),
      h i List.mem_cons_self]

theorem fibreSum_single_zero {X : Type} (ρ : Matrix X X ℂ) :
    fibreSum memDecQ (Pi.single (0 : Q × MQ → F2) ρ) = Pi.single (0 : Q → F2) ρ := by
  funext d
  have h0 : memDecQ (0 : Q × MQ → F2) = 0 := by
    funext q
    exact decodeBit_const 0
  simp only [fibreSum]
  by_cases hd : d = 0
  · subst hd
    rw [Finset.sum_eq_single_of_mem (0 : Q × MQ → F2) (mem_filter.2 ⟨mem_univ _, h0⟩)]
    · simp
    · intro m _ hm
      simp [hm]
  · rw [Pi.single_eq_of_ne hd]
    refine Finset.sum_eq_zero fun m hm => Pi.single_eq_of_ne (fun h => hd ?_) _
    rw [← (mem_filter.1 hm).2, h, h0]

/-- **Lemma 14.5 in the memory model, its classical part**: in every realization of the compiled
circuit with block-local faults seeing the selected gate, and for every truncation `cut`, the
final state summed over the raw memories with the same decoded memory is obtained from the
initial state (raw memory `0`, decoded memory `0`) by the rectangles `rectK cut j` of the
locations `j = 0, …, n + 1` of the circuit, in order: memory-controlled instruments on the
decoded memory whose Kraus operators see the decoded memory only through the instrument it
selects at `j` (`rectOp_congr`), act on the blocks of `j` (`isBlockLocal_rectOp`), and update the
decoded memory as the location `j` does, with the decoded outcome (`rectOut`). -/
theorem fibreSum_state_final {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') :
    fibreSum memDecQ (r.toViewRealization.toRealization.state (A.nc + 2)) =
      listComp (fun j => (A.rectK cut r.toViewRealization j).step) (List.finRange (n + 2))
        (Pi.single 0 r.toViewRealization.toRealization.initState) := by
  rw [A.state_eq_listComp_rect cut r, ← List.map_coe_finRange_eq_range, listComp_map]
  refine (listComp_intertwine
    (α := (Q × MQ → F2) → Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ)
    (β := (Q → F2) → Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ)
    (fibreSum (memDecQ (Q := Q))) _
    (fun j => (A.rectK cut r.toViewRealization j).step) _
    (fun j _ ρ => A.fibreSum_rect cut r.toViewRealization j ρ) _).trans ?_
  congr 1
  have h0 : r.toViewRealization.toRealization.state 0 =
      Pi.single (0 : Q × MQ → F2) r.toViewRealization.toRealization.initState :=
    CKFam.step_one _
  rw [h0]
  exact fibreSum_single_zero (Q := Q) _

/-- **The outcome distribution of every realization of the compiled circuit is that of its
rectangles on the decoded memory** (Lemma 14.5 in the memory model, the classical part, with the
readout). -/
theorem out_eq_rect [DecidableEq Out] {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F') (o : Out) :
    r.toViewRealization.out o =
      ∑ d, ∑ σ with A.read d (fun q => decodeBit fun i => σ (q, dq i)) = o, ∑ e,
        (listComp (fun j => (A.rectK cut r.toViewRealization j).step) (List.finRange (n + 2))
          (Pi.single 0 r.toViewRealization.toRealization.initState) d (σ, e) (σ, e)).re := by
  rw [A.out_eq_fibreSum r.toViewRealization o, A.fibreSum_state_final cut r]

/-! ### The truncation of Procedure 14.1 -/

/-- **The truncation of Procedure 14.1** for the faults `F'` of the compiled circuit (at most one
fault per good exRec): the trailing EC gadget of `j` on the block `q` is cut when the next
location acting on `q` is bad. -/
def procCut (F' : Finset (Fin (A.nc + 2))) (j : Fin (n + 2)) (q : Q) : Prop :=
  ∃ h : Layout.HasNext A.blk j.val q,
    (⟨Layout.nextUse A.blk j.val q h, Layout.nextUse_lt A.blk _ _ h⟩ : Fin (n + 2)) ∈
      A.layout.W.badBy (DagExRec.Wiring.countBad (Le := Fin 226) (Lg := fun _ => Fin 459) 1)
        (F'.map A.siteE)

noncomputable instance (F' : Finset (Fin (A.nc + 2))) (j : Fin (n + 2)) (q : Q) :
    Decidable (A.procCut F' j q) := by
  unfold procCut
  infer_instance

/-- **`procCut` is the truncation of Procedure 14.1** (`DagExRec.Wiring.cutBy`) on the links of
the layout. -/
theorem procCut_iff (F' : Finset (Fin (A.nc + 2))) (j : Fin (n + 2)) (q : Q)
    (hq : q ∈ A.blk j) (h : Layout.HasNext A.blk j.val q) :
    A.procCut F' j q ↔ A.layout.W.cutBy (DagExRec.Wiring.countBad (Le := Fin 226)
      (Lg := fun _ => Fin 459) 1) (F'.map A.siteE) j ⟨(j, q), hq, h⟩ = true := by
  rw [DagExRec.Wiring.cutBy_eq_true_iff]
  exact ⟨fun ⟨_, hb⟩ => ⟨rfl, hb⟩, fun ⟨_, hb⟩ => ⟨h, hb⟩⟩

omit [Fintype Q] in
/-- **Non-vacuity**: the outcome distribution of the fault-free realization of the compiled
measurement-controlled Pauli `feedQ`, read through its rectangles for the truncation of
Procedure 14.1. -/
theorem out_eq_rect_feedQ (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e0 : Fin 2 × MQ → Eb)
    (o : F2) :
    (CMCircuit.trivialViewLocalRealization feedQ.compile.gateLocal Eb e0).toViewRealization.out
      o = ∑ d, ∑ σ with feedQ.read d (fun q => decodeBit fun i => σ (q, dq i)) = o, ∑ e,
        (listComp (fun j => (feedQ.rectK (feedQ.procCut ∅) (CMCircuit.trivialViewLocalRealization
          feedQ.compile.gateLocal Eb e0).toViewRealization j).step) (List.finRange (2 + 2))
          (Pi.single 0 (CMCircuit.trivialViewLocalRealization feedQ.compile.gateLocal Eb
            e0).toViewRealization.toRealization.initState) d (σ, e) (σ, e)).re :=
  feedQ.out_eq_rect (feedQ.procCut ∅) _ o

end QSpec

end MemTower

end HilbertMB
