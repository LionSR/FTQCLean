/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.LineCP5.FactoryCirc
/-!
# A Clifford + `T` word as a circuit with magic slots

Gottesman, Sections 13.2 and 13.4. The circuit of a word of `H`, `S`, `T`, `CNOT` on the
register `|0…0⟩` (`BS5Compile.circ`) consumes one `|Y⟩` per phase gadget and one `|A⟩` per `T`
gate. This file makes these ancillas the slots of a circuit with slots (`BS5Fac.wordF`): the
register and the idle ancillas are prepared in `|0⟩` first, and the frame bits of the slots are
absorbed in the record: a frame bit on the `|Y⟩` of a phase gadget flips the outcome of that
gadget; a frame bit on the `|A⟩` of a `T` gate flips the outcome of the `|Y⟩` gadget of that
gate, and so does the frame bit of its `|Y⟩` when the correction `S` is applied (`gcorr`,
`tau`). The bases and the readout are those of `BS5Compile` on the corrected record.

## Main statements

* `tol_wordF`: with exact magic states `Z^f |Y⟩`, `Z^f |A⟩` on its slots and the frame bits
  `f`, the circuit gives the outcome `y` with probability `|⟨y| g_k ⋯ g_1 |0…0⟩|²`.
* `wf_wordF`: the circuit is well formed.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 13.2 and 13.4.
-/

open Finset Matrix
open CSSTower (Op Fault kprod qrec bf)
open BS5Compile (CTGate progG progM grec word rkL)

set_option synthInstance.maxSize 1024

namespace BS5Fac

variable {ι : Type} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The ancilla `a` of a gate holds `|Y⟩`. -/
def isY : CTGate ι → Fin 3 → Bool
  | .had _, _ => true
  | .ph _, a => decide (a = 0)
  | .tg _, a => decide (a = 1)
  | .cx _ _ _, _ => false

/-- The ancilla `a` of a gate holds `|A⟩`. -/
def isA : CTGate ι → Fin 3 → Bool
  | .tg _, a => decide (a = 0)
  | _, _ => false

omit [Fintype ι] [DecidableEq ι] in
theorem not_isY_and_isA (G : CTGate ι) (a : Fin 3) : ¬ (isY G a = true ∧ isA G a = true) := by
  cases G <;> simp only [isY, isA, Bool.false_eq_true, and_false, not_false_eq_true]
  rintro ⟨h1, h2⟩
  rw [decide_eq_true_eq] at h1 h2
  exact absurd (h1.symm.trans h2) (by decide)

/-- **The record corrected by the frame bits `f` of the ancillas of a gate**, `F` the Pauli
frame before the gate: the outcome of every `|Y⟩` gadget is flipped by the frame bit of its
`|Y⟩`; in a `T` gate, the outcome of the `|Y⟩` gadget is flipped by the frame bit of `|A⟩`, and
by the frame bit of `|Y⟩` when the correction `S` is applied. -/
def gcorr : CTGate ι → (ι → F2) × (ι → F2) → (Fin 3 → Bool) → (Fin 6 → Bool) → Fin 6 → Bool
  | .had _, _, f, rr => fun j =>
    xor (rr j) (if j = 1 then f 0 else if j = 3 then f 1 else if j = 5 then f 2 else false)
  | .ph _, _, f, rr => fun j => xor (rr j) (decide (j = 1) && f 0)
  | .tg q, F, f, rr => fun j =>
    xor (rr j) (decide (j = 3) && xor (f 0) (!decide (bf (rr 1) + F.1 q = 0) && f 1))
  | .cx _ _ _, _, _, rr => rr

variable (g : Fin k → CTGate ι)

/-- **The Pauli frame before the gate `n`** with the frame bits `f` of the ancillas. -/
def frF (f : Fin k × Fin 3 → Bool) (r : Fin k × Fin 6 ⊕ ι → Bool) (n : ℕ) :
    (ι → F2) × (ι → F2) :=
  ((List.finRange k).take n).foldl
    (fun F i => (g i).gupd F (gcorr (g i) F (fun a => f (i, a)) (grec r i))) (0, 0)

/-- **The record corrected by the frame bits of the ancillas.** -/
def tau (f : Fin k × Fin 3 → Bool) (r : Fin k × Fin 6 ⊕ ι → Bool) : Fin k × Fin 6 ⊕ ι → Bool
  | .inl (i, j) => gcorr (g i) (frF g f r i.val) (fun a => f (i, a)) (grec r i) j
  | .inr q => r (.inr q)

/-- The slots `|Y⟩` of the word. -/
abbrev WY : Type := {p : Fin k × Fin 3 // isY (g p.1) p.2 = true}

/-- The slots `|A⟩` of the word. -/
abbrev WA : Type := {p : Fin k × Fin 3 // isA (g p.1) p.2 = true}

/-- The frame bits of the ancillas from those of the slots (`false` on an idle ancilla). -/
def fx (f : WY g ⊕ WA g → Bool) (p : Fin k × Fin 3) : Bool :=
  if h : isY (g p.1) p.2 = true then f (.inl ⟨p, h⟩)
  else if h' : isA (g p.1) p.2 = true then f (.inr ⟨p, h'⟩) else false

/-- The qubits of the slots. -/
def wsq : WY g ⊕ WA g → ι ⊕ Fin k × Fin 3 :=
  Sum.elim (fun p => .inr p.val) fun p => .inr p.val

omit [Fintype ι] [DecidableEq ι] in
theorem wsq_injective : Function.Injective (wsq g) := by
  rintro (⟨p, hp⟩ | ⟨p, hp⟩) (⟨p', hp'⟩ | ⟨p', hp'⟩) h <;>
    simp only [wsq, Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq] at h
  · subst h; rfl
  · subst h; exact absurd ⟨hp, hp'⟩ (not_isY_and_isA _ _)
  · subst h; exact absurd ⟨hp', hp⟩ (not_isY_and_isA _ _)
  · subst h; rfl

/-- The first locations: a preparation in `|0⟩` of every qubit that is not a slot, a wait on
every slot. -/
noncomputable def wprep :
    List (((ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι)) × Op (ι ⊕ Fin k × Fin 3)) :=
  (Finset.univ : Finset (ι ⊕ Fin k × Fin 3)).toList.map fun q =>
    (.inl q, match q with
      | .inl _ => Op.prep q
      | .inr p => if isY (g p.1) p.2 || isA (g p.1) p.2 then Op.wait q else Op.prep q)

/-- **The program of the word with its first preparations.** -/
noncomputable def wprog :
    List (((ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι)) × Op (ι ⊕ Fin k × Fin 3)) :=
  wprep g ++ (progG g ++ progM).map
    fun x : (Fin k × Fin 6 ⊕ ι) × Op (ι ⊕ Fin k × Fin 3) => (.inr x.1, x.2)

omit [DecidableEq ι] in
/-- The labels of the first locations are the qubits. -/
theorem map_fst_wprep :
    (wprep g).map Prod.fst = (Finset.univ : Finset (ι ⊕ Fin k × Fin 3)).toList.map Sum.inl := by
  rw [wprep, List.map_map]
  rfl

omit [DecidableEq ι] in
/-- The labels of the gadget locations and the final measurements. -/
theorem map_fst_wprog_inr :
    ((progG g ++ progM).map
      fun x : (Fin k × Fin 6 ⊕ ι) × Op (ι ⊕ Fin k × Fin 3) =>
        ((.inr x.1 : (ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι)), x.2)).map Prod.fst =
      ((progG g ++ progM).map Prod.fst).map Sum.inr := by
  rw [List.map_map, List.map_map]
  rfl

omit [DecidableEq ι] in
/-- The locations of the word have distinct labels. -/
theorem nodup_wprog : ((wprog g).map Prod.fst).Nodup := by
  rw [wprog, List.map_append, List.nodup_append, map_fst_wprep, map_fst_wprog_inr]
  refine ⟨(Finset.nodup_toList _).map Sum.inl_injective,
    (BS5Compile.nodup_prog g).map Sum.inr_injective, ?_⟩
  intro a ha b hb
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp ha
  obtain ⟨_, -, rfl⟩ := List.mem_map.mp hb
  exact Sum.inl_ne_inr

omit [DecidableEq ι] in
/-- Every label of the word is the label of a location. -/
theorem complete_wprog (l : (ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι)) :
    l ∈ (wprog g).map Prod.fst := by
  rw [wprog, List.map_append, List.mem_append, map_fst_wprep, map_fst_wprog_inr]
  rcases l with q | l
  · exact .inl (List.mem_map.mpr ⟨q, Finset.mem_toList.mpr (Finset.mem_univ q), rfl⟩)
  · exact .inr (List.mem_map.mpr ⟨l, BS5Compile.complete_prog g l, rfl⟩)

/-- **The Clifford + `T` word `g` on `|0…0⟩` as a circuit with magic slots**: the slots are the
ancillas `|Y⟩` and `|A⟩` of its gadgets; the bases and the readout are those of
`BS5Compile.circ g` on the record corrected by the frame bits of the slots. -/
noncomputable def wordF : FCirc (ι → F2) where
  Q := ι ⊕ Fin k × Fin 3
  L := (ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι)
  Y := WY g
  A := WA g
  prog := wprog g
  nodup := nodup_wprog g
  complete := complete_wprog g
  sq := wsq g
  sq_inj := wsq_injective g
  bas f r := Sum.elim (fun _ => false)
    (BS5Compile.bas g (tau g (fx g f) fun l => r (.inr l)))
  rk := Sum.elim (fun _ => 0) fun l => rkL l + 1
  ro f r := BS5Compile.ro g (tau g (fx g f) fun l => r (.inr l))

/-- The register state `|0…0⟩`. -/
def ket0 (s : ι → F2) : ℂ := if s = 0 then 1 else 0

/-! ### The circuit is well formed -/

omit [Fintype ι] [DecidableEq ι] in
/-- The corrected record of a gate at a measurement reads the record at the measurements
only. -/
theorem gcorr_congr (G : CTGate ι) (F : (ι → F2) × (ι → F2)) (fa : Fin 3 → Bool)
    {rr rr' : Fin 6 → Bool} (h : ∀ j, G.isMeas j → rr j = rr' j) (j : Fin 6)
    (hj : G.isMeas j) : gcorr G F fa rr j = gcorr G F fa rr' j := by
  cases G with
  | tg q => simp only [gcorr, h j hj, h 1 rfl]
  | cx a b _ => exact h j hj
  | _ => simp only [gcorr, h j hj]

omit [Fintype ι] in
/-- **The frame with the frame bits is causal**: the frame before the gate `n` reads the records
of the measurements of the gates before `n` only. -/
theorem frF_congr (f : Fin k × Fin 3 → Bool) {r r' : Fin k × Fin 6 ⊕ ι → Bool} (n : ℕ)
    (h : ∀ i : Fin k, i.val < n → ∀ j, (g i).isMeas j → r (.inl (i, j)) = r' (.inl (i, j))) :
    frF g f r n = frF g f r' n := by
  unfold frF
  refine CSSTower.foldl_congr_mem (fun i hi F => BS5Compile.gupd_congr _ _ fun j hj =>
    gcorr_congr _ _ _ (fun j' hj' => h i ?_ j' hj') j hj) _
  rw [List.mem_iff_getElem] at hi
  obtain ⟨t, ht, rfl⟩ := hi
  simp only [List.length_take, List.length_finRange, lt_min_iff] at ht
  simp [ht.1]

omit [Fintype ι] in
/-- The frame before the gate `n + 1` with the frame bits. -/
theorem frF_succ (f : Fin k × Fin 3 → Bool) (r : Fin k × Fin 6 ⊕ ι → Bool) {n : ℕ} (hn : n < k) :
    frF g f r (n + 1) = (g ⟨n, hn⟩).gupd (frF g f r n)
      (gcorr (g ⟨n, hn⟩) (frF g f r n) (fun a => f (⟨n, hn⟩, a)) (grec r ⟨n, hn⟩)) := by
  rw [frF, BS5Compile.take_finRange_succ hn, List.foldl_append]
  rfl

omit [Fintype ι] in
/-- **The frame of `BS5Compile` on the corrected record** is the frame with the frame bits. -/
theorem frN_tau (f : Fin k × Fin 3 → Bool) (r : Fin k × Fin 6 ⊕ ι → Bool) :
    ∀ n, BS5Compile.frN g (tau g f r) n = frF g f r n
  | 0 => rfl
  | n + 1 => by
    by_cases hn : n < k
    · have h1 : BS5Compile.frN g (tau g f r) (n + 1) =
          (g ⟨n, hn⟩).gupd (BS5Compile.frN g (tau g f r) n) (grec (tau g f r) ⟨n, hn⟩) := by
        rw [BS5Compile.frN, BS5Compile.take_finRange_succ hn, List.foldl_append]
        rfl
      rw [h1, frF_succ g f r hn, frN_tau f r n]
      rfl
    · have e : (List.finRange k).take (n + 1) = (List.finRange k).take n := by
        rw [List.take_of_length_le (by simp only [List.length_finRange]; omega),
          List.take_of_length_le (by simp only [List.length_finRange]; omega)]
      have h := frN_tau f r n
      unfold BS5Compile.frN frF at h ⊢
      rw [e]
      exact h

omit [Fintype ι] in
/-- The corrected record of the gadget of a gate. -/
theorem grec_tau (f : Fin k × Fin 3 → Bool) (r : Fin k × Fin 6 ⊕ ι → Bool) (i : Fin k) :
    grec (tau g f r) i = gcorr (g i) (frF g f r i.val) (fun a => f (i, a)) (grec r i) :=
  rfl

omit [Fintype ι] in
/-- **The bases of the word on the corrected record are causal.** -/
theorem bas_tau_congr (f : Fin k × Fin 3 → Bool) {r r' : Fin k × Fin 6 ⊕ ι → Bool}
    (l : Fin k × Fin 6 ⊕ ι) (h : ∀ j, rkL j < rkL l → r j = r' j) :
    BS5Compile.bas g (tau g f r) l = BS5Compile.bas g (tau g f r') l := by
  rcases l with ⟨i, j⟩ | q
  · simp only [BS5Compile.bas]
    refine BS5Compile.bs_congr _ j fun hj => ?_
    subst hj
    have hF : frF g f r i.val = frF g f r' i.val := frF_congr g f _ fun i' hi' j' _ =>
      h _ (by simp only [rkL]; omega)
    have h1 : r (.inl (i, 1)) = r' (.inl (i, 1)) := h _ (by simp [rkL])
    rw [frN_tau, frN_tau, hF, grec_tau, grec_tau]
    cases g i with
    | tg q => simp [CTGate.xb, gcorr, BS5Compile.grec, h1]
    | _ => rfl
  · rfl

/-- The first location on `q` of a list of one-qubit locations, one per qubit of a list
containing `q`, is the location of `q`. -/
theorem firstPrep_map {Q L : Type} [DecidableEq Q] (h : Q → L × Op Q)
    (hs : ∀ q', (h q').2.supp = [q']) {q : Q} (hq : (h q).2 = .prep q) :
    ∀ l : List Q, q ∈ l → BS5Inj.FirstPrep (l.map h) q
  | [], hl => absurd hl List.not_mem_nil
  | q' :: l, hl => by
    simp only [List.map_cons, BS5Inj.FirstPrep, hs, List.mem_singleton]
    by_cases e : q = q'
    · subst e
      rw [ite_eq_left rfl]
      exact hq
    · rw [ite_eq_right e]
      exact firstPrep_map h hs hq l ((List.mem_cons.mp hl).resolve_left e)

/-- The first location on a qubit that is not a slot prepares it. -/
theorem firstPrep_wprog (q : ι ⊕ Fin k × Fin 3) (hq : q ∉ Set.range (wsq g)) :
    BS5Inj.FirstPrep (wprog g) q := by
  have hs : ∀ q' : ι ⊕ Fin k × Fin 3, (match q' with
      | .inl _ => Op.prep q'
      | .inr p => if isY (g p.1) p.2 || isA (g p.1) p.2 then Op.wait q' else Op.prep q').supp =
      [q'] := by
    rintro (q' | p)
    · rfl
    · simp only
      split <;> rfl
  have hp : ∀ q' : ι ⊕ Fin k × Fin 3, q' ∉ Set.range (wsq g) → (match q' with
      | .inl _ => Op.prep q'
      | .inr p => if isY (g p.1) p.2 || isA (g p.1) p.2 then Op.wait q' else Op.prep q') =
      Op.prep q' := by
    rintro (q' | p) hq'
    · rfl
    · simp only
      refine ite_eq_right ?_
      rw [Bool.or_eq_true, not_or]
      exact ⟨fun hY => hq' ⟨.inl ⟨p, hY⟩, rfl⟩, fun hA => hq' ⟨.inr ⟨p, hA⟩, rfl⟩⟩
  have hmem : q ∈ (Finset.univ : Finset (ι ⊕ Fin k × Fin 3)).toList :=
    Finset.mem_toList.mpr (Finset.mem_univ q)
  refine BS5Inj.firstPrep_append_of_first (firstPrep_map _ hs (hp q hq) _ hmem)
    ⟨_, List.mem_map.mpr ⟨q, hmem, rfl⟩, ?_⟩
  dsimp only
  rw [hs]
  exact List.mem_singleton_self q

/-- **The circuit of a word is well formed.** -/
theorem wf_wordF : (wordF g).WF where
  sorted := by
    change (wprog g).Pairwise fun x y => Sum.elim (fun _ => 0) (fun l => rkL l + 1) x.1 ≤
      Sum.elim (fun _ => 0) (fun l => rkL l + 1) y.1
    rw [wprog, List.pairwise_append, List.pairwise_map]
    refine ⟨?_, (BS5Compile.sorted_prog g).imp fun h => Nat.succ_le_succ h, ?_⟩
    · rw [wprep, List.pairwise_map]
      exact List.pairwise_of_forall fun _ _ => le_rfl
    · intro x hx y _
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      exact Nat.zero_le _
  causal f r r' s h := by
    rcases s with q | l
    · rfl
    · exact bas_tau_congr g _ l fun j hj => h (.inr j) (Nat.succ_lt_succ hj)
  fresh q hq := firstPrep_wprog g q hq

-- SKEL unit=g15.lf_word size=L route=gate_step, kfold_spec, bornLaw_aux with framed ancillas
/-- **A word on exact magic states with frame bits** (Gottesman, Section 13.2): when every
slot holds `Z^f |Y⟩` or `Z^f |A⟩` with the frame bits `f` told to the circuit, the outcome `y`
has the probability `|⟨y| g_k ⋯ g_1 |0…0⟩|²`. -/
theorem tol_wordF : (wordF g).Tol (fun B => B = ∅) fun y => ‖word g ket0 y‖ ^ 2 := by
  sorry

end BS5Fac
