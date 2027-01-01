/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryCirc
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
open CSSTower (Op Fault kprod qrec)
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
  | .idl _, a => decide (a = 0)

/-- The ancilla `a` of a gate holds `|A⟩`. -/
def isA : CTGate ι → Fin 3 → Bool
  | .tg _, a => decide (a = 0)
  | _, _ => false

omit [Fintype ι] [DecidableEq ι] in
/-- No ancilla holds both `|Y⟩` and `|A⟩`. -/
theorem not_isY_and_isA (G : CTGate ι) (a : Fin 3) : ¬ (isY G a = true ∧ isA G a = true) := by
  cases G <;> simp only [isY, isA, Bool.false_eq_true, and_false, not_false_eq_true]
  rintro ⟨h1, h2⟩
  rw [decide_eq_true_eq] at h1 h2
  exact absurd (h1.symm.trans h2) (by decide)

/-- **The record corrected by the frame bits `f` of the ancillas of a gate**, `F` the Pauli
frame before the gate: the outcome of every `|Y⟩` gadget is flipped by the frame bit of its
`|Y⟩`; in a `T` gate, the outcome of the `|Y⟩` gadget is flipped by the frame bit of `|A⟩`, and
by the frame bit of `|Y⟩` when the correction `S` is applied. The outcome of a `|Y⟩` measured in the
`X` basis is not flipped by its frame bit. -/
def gcorr : CTGate ι → (ι → F2) × (ι → F2) → (Fin 3 → Bool) → (Fin 6 → Bool) → Fin 6 → Bool
  | .had _, _, f, rr => fun j =>
    xor (rr j) (if j = 1 then f 0 else if j = 3 then f 1 else if j = 5 then f 2 else false)
  | .ph _, _, f, rr => fun j => xor (rr j) (decide (j = 1) && f 0)
  | .tg q, F, f, rr => fun j =>
    xor (rr j) (decide (j = 3) && xor (f 0) (!decide (F2.ofBool (rr 1) + F.1 q = 0) && f 1))
  | .cx _ _ _, _, _, rr => rr
  | .idl _, _, _, rr => rr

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
/-- Distinct slots are distinct qubits. -/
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
  | idl q => exact h j hj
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

/-- The first location on a qubit that is not a slot prepares it, whatever follows the first
locations. -/
theorem firstPrep_wprep_append
    (P : List (((ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι)) × Op (ι ⊕ Fin k × Fin 3)))
    (q : ι ⊕ Fin k × Fin 3) (hq : q ∉ Set.range (wsq g)) :
    BS5Inj.FirstPrep (wprep g ++ P) q := by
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

/-- The first location on a qubit that is not a slot prepares it. -/
theorem firstPrep_wprog (q : ι ⊕ Fin k × Fin 3) (hq : q ∉ Set.range (wsq g)) :
    BS5Inj.FirstPrep (wprog g) q :=
  firstPrep_wprep_append g _ q hq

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

/-! ### The law of the word on framed magic states -/

section Framed
open BS5Compile (magY dlt fr is2 sD teD kV hatW)
open MagicRealize (magA pst)

/-- The phase `PhaseTower.yPhase b` has norm one. -/
theorem norm_yPhase (b : Bool) : ‖PhaseTower.yPhase b‖ = 1 := by
  cases b <;> simp [PhaseTower.yPhase]

/-- **The `Z`-basis gadget on `Z^b |Y⟩`**: on a register in the frame `(x, z)`, the outcome `m`
acts as the outcome `m ⊕ b` of the gadget on `|Y⟩`, up to the phase `PhaseTower.yPhase b`. -/
theorem sZF_fr (q : ι) (m b : Bool) (x z : ι → F2) (φ : (ι → F2) → ℂ) :
    Qubit.onSite q (Matrix.diagonal fun d => magZ false b (F2.ofBool m + d)) *ᵥ fr x z φ =
      (PhaseTower.yPhase b * magY (F2.ofBool (xor m b) + x q)) • fr x (z
        + Pi.single q (F2.ofBool (xor m b) + x q))
        (Qubit.onSite q (Matrix.diagonal sD) *ᵥ φ) := by
  refine BS5Compile.diag_fr q _ _ _ _ x z (fun d => ?_) φ
  generalize x q = c
  rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    cases m <;> cases b <;>
    simp [magZ, magY, sD, PhaseTower.yPhase, show (1 : F2) + 1 = 0 from rfl] <;> ring_nf <;>
    simp [Complex.I_sq]

/-- The kernel of the `X`-type gadget on `Z^b |Y⟩` at the outcome `m` is that on `|Y⟩` at the
outcome `m ⊕ b`. -/
theorem kV_magZ (m b : Bool) : kV (magZ false b) (F2.ofBool m) = kV magY (F2.ofBool (xor m b)) := by
  ext d a
  cases m <;> cases b <;> simp [kV, magZ]

/-- The coefficient of the `X`-basis gadget on `Z^b |Y⟩` at the outcome `m` is that on `|Y⟩` at
the outcome `m ⊕ b`. -/
theorem hatW_magZ (m b : Bool) : hatW (magZ false b) (F2.ofBool m) =
  hatW magY (F2.ofBool (xor m b)) := by
  cases m <;> cases b <;> simp [hatW, magZ]

/-- **The injection of `Z^b |A⟩`**: on a register in the frame `(x, z)`, the outcome `m` acts as
the injection of `|A⟩` with the same outcome, the frame gaining `Z^b` on the qubit `q`. -/
theorem tZF_fr (q : ι) (m b : Bool) (x z : ι → F2) (φ : (ι → F2) → ℂ) :
    Qubit.onSite q (Matrix.diagonal fun d => magZ true b (F2.ofBool m + d)) *ᵥ fr x z φ =
      (F2.sign ℂ (F2.ofBool b * (F2.ofBool m + x q)) * magA (F2.ofBool m + x q)) • fr x (z +
        Pi.single q (F2.ofBool b))
        (Qubit.onSite q (Matrix.diagonal (teD (F2.ofBool m + x q))) *ᵥ φ) := by
  refine BS5Compile.diag_fr q _ _ _ _ x z (fun d => ?_) φ
  have hs : BS5Compile.om * (starRingEnd ℂ) BS5Compile.om = 1 := BS5Compile.om_mul_star
  generalize x q = c
  rcases F2.eq_zero_or_eq_one d with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    cases m <;> cases b <;>
    simp [magZ, BS5Compile.magA_eq, teD, show (1 : F2) + 1 = 0 from rfl] <;>
    linear_combination (-is2) * hs

/-- The framed magic states are unit vectors. -/
theorem sum_norm_magZ_sq (kind f : Bool) : ∑ a, ‖magZ kind f a‖ ^ 2 = 1 := by
  simp only [magZ, norm_mul, F2.norm_sign, one_mul]
  cases kind
  · exact BS5Compile.sum_norm_magY_sq
  · exact MagicRealize.sum_norm_magA_sq

/-- **The input state of the ancilla `a` of a gate with the frame bits `fa`**: `Z^f |Y⟩` or
`Z^f |A⟩` on a slot, `|0⟩` on an idle ancilla. -/
noncomputable def nuF (G : CTGate ι) (fa : Fin 3 → Bool) (a : Fin 3) : F2 → ℂ :=
  if isY G a then magZ false (fa a) else if isA G a then magZ true (fa a) else dlt 0

omit [Fintype ι] [DecidableEq ι] in
/-- The input states of the ancillas are unit vectors. -/
theorem sum_norm_nuF (G : CTGate ι) (fa : Fin 3 → Bool) (a : Fin 3) :
    ∑ b, ‖nuF G fa a b‖ ^ 2 = 1 := by
  simp only [nuF]
  split_ifs
  · exact sum_norm_magZ_sq _ _
  · exact sum_norm_magZ_sq _ _
  · exact BS5Compile.sum_norm_dlt 0

section GateStep

open BS5Compile

/-- **The Hadamard gadget with framed `|Y⟩` ancillas**, the bases chosen on the corrected
record. -/
theorem gate_hadF (q : ι) (i : Fin k) (F : (ι → F2) × (ι → F2)) (fa : Fin 3 → Bool)
    (rr mm : Fin 6 → Bool) (hrr : ∀ j, (CTGate.had q).isMeas j → rr j = mm j)
    (φ : (ι → F2) → ℂ) (ν : Fin k × Fin 3 → F2 → ℂ) (hν : ∀ a, ν (i, a) = magZ false (fa a)) :
    GateOut (.had q) i F (gcorr (.had q) F fa rr) mm φ ν := by
  obtain ⟨x, z⟩ := F
  have e1 : gcorr (.had q) (x, z) fa rr 1 = xor (mm 1) (fa 0) := by simp [gcorr, hrr 1 rfl]
  have e3 : gcorr (.had q) (x, z) fa rr 3 = xor (mm 3) (fa 1) := by simp [gcorr, hrr 3 rfl]
  have e5 : gcorr (.had q) (x, z) fa rr 5 = xor (mm 5) (fa 2) := by simp [gcorr, hrr 5 rfl]
  simp only [GateOut, gfold, kst, CTGate.ops, CTGate.bs, CTGate.gupd, CTGate.mat, e1, e3, e5]
  simp only [Matrix.cons_val, b03, b13, b23, b33, b43, b53, k_cnot, k_measZ, k_measX,
    Matrix.mulVec_smul]
  rw [dgZ_pst, hν 0, sZF_fr]
  simp only [pst_smul, Matrix.mulVec_smul]
  rw [vx_pst, Function.update_of_ne (by simp), hν 1, kV_magZ, v_fr]
  simp only [pst_smul, Matrix.mulVec_smul]
  rw [dgZ_pst, Function.update_of_ne (by simp), Function.update_of_ne (by simp), hν 2, sZF_fr]
  simp only [pst_smul, smul_smul]
  rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Qubit.onSite_mul, Qubit.onSite_mul,
    svs_fr, pst_smul, smul_smul]
  refine ⟨_, _, ?_, ?_, ?_, rfl⟩
  · simp only [norm_mul, mul_pow, norm_neg, F2.norm_sign, norm_bz_sq, norm_magY_sq, norm_cV_sq,
      norm_yPhase, Fin.prod_univ_six]
    simp (config := {decide := true}) only [CTGate.nrm, CTGate.isMeas]
    cases mm 0 <;> cases mm 2 <;> cases mm 4 <;> norm_num
  · intro p hp
    rw [Function.update_of_ne, Function.update_of_ne, Function.update_of_ne] <;>
      rintro rfl <;> exact hp rfl
  · intro a
    fin_cases a <;> simp [sum_norm_dlt, sum_norm_pmY]

/-- **The phase gadget with a framed `|Y⟩` ancilla**, the bases chosen on the corrected
record. -/
theorem gate_phF (q : ι) (i : Fin k) (F : (ι → F2) × (ι → F2)) (fa : Fin 3 → Bool)
    (rr mm : Fin 6 → Bool) (hrr : ∀ j, (CTGate.ph q).isMeas j → rr j = mm j)
    (φ : (ι → F2) → ℂ) (ν : Fin k × Fin 3 → F2 → ℂ) (hY : ν (i, 0) = magZ false (fa 0))
    (h1 : ν (i, 1) = dlt 0) (h2 : ν (i, 2) = dlt 0) :
    GateOut (.ph q) i F (gcorr (.ph q) F fa rr) mm φ ν := by
  obtain ⟨x, z⟩ := F
  have e1 : gcorr (.ph q) (x, z) fa rr 1 = xor (mm 1) (fa 0) := by simp [gcorr, hrr 1 rfl]
  simp only [GateOut, gfold, kst, CTGate.ops, CTGate.bs, CTGate.gupd, CTGate.mat, e1]
  simp only [Matrix.cons_val, k_cnot, k_measZ, k_wait, Matrix.mulVec_smul]
  rw [dgZ_pst, hY, sZF_fr]
  simp only [pst_smul, smul_smul]
  refine ⟨_, _, ?_, ?_, ?_, rfl⟩
  · simp only [norm_mul, mul_pow, norm_bz_sq, norm_magY_sq, norm_yPhase, Fin.prod_univ_six]
    simp (config := {decide := true}) only [CTGate.nrm, CTGate.isMeas]
    cases mm 0 <;> cases mm 2 <;> cases mm 3 <;> cases mm 4 <;> cases mm 5 <;> norm_num
  · intro p hp
    rw [Function.update_of_ne]
    rintro rfl
    exact hp rfl
  · intro a
    fin_cases a
    · simp [sum_norm_dlt]
    · simp [h1, sum_norm_dlt]
    · simp [h2, sum_norm_dlt]

/-- **The `T` gadget with framed `|A⟩` and `|Y⟩` ancillas**: the corrected record of the injection
chooses the basis of the `|Y⟩` gadget, and the frame bit of `|Y⟩` enters only when the correction
`S` is applied. -/
theorem gate_tgF (q : ι) (i : Fin k) (F : (ι → F2) × (ι → F2)) (fa : Fin 3 → Bool)
    (rr mm : Fin 6 → Bool) (hrr : ∀ j, (CTGate.tg q).isMeas j → rr j = mm j)
    (φ : (ι → F2) → ℂ) (ν : Fin k × Fin 3 → F2 → ℂ) (hA : ν (i, 0) = magZ true (fa 0))
    (hY : ν (i, 1) = magZ false (fa 1)) (h2 : ν (i, 2) = dlt 0) :
    GateOut (.tg q) i F (gcorr (.tg q) F fa rr) mm φ ν := by
  obtain ⟨x, z⟩ := F
  have e1 : gcorr (.tg q) (x, z) fa rr 1 = mm 1 := by simp [gcorr, hrr 1 rfl]
  have e3 : gcorr (.tg q) (x, z) fa rr 3 =
      xor (mm 3) (xor (fa 0) (!decide (F2.ofBool (mm 1) + x q = 0) && fa 1)) := by
    simp [gcorr, hrr 1 rfl, hrr 3 rfl]
  simp only [GateOut, gfold, kst, CTGate.ops, CTGate.bs, CTGate.gupd, CTGate.mat, CTGate.xb, e1,
    e3]
  simp only [Matrix.cons_val, b03, b13, b23, b33, b43, b53, Bool.false_and, Bool.true_and,
    k_cnot, k_measZ, k_wait, Matrix.mulVec_smul]
  rw [dgZ_pst, hA, tZF_fr]
  simp only [pst_smul, Matrix.mulVec_smul, smul_smul]
  by_cases he : F2.ofBool (mm 1) + x q = 0
  · simp only [he, decide_true, k_measX, ite_true, add_zero, Bool.not_true, Bool.false_and,
      Bool.xor_false]
    rw [dgX_pst, Function.update_of_ne (by simp), hY, sX_fr, teD_zero]
    simp only [pst_smul, smul_smul]
    rw [F2.ofBool_xor, add_comm (F2.ofBool (mm 3)), Pi.single_add, ← add_assoc]
    refine ⟨_, _, ?_, ?_, ?_, rfl⟩
    · simp only [norm_mul, mul_pow, norm_bz_sq, norm_magA_sq, F2.norm_sign, hatW_magZ,
        norm_hatW_magY_sq, norm_is2_sq, one_pow, mul_one, Fin.prod_univ_six]
      simp (config := {decide := true}) only [CTGate.nrm, CTGate.isMeas]
      cases mm 0 <;> cases mm 2 <;> cases mm 4 <;> cases mm 5 <;> norm_num
    · intro p hp
      rw [Function.update_of_ne, Function.update_of_ne] <;> rintro rfl <;> exact hp rfl
    · intro a
      fin_cases a <;> simp [h2, sum_norm_dlt, sum_norm_pmY]
  · simp only [he, decide_false, k_measZ, ite_false, Bool.not_false, Bool.true_and]
    rw [dgZ_pst, Function.update_of_ne (by simp), hY, sZF_fr]
    simp only [pst_smul, smul_smul]
    have he1 : F2.ofBool (mm 1) + x q = 1 := by
      rcases F2.eq_zero_or_eq_one (F2.ofBool (mm 1) + x q) with h | h
      · exact absurd h he
      · exact h
    rw [Matrix.mulVec_mulVec, Qubit.onSite_mul, he1, sD_teD_one, add_assoc z, ← Pi.single_add]
    have hz : F2.ofBool (fa 0) + (F2.ofBool (mm 3 ^^ fa 1) + x q) =
      F2.ofBool (mm 3 ^^ (fa 0 ^^ fa 1)) + x q := by
      simp only [F2.ofBool_xor]
      ring
    rw [hz]
    refine ⟨_, _, ?_, ?_, ?_, rfl⟩
    · simp only [norm_mul, mul_pow, norm_bz_sq, norm_magA_sq, norm_magY_sq, norm_yPhase,
        F2.norm_sign, Fin.prod_univ_six]
      simp (config := {decide := true}) only [CTGate.nrm, CTGate.isMeas]
      cases mm 0 <;> cases mm 2 <;> cases mm 4 <;> cases mm 5 <;> norm_num
    · intro p hp
      rw [Function.update_of_ne, Function.update_of_ne] <;> rintro rfl <;> exact hp rfl
    · intro a
      fin_cases a <;> simp [h2, sum_norm_dlt]

/-- **One gate through its gadget with framed magic states**: on a product state with the
register in the frame `F` and the ancillas of the gate in their input states with the frame bits
`fa`, the six locations, with the bases chosen on the corrected record, apply the gate up to the
new frame computed on the corrected record. -/
theorem gate_stepF (G : CTGate ι) (i : Fin k) (F : (ι → F2) × (ι → F2)) (fa : Fin 3 → Bool)
    (rr mm : Fin 6 → Bool) (hrr : ∀ j, G.isMeas j → rr j = mm j) (φ : (ι → F2) → ℂ)
    (ν : Fin k × Fin 3 → F2 → ℂ) (hν : ∀ a, ν (i, a) = nuF G fa a) :
    GateOut G i F (gcorr G F fa rr) mm φ ν := by
  cases G with
  | had q => exact gate_hadF q i F fa rr mm hrr φ ν fun a => by rw [hν]; simp [nuF, isY]
  | ph q =>
    refine gate_phF q i F fa rr mm hrr φ ν ?_ ?_ ?_ <;> rw [hν] <;> simp [nuF, isY, isA]
  | tg q =>
    refine gate_tgF q i F fa rr mm hrr φ ν ?_ ?_ ?_ <;> rw [hν] <;> simp [nuF, isY, isA]
  | cx a b h =>
    exact gate_cx a b h i F rr mm φ ν fun a' => by rw [hν]; simp [nuF, isY, isA, CTGate.nu0]
  | idl q =>
    refine gate_idl q i F rr mm hrr φ ν (fun y => ?_) ?_ ?_ <;> rw [hν]
    · obtain ⟨m, rfl⟩ : ∃ m : Bool, F2.ofBool m = y := by
        rcases F2.eq_zero_or_eq_one y with rfl | rfl
        exacts [⟨false, rfl⟩, ⟨true, rfl⟩]
      rw [show nuF (.idl q) fa 0 = magZ false (fa 0) by simp [nuF, isY], hatW_magZ]
      exact norm_hatW_magY_sq _
    · simp [nuF, isY, isA]
    · simp [nuF, isY, isA]

end GateStep

section Fold

open BS5Compile


/-- **The input states of the ancillas of the word with the frame bits `f`.** -/
noncomputable def nuInF (f : Fin k × Fin 3 → Bool) (p : Fin k × Fin 3) : F2 → ℂ :=
  nuF (g p.1) (fun a => f (p.1, a)) p.2

/-- **The gadgets of the first `n` gates on framed magic states**: with the bases chosen on the
record `r` corrected by the frame bits `f` (`r` agreeing with the outcomes `m` at the
measurements), the gadgets apply the word up to the frame `frF g f r n`, with a scalar of
squared norm the product of the weights. -/
theorem kfold_specF (f : Fin k × Fin 3 → Bool) (r m : Fin k × Fin 6 ⊕ ι → Bool)
    (hr : ∀ i j, (g i).isMeas j → r (.inl (i, j)) = m (.inl (i, j))) (ψ : (ι → F2) → ℂ) :
    ∀ n, n ≤ k → ∃ (C : ℂ) (ν' : Fin k × Fin 3 → F2 → ℂ),
      ‖C‖ ^ 2 = ∏ p : Fin k × Fin 6, (if p.1.val < n then (g p.1).nrm p.2 (m (.inl p)) else 1) ∧
      (∀ p, n ≤ p.1.val → ν' p = nuInF g f p) ∧ (∀ p, ∑ b, ‖ν' p b‖ ^ 2 = 1) ∧
      kfold g (tau g f r) m n (pst ψ (nuInF g f)) =
        C • pst (fr (frF g f r n).1 (frF g f r n).2 (wv g n ψ)) ν'
  | 0, _ => ⟨1, nuInF g f, by simp, fun _ _ => rfl, fun p => sum_norm_nuF _ _ _, by
      simp [kfold, frF, wv, fr_zero]⟩
  | n + 1, hn => by
    obtain ⟨C, ν', hC, hν', hu, he⟩ := kfold_specF f r m hr ψ n (Nat.le_of_succ_le hn)
    have hlt : n < k := hn
    set i : Fin k := ⟨n, hlt⟩
    obtain ⟨C', ν'', hC', hν1, hν2, he'⟩ := gate_stepF (g i) i (frF g f r n)
      (fun a => f (i, a)) (grec r i) (grec m i) (fun j hj => hr i j hj) (wv g n ψ) ν'
      (fun a => hν' (i, a) le_rfl)
    refine ⟨C * C', ν'', ?_, ?_, ?_, ?_⟩
    · rw [norm_mul, mul_pow, hC, hC', prod_ite_succ _ hlt]
      rfl
    · intro p hp
      have hpi : p.1 ≠ i := fun e => by
        have := congrArg Fin.val e
        simp only [i] at this
        omega
      rw [hν1 p hpi, hν' p (by omega)]
    · intro p
      by_cases hpi : p.1 = i
      · obtain ⟨p1, p2⟩ := p
        simp only at hpi
        subst hpi
        exact hν2 p2
      · rw [hν1 p hpi]
        exact hu p
    · have hk : kfold g (tau g f r) m (n + 1) (pst ψ (nuInF g f)) =
          gfold (g i) i ((g i).bs ((g i).xb (frN g (tau g f r) n) (grec (tau g f r) i)))
            (grec m i) (kfold g (tau g f r) m n (pst ψ (nuInF g f))) := by
        rw [kfold, take_finRange_succ hlt, List.foldl_append]
        rfl
      have hx : (g i).xb (frN g (tau g f r) n) (grec (tau g f r) i) =
          (g i).xb (frF g f r n) (gcorr (g i) (frF g f r n) (fun a => f (i, a)) (grec r i)) := by
        rw [frN_tau]
        rfl
      have hf : frF g f r (n + 1) = (g i).gupd (frF g f r n)
          (gcorr (g i) (frF g f r n) (fun a => f (i, a)) (grec r i)) := frF_succ g f r hlt
      have hw : wv g (n + 1) ψ = (g i).mat *ᵥ wv g n ψ := by
        rw [wv, take_finRange_succ hlt, List.foldl_append]
        rfl
      rw [hk, hx, he, gfold_smul, he', smul_smul, hf, hw]

end Fold

section Law

open BS5Compile MagicRealize CSSTower


omit [Fintype ι] in
/-- **The bases of the word read the record at the measurements only.** -/
theorem bas_tau_meas (f : Fin k × Fin 3 → Bool) {r r' : Fin k × Fin 6 ⊕ ι → Bool}
    (h : ∀ i j, (g i).isMeas j → r (.inl (i, j)) = r' (.inl (i, j))) :
    BS5Compile.bas g (tau g f r) = BS5Compile.bas g (tau g f r') := by
  funext l
  rcases l with ⟨i, j⟩ | q
  · simp only [BS5Compile.bas]
    refine bs_congr _ j fun hj => ?_
    subst hj
    rw [frN_tau, frN_tau, frF_congr g f _ fun i' _ j' hj' => h i' j' hj', grec_tau, grec_tau]
    have h1 := h i 1
    cases hg : g i with
    | tg q => simp [CTGate.xb, gcorr, BS5Compile.grec, h1 (by rw [hg]; rfl)]
    | _ => rfl
  · rfl

/-- **The weights of the branches sum to one** over the outcomes, the register outcomes being
corrected by the frame with the frame bits. -/
theorem sum_weightsF (f : Fin k × Fin 3 → Bool) (y : ι → F2) :
    ∑ m : Fin k × Fin 6 ⊕ ι → Bool, (if (fun q => F2.ofBool (m (.inr q))) + (frF g f m k).1 = y then
      ∏ p : Fin k × Fin 6, (g p.1).nrm p.2 (m (.inl p)) else 0) = 1 := by
  rw [MagicRealize.sum_sumArrow]
  have hX : ∀ (u : Fin k × Fin 6 → Bool) (v : ι → Bool),
      frF g f (Sum.elim u v) k = frF g f (Sum.elim u fun _ => false) k :=
    fun u v => frF_congr g f k fun _ _ _ _ => rfl
  have e : ∀ u : Fin k × Fin 6 → Bool, ∑ v : ι → Bool,
      (if (fun q => F2.ofBool (Sum.elim u v (.inr q))) + (frF g f (Sum.elim u v) k).1 = y then
        ∏ p : Fin k × Fin 6, (g p.1).nrm p.2 (Sum.elim u v (.inl p)) else 0) =
      ∏ p : Fin k × Fin 6, (g p.1).nrm p.2 (u p) := by
    intro u
    simp only [Sum.elim_inl, Sum.elim_inr, hX]
    set X := (frF g f (Sum.elim u fun _ => false) k).1
    have h : ∀ v : ι → Bool, (if (fun q => F2.ofBool (v q)) + X = y then
        ∏ p : Fin k × Fin 6, (g p.1).nrm p.2 (u p) else 0) =
        (∏ p : Fin k × Fin 6, (g p.1).nrm p.2 (u p)) *
          (if (fun q => F2.ofBool (v q)) = y + X then 1 else 0) := by
      intro v
      have hiff : (fun q => F2.ofBool (v q)) + X = y ↔ (fun q => F2.ofBool (v q)) = y + X := by
        constructor
        · intro h; rw [← h, add_assoc, F2.vec_add_self, add_zero]
        · intro h; rw [h, add_assoc, F2.vec_add_self, add_zero]
      by_cases hv : (fun q => F2.ofBool (v q)) = y + X
      · rw [ite_eq_left (hiff.mpr hv), ite_eq_left hv, mul_one]
      · rw [ite_eq_right fun h => hv (hiff.mp h), ite_eq_right hv, mul_zero]
    rw [Finset.sum_congr rfl fun v _ => h v, ← Finset.mul_sum, sum_bf_eq, mul_one]
  rw [Finset.sum_congr rfl fun u _ => e u,
    ← Fintype.prod_sum (κ := fun _ => Bool) (fun (p : Fin k × Fin 6) (b : Bool) =>
      (g p.1).nrm p.2 b),
    Finset.prod_eq_one fun p _ => CTGate.sum_nrm _ _]

/-- One preparation in `|0⟩`, on a vector that vanishes unless its qubit is `0`: the identity on
the outcome `0`, zero on the outcome `1`. -/
theorem kraus_prep_mulVec {Q : Type} [Fintype Q] [DecidableEq Q] (q : Q) (b : Bool)
    (v : (Q → F2) → ℂ) (hv : ∀ σ : Q → F2, σ q ≠ 0 → v σ = 0) :
    kraus false (.prep q) 0 b *ᵥ v = if b then 0 else v := by
  have hP : Pauli.measProj (Pauli.Z q) (F2.ofBool b) *ᵥ v = if b then 0 else v := by
    funext σ
    rw [measZ_mulVec]
    by_cases h : σ q = 0
    · cases b <;> simp [h]
    · cases b <;> simp [h, hv σ h]
  simp only [kraus, baseKraus, STower.faultX_zero, STower.faultZ_zero, toF_zero, pmat_zero_zero,
    Matrix.one_mul, Bool.false_eq_true, ite_false]
  rw [← Matrix.mulVec_mulVec, hP]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [toF_single, F2.ofBool_false, Pi.single_zero, pmat_zero_zero, Matrix.one_mulVec]
  · simp

omit [Fintype ι] [DecidableEq ι] in
/-- A register qubit is not a slot. -/
theorem inl_notMem_range_wsq (q : ι) : (Sum.inl q : ι ⊕ Fin k × Fin 3) ∉ Set.range (wsq g) := by
  rintro ⟨s | s, hs⟩ <;> exact Sum.inr_ne_inl hs

omit [Fintype ι] [DecidableEq ι] in
/-- An ancilla is a slot exactly when it holds `|Y⟩` or `|A⟩`. -/
theorem inr_mem_range_wsq (p : Fin k × Fin 3) :
    (Sum.inr p : ι ⊕ Fin k × Fin 3) ∈ Set.range (wsq g) ↔
      (isY (g p.1) p.2 || isA (g p.1) p.2) = true := by
  constructor
  · rintro ⟨⟨p', h⟩ | ⟨p', h⟩, hs⟩ <;> obtain rfl := Sum.inr_injective hs <;> simp [h]
  · intro h
    rcases Bool.or_eq_true _ _ ▸ h with hY | hA
    · exact ⟨.inl ⟨p, hY⟩, rfl⟩
    · exact ⟨.inr ⟨p, hA⟩, rfl⟩

/-- A product of locations on a zero vector. -/
theorem foldl_mulVec_zero {Q α : Type} [Fintype Q] [DecidableEq Q]
    (K : α → Matrix (Q → F2) (Q → F2) ℂ) :
    ∀ P : List α, P.foldl (fun v x => K x *ᵥ v) 0 = 0
  | [] => rfl
  | x :: P => by rw [List.foldl_cons, Matrix.mulVec_zero, foldl_mulVec_zero K P]

/-- **One-qubit preparations and waits, one per qubit of a list**, on a vector that vanishes
unless the prepared qubits are `0`: the identity when every outcome is `0`, zero otherwise. -/
theorem foldl_prepWait {Q L : Type} [Fintype Q] [DecidableEq Q] (h : Q → L × Op Q)
    (β m : L → Bool) (P : Q → Prop)
    (hh : ∀ q, (h q).2 = .wait q ∨ ((h q).2 = .prep q ∧ β (h q).1 = false ∧ P q)) :
    ∀ (l : List Q) (v : (Q → F2) → ℂ), (∀ q, P q → ∀ σ : Q → F2, σ q ≠ 0 → v σ = 0) →
      (l.map h).foldl (fun v x => kraus (β x.1) x.2 ((0 : L → Fault) x.1) (m x.1) *ᵥ v) v =
        if ∀ q ∈ l, m (h q).1 = false then v else 0
  | [], v, _ => by simp
  | q :: l, v, hv => by
    have hs : kraus (β (h q).1) (h q).2 ((0 : L → Fault) (h q).1) (m (h q).1) *ᵥ v =
        if m (h q).1 then 0 else v := by
      rw [Pi.zero_apply]
      rcases hh q with hw | ⟨hp, hb, hP⟩
      · rw [hw, k_wait]
        cases m (h q).1 <;> simp [bz]
      · rw [hp, hb]
        exact kraus_prep_mulVec q _ v (hv q hP)
    rw [List.map_cons, List.foldl_cons, hs]
    by_cases hm : m (h q).1 = true
    · rw [ite_eq_left hm, foldl_prepWait h β m P hh l 0 fun _ _ _ _ => rfl]
      simp [hm]
    · rw [ite_eq_right hm, foldl_prepWait h β m P hh l v hv]
      simp only [Bool.not_eq_true] at hm
      simp [hm]

/-- **The Kraus operator of a branch of the word**, on a vector that vanishes unless the qubits
that are not slots are `0`: the first locations are the identity when their outcomes are `0`,
and the branch vanishes otherwise. -/
theorem kprod_wprog_mulVec (β m : (ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι) → Bool)
    (hβ : ∀ q, β (.inl q) = false) (v : (ι ⊕ Fin k × Fin 3 → F2) → ℂ)
    (hv : ∀ q, q ∉ Set.range (wsq g) → ∀ σ : ι ⊕ Fin k × Fin 3 → F2, σ q ≠ 0 → v σ = 0) :
    kprod β 0 (wprog g) m *ᵥ v = if ∀ q, m (.inl q) = false then
      kprod (fun l => β (.inr l)) 0 (progG g ++ BS5Compile.progM) (fun l => m (.inr l)) *ᵥ v
    else 0 := by
  rw [kprod, foldl_mul_mulVec, Matrix.one_mulVec, wprog, List.foldl_append, wprep,
    foldl_prepWait _ β m (fun q => q ∉ Set.range (wsq g)) ?_ _ v hv, List.foldl_map]
  · simp only [Finset.mem_toList, Finset.mem_univ, true_implies]
    split_ifs
    · rw [kprod, foldl_mul_mulVec, Matrix.one_mulVec]
      rfl
    · exact foldl_mulVec_zero _ _
  · rintro (q | p)
    · exact .inr ⟨rfl, hβ _, inl_notMem_range_wsq g q⟩
    · by_cases hs : (isY (g p.1) p.2 || isA (g p.1) p.2) = true
      · exact .inl (ite_eq_left hs)
      · refine .inr ⟨ite_eq_right hs, hβ _, ?_⟩
        rw [inr_mem_range_wsq]
        exact hs

/-- **The record of a gadget measurement of the word is its outcome.** -/
theorem qrec_wprog_gadget (β m : (ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι) → Bool) (i : Fin k)
    (j : Fin 6) (h : (g i).isMeas j) :
    qrec β 0 (wprog g) m (.inr (.inl (i, j))) = m (.inr (.inl (i, j))) := by
  obtain ⟨q, hq⟩ := ops_meas (g i) i j h
  refine qrec_meas β m (.inr (.inl (i, j))) q _ 0 (nodup_wprog g)
    (List.mem_append_right _ (List.mem_map.mpr ⟨(.inl (i, j), .meas q),
      List.mem_append_left _ (List.mem_map.mpr ⟨(i, j), List.mem_product.mpr
        ⟨List.mem_finRange i, List.mem_finRange j⟩, ?_⟩), rfl⟩))
  rw [hq]

/-- **The record of a final measurement of the word is its outcome.** -/
theorem qrec_wprog_final (β m : (ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι) → Bool) (q : ι) :
    qrec β 0 (wprog g) m (.inr (.inr q)) = m (.inr (.inr q)) :=
  qrec_meas β m (.inr (.inr q)) (.inl q) _ 0 (nodup_wprog g)
    (List.mem_append_right _ (List.mem_map.mpr ⟨(.inr q, .meas (.inl q)),
      List.mem_append_right _ (List.mem_map.mpr ⟨q, by simp, rfl⟩), rfl⟩))

/-- The input of the word vanishes unless the qubits that are not slots are `0`. -/
theorem inVec_wordF_eq_zero (w : (wordF g).S → F2 → ℂ) (q : ι ⊕ Fin k × Fin 3)
    (hq : q ∉ Set.range (wsq g)) (σ : ι ⊕ Fin k × Fin 3 → F2) (hσ : σ q ≠ 0) :
    (wordF g).inVec w σ = 0 := by
  simp only [FCirc.inVec]
  rw [ite_eq_right fun h => hσ (h q hq), mul_zero]

/-- **The input of the word on framed magic states**: the register and the idle ancillas in
`|0⟩`, the framed magic states on the ancillas of the gates. -/
theorem inVec_wordF (f : (wordF g).S → Bool) :
    (wordF g).inVec (fun s => magZ ((wordF g).kind s) (f s))
      = pst (Pi.single 0 1) (nuInF g (fx g f)) := by
  funext σ
  have hn : ∀ p : Fin k × Fin 3, (Sum.inr p : ι ⊕ Fin k × Fin 3) ∉ Set.range (wsq g) →
      nuInF g (fx g f) p = dlt 0 := by
    intro p hp
    rw [inr_mem_range_wsq, Bool.or_eq_true, not_or] at hp
    simp [nuInF, nuF, hp.1, hp.2]
  simp only [FCirc.inVec, pst]
  by_cases hσ : ∀ q, q ∉ Set.range (wsq g) → σ q = 0
  · rw [ite_eq_left (show ∀ q ∉ Set.range (wordF g).sq, σ q = 0 from hσ), mul_one]
    have h0 : (fun q => σ (.inl q)) = 0 := funext fun q => hσ _ (inl_notMem_range_wsq g q)
    rw [h0, Pi.single_apply, ite_eq_left rfl, one_mul]
    have he : ∀ s : WY g ⊕ WA g,
        wsq g s = .inr (Sum.elim (fun p => p.val) (fun p => p.val) s) := by
      rintro (s | s) <;> rfl
    refine Fintype.prod_of_injective (Sum.elim (fun p => p.val) fun p => p.val)
      (fun s s' h => wsq_injective g (by rw [he, he, h])) _ _ (fun p hp => ?_) ?_
    · have hp' : (Sum.inr p : ι ⊕ Fin k × Fin 3) ∉ Set.range (wsq g) := by
        rintro ⟨s, hs⟩
        exact hp ⟨s, Sum.inr_injective ((he s).symm.trans hs)⟩
      rw [hn p hp', hσ _ hp']
      simp [dlt]
    · rintro (⟨p, hp⟩ | ⟨p, hp⟩)
      · change magZ false (f (.inl ⟨p, hp⟩)) (σ (.inr p)) = nuInF g (fx g f) p (σ (.inr p))
        simp [nuInF, nuF, fx, hp]
        rfl
      · have hY : isY (g p.1) p.2 = false := by
          by_contra h
          exact not_isY_and_isA _ _ ⟨Bool.not_eq_false _ ▸ h, hp⟩
        change magZ true (f (.inr ⟨p, hp⟩)) (σ (.inr p)) = nuInF g (fx g f) p (σ (.inr p))
        simp [nuInF, nuF, fx, hp, hY]
        rfl
  · push Not at hσ
    obtain ⟨q, hq, hσq⟩ := hσ
    rw [ite_eq_right fun h => hσq (h q hq), mul_zero]
    rcases q with q | p
    · rw [Pi.single_apply, ite_eq_right fun h => hσq (congrFun h q), zero_mul]
    · rw [Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hn p hq, dlt, hσq]), mul_zero]

/-- **The branch `m` of the word on framed magic states**: zero unless the first locations give
`0`; otherwise the weight of the gadget outcomes, if the corrected register outcome is `x`, times
the probability of `x` for the word. -/
theorem term_wordF (f : (wordF g).S → Bool) (x : ι → F2)
    (m : (ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι) → Bool) :
    (if (wordF g).ro f (qrec (fun _ => false) 0 (wprog g) m) = x then
      ∑ σ, ‖(kprod (L := (ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι))
        ((wordF g).bas f (qrec (fun _ => false) 0 (wprog g) m)) 0 (wprog g) m *ᵥ
        (wordF g).inVec (fun s => magZ ((wordF g).kind s) (f s))) σ‖ ^ 2 else 0) =
      (if ∀ q, m (.inl q) = false then
        (if (fun q => F2.ofBool (m (.inr (.inr q)))) + (frF g (fx g f) (fun l => m (.inr l)) k).1 =
          x
          then ∏ p : Fin k × Fin 6, (g p.1).nrm p.2 (m (.inr (.inl p))) else 0) else 0) *
        ‖word g (Pi.single 0 1) x‖ ^ 2 := by
  have hmeas : ∀ i j, (g i).isMeas j →
      qrec (fun _ => false) 0 (wprog g) m (.inr (.inl (i, j))) = m (.inr (.inl (i, j))) :=
    fun i j h => qrec_wprog_gadget g _ m i j h
  have hF : frF g (fx g f) (fun l => qrec (fun _ => false) 0 (wprog g) m (.inr l)) k =
      frF g (fx g f) (fun l => m (.inr l)) k :=
    frF_congr g _ k fun i _ j hj => hmeas i j hj
  have hro : (wordF g).ro f (qrec (fun _ => false) 0 (wprog g) m) =
      (fun q => F2.ofBool (m (.inr (.inr q)))) + (frF g (fx g f) (fun l => m (.inr l)) k).1 := by
    funext q
    change F2.ofBool (qrec (fun _ => false) 0 (wprog g) m (.inr (.inr q))) +
      (BS5Compile.frN g (tau g (fx g f) fun l => qrec (fun _ => false) 0 (wprog g) m (.inr l))
        k).1 q = _
    rw [frN_tau, hF, qrec_wprog_final]
    rfl
  have hv := inVec_wordF_eq_zero g fun s => magZ ((wordF g).kind s) (f s)
  rw [hro, kprod_wprog_mulVec g ((wordF g).bas f (qrec (fun _ => false) 0 (wprog g) m)) m
    (fun _ => rfl) _ hv]
  by_cases h0 : ∀ q, m (.inl q) = false
  · rw [ite_eq_left h0, ite_eq_left h0]
    by_cases hy : (fun q => F2.ofBool (m (.inr (.inr q)))) + (frF g (fx g f) (fun l => m (.inr l))
      k).1 = x
    · rw [ite_eq_left hy, ite_eq_left hy]
      have hb : BS5Compile.bas g (tau g (fx g f) fun l =>
          qrec (fun _ => false) 0 (wprog g) m (.inr l)) =
          BS5Compile.bas g (tau g (fx g f) fun l => m (.inr l)) :=
        bas_tau_meas g _ fun i j hj => hmeas i j hj
      obtain ⟨C, ν', hC, -, hu, he⟩ := kfold_specF g (fx g f) (fun l => m (.inr l))
        (fun l => m (.inr l)) (fun _ _ _ => rfl) (Pi.single 0 1) k le_rfl
      have hk := BS5Compile.krausOf_mulVec g (tau g (fx g f) fun l => m (.inr l))
        (fun l => m (.inr l)) (pst (Pi.single 0 1) (nuInF g (fx g f)))
      change kprod (BS5Compile.bas g (tau g (fx g f) fun l => m (.inr l))) 0
        (BS5Compile.progG g ++ BS5Compile.progM) (fun l => m (.inr l)) *ᵥ _ = _ at hk
      have hs : ∑ σ, ‖(kprod (BS5Compile.bas g (tau g (fx g f) fun l =>
          qrec (fun _ => false) 0 (wprog g) m (.inr l))) 0 (BS5Compile.progG g ++ BS5Compile.progM)
            (fun l => m (.inr l)) *ᵥ pst (Pi.single 0 1) (nuInF g (fx g f))) σ‖ ^ 2 =
          ∑ s : ι ⊕ Fin k × Fin 3 → F2, ‖(if ∀ q, s (.inl q) = F2.ofBool (m (.inr (.inr q))) then
            (C • pst (fr (frF g (fx g f) (fun l => m (.inr l)) k).1
              (frF g (fx g f) (fun l => m (.inr l)) k).2 (wv g k (Pi.single 0 1))) ν') s else 0)‖ ^
                2 := by
        rw [hb]
        erw [hk]
        rw [he]
      rw [inVec_wordF g f]
      erw [hs]
      rw [sum_norm_proj_pst, Finset.prod_eq_one fun p _ => hu p, mul_one, hC, norm_fr, wv_k, hy]
      congr 1
      exact Finset.prod_congr rfl fun p _ => ite_eq_left p.1.isLt
    · rw [ite_eq_right hy, ite_eq_right hy, zero_mul]
  · rw [ite_eq_right h0, ite_eq_right h0, zero_mul]
    simp

/-- **The branches of the word on framed magic states** sum to the probability of `x`. -/
theorem sum_term_wordF (f : Fin k × Fin 3 → Bool) (x : ι → F2) :
    ∑ m : (ι ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ ι) → Bool,
      (if ∀ q, m (.inl q) = false then
        (if (fun q => F2.ofBool (m (.inr (.inr q)))) + (frF g f (fun l => m (.inr l)) k).1 = x
          then ∏ p : Fin k × Fin 6, (g p.1).nrm p.2 (m (.inr (.inl p))) else 0) else 0) *
        ‖word g (Pi.single 0 1) x‖ ^ 2 = ‖word g (Pi.single 0 1) x‖ ^ 2 := by
  rw [← Finset.sum_mul, MagicRealize.sum_sumArrow, Finset.sum_eq_single (fun _ => false)]
  · simp only [Sum.elim_inl, Sum.elim_inr, implies_true, ↓reduceIte]
    exact (congrArg (· * ‖word g (Pi.single 0 1) x‖ ^ 2) (sum_weightsF g f x)).trans (one_mul _)
  · intro u _ hu
    have h : ¬ ∀ q, u q = false := fun h => hu (funext h)
    simp only [Sum.elim_inl, h, ite_false, Finset.sum_const_zero]
  · simp

end Law

end Framed

/-- **A word on exact magic states with frame bits** (Gottesman, Section 13.2): when every
slot holds `Z^f |Y⟩` or `Z^f |A⟩` with the frame bits `f` told to the circuit, the outcome `y`
has the probability `|⟨y| g_k ⋯ g_1 |0…0⟩|²`. -/
theorem tol_wordF : (wordF g).Tol (fun B => B = ∅) fun y => ‖word g (Pi.single 0 1) y‖ ^ 2 := by
  rintro B rfl f w hw x
  obtain rfl : w = fun s => magZ ((wordF g).kind s) (f s) :=
    funext fun s => hw s (Finset.notMem_empty s)
  rw [FCirc.sum_norm_inVec_sq, Finset.prod_eq_one fun s _ => sum_norm_magZ_sq _ _, mul_one]
  unfold FCirc.lawOn
  have hq : ∀ r m, qrec ((wordF g).bas f r) 0 (wordF g).prog m =
      qrec (fun _ => false) 0 (wordF g).prog m := fun r m => BS5Compile.qrec_basis _ _ _ _
  simp only [hq]
  refine (MagicRealize.sum_record_swap ((wordF g).ro f)
    (fun m => qrec (fun _ => false) 0 (wordF g).prog m)
    (fun r m => ∑ σ, ‖(kprod ((wordF g).bas f r) 0 (wordF g).prog m *ᵥ
      (wordF g).inVec fun s => magZ ((wordF g).kind s) (f s)) σ‖ ^ 2) x).trans ?_
  exact (Finset.sum_congr rfl fun m _ => term_wordF g f x m).trans (sum_term_wordF g (fx g f) x)

end BS5Fac
