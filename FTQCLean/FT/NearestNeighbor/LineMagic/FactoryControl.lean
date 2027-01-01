/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.NearestNeighbor.LineMagic.FactoryTolerant
import FTQCLean.FT.Tower.Scheduling.TimeOrder

/-!
# Words with gates that depend on measurement outcomes, as circuits with magic slots

Gottesman, Definition 10.1 and Section 13.2. In `BS5Fac.wordF` the gates are fixed and every qubit
of the register is measured at the end. Here the qubit `q` of the register is measured after the
gate `τ q`, and the gates depend on the outcomes `u` of the measurements: `W u i` is the gate `i`.
It depends only on outcomes that are known before it, and its locations do not depend on `u`:
switching between the phase gate `S` and the identity changes only the basis of a measurement
(`BS5Compile.CTGate.idl`).

The circuit `BS5Fac.ctlF` has the locations of `wordF (W 0)` in the order of time. Its controller
computes the outcomes `u` from the record, one after the other (`BS5Fac.dec`), and chooses the bases
of the word `W u`. A record with the outcomes `u` has the probability that it has in the circuit of
the fixed word `W u`. So the outcomes are `u` with the probability that the word `W u` gives the
outcome `u`.

## Main definitions

* `BS5Fac.shape`: a gate up to the switch between `S` and the identity.
* `BS5Fac.Ctl`: the condition on the gates `W` and the times `τ`.
* `BS5Fac.dec`: the outcomes that the controller computes.
* `BS5Fac.ctlF`: the circuit.

## Main statements

* `BS5Fac.wf_ctlF`: the circuit is well formed, so its bases depend on earlier outcomes only.
* `BS5Fac.tol_ctlF`: its outcome distribution on exact magic states with frame bits.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1, Sections 13.2 and 13.4.
-/

open Finset Matrix
open CSSTower (Op Fault kprod qrec)
open BS5Compile (CTGate progG progM grec word rkL)

set_option synthInstance.maxSize 1024

namespace BS5Fac

variable {κ : Type} [Fintype κ] [DecidableEq κ] {k : ℕ}

/-! ### The locations of a gate -/

/-- A gate up to the switch between the phase gate `S` and the identity, which have the same
locations. -/
def shape : CTGate κ → CTGate κ
  | .idl q => .ph q
  | G => G

omit [Fintype κ] [DecidableEq κ] in
theorem ops_shape (i : Fin k) (G : CTGate κ) : CTGate.ops i (shape G) = CTGate.ops i G := by
  cases G <;> rfl

omit [Fintype κ] [DecidableEq κ] in
theorem isY_shape (G : CTGate κ) : isY (shape G) = isY G := by
  cases G <;> rfl

omit [Fintype κ] [DecidableEq κ] in
theorem isA_shape (G : CTGate κ) : isA (shape G) = isA G := by
  cases G <;> rfl

section Shape

variable {g g' : Fin k → CTGate κ} (h : ∀ i, shape (g i) = shape (g' i))

include h

omit [Fintype κ] [DecidableEq κ] in
theorem ops_eq_of_shape (i : Fin k) : CTGate.ops i (g i) = CTGate.ops i (g' i) := by
  rw [← ops_shape, h, ops_shape]

omit [Fintype κ] [DecidableEq κ] in
theorem isY_eq_of_shape (i : Fin k) : isY (g i) = isY (g' i) := by
  rw [← isY_shape, h, isY_shape]

omit [Fintype κ] [DecidableEq κ] in
theorem isA_eq_of_shape (i : Fin k) : isA (g i) = isA (g' i) := by
  rw [← isA_shape, h, isA_shape]

omit [Fintype κ] [DecidableEq κ] in
theorem progG_eq_of_shape : progG g = progG g' :=
  List.map_congr_left fun p _ => by rw [ops_eq_of_shape h]

omit [DecidableEq κ] in
theorem wprep_eq_of_shape : wprep g = wprep g' :=
  List.map_congr_left fun q _ => by
    rcases q with q | p
    · rfl
    · simp only [isY_eq_of_shape h, isA_eq_of_shape h]

omit [DecidableEq κ] in
theorem wprog_eq_of_shape : wprog g = wprog g' := by
  rw [wprog, wprog, wprep_eq_of_shape h, progG_eq_of_shape h]

omit [Fintype κ] [DecidableEq κ] in
theorem nuInF_eq_of_shape (φ : Fin k × Fin 3 → Bool) : nuInF g φ = nuInF g' φ := by
  funext p
  simp only [nuInF, nuF, isY_eq_of_shape h, isA_eq_of_shape h]

end Shape

/-! ### The Pauli frame of a qubit after its last gate -/

omit [Fintype κ] in
/-- A gate does not change the frame of the qubits that its locations do not touch. -/
theorem gupd_fst_of_notMem (G : CTGate κ) (i : Fin k) {q : κ}
    (h : ∀ j, Sum.inl q ∉ (CTGate.ops i G j).supp) (F : (κ → F2) × (κ → F2))
    (rr : Fin 6 → Bool) : (G.gupd F rr).1 q = F.1 q := by
  have h0 := h 0
  cases G <;> simp [CTGate.ops, Op.supp] at h0 <;> simp [CTGate.gupd, h0]

variable {g g' : Fin k → CTGate κ}

omit [Fintype κ] in
/-- The frame before the gate `n` depends on the earlier gates and their records only. -/
theorem frF_congr₂ {φ : Fin k × Fin 3 → Bool} {r r' : Fin k × Fin 6 ⊕ κ → Bool} {n : ℕ}
    (hg : ∀ i : Fin k, i.val < n → g i = g' i)
    (h : ∀ i : Fin k, i.val < n → ∀ j, r (.inl (i, j)) = r' (.inl (i, j))) :
    frF g φ r n = frF g' φ r' n := by
  unfold frF
  refine CSSTower.foldl_congr_mem (fun i hi F => ?_) _
  rw [List.mem_iff_getElem] at hi
  obtain ⟨t, ht, rfl⟩ := hi
  simp only [List.length_take, List.length_finRange, lt_min_iff] at ht
  have hi : ((List.take n (List.finRange k))[t]'(by simpa using ht)).val < n := by simpa using ht.1
  rw [hg _ hi, show grec r _ = grec r' _ from funext fun j => h _ hi j]

omit [Fintype κ] in
/-- The frame of a qubit stays as it is after the last gate on it. -/
theorem frF_fst_of_le {φ : Fin k × Fin 3 → Bool} {r : Fin k × Fin 6 ⊕ κ → Bool} {q : κ} {n : ℕ}
    (h : ∀ i : Fin k, n ≤ i.val → ∀ j, Sum.inl q ∉ (CTGate.ops i (g i) j).supp) :
    ∀ m, n ≤ m → m ≤ k → (frF g φ r m).1 q = (frF g φ r n).1 q := by
  refine Nat.le_induction (fun _ => rfl) fun m hm ih hk => ?_
  rw [frF_succ g φ r hk, gupd_fst_of_notMem _ ⟨m, hk⟩ (h ⟨m, hk⟩ hm)]
  exact ih (Nat.le_of_succ_le hk)

/-! ### The gates and the times -/

/-- **The condition on a word with a controller**: the gate `i` for the outcomes `u` is `W u i`,
and the qubit `q` is measured after the first `τ q` gates. The locations of a gate do not depend on
the outcomes, the gate depends on the outcomes that are known before it, and no gate acts on a qubit
after its measurement. -/
def Ctl (W : (κ → F2) → Fin k → CTGate κ) (τ : κ → ℕ) : Prop :=
  (∀ u u' i, shape (W u i) = shape (W u' i)) ∧ (∀ q, τ q ≤ k) ∧
    (∀ u u' (i : Fin k), (∀ q, τ q ≤ i.val → u q = u' q) → W u i = W u' i) ∧
      ∀ u q (i : Fin k), τ q ≤ i.val → ∀ j, Sum.inl q ∉ (CTGate.ops i (W u i) j).supp

variable (W : (κ → F2) → Fin k → CTGate κ) (τ : κ → ℕ)

/-- The outcomes read from the record `r` by the word of the outcomes `u`. -/
def next (φ : Fin k × Fin 3 → Bool) (r : Fin k × Fin 6 ⊕ κ → Bool) (u : κ → F2) : κ → F2 :=
  BS5Compile.ro (W u) (tau (W u) φ r)

/-- **The outcomes that the controller computes** from the record `r` with the frame bits `φ` of the
magic states. -/
def dec (φ : Fin k × Fin 3 → Bool) (r : Fin k × Fin 6 ⊕ κ → Bool) : κ → F2 :=
  (next W φ r)^[k + 1] 0

/-- **The time of a location**: the first preparations, then the locations of the gates, the qubit
`q` being measured before the gate `τ q`. -/
def rkT : (κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ) → ℕ
  | .inl _ => 0
  | .inr (.inl p) => 7 * p.1.val + 1 + p.2.val
  | .inr (.inr q) => 7 * τ q

variable {W τ}

omit [Fintype κ] in
theorem next_apply (φ : Fin k × Fin 3 → Bool) (r : Fin k × Fin 6 ⊕ κ → Bool) (u : κ → F2) (q : κ) :
    next W φ r u q = F2.ofBool (r (.inr q)) + (frF (W u) φ r k).1 q := by
  rw [← frN_tau]
  rfl

omit [Fintype κ] in
/-- The outcome of `q` depends on the outcomes and the record before its time. -/
theorem next_congr (h : Ctl W τ) {φ : Fin k × Fin 3 → Bool} {r r' : Fin k × Fin 6 ⊕ κ → Bool}
    {u u' : κ → F2} {q : κ} (hu : ∀ q', τ q' < τ q → u q' = u' q')
    (hr : ∀ l, rkT τ (.inr l) ≤ 7 * τ q → r l = r' l) : next W φ r u q = next W φ r' u' q := by
  obtain ⟨-, h1, h2, h3⟩ := h
  rw [next_apply, next_apply, hr _ le_rfl, frF_fst_of_le (h3 u q) k (h1 q) le_rfl,
    frF_fst_of_le (h3 u' q) k (h1 q) le_rfl,
    frF_congr₂ (fun i hi => h2 u u' i fun q' hq' => hu q' (hq'.trans_lt hi)) fun i hi j => hr _ ?_]
  have := j.isLt
  simp only [rkT]
  omega

omit [Fintype κ] in
theorem iterate_next_congr (h : Ctl W τ) (φ : Fin k × Fin 3 → Bool)
    (r : Fin k × Fin 6 ⊕ κ → Bool) :
    ∀ (n : ℕ) (u u' : κ → F2) (q : κ), τ q < n → (next W φ r)^[n] u q = (next W φ r)^[n] u' q
  | 0, _, _, _, hq => absurd hq (Nat.not_lt_zero _)
  | n + 1, u, u', q, hq => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact next_congr h (fun q' hq' => iterate_next_congr h φ r n u u' q' (by omega)) fun _ _ => rfl

omit [Fintype κ] in
/-- **The computed outcomes are those that the word of these outcomes reads**, and no others
are. -/
theorem dec_eq_iff (h : Ctl W τ) (φ : Fin k × Fin 3 → Bool) (r : Fin k × Fin 6 ⊕ κ → Bool)
    (u : κ → F2) : dec W φ r = u ↔ next W φ r u = u := by
  have h0 : ∀ u u', (next W φ r)^[k + 1] u = (next W φ r)^[k + 1] u' := fun u u' =>
    funext fun q => iterate_next_congr h φ r _ u u' q (Nat.lt_succ_of_le (h.2.1 q))
  constructor
  · rintro rfl
    exact (Function.iterate_succ_apply' _ _ _).symm.trans
      ((Function.iterate_succ_apply _ _ _).trans (h0 _ _))
  · intro hu
    rw [dec, h0 0 u, Function.iterate_fixed hu]

omit [Fintype κ] in
/-- **The computed outcomes are causal**: the outcome of `q` depends on the record up to its
time. -/
theorem dec_congr (h : Ctl W τ) {φ : Fin k × Fin 3 → Bool} {r r' : Fin k × Fin 6 ⊕ κ → Bool}
    {n : ℕ} (hr : ∀ l, rkT τ (.inr l) ≤ 7 * n → r l = r' l) :
    ∀ m, ∀ q, τ q = m → m ≤ n → dec W φ r q = dec W φ r' q := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro q hq hm
    rw [← congrFun ((dec_eq_iff h φ r _).mp rfl) q, ← congrFun ((dec_eq_iff h φ r' _).mp rfl) q]
    exact next_congr h (fun q' hq' => ih _ (hq ▸ hq') q' rfl (by omega)) fun l hl => hr l (by omega)

/-! ### The circuit -/

variable {Out : Type}

variable (W τ) in
/-- The locations of the gates and the measurements of the register, in the order of time. -/
noncomputable def ctlTail :
    List (((κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ)) × Op (κ ⊕ Fin k × Fin 3)) :=
  MTower.byTime (rkT τ) ((progG (W 0) ++ progM).map
    fun x : (Fin k × Fin 6 ⊕ κ) × Op (κ ⊕ Fin k × Fin 3) => (.inr x.1, x.2))

omit [DecidableEq κ] in
theorem perm_ctlTail : (wprep (W 0) ++ ctlTail W τ).Perm (wprog (W 0)) :=
  (List.perm_insertionSort _ _).append_left _

variable (W τ) in
/-- **The circuit of a word with a controller**: the locations of `wordF (W 0)` in the order of
time; the bases are those of the word of the computed outcomes, and the readout is a function of
these outcomes. -/
noncomputable def ctlF (out : (κ → F2) → Out) : FCirc Out where
  Q := κ ⊕ Fin k × Fin 3
  L := (κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ)
  Y := WY (W 0)
  A := WA (W 0)
  prog := wprep (W 0) ++ ctlTail W τ
  nodup := (perm_ctlTail.map _).nodup_iff.mpr (nodup_wprog (W 0))
  complete l := (perm_ctlTail.map _).mem_iff.mpr (complete_wprog (W 0) l)
  sq := wsq (W 0)
  sq_inj := wsq_injective (W 0)
  bas f r := Sum.elim (fun _ => false)
    (BS5Compile.bas (W (dec W (fx (W 0) f) fun l => r (.inr l)))
      (tau (W (dec W (fx (W 0) f) fun l => r (.inr l))) (fx (W 0) f) fun l => r (.inr l)))
  rk := rkT τ
  ro f r := out (dec W (fx (W 0) f) fun l => r (.inr l))

omit [Fintype κ] in
/-- The bases of a word at the gate `i` depend on the gates up to `i`. -/
theorem bas_tau_congr_word {φ : Fin k × Fin 3 → Bool} {r : Fin k × Fin 6 ⊕ κ → Bool}
    {i : Fin k} (hg : ∀ i' : Fin k, i'.val ≤ i.val → g i' = g' i') (j : Fin 6) :
    BS5Compile.bas g (tau g φ r) (.inl (i, j)) = BS5Compile.bas g' (tau g' φ r) (.inl (i, j)) := by
  have h1 : frF g φ r i.val = frF g' φ r i.val := frF_congr₂ (fun i' h => hg i' h.le) fun _ _ _ =>
    rfl
  simp only [BS5Compile.bas]
  rw [frN_tau, frN_tau, grec_tau, grec_tau, h1, hg i le_rfl]

/-- **The circuit is well formed**: a location follows the outcomes that it depends on. -/
theorem wf_ctlF (h : Ctl W τ) (out : (κ → F2) → Out) : (ctlF W τ out).WF where
  sorted := by
    change (wprep (W 0) ++ ctlTail W τ).Pairwise fun x y => rkT τ x.1 ≤ rkT τ y.1
    have : IsTrans (((κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ)) × Op (κ ⊕ Fin k × Fin 3))
        fun x y => rkT τ x.1 ≤ rkT τ y.1 := ⟨fun _ _ _ => le_trans⟩
    have : Std.Total (α := ((κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ)) × Op (κ ⊕ Fin k × Fin 3))
        fun x y => rkT τ x.1 ≤ rkT τ y.1 := ⟨fun _ _ => le_total _ _⟩
    refine List.pairwise_append.mpr ⟨?_, List.pairwise_insertionSort _ _, ?_⟩
    · rw [wprep, List.pairwise_map]
      exact List.pairwise_of_forall fun _ _ => le_rfl
    · intro x hx y _
      obtain ⟨q, -, rfl⟩ := List.mem_map.mp hx
      exact Nat.zero_le _
  causal f r r' s hr := by
    change ∀ j, rkT τ j < rkT τ s → _ at hr
    rcases s with q | ⟨i, j⟩ | q
    · rfl
    · refine (bas_tau_congr (W _) _ (.inl (i, j)) fun l hl => hr (.inr l) ?_).trans
        (bas_tau_congr_word (fun i' hi' => h.2.2.1 _ _ i' fun q hq =>
          dec_congr h (n := i.val) (fun l hl => hr (.inr l) ?_) _ q rfl (hq.trans hi')) j)
      · rcases l with ⟨i', j'⟩ | q
        · have := j'.isLt
          simp only [rkL] at hl
          simp only [rkT]
          omega
        · have := i.isLt
          have := j.isLt
          simp only [rkL] at hl
          omega
      · refine hl.trans_lt ?_
        simp only [rkT]
        omega
    · rfl
  fresh q hq := firstPrep_wprep_append _ _ q hq

/-! ### The outcome distribution -/

omit [DecidableEq κ] in
/-- Locations with a common qubit are in the order of time. -/
theorem timeSorted_tail [DecidableEq κ] (h : Ctl W τ) :
    MTower.TimeSorted (rkT τ) ((progG (W 0) ++ progM).map
      fun x : (Fin k × Fin 6 ⊕ κ) × Op (κ ⊕ Fin k × Fin 3) =>
        ((.inr x.1 : (κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ)), x.2)) := by
  have hm : ∀ q : κ, QCoh.opSupp (Op.meas (Sum.inl q : κ ⊕ Fin k × Fin 3)) = {.inl q} :=
    fun _ => rfl
  rw [MTower.TimeSorted, List.pairwise_map, List.pairwise_append]
  refine ⟨?_, ?_, ?_⟩
  · refine ((List.pairwise_append.mp (BS5Compile.sorted_prog (W 0))).1).imp_of_mem ?_
    intro x y hx hy hxy
    obtain ⟨⟨i, j⟩, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨⟨i', j'⟩, -, rfl⟩ := List.mem_map.mp hy
    have := j.isLt
    have := j'.isLt
    simp only [rkL] at hxy
    refine .inl ?_
    simp only [rkT]
    omega
  · rw [progM, List.pairwise_map]
    refine (Finset.nodup_toList Finset.univ).imp fun {a b} hab => .inr ?_
    rw [hm, hm, Finset.disjoint_singleton]
    exact fun e => hab (Sum.inl_injective e)
  · intro x hx y hy
    obtain ⟨⟨i, j⟩, -, rfl⟩ := List.mem_map.mp hx
    obtain ⟨q, -, rfl⟩ := List.mem_map.mp hy
    by_cases hi : τ q ≤ i.val
    · refine .inr ?_
      rw [hm, Finset.disjoint_singleton_right]
      intro hq
      refine h.2.2.2 0 q i hi j ?_
      generalize CTGate.ops i (W 0 i) j = op at hq
      cases op <;> simpa [QCoh.opSupp, Op.supp] using hq
    · refine .inl ?_
      have := j.isLt
      simp only [rkT]
      omega

/-- **The Kraus operators of the circuit are those of the word with fixed gates**, with the same
bases. -/
theorem kprod_ctlTail (h : Ctl W τ)
    (β m : (κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ) → Bool) :
    kprod β 0 (wprep (W 0) ++ ctlTail W τ) m = kprod β 0 (wprog (W 0)) m := by
  rw [kprod_eq_skprod, kprod_eq_skprod, wprog, DistillCircuit.skprod_append,
    DistillCircuit.skprod_append]
  exact congrArg (· * _) (MTower.skprod_byTime _ _ _ _ _ m (timeSorted_tail h))

omit [DecidableEq κ] in
/-- The record of the circuit is that of the word with fixed gates. -/
theorem qrec_ctlTail [DecidableEq κ] (β m : (κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ) → Bool) :
    qrec β 0 (wprep (W 0) ++ ctlTail W τ) m = qrec β 0 (wprog (W 0)) m :=
  MTower.qrec_perm β 0 perm_ctlTail
    ((perm_ctlTail.map _).nodup_iff.mpr (nodup_wprog (W 0))) m

omit [Fintype κ] [DecidableEq κ] in
/-- The frame bits of the ancillas of a word are those of a word with the same locations. -/
theorem exists_fx_eq {g g' : Fin k → CTGate κ} (h : ∀ i, shape (g i) = shape (g' i))
    (f : WY g' ⊕ WA g' → Bool) : ∃ f', fx g f' = fx g' f := by
  refine ⟨Sum.elim (fun p => fx g' f p.val) fun p => fx g' f p.val, funext fun p => ?_⟩
  by_cases h1 : isY (g p.1) p.2 = true
  · simp [fx, h1]
  · by_cases h2 : isA (g p.1) p.2 = true
    · simp [fx, h1, h2]
    · simp [fx, h1, h2, ← isY_eq_of_shape h, ← isA_eq_of_shape h]

/-- **The outcome distribution of a word as a sum over the branches**, on magic states with the
frame bits `φ`. -/
theorem norm_word_sq_eq_sum (g : Fin k → CTGate κ) {φ : Fin k × Fin 3 → Bool}
    (hφ : ∃ f : (wordF g).S → Bool, fx g f = φ) (u : κ → F2) : ‖word g (Pi.single 0 1) u‖ ^ 2 =
      ∑ m : (κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ) → Bool,
        if BS5Compile.ro g (tau g φ fun l => qrec (fun _ => false) 0 (wprog g) m (.inr l)) = u then
          ∑ σ, ‖(kprod (Sum.elim (fun _ => false) (BS5Compile.bas g (tau g φ
            fun l => qrec (fun _ => false) 0 (wprog g) m (.inr l)))) 0 (wprog g) m *ᵥ
              MagicRealize.pst (Pi.single 0 1) (nuInF g φ)) σ‖ ^ 2 else 0 := by
  obtain ⟨f, rfl⟩ := hφ
  have e := tol_wordF g ∅ rfl f (fun s => magZ ((wordF g).kind s) (f s)) (fun _ _ => rfl) u
  rw [FCirc.sum_norm_inVec_sq, Finset.prod_eq_one fun s _ => sum_norm_magZ_sq _ _, mul_one,
    FCirc.lawOn_eq, inVec_wordF] at e
  exact e.symm

/-- **The circuit on exact magic states with frame bits**: the outcomes of the measurements are
`u` with the probability `|⟨u| W_u |0…0⟩|²` that the word `W u` gives the outcomes `u`. -/
theorem tol_ctlF [DecidableEq Out] (h : Ctl W τ) (out : (κ → F2) → Out) :
    (ctlF W τ out).Tol (fun B => B = ∅) fun x =>
      ∑ u, if out u = x then ‖word (W u) (Pi.single 0 1) u‖ ^ 2 else 0 := by
  rintro B rfl f w hw x
  obtain rfl : w = fun s => magZ ((ctlF W τ out).kind s) (f s) :=
    funext fun s => hw s (Finset.notMem_empty s)
  rw [FCirc.sum_norm_inVec_sq, Finset.prod_eq_one fun s _ => sum_norm_magZ_sq _ _, mul_one,
    FCirc.lawOn_eq]
  have hin : (ctlF W τ out).inVec (fun s => magZ ((ctlF W τ out).kind s) (f s)) =
      MagicRealize.pst (Pi.single 0 1) (nuInF (W 0) (fx (W 0) f)) := inVec_wordF (W 0) f
  rw [hin]
  obtain ⟨φ, hφ⟩ : ∃ φ, φ = fx (W 0) f := ⟨_, rfl⟩
  have hs : ∀ u i, shape (W u i) = shape (W 0 i) := fun u i => h.1 u 0 i
  -- the squared norm of the branch `m` with the bases of the word of the outcomes `u`
  obtain ⟨N, hN⟩ : ∃ N : (κ → F2) → ((κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ) → Bool) → ℝ,
      N = fun u m => ∑ σ, ‖(kprod (Sum.elim (fun _ => false) (BS5Compile.bas (W u) (tau (W u) φ
        fun l => qrec (fun _ => false) 0 (wprog (W 0)) m (.inr l)))) 0 (wprog (W 0)) m *ᵥ
          MagicRealize.pst (Pi.single 0 1) (nuInF (W 0) φ)) σ‖ ^ 2 := ⟨_, rfl⟩
  have e : ∀ u, ‖word (W u) (Pi.single 0 1) u‖ ^ 2 =
      ∑ m, if dec W φ (fun l => qrec (fun _ => false) 0 (wprog (W 0)) m (.inr l)) = u then N u m
        else 0 := fun u => by
    rw [norm_word_sq_eq_sum (W u) (hφ ▸ exists_fx_eq (hs u) f) u, wprog_eq_of_shape (hs u),
      nuInF_eq_of_shape (hs u), hN]
    simp only [dec_eq_iff h]
    rfl
  have e' : ∀ (m r : (κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ) → Bool)
      (K : ((κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ) → Bool) →
        Matrix (κ ⊕ Fin k × Fin 3 → F2) (κ ⊕ Fin k × Fin 3 → F2) ℂ),
      r = qrec (fun _ => false) 0 (wprog (W 0)) m → (∀ β, K β = kprod β 0 (wprog (W 0)) m) →
      (if out (dec W φ fun l => r (.inr l)) = x then
        ∑ σ, ‖(K (Sum.elim (fun _ => false) (BS5Compile.bas (W (dec W φ fun l => r (.inr l)))
          (tau (W (dec W φ fun l => r (.inr l))) φ fun l => r (.inr l)))) *ᵥ
            MagicRealize.pst (Pi.single 0 1) (nuInF (W 0) φ)) σ‖ ^ 2 else 0) =
      ∑ u, if out u = x then
        (if dec W φ (fun l => qrec (fun _ => false) 0 (wprog (W 0)) m (.inr l)) = u then N u m
          else 0) else 0 := by
    rintro m _ K rfl hK
    rw [Finset.sum_eq_single (dec W φ fun l => qrec (fun _ => false) 0 (wprog (W 0)) m (.inr l)),
      ite_eq_left (rfl : dec W φ _ = _), hN, hK]
    · intro u _ hu
      rw [ite_eq_right (Ne.symm hu), ite_self]
    · exact fun h => absurd (Finset.mem_univ _) h
  have e2 : ∑ m : (κ ⊕ Fin k × Fin 3) ⊕ (Fin k × Fin 6 ⊕ κ) → Bool, ∑ u, (if out u = x then
      (if dec W φ (fun l => qrec (fun _ => false) 0 (wprog (W 0)) m (.inr l)) = u then N u m
        else 0) else 0) = ∑ u, if out u = x then ‖word (W u) (Pi.single 0 1) u‖ ^ 2 else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [e u]
    split_ifs
    · rfl
    · exact Finset.sum_const_zero
  subst hφ
  exact (Finset.sum_congr rfl fun m _ => e' m _ (fun β => kprod β 0 (wprep (W 0) ++ ctlTail W τ) m)
    (qrec_ctlTail _ m) fun β => kprod_ctlTail h β m).trans e2

end BS5Fac
