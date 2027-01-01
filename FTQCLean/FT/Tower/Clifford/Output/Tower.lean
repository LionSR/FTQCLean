/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Scheduling.IdleSchedule
import FTQCLean.FT.ConstantOverhead.Protocol.DecodingNoise

/-!
# The Steane tower with decoded outputs

A factory of ancillas is a circuit `C` that is simulated with `k` levels of the Steane code and
whose outputs are decoded level by level. This file defines the tower and proves that its output is
that of `C`, with errors that are local stochastic at a rate that does not depend on `k`.

## Main statements

* `STower.OutCircuit`, `STower.OutCircuit.next`, `STower.OutCircuit.tower`: circuits with outputs,
  one level `FT(C)` with decoded outputs, and the tower. A parameter `w` says how many waits are
  listed: after a location a qubit has a wait in every step until its next location, for at most
  `w` steps. At `w = 0` no waits are added.
* `STower.OutCircuit.Tight.tower` (**no unlisted waits**): for `w ≥ 2 blockTime = 540`, if the
  circuit has no unlisted waits, neither has the tower, at any number of levels.
* `STower.OutCircuit.tower_out` (**the recursion over the levels**): for all Pauli faults in `Φ`,
  the outputs of the tower, corrected from the record, are those of `C` with some faults, which are
  zero if `Φ` contains no set of `common`; the Pauli error on the output `i` is zero unless `Φ`
  contains a set of `wit i`.
* `STower.OutCircuit.isNearLS_tower`: under local stochastic noise of rate `p`, with
  `2 · pairs w · p ≤ 1`, the outputs with an error are local stochastic of rate `2 · nears w · p`,
  up to a failure of weight `|C| (pairs w · p) ^ (2 ^ k) / pairs w`. Here `pairs 0 = 327645` and
  `nears 0 = 822`; `pairs 540` is about `4 · 10 ^ 11`.
* `STower.OutCircuit.card_tower_le`: the tower has at most `(462 (2 w + 1)) ^ k |C|` locations.

## Restrictions

Clifford circuits, the Steane code, and Pauli faults that do not depend on the measurement
outcomes. The classical computation has no faults and takes no time. Only listed locations have
faults. So for `w ≥ 540` every step in which a qubit waits between its first and its last location
has a fault, and for `w = 0` only the locations listed in the gadgets have faults.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Section 5; D. Gottesman, *Surviving as a Quantum Computer in a Classical World*
(draft of 31 March 2026), Theorem 14.6. The constants are not from the sources.
-/

open Finset Matrix CSSTower STower HTower ConstantOverheadTeleport DecodingNoise

namespace STower

section Ops

variable {Q I : Type} [Fintype Q] [Fintype I]

/-- The Pauli operator on the outputs `o i` with the `X` word `a` and the `Z` word `a'`. -/
noncomputable def opI (o : I → Q) (a a' : I → Bool) : PV Q :=
  (0, Function.extend o a fun _ => false, Function.extend o a' fun _ => false)

/-- The sign (as a bit) of a Pauli error `e` of the outputs on the operator with the words `a`,
`a'`. -/
def sgnI (e : (I → Bool) × (I → Bool)) (a a' : I → Bool) : Bool := e.1 ⬝ᵥ a' + e.2 ⬝ᵥ a

theorem dot_extend {o : I → Q} (ho : Function.Injective o) (v : Q → Bool) (a : I → Bool) :
    v ⬝ᵥ (Function.extend o a fun _ => false) = (v ∘ o) ⬝ᵥ a := by
  refine (Fintype.sum_of_injective o ho _ _ (fun q hq => ?_) fun i => ?_).symm
  · rw [Function.extend_apply' _ _ _ (by simpa using hq)]
    exact Bool.and_false _
  · simp [ho.extend_apply]

theorem sgnI_add (e f : (I → Bool) × (I → Bool)) (a a' : I → Bool) :
    sgnI (e + f) a a' = sgnI e a a' + sgnI f a a' := by
  simp only [sgnI, Prod.fst_add, Prod.snd_add, add_dotProduct]
  abel

end Ops

/-- The operator on the decoded outputs, for words on the outputs. -/
theorem outOp_extend {Out I : Type} [Fintype I] [DecidableEq I] {C : Circuit Out} {o : I → C.Q}
    (ho : Function.Injective o) (a a' : I → Bool) :
    outOp C (Function.extend o a fun _ => false) (Function.extend o a' fun _ => false) =
      opI (outN C o) a a' := by
  have hN : Function.Injective (outN C o) := fun _ _ h =>
    ho (Sum.inl_injective (congrArg Prod.fst h))
  have h : ∀ a : I → Bool, lay at2 (dbl (Function.extend o a fun _ => false)) =
      Function.extend (outN C o) a fun _ => false := fun a => by
    funext ⟨b, n⟩
    by_cases hb : ∃ i, outN C o i = (b, n)
    · obtain ⟨i, hi⟩ := hb
      rw [← hi, hN.extend_apply]
      change (Function.extend o a (fun _ => false) (o i) && true) = _
      rw [ho.extend_apply, Bool.and_true]
    · rw [Function.extend_apply' _ _ _ hb]
      rcases b with q | b
      · by_cases hn : n = 2
        · have h1 : ¬ ∃ i, o i = q := fun ⟨i, hi⟩ => hb ⟨i, by rw [hn, ← hi]; rfl⟩
          change (Function.extend o a (fun _ => false) q && _) = _
          rw [Function.extend_apply' _ _ _ h1, Bool.false_and]
        · have h1 : ∀ n : Fin 7, n ≠ 2 → at2 n = false := by decide
          exact (congrArg (_ && ·) (h1 n hn)).trans (Bool.and_false _)
      · rfl
  exact Prod.ext rfl (Prod.ext (h a) (h a'))

/-! ### One step -/

/-- **A circuit with outputs** `o i`: distinct qubits with regions, every location acting on
prepared qubits. -/
structure OutCircuit (Out I : Type) where
  /-- The circuit. -/
  C : Circuit Out
  /-- The outputs. -/
  o : I → C.Q
  inj : Function.Injective o
  /-- The regions of the outputs. -/
  regs : OutRegions C o
  pf : PrepFirstH C.gates ∅ C.prog
  /-- The time step of every location. No property is required here: see `OutCircuit.Tight`. -/
  tm : C.L → ℕ
  /-- The time step of the last locations on the outputs, if the circuit is tight. -/
  tE : ℕ

namespace OutCircuit

variable {Out I : Type} [Fintype I] [DecidableEq I]

/-- **`FT(C)` with decoded outputs**, the waits of `C` on unprepared qubits being turned into
preparations. Its time steps are those of `STower.simTime`. -/
noncomputable def core (T : OutCircuit Out I) : OutCircuit Out I where
  C := dft T.C.fixC T.o
  o := outN T.C.fixC T.o
  inj _ _ h := T.inj (Sum.inl_injective (congrArg Prod.fst h))
  regs := T.regs.fixC.dft T.inj
  pf := prepFirstH_dft (C := T.C.fixC) T.regs.fixC (prepFirstH_sft_fixC T.C T.pf)
  tm := simTime T.C.fixC.prog T.tm T.tE
  tE := blockTime * (T.tE + 1) + 11

/-- The number of waits that `pad w` adds after a location: until the next location on the qubit, at
most `w`. -/
def gap (w : ℕ) (T : OutCircuit Out I) : T.C.L → T.C.Q → ℕ := gapAt w T.tm T.C.prog

omit [Fintype I] [DecidableEq I] in
theorem gap_eq_zero (w : ℕ) (T : OutCircuit Out I) (l : T.C.L) (q : T.C.Q)
    (hq : q ∉ (T.C.opAt l).supp) : T.gap w l q = 0 :=
  gapAt_eq_zero T.C.nodup (T.C.opAt_mem l) hq

/-- **The circuit with its waits listed**: every qubit waits until its next location, for at most
`w` steps. For `w = 0` no wait is added. -/
def pad (w : ℕ) (T : OutCircuit Out I) : OutCircuit Out I where
  C := T.C.pad (T.gap w) (T.gap_eq_zero w)
  o := T.o
  inj := T.inj
  regs := T.regs.pad _ _ fun i => by
    obtain ⟨A, B, h1, h2, -⟩ := T.regs.last_spec i
    have h3 := T.C.nodup
    rw [← h1] at h3
    exact (congrArg (fun P => gapAt w T.tm P (T.regs.last i) (T.o i)) h1).symm.trans
      (gapAt_last h3 h2)
  pf := T.C.prepFirstH_pad _ _ T.pf
  tm := padTime T.tm
  tE := T.tE

/-- **One level**: `FT(C)` with decoded outputs and with its waits listed, at most `w` after a
location on a qubit. -/
noncomputable def next (w : ℕ) (T : OutCircuit Out I) : OutCircuit Out I := T.core.pad w

/-- **The tower with decoded outputs**. -/
noncomputable def tower (w : ℕ) (T : OutCircuit Out I) : ℕ → OutCircuit Out I
  | 0 => T
  | k + 1 => (T.tower w k).next w

/-! ### No unlisted waits -/

/-- **A circuit without unlisted waits**: on every qubit the locations, from the first to the last,
take consecutive time steps, and the last locations on the outputs take the same step. -/
structure Tight (T : OutCircuit Out I) : Prop where
  gaps : Gaps 0 T.tm T.C.prog
  last : ∀ i, T.tm (T.regs.last i) = T.tE

omit [Fintype I] [DecidableEq I] in
/-- With its waits listed, a circuit with gaps at most `w` has no unlisted waits. -/
theorem tight_pad {w : ℕ} {T : OutCircuit Out I} (h : Gaps w T.tm T.C.prog)
    (hl : ∀ i, T.tm (T.regs.last i) = T.tE) : (T.pad w).Tight where
  gaps := gaps_padP T.C.nodup (fun _ _ _ => rfl) h
  last := hl

/-- **One level keeps the property**, if `w` is at least twice the duration of a gadget with its
EC gadgets. -/
theorem Tight.next {w : ℕ} (hw : 2 * blockTime ≤ w) {T : OutCircuit Out I} (h : T.Tight) :
    (T.next w).Tight := by
  refine tight_pad (fun z => (gaps_dprog T.C.fixC.nodup T.inj (fun z => ?_) (fun i t ht => ?_)
    z).imp fun a b h => ⟨h.1, by omega⟩) fun i => rfl
  · exact (times_fixP T.tm ∅ T.C.prog z).symm ▸ h.gaps z
  · have h0 : t ∈ (times T.tm T.C.prog (T.o i)).getLast? :=
      times_fixP T.tm ∅ T.C.prog (T.o i) ▸ ht
    obtain ⟨A, B, h1, h2, -⟩ := T.regs.last_spec i
    rw [← h1, times_append, times_cons, ite_eq_left
      (show T.o i ∈ (Op.wait (T.o i)).supp from List.mem_singleton_self _),
      times_eq_nil h2, List.getLast?_append] at h0
    have h3 : T.tm (T.regs.last i) = t := by simpa using h0
    exact h3.symm.trans (h.last i)

/-- **The tower over a circuit without unlisted waits has no unlisted waits.** -/
theorem Tight.tower {w : ℕ} (hw : 2 * blockTime ≤ w) {T : OutCircuit Out I} (h : T.Tight) :
    ∀ k, (T.tower w k).Tight
  | 0 => h
  | k + 1 => (h.tower hw k).next hw

/-! ### One step without the added waits -/

/-- A location of `FT(C)`, as a location of `FT(C)` with decoded outputs. -/
def inlN (T : OutCircuit Out I) (s : (sft T.C.fixC).L) : T.core.C.L := Sum.inl s

theorem inlN_injective (T : OutCircuit Out I) : Function.Injective T.inlN :=
  Sum.inl_injective

/-- The extended rectangle of a location, in `FT(C)` with decoded outputs. -/
noncomputable def rect₀ (T : OutCircuit Out I) (l : T.C.L) : Finset T.core.C.L :=
  ((wir T.C.fixC.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc) l fun _ => false).image
    T.inlN

/-- The sets of faults that can make a location fail: the pairs of its extended rectangle. -/
noncomputable def mal₀ (T : OutCircuit Out I) (l : T.C.L) : Finset (Finset T.core.C.L) :=
  (T.rect₀ l).powersetCard 2

/-- The faults in `FT(C)`, without the decoders. -/
noncomputable def low (T : OutCircuit Out I) (Φ : Finset T.core.C.L) : Finset (sft T.C.fixC).L :=
  Φ.preimage T.inlN T.inlN_injective.injOn

/-- The locations of `C` that fail for the faults `Φ`. -/
noncomputable def bad₀ (T : OutCircuit Out I) (Φ : Finset T.core.C.L) : Finset T.C.L :=
  badX T.C.fixC.nodup (T.low Φ)

/-- The locations next to the output `i`: the extended rectangle of the last wait, and the
decoder. -/
noncomputable def near₀ (T : OutCircuit Out I) (i : I) : Finset T.core.C.L :=
  T.rect₀ (T.regs.last i) ∪ univ.image fun n : Fin 12 => (Sum.inr (i, n) : T.core.C.L)

theorem card_rect₀_le (T : OutCircuit Out I) (l : T.C.L) : #(T.rect₀ l) ≤ 810 :=
  card_image_le.trans (card_exRec_le T.C.fixC.toHCircuit.toCircuit l _)

theorem card_near₀_le (T : OutCircuit Out I) (i : I) : #(T.near₀ i) ≤ 822 :=
  (card_union_le _ _).trans (add_le_add (T.card_rect₀_le _) (card_image_le.trans (card_fin 12).le))

/-- **The overhead of one level.** -/
theorem card_core_le (T : OutCircuit Out I) :
    Fintype.card T.core.C.L ≤ 462 * Fintype.card T.C.L := by
  have h1 : Fintype.card T.core.C.L = Fintype.card (sft T.C.fixC).L + Fintype.card I * 12 := by
    change Fintype.card ((sft T.C.fixC).L ⊕ (I × Fin 12)) = _
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  have h2 : Fintype.card I ≤ Fintype.card T.C.L :=
    Fintype.card_le_of_injective T.regs.last fun i j h => by
      by_contra hij
      exact Set.disjoint_left.1 (T.regs.disjoint i j hij) (T.regs.last_mem i)
        (h ▸ T.regs.last_mem j)
  have h3 : Fintype.card (sft T.C.fixC).L ≤ 450 * Fintype.card T.C.L := card_sft_le T.C.fixC
  omega

/-- The failing locations have disjoint witnesses. -/
theorem exists_wit₀ (T : OutCircuit Out I) (Φ : Finset T.core.C.L) :
    ∃ g : T.C.L → Finset T.core.C.L, (∀ l ∈ T.bad₀ Φ, g l ∈ T.mal₀ l ∧ g l ⊆ Φ) ∧
      ∀ l ∈ T.bad₀ Φ, ∀ l' ∈ T.bad₀ Φ, l ≠ l' → Disjoint (g l) (g l') := by
  obtain ⟨g, h1, h2⟩ := (wir T.C.fixC.nodup).exists_disjoint_witness_full (t := 1) (T.low Φ)
  refine ⟨fun l => (g l).image T.inlN, fun l hl => ?_, fun l hl l' hl' hne =>
    (disjoint_image T.inlN_injective).2 (h2 l hl l' hl' hne)⟩
  obtain ⟨h3, h4⟩ := h1 l hl
  obtain ⟨h5, h6⟩ := mem_powersetCard.1 h3
  exact ⟨mem_powersetCard.2 ⟨image_subset_image h5,
    (card_image_of_injective _ T.inlN_injective).trans h6⟩,
    image_subset_iff.2 fun s hs => mem_preimage.1 (h4 hs)⟩

/-- An output without faults near it is clean. -/
theorem cleanOut₀ (T : OutCircuit Out I) {Φ : Finset T.core.C.L} {F : T.core.C.L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) {i : I} (hi : Disjoint (T.near₀ i) Φ) :
    CleanOut T.C.fixC T.o (T.low Φ) F i := by
  have h0 : ∀ s ∈ T.near₀ i, F s = 0 := fun s hs => hF s (disjoint_left.1 hi hs)
  have h1 : ∀ s ∈ (wir T.C.fixC.nodup).exRec (Le := Bool × HLoc) (Lg := fun _ => HLoc)
      (T.regs.last i) (fun _ => false), F (T.inlN s) = 0 := fun s hs =>
    h0 _ (mem_union_left _ (mem_image_of_mem _ hs))
  obtain ⟨A, B, e1, e2, -⟩ := T.regs.fixC.last_spec i
  refine ⟨A, B, T.regs.last i, e1, e2, (T.regs.plain i).1, (T.regs.plain i).2, fun hb => ?_,
    fun g => h1 _ ?_, fun k hk _ a => h1 _ ?_, fun n => h0 _ ?_⟩
  · obtain ⟨g, hg, -⟩ := T.exists_wit₀ Φ
    obtain ⟨h2, h3⟩ := hg _ (show T.regs.last i ∈ T.bad₀ Φ from hb)
    obtain ⟨h4, h5⟩ := mem_powersetCard.1 h2
    obtain ⟨s, hs⟩ := card_pos.1 (h5 ▸ two_pos)
    exact disjoint_left.1 hi (mem_union_left _ (h4 hs)) (h3 hs)
  · refine ((wir T.C.fixC.nodup).mem_exRec (Lg := fun _ => HLoc)).2 ?_
    exact ((wir T.C.fixC.nodup).inExRec_gad (Lg := fun _ => HLoc) _ _ _ g).2 rfl
  · refine ((wir T.C.fixC.nodup).mem_exRec (Lg := fun _ => HLoc)).2 ?_
    exact ((wir T.C.fixC.nodup).inExRec_ec _ _ k a).2 (Or.inl hk)
  · exact mem_union_right _ (mem_image_of_mem _ (mem_univ n))

/-- The record of `C` decoded from a record of the next level. -/
def decN₀ (T : OutCircuit Out I) (r : T.core.C.L → Bool) : T.C.L → Bool :=
  decS T.C.fixC (r ∘ Sum.inl)

/-- The correction of the outputs computed at the next level. -/
def corN₀ (T : OutCircuit Out I) (r : T.core.C.L → Bool) : (I → Bool) × (I → Bool) :=
  ((outCor T.C.fixC (r ∘ Sum.inl)).1 ∘ T.o, (outCor T.C.fixC (r ∘ Sum.inl)).2 ∘ T.o)

omit [Fintype I] [DecidableEq I] in
theorem mem_prepSet (T : OutCircuit Out I) (i : I) : T.o i ∈ prepSet T.C.prog := by
  obtain ⟨A, B, h1, -, h3⟩ := T.regs.last_spec i
  exact h1 ▸ prepSet_append_left h3

/-- **One level, for the outputs.** -/
theorem step₀ (T : OutCircuit Out I) {Φ : Finset T.core.C.L} {F : T.core.C.L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ (G : T.C.L → Fault) (e : (I → Bool) × (I → Bool)), (∀ l, l ∉ T.bad₀ Φ → G l = 0) ∧
      (∀ i, Disjoint (T.near₀ i) Φ → e.1 i = false ∧ e.2 i = false) ∧
      ∀ (a a' : I → Bool) (s : T.C.L → Bool),
        ∑ r : T.core.C.L → Bool, (if T.decN₀ r = s then F2.sign ℂ (F2.ofBool (sgnI (T.corN₀ r) a
          a')) else 0) *
          T.core.C.outVal F (opI T.core.o a a') r =
        F2.sign ℂ (F2.ofBool (sgnI e a a')) * T.C.outVal G (opI T.o a a') s := by
  obtain ⟨G, e, h1, h2, h3⟩ := level_out T.C.fixC
    (CSSTower.prepFirstS_fixC T.C.toHCircuit.toCircuit T.pf.prepFirst) T.inj (fun i => by
      obtain ⟨A, B, e1, -, -⟩ := T.regs.fixC.last_spec i
      exact ⟨_, e1 ▸ List.mem_append_right _ List.mem_cons_self, List.mem_singleton_self _⟩)
    (Φ := T.low Φ) (F := F) fun s hs => hF _ fun h => hs (mem_preimage.2 h)
  refine ⟨G, (e.1 ∘ T.o, e.2 ∘ T.o), h1, fun i hi => h2 i (T.cleanOut₀ hF hi), fun a a' s => ?_⟩
  have h4 := h3 (Function.extend T.o a fun _ => false) (Function.extend T.o a' fun _ => false)
    (fun q hq => ⟨Function.extend_apply' _ _ _ (by simpa using hq),
      Function.extend_apply' _ _ _ (by simpa using hq)⟩) s
  have h5 : ∀ e : (T.C.Q → Bool) × (T.C.Q → Bool), Circuit.errSign e (opI T.o a a') =
      sgnI (e.1 ∘ T.o, e.2 ∘ T.o) a a' := fun e =>
    congrArg₂ (· + ·) (dot_extend T.inj _ _) (dot_extend T.inj _ _)
  have h6 : T.C.fixC.outVal G (opI T.o a a') = T.C.outVal G (opI T.o a a') :=
    T.C.outVal_fixC T.pf G fun q hq => by
      have : ¬ ∃ i, T.o i = q := fun ⟨i, hi⟩ => hq (hi ▸ T.mem_prepSet i)
      exact ⟨Function.extend_apply' a (fun _ => false) q this,
        Function.extend_apply' a' (fun _ => false) q this⟩
  rw [outOp_extend (C := T.C.fixC) T.inj] at h4
  refine Eq.trans (sum_congr rfl fun r _ => ?_) (h4.trans
    (congrArg₂ (· * ·) (congrArg (fun x => (F2.sign ℂ (F2.ofBool x) : ℂ)) (h5 e)) (congrFun h6 s)))
  exact congrArg (· * _) (congrArg (fun x => if T.decN₀ r =
    s then (F2.sign ℂ (F2.ofBool x) : ℂ) else 0)
    (h5 (outCor T.C.fixC (r ∘ Sum.inl))).symm)

/-! ### One step -/

/-- The locations of `M` with the waits after them. -/
def up (w : ℕ) (T : OutCircuit Out I) (M : Finset T.C.L) : Finset (PadLab (T.gap w)) :=
  univ.filter fun s => padBase (n := T.gap w) s ∈ M

omit [Fintype I] [DecidableEq I] in
theorem mem_up {w : ℕ} {T : OutCircuit Out I} {M : Finset T.C.L} {s : PadLab (T.gap w)} :
    s ∈ T.up w M ↔ padBase (n := T.gap w) s ∈ M :=
  mem_filter.trans (and_iff_right (mem_univ _))

/-- The locations of `Φ` without the waits, which are replaced by the location before them. -/
def down (w : ℕ) (T : OutCircuit Out I) (Φ : Finset (T.pad w).C.L) : Finset T.C.L :=
  Φ.image (padBase : PadLab (T.gap w) → T.C.L)

omit [Fintype I] [DecidableEq I] in
/-- At most `2 w` waits are added after a location. -/
theorem card_up_le (w : ℕ) (T : OutCircuit Out I) (M : Finset T.C.L) :
    #(T.up w M) ≤ (2 * w + 1) * #M := by
  have h1 : T.up w M ⊆ M.image Sum.inl ∪ M.biUnion fun l => (T.C.opAt l).supp.toFinset.biUnion
      fun q => univ.image fun i => (Sum.inr ⟨(l, q), i⟩ : PadLab (T.gap w)) := by
    rintro (l | ⟨⟨l, q⟩, i⟩) hs
    · exact mem_union_left _ (mem_image_of_mem _ (mem_up.1 hs))
    · refine mem_union_right _ (mem_biUnion.2 ⟨l, mem_up.1 hs, mem_biUnion.2 ⟨q, ?_,
        mem_image_of_mem _ (mem_univ i)⟩⟩)
      by_contra h
      exact (Nat.pos_iff_ne_zero.1 i.pos) (T.gap_eq_zero w l q fun h' => h (List.mem_toFinset.2 h'))
  have h2 : ∀ l : T.C.L, #((T.C.opAt l).supp.toFinset.biUnion fun q => univ.image fun i =>
      (Sum.inr ⟨(l, q), i⟩ : PadLab (T.gap w))) ≤ 2 * w := fun l => by
    refine (card_biUnion_le_card_mul _ _ w fun q _ => ?_).trans (Nat.mul_le_mul_right _ ?_)
    · exact card_image_le.trans ((card_fin _).le.trans (gapAt_le _ _ _ _ _))
    · refine (List.toFinset_card_le _).trans ?_
      cases T.C.opAt l <;> simp [Op.supp]
  have h3 := card_biUnion_le_card_mul M (fun l => (T.C.opAt l).supp.toFinset.biUnion
    fun q => univ.image fun i => (Sum.inr ⟨(l, q), i⟩ : PadLab (T.gap w))) _ fun l _ => h2 l
  have h4 : #(M.image (Sum.inl : T.C.L → PadLab (T.gap w))) ≤ #M := card_image_le
  have h5 := (card_le_card h1).trans (card_union_le _ _)
  calc _ ≤ #M + #M * (2 * w) := h5.trans (Nat.add_le_add h4 h3)
    _ = _ := by ring

/-- The number of pairs of faults in an extended rectangle with its waits; `327645` for `w = 0`. -/
def pairs (w : ℕ) : ℕ := (810 * (2 * w + 1)).choose 2

/-- The number of locations next to an output, with their waits; `822` for `w = 0`. -/
def nears (w : ℕ) : ℕ := 822 * (2 * w + 1)

theorem pairs_zero : pairs 0 = 327645 := by norm_num [pairs, Nat.choose_two_right]

theorem pairs_pos (w : ℕ) : 0 < pairs w := Nat.choose_pos (by omega)

/-- **The locations that a location becomes at the next level**: its extended rectangle, with the
waits. -/
noncomputable def rect (w : ℕ) (T : OutCircuit Out I) (l : T.C.L) : Finset (T.next w).C.L :=
  T.core.up w (T.rect₀ l)

/-- The sets of faults that can make a location fail: the pairs of its extended rectangle. -/
noncomputable def mal (w : ℕ) (T : OutCircuit Out I) (l : T.C.L) :
    Finset (Finset (T.next w).C.L) :=
  (T.rect w l).powersetCard 2

/-- The locations of `C` that fail for the faults `Φ`. -/
noncomputable def bad (w : ℕ) (T : OutCircuit Out I) (Φ : Finset (T.next w).C.L) : Finset T.C.L :=
  T.bad₀ (T.core.down w Φ)

/-- The locations next to the output `i`, with the waits. -/
noncomputable def near (w : ℕ) (T : OutCircuit Out I) (i : I) : Finset (T.next w).C.L :=
  T.core.up w (T.near₀ i)

theorem card_near_le (w : ℕ) (T : OutCircuit Out I) (i : I) : #(T.near w i) ≤ nears w :=
  (T.core.card_up_le w _).trans ((Nat.mul_le_mul_left _ (T.card_near₀_le i)).trans
    (mul_comm _ _).le)

theorem card_mal_le (w : ℕ) (T : OutCircuit Out I) (l : T.C.L) : #(T.mal w l) ≤ pairs w := by
  rw [mal, card_powersetCard]
  exact Nat.choose_le_choose 2 ((T.core.card_up_le w _).trans
    ((Nat.mul_le_mul_left _ (T.card_rect₀_le l)).trans (mul_comm _ _).le))

/-- **The overhead of one level.** -/
theorem card_next_le (w : ℕ) (T : OutCircuit Out I) :
    Fintype.card (T.next w).C.L ≤ 462 * (2 * w + 1) * Fintype.card T.C.L := by
  have h1 : (univ : Finset (T.next w).C.L) = T.core.up w univ :=
    (eq_univ_of_forall fun _ => mem_up.2 (mem_univ _)).symm
  rw [← card_univ, h1]
  refine (T.core.card_up_le w _).trans ((Nat.mul_le_mul_left _ T.card_core_le).trans
    (le_of_eq ?_))
  ring

/-- **The overhead of the tower**: at most `(462 (2 w + 1)) ^ k` times the locations of `C`. -/
theorem card_tower_le (w : ℕ) (T : OutCircuit Out I) (k : ℕ) :
    Fintype.card (T.tower w k).C.L ≤ (462 * (2 * w + 1)) ^ k * Fintype.card T.C.L := by
  induction k with
  | zero => exact (one_mul _).ge
  | succ k ih =>
    refine ((T.tower w k).card_next_le w).trans ((Nat.mul_le_mul_left _ ih).trans (le_of_eq ?_))
    ring

/-- The failing locations have disjoint witnesses. -/
theorem exists_wit (w : ℕ) (T : OutCircuit Out I) (Φ : Finset (T.next w).C.L) :
    ∃ g : T.C.L → Finset (T.next w).C.L, (∀ l ∈ T.bad w Φ, g l ∈ T.mal w l ∧ g l ⊆ Φ) ∧
      ∀ l ∈ T.bad w Φ, ∀ l' ∈ T.bad w Φ, l ≠ l' → Disjoint (g l) (g l') := by
  classical
  obtain ⟨g, h1, h2⟩ := T.exists_wit₀ (T.core.down w Φ)
  have h3 : ∀ s : T.core.C.L, ∃ s' : (T.next w).C.L, s ∈ T.core.down w Φ → s' ∈ Φ ∧
      padBase s' = s := fun s => by
    by_cases hs : s ∈ T.core.down w Φ
    · obtain ⟨s', h4, h5⟩ := mem_image.1 hs
      exact ⟨s', fun _ => ⟨h4, h5⟩⟩
    · exact ⟨Sum.inl s, fun h => absurd h hs⟩
  choose σ hσ using h3
  refine ⟨fun l => (g l).image σ, fun l hl => ?_, fun l hl l' hl' hne => ?_⟩
  · obtain ⟨h4, h5⟩ := h1 l hl
    obtain ⟨h6, h7⟩ := mem_powersetCard.1 h4
    refine ⟨mem_powersetCard.2 ⟨image_subset_iff.2 fun s hs => mem_up.2 ?_,
      (card_image_of_injOn fun s hs s' hs' he => ?_).trans h7⟩,
      image_subset_iff.2 fun s hs => (hσ s (h5 hs)).1⟩
    · exact (hσ s (h5 hs)).2.symm ▸ h6 hs
    · exact (hσ s (h5 hs)).2.symm.trans ((congrArg padBase he).trans (hσ s' (h5 hs')).2)
  · refine disjoint_left.2 fun s hs hs' => ?_
    obtain ⟨a, ha, rfl⟩ := mem_image.1 hs
    obtain ⟨b, hb, he⟩ := mem_image.1 hs'
    have h4 : b = a := (hσ b ((h1 l' hl').2 hb)).2.symm.trans
      ((congrArg padBase he).trans (hσ a ((h1 l hl).2 ha)).2)
    exact disjoint_left.1 (h2 l hl l' hl' hne) ha (h4 ▸ hb)

/-- The record of `C` decoded from a record of the next level. The added waits have no outcome. -/
def decN (w : ℕ) (T : OutCircuit Out I) (r : (T.next w).C.L → Bool) : T.C.L → Bool :=
  T.decN₀ (r ∘ Sum.inl)

/-- The correction of the outputs computed at the next level. -/
def corN (w : ℕ) (T : OutCircuit Out I) (r : (T.next w).C.L → Bool) : (I → Bool) × (I → Bool) :=
  T.corN₀ (r ∘ Sum.inl)

/-- **One level, for the outputs.** -/
theorem step (w : ℕ) (T : OutCircuit Out I) {Φ : Finset (T.next w).C.L}
    {F : (T.next w).C.L → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ (G : T.C.L → Fault) (e : (I → Bool) × (I → Bool)), (∀ l, l ∉ T.bad w Φ → G l = 0) ∧
      (∀ i, Disjoint (T.near w i) Φ → e.1 i = false ∧ e.2 i = false) ∧
      ∀ (a a' : I → Bool) (s : T.C.L → Bool),
        ∑ r : (T.next w).C.L → Bool, (if T.decN w r = s then F2.sign ℂ (F2.ofBool (sgnI (T.corN w r)
          a a'))
          else 0) * (T.next w).C.outVal F (opI (T.next w).o a a') r =
        F2.sign ℂ (F2.ofBool (sgnI e a a')) * T.C.outVal G (opI T.o a a') s := by
  obtain ⟨G, e, h1, h2, h3⟩ := T.step₀ (Φ := T.core.down w Φ) (F := T.core.C.fold F) fun s hs =>
    T.core.C.fold_eq_zero fun s' hs' => hF s' fun h => hs (hs' ▸ mem_image_of_mem _ h)
  refine ⟨G, e, h1, fun i hi => h2 i (disjoint_left.2 fun s hs hs' => ?_), fun a a' s => ?_⟩
  · obtain ⟨s', h4, h5⟩ := mem_image.1 hs'
    exact disjoint_left.1 hi (mem_up.2 (h5.symm ▸ hs)) h4
  · rw [← h3 a a' s]
    have h4 := T.core.C.sum_outVal_pad (T.core.gap w) (T.core.gap_eq_zero w) F (opI T.core.o a a')
    simp only [← h4, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun r' _ => ?_
    simp only [mul_ite, mul_zero, sum_ite_eq, mem_univ, ite_true]
    rfl

/-! ### All levels -/

/-- The record of `C` decoded level by level. -/
noncomputable def recT (w : ℕ) (T : OutCircuit Out I) :
    ∀ k, ((T.tower w k).C.L → Bool) → T.C.L → Bool
  | 0, r => r
  | k + 1, r => T.recT w k ((T.tower w k).decN w r)

/-- The correction of the outputs computed from all levels. -/
noncomputable def corT (w : ℕ) (T : OutCircuit Out I) :
    ∀ k, ((T.tower w k).C.L → Bool) → (I → Bool) × (I → Bool)
  | 0, _ => 0
  | k + 1, r => (T.tower w k).corN w r + T.corT w k ((T.tower w k).decN w r)

/-- **The sets of faults that can make some location of `C` fail.** -/
noncomputable def common (w : ℕ) (T : OutCircuit Out I) : ∀ k, Finset (Finset (T.tower w k).C.L)
  | 0 => univ.image fun l => {l}
  | k + 1 => (T.common w k).biUnion (graft ((T.tower w k).mal w))

/-- **The sets of faults that can make an error on the output `i`**, by a fault next to the output
at some level. -/
noncomputable def wit (w : ℕ) (T : OutCircuit Out I) (i : I) :
    ∀ k, Finset (Finset (T.tower w k).C.L)
  | 0 => ∅
  | k + 1 => ((T.tower w k).near w i).image (fun l => {l}) ∪
      (T.wit w i k).biUnion (graft ((T.tower w k).mal w))

variable (w : ℕ) (T : OutCircuit Out I)

/-- A set of failing locations contains the faults of a set of the composed family. -/
theorem exists_graft {Φ : Finset (T.next w).C.L} {M : Finset T.C.L} (hM : M ⊆ T.bad w Φ) :
    ∃ N ∈ graft (T.mal w) M, N ⊆ Φ := by
  obtain ⟨g, h1, h2⟩ := T.exists_wit w Φ
  exact ⟨M.biUnion g, mem_graft (fun l hl => (h1 l (hM hl)).1) fun l hl l' hl' =>
    h2 l (hM hl) l' (hM hl'), biUnion_subset.2 fun l hl => (h1 l (hM hl)).2⟩

/-- **The outputs of the tower.** For every fault path `F` in `Φ` on the level `k` of the tower
there are faults `G` of `C` and a Pauli error `e` of the outputs such that the output of the tower,
corrected as its record says, on the records that decode to `s`, is the output of `C` with the
faults `G` on the record `s`, with the error `e`. The faults `G` are zero unless `Φ` contains a set
of `common`, and the error on the output `i` is zero unless `Φ` contains a set of `wit i`. The
states are compared by all Pauli operators on the outputs. -/
theorem tower_out (k : ℕ) : ∀ {Φ : Finset (T.tower w k).C.L} {F : (T.tower w k).C.L → Fault},
    (∀ s, s ∉ Φ → F s = 0) →
    ∃ (G : T.C.L → Fault) (e : (I → Bool) × (I → Bool)),
      ((∀ M ∈ T.common w k, ¬ M ⊆ Φ) → G = 0) ∧
      (∀ i, (∀ M ∈ T.wit w i k, ¬ M ⊆ Φ) → e.1 i = false ∧ e.2 i = false) ∧
      ∀ (a a' : I → Bool) (s : T.C.L → Bool),
        ∑ r : (T.tower w k).C.L → Bool, (if T.recT w k r = s then
          F2.sign ℂ (F2.ofBool (sgnI (T.corT w k r) a a')) else 0) *
            (T.tower w k).C.outVal F (opI (T.tower w k).o a a') r =
        F2.sign ℂ (F2.ofBool (sgnI e a a')) * T.C.outVal G (opI T.o a a') s := by
  induction k with
  | zero =>
    intro Φ F hF
    refine ⟨F, 0, fun h => funext fun l => hF l fun hl => h {l}
      (mem_image_of_mem _ (mem_univ l)) (singleton_subset_iff.2 hl), fun _ _ => ⟨rfl, rfl⟩,
      fun a a' s => ?_⟩
    have h0 : sgnI (0 : (I → Bool) × (I → Bool)) a a' = false := by
      simp only [sgnI, Prod.fst_zero, Prod.snd_zero, zero_dotProduct, add_zero]
      rfl
    refine (sum_eq_single s (fun r _ hr => ?_) fun h => absurd (mem_univ s) h).trans ?_
    · exact mul_eq_zero_of_left (ite_eq_right hr) _
    · exact congrArg (· * _) (ite_eq_left rfl)
  | succ k ih =>
    intro Φ F hF
    obtain ⟨G₁, e₁, h1, h2, h3⟩ := (T.tower w k).step w hF
    obtain ⟨G, e, h4, h5, h6⟩ := ih (Φ := (T.tower w k).bad w Φ) (F := G₁) h1
    refine ⟨G, e₁ + e, fun h => h4 fun M hM hs => ?_, fun i hi => ?_, fun a a' s => ?_⟩
    · obtain ⟨N, hN, hs⟩ := (T.tower w k).exists_graft w hs
      exact h N (mem_biUnion.2 ⟨M, hM, hN⟩) hs
    · obtain ⟨x1, x2⟩ := h2 i (disjoint_left.2 fun l hl hs => hi {l}
        (mem_union_left _ (mem_image_of_mem _ hl)) (singleton_subset_iff.2 hs))
      obtain ⟨y1, y2⟩ := h5 i fun M hM hs => by
        obtain ⟨N, hN, hs⟩ := (T.tower w k).exists_graft w hs
        exact hi N (mem_union_right _ (mem_biUnion.2 ⟨M, hM, hN⟩)) hs
      exact ⟨by simp [x1, y1], by simp [x2, y2]⟩
    · rw [sgnI_add, bf_add, F2.sign_add, mul_assoc, ← h6 a a' s, mul_sum]
      have h7 : ∀ r₁ : (T.tower w k).C.L → Bool,
          (F2.sign ℂ (F2.ofBool (sgnI e₁ a a')) : ℂ) * ((if T.recT w k r₁ = s then
            F2.sign ℂ (F2.ofBool (sgnI (T.corT w k r₁) a a')) else 0) *
              (T.tower w k).C.outVal G₁ (opI (T.tower w k).o a a') r₁) =
          ∑ r : ((T.tower w k).next w).C.L → Bool, if (T.tower w k).decN w r = r₁ then
            (if T.recT w k r₁ = s then F2.sign ℂ (F2.ofBool (sgnI (T.corT w k r₁) a a')) else 0) *
              (F2.sign ℂ (F2.ofBool (sgnI ((T.tower w k).corN w r) a a')) *
                ((T.tower w k).next w).C.outVal F (opI ((T.tower w k).next w).o a a') r) else 0 :=
            fun r₁ => by
        rw [mul_left_comm, ← h3 a a' r₁, mul_sum]
        refine sum_congr rfl fun r _ => ?_
        by_cases hr : (T.tower w k).decN w r = r₁
        · rw [ite_eq_left hr, ite_eq_left hr]
        · rw [ite_eq_right hr, ite_eq_right hr, zero_mul, mul_zero]
      rw [sum_congr rfl fun r₁ _ => h7 r₁, sum_comm]
      refine sum_congr rfl fun r _ => ?_
      rw [sum_ite_eq]
      simp only [mem_univ, ite_true]
      change (if T.recT w k ((T.tower w k).decN w r) = s then
        F2.sign ℂ (F2.ofBool (sgnI ((T.tower w k).corN w r + T.corT w k ((T.tower w k).decN w r)) a
          a')) else 0) *
          _ = _
      split_ifs
      · rw [← mul_assoc, ← F2.sign_add, ← bf_add, ← sgnI_add, add_comm (T.corT w k _)]
        rfl
      · rw [zero_mul, zero_mul]

/-! ### The laws of the failures -/

theorem mass_mal_le (p : ℝ) (l : T.C.L) :
    familyWeight (fun _ => p) (T.mal w l) ≤ pairs w * p ^ 2 := by
  refine (sum_le_card_nsmul _ _ (p ^ 2) fun M hM => ?_).trans ?_
  · rw [prod_const, (mem_powersetCard.1 hM).2]
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast T.card_mal_le w l) (sq_nonneg p)

/-- **The weight of the common failures** is doubly exponentially small in the number of levels. -/
theorem mass_common_le (k : ℕ) : ∀ {p : ℝ}, 0 ≤ p → familyWeight (fun _ => p) (T.common w k) ≤
    Fintype.card T.C.L * ((pairs w * p) ^ 2 ^ k / pairs w) := by
  induction k with
  | zero =>
    intro p hp
    refine (sum_image_le_of_nonneg fun _ _ => prod_nonneg fun _ _ => hp).trans (le_of_eq ?_)
    change ∑ l : T.C.L, ∏ _x ∈ ({l} : Finset T.C.L), p = _
    have h : (pairs w : ℝ) ≠ 0 := by exact_mod_cast (pairs_pos w).ne'
    simp only [pow_zero, pow_one, prod_singleton, sum_const, nsmul_eq_mul, card_univ]
    rw [mul_div_cancel_left₀ _ h]
  | succ k ih =>
    intro p hp
    refine (familyWeight_graft_const hp ((T.tower w k).mass_mal_le w p) _).trans ((ih (by
        positivity)).trans
      (le_of_eq ?_))
    rw [pow_succ 2 k, mul_comm (2 ^ k) 2, pow_mul]
    congr 3
    ring

/-- **The weight of the failures at an output** is linear in `p`, for any number of levels. -/
theorem mass_wit_le (i : I) (k : ℕ) : ∀ {p : ℝ}, 0 ≤ p → 2 * (pairs w * p) ≤ 1 →
    familyWeight (fun _ => p) (T.wit w i k) ≤ 2 * nears w * p := by
  induction k with
  | zero => exact fun hp _ => sum_empty.trans_le (by positivity)
  | succ k ih =>
    intro p hp h1
    have h2 : pairs w * p ^ 2 ≤ p / 2 := by nlinarith
    have h3 := (familyWeight_graft_const hp ((T.tower w k).mass_mal_le w p) (T.wit w i k)).trans
      (ih (by positivity) (by nlinarith))
    have h4 : familyWeight (fun _ => p) (((T.tower w k).near w i).image fun l => {l})
        ≤ nears w * p := by
      refine (sum_image_le_of_nonneg fun _ _ => prod_nonneg fun _ _ => hp).trans ?_
      simp only [prod_singleton, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast (T.tower w k).card_near_le w i) hp
    refine (familyWeight_union_le (fun _ => hp) _ _).trans ((add_le_add h4 h3).trans ?_)
    have h5 := mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α := ℝ) (2 * nears w))
    push_cast at h5
    linarith

/-- A location of the extended rectangle of a location of the region of an output is in its region
at the next level. -/
theorem rect_subset {i : I} {l : T.C.L} (hl : l ∈ T.regs.reg i) :
    ∀ s ∈ T.rect w l, s ∈ (T.next w).regs.reg i := fun s hs => by
  obtain ⟨s', hs', he⟩ := mem_image.1 (mem_up.1 hs)
  have h := (T.regs.fixC.closed i).exRec_subset T.C.fixC.nodup hl (T.C.fixC.complete l) _ s' hs'
  exact (show padBase (n := T.core.gap w) s ∈ T.core.regs.reg i from he ▸ h)

/-- **The faults that can make an error on an output are in its region.** -/
theorem wit_subset (i : I) (k : ℕ) : ∀ M ∈ T.wit w i k, ∀ s ∈ M, s ∈ (T.tower w k).regs.reg i := by
  induction k with
  | zero => intro M hM; exact absurd hM (notMem_empty M)
  | succ k ih =>
    intro M hM s hs
    rcases mem_union.1 hM with hM | hM
    · obtain ⟨l, hl, rfl⟩ := mem_image.1 hM
      rw [mem_singleton.1 hs]
      rcases mem_union.1 (mem_up.1 hl) with h | h
      · exact (T.tower w k).rect_subset w ((T.tower w k).regs.last_mem i) l (mem_up.2 h)
      · obtain ⟨n, -, he⟩ := mem_image.1 h
        exact (show padBase (n := (T.tower w k).core.gap w) l ∈ (T.tower w k).core.regs.reg i from
          he ▸ (rfl : i = i))
    · obtain ⟨N, hN, hM⟩ := mem_biUnion.1 hM
      obtain ⟨l, hl, N', hN', hs⟩ := exists_of_mem_graft hM hs
      exact (T.tower w k).rect_subset w (ih N hN l hl) s ((mem_powersetCard.1 hN').1 hs)

open Classical in
/-- **The noise of the outputs of the tower** (Gottesman `1310.2984v3`, Section 5). For local
stochastic noise of rate `p ≤ 1 / (2 pairs w)` on the tower with `k` levels, the outputs with an
error are local stochastic of rate `2 nears w p` up to the total weight
`T (pairs w p) ^ 2 ^ k / pairs w`, `T` being the number of locations of `C`: the rate does not
depend on the number of levels. Here `out Φ` is any set of outputs that, unless `Φ` contains a set
of `common`, has only outputs `i` such that `Φ` contains a set of `wit i`; the errors of
`tower_out` are such. -/
theorem isNearLS_tower (k : ℕ) {μ : Finset (T.tower w k).C.L → ℝ} {p : ℝ}
    (hw : IsLocalStochastic μ fun _ => p) (hp0 : 0 ≤ p) (hp : 2 * (pairs w * p) ≤ 1)
    (out : Finset (T.tower w k).C.L → Finset I)
    (hout : ∀ Φ, (∀ M ∈ T.common w k, ¬ M ⊆ Φ) → ∀ i ∈ out Φ, ∃ M ∈ T.wit w i k, M ⊆ Φ) :
    IsNearLS (fiberWeight out μ) (fun _ => 2 * nears w * p)
      (Fintype.card T.C.L * ((pairs w * p) ^ 2 ^ k / pairs w)) := by
  have h1 : ∑ Φ with ∃ M ∈ T.common w k, M ⊆ Φ, μ Φ ≤
      Fintype.card T.C.L * ((pairs w * p) ^ 2 ^ k / pairs w) :=
    (hw.sum_exists_le _).trans (T.mass_common_le w k hp0)
  have h2 := isNearLS_of_region hw out (fun i => T.wit w i k)
    (fun i => univ.filter fun s => s ∈ (T.tower w k).regs.reg i)
    (fun i j hij => disjoint_left.2 fun s hs hs' =>
      Set.disjoint_left.1 ((T.tower w k).regs.disjoint i j hij) (mem_filter.1 hs).2
        (mem_filter.1 hs').2)
    (fun i M hM s hs => mem_filter.2 ⟨mem_univ _, T.wit_subset w i k M hM s hs⟩)
    (fun Φ => ∃ M ∈ T.common w k, M ⊆ Φ) h1
    (fun Φ hΦ => hout Φ fun M hM hs => hΦ ⟨M, hM, hs⟩)
  exact h2.mono (fun i => T.mass_wit_le w i k hp0 hp) le_rfl

end OutCircuit
end STower
