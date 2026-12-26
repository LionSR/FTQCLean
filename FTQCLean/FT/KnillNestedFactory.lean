/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KnillFactoryBridge

/-!
# Knill's `C4/C6` scheme: the nested Bell-pair factories and their derived layout

`FTQCLean.FT.KnillRecursiveLayout` proves the threshold of Knill's recursive scheme (Knill,
Nature 434, 39 (2005); Gottesman, Section 16.1, titled only; book lines L8921, L13867, L15313)
**assuming** a recursive layout (`KnillConcat.RecLayout.Sound`). This file builds a circuit model
of the full nested recursion of Knill's Bell-pair factories and **derives** the layout from it,
in the dynamic form `KnillConcat.RecLayout.SoundD` of `FTQCLean.FT.KnillRecursiveLayout`; the
threshold of the nested scheme follows with explicit constants.

## The circuit model

* A **factory of level `0`** is a physical Bell pair, one location per qubit.
* A **factory of level `m + 1`** (`KnillConcat.Nested.fac`, one level `KnillConcat.Nested.build`)
  is a run on level-`m` blocks, every step a transversal `CNOT` layer followed by Knill's
  teleportation of every block through a Bell pair delivered by a factory of level `m`
  (`KnillConcat.Nested.TR`, one factory per teleportation record). It runs two attempts of the
  verified preparation of `FTQCLean.FT.KnillVerifiedBell`: four encoders (`e + 1` steps each, the
  first preparing fresh blocks from Bell pairs, any `CNOT` schedule `KnillConcat.Nested.Sched`),
  the check `CNOT`s `A' → A`, `B → B'`, the readouts of `A'` and `B'` (`KnillConcat.Nested.Rc`),
  then selects the first attempt that is accepted and has no flagged record, and applies the
  final `CNOT` `A → B` with its teleportation.
* **Record faults** (`KnillConcat.Nested.recU`): the output frames of the previous step through
  the `CNOT` layer, the `CNOT` faults, the first block of the record's Bell pair and the
  Bell-measurement faults, all derived from location values and the deliveries below. Every
  record is decoded by Knill's flagged decoder (`KnillConcat.Nested.decR`) with the flags of the
  deliveries feeding it.
* **Logical level** (`KnillConcat.Nested.vf`): a record that decodes correctly leaves no logical
  error; a failed one leaves an adversarial logical error on its sub-block; an encoder with a
  failed inner record leaves an adversarial error on its block. These feed
  `KnillConcat.VFaults`, whose acceptance and output give the delivered logical frame
  (`KnillConcat.Nested.outL`).
* **The delivery** (`KnillConcat.Nested.Del`): each block is the glued representative of the
  delivered logical frame modulo the Bell stabilizer (`KnillConcat.Nested.vrep`, justified by
  `KnillConcat.tpOut_bellStab`) plus the output frames of the final factories, with flagged nodes
  (both attempts rejected; a flagged final record; flags below) and damaged nodes (failures that do
  not fit one target `KnillConcat.Nested.Compat`; the target sub-block of an unflagged failure;
  damage below). The flags are functions of observed flags only.

## Main results

* `KnillConcat.Nested.exists_repSpec`, `KnillConcat.Nested.fac_covered` (**the delivered block is
  covered**, the physical bridge of the verified preparation): if the failures fit one target,
  the delivered pair is, up to its Bell stabilizer, damaged only on the target sub-block, and every
  delivered block is covered by its flagged and damaged nodes (`KnillConcat.Cov`).
* `KnillConcat.Nested.cov_recU`: every record fault is covered by its flagged and damaged nodes.
* `KnillConcat.Nested.single_of_pairwise`, `exists_disjoint_of_not_single` (**overlapping
  regions are compatible**): failures that do not fit one target contain two failed records with
  disjoint regions. With the Bell pair between two consecutive steps of a block counted in both
  regions, the records that share a region (consecutive steps of a block, `CNOT` partners,
  encoder and check of the same sub-block) always fit one target.
* `KnillConcat.Nested.del_caused`, `KnillConcat.Nested.rec_caused` (**every mark has a cause,
  disjoint at separated nodes**), and `KnillConcat.Nested.good`.
* `KnillConcat.Nested.layout`, `KnillConcat.Nested.layout_soundD` (**the layout is derived**):
  the records of all levels of a factory of level `K` form a `KnillConcat.RecLayout` satisfying
  `KnillConcat.RecLayout.SoundD`, for every realization whose faults sit at faulty locations.
* `KnillConcat.Nested.layout_counts`: at most `c = 6 recB` local gadgets, `d = 6 recB ^ 2` Bell
  pairs (singleton halves) per node and `6 physB + 2` locations per qubit, `recB = 4 (8 (e + 1) +
  14)`, `physB = 1 + |FLoc 1|`.
* `KnillConcat.Nested.prob_fail_le`, `KnillConcat.Nested.prob_fail_odd_le` (**the threshold of
  the nested scheme**): under local stochastic noise of rate `q` per location, the flagged decoding
  of every record of level `2 k + 1` fails with probability at most `(κ (4 + d) r) ^ (2 ^ k) / κ`,
  `κ = kκ c d`, `r = (6 physB + 2) q`, whenever `κ (4 + d) r ≤ 1`. For `e = 2` this evaluates
  (informally) to a threshold of order `10 ^ (-42)` per location: the constants are crude.
* `KnillConcat.Nested.prob_all_fail_le`: records with disjoint regions fail jointly with the
  product bound; `KnillConcat.Nested.prob_root_le`: the delivered Bell pair of level `k + 1` is
  damaged as a whole with probability at most `recB ^ 2 X_k ^ 2`.
* `KnillConcat.Nested.instance_holds`: the hypotheses are satisfiable.

## Restrictions

* The logical errors of failed records and of failed encoders are adversarial (worst case over
  the by-products); the propagation of a failed inner encoder record is replaced by an arbitrary
  error on its block, which is what damage confinement (`KnillConcat.act_eq_logi`) gives. The
  acceptance of an attempt is evaluated on these logical errors (`KnillConcat.VFaults.Accepted`).
* The encoders' logical gates other than their transversal `CNOT`s between sub-blocks (Hadamards,
  `CNOT`s inside a sub-block) are not modelled, nor are twisted Bell pairs for gate teleportation;
  the frame analysis does not depend on them, the preparation of the ideal states does (it is
  `KnillConcat.c6Enc0_correct` at the stabilizer level).
* Pauli corrections are applied in software (no correction locations); idle locations are not
  modelled; a Bell measurement is one location per qubit. Two attempts, no repeat-until-success.
* Only the factories are modelled; a top-level Clifford computation fed by them
  (`FTQCLean.FT.KnillComputation`) has records of the same form but is not assembled here.
* Non-Clifford gates (magic-state injection with `C4/C6` `|A⟩` preparation) and the Hilbert-space
  acceptance tied to the record are not treated.
-/

open Finset KnillHTower PauliFrame

namespace KnillConcat

namespace Nested

/-! ### The records and locations of one factory -/

/-- **An encoder schedule**: every encoder has `e + 1` steps; at level `m`, step `s` of the
encoder of the block `X` applies the transversal `CNOT` `ec m X s` (control and target
sub-blocks) before teleporting every sub-block. -/
structure Sched where
  /-- The number of encoder steps is `e + 1`. -/
  e : ℕ
  /-- The `CNOT` of every encoder step. -/
  ec : (m : ℕ) → Fin 4 → Fin (e + 1) → Option (Lev m × Lev m)

/-- **The teleportation records of a factory** (each consumes a Bell pair of the level below):
step `s` of the encoder of block `X` (`0, 1, 2, 3` for `A`, `A'`, `B`, `B'`) of attempt `a` at
sub-block `j`; the step of the check `CNOT`s (`A' → A`, `B → B'`) at `j`; the final step
(`CNOT` `A → B`) of the selected attempt at `j` (`false` for `A`, `true` for `B`). -/
inductive TR (M : Type) (n : ℕ) : Type
  | enc (a : Fin 2) (X : Fin 4) (s : Fin n) (j : M)
  | chk (a : Fin 2) (X : Fin 4) (j : M)
  | fin (X : Bool) (j : M)
  deriving DecidableEq, Fintype

/-- **The records of a factory**: the teleportations and the readouts of the check blocks `A'`
(`false`) and `B'` (`true`) at `j`. -/
inductive Rc (M : Type) (n : ℕ) : Type
  | tp (r : TR M n)
  | rd (a : Fin 2) (Y : Bool) (j : M)
  deriving DecidableEq, Fintype

/-- **The `CNOT` slots of a factory**: the `CNOT` of an encoder step, the check `CNOT`s at `j`
and the final `CNOT` at `j`. -/
inductive CS (M : Type) (n : ℕ) : Type
  | enc (a : Fin 2) (X : Fin 4) (s : Fin n)
  | chkA (a : Fin 2) (j : M)
  | chkB (a : Fin 2) (j : M)
  | fin (j : M)
  deriving DecidableEq, Fintype

variable (σ : Sched)

/-- The teleportation records of a factory of level `m + 1` (a run on level-`m` blocks). -/
abbrev TRec (m : ℕ) : Type := TR (Lev m) (σ.e + 1)

/-- The records of a factory of level `m + 1`. -/
abbrev Rec (m : ℕ) : Type := Rc (Lev m) (σ.e + 1)

/-- **The physical locations of a run on level-`m` blocks**: the Bell measurement (with its
`CNOT` and readouts) of a record at a qubit, and a `CNOT` slot at a qubit. -/
abbrev PL (m : ℕ) : Type := (Rec σ m × Pos m) ⊕ (CS (Lev m) (σ.e + 1) × Pos m)

/-- **The locations of a factory of level `m`**: a level-`0` factory is a physical Bell pair (one
location per qubit, `false` for the first block); a factory of level `m + 1` has the locations
of the factories of level `m` of its teleportation records, and its own physical locations. -/
def FLoc : ℕ → Type
  | 0 => Bool
  | m + 1 => (TRec σ m × FLoc m) ⊕ PL σ m

instance instFintypeFLoc : ∀ m, Fintype (FLoc σ m)
  | 0 => inferInstanceAs (Fintype Bool)
  | m + 1 => letI := instFintypeFLoc m
    inferInstanceAs (Fintype ((TRec σ m × FLoc σ m) ⊕ PL σ m))

instance instDecidableEqFLoc : ∀ m, DecidableEq (FLoc σ m)
  | 0 => inferInstanceAs (DecidableEq Bool)
  | m + 1 => letI := instDecidableEqFLoc m
    inferInstanceAs (DecidableEq ((TRec σ m × FLoc σ m) ⊕ PL σ m))

/-- The value of a location: a Pauli frame on (at most) two qubits. -/
abbrev V : Type := Symp Bool F2

/-- **The adversarial data of a factory**: for every record, the logical error it leaves when its
decoding fails (the decoded value or the random by-product, chosen by an adversary); for every
encoder, the error of its output when one of its inner records fails; and the data of the
factories of the level below. -/
def Adv : ℕ → Type
  | 0 => Unit
  | m + 1 => (Rec σ m → Symp (KA m) F2) × (Fin 2 × Fin 4 → Symp (Lev m × KA m) F2) ×
      (TRec σ m → Adv m)

/-! ### Frames of location values -/

/-- The frame of the first qubit of the values `f`. -/
def fr0 {P : Type} (f : P → V) : Symp P F2 :=
  Symp.mk (fun x => f x (Sum.inl false)) (fun x => f x (Sum.inr false))

/-- The frame of the second qubit of the values `f`. -/
def fr1 {P : Type} (f : P → V) : Symp P F2 :=
  Symp.mk (fun x => f x (Sum.inl true)) (fun x => f x (Sum.inr true))

theorem ne_zero_of_mem_support_fr0 {P : Type} [Fintype P] {f : P → V} {x : P}
    (h : x ∈ Symp.support (fr0 f)) : f x ≠ 0 := by
  intro h0
  rw [Symp.mem_support] at h
  simp [fr0, h0] at h

theorem ne_zero_of_mem_support_fr1 {P : Type} [Fintype P] {f : P → V} {x : P}
    (h : x ∈ Symp.support (fr1 f)) : f x ≠ 0 := by
  intro h0
  rw [Symp.mem_support] at h
  simp [fr1, h0] at h

/-! ### The delivered Bell pair of a factory -/

/-- **The delivery of a factory of level `m`**: the frames of its two blocks (`A` measured by the
consumer, `B` its output), each with its flagged nodes `E` (known to the decoder) and its damaged
nodes `D`. -/
structure Del (m : ℕ) where
  /-- The frame of the first block. -/
  dA : Symp (Pos m) F2
  /-- The frame of the second block. -/
  dB : Symp (Pos m) F2
  /-- The flagged nodes of the first block. -/
  EA : Finset (Node m)
  /-- The damaged nodes of the first block. -/
  DA : Finset (Node m)
  /-- The flagged nodes of the second block. -/
  EB : Finset (Node m)
  /-- The damaged nodes of the second block. -/
  DB : Finset (Node m)

namespace Del

variable {m : ℕ} (d : Del m)

/-- The frame of a side (`false`: `A`, `true`: `B`). -/
def fr (b : Bool) : Symp (Pos m) F2 := if b then d.dB else d.dA

/-- The flagged nodes of a side. -/
def fE (b : Bool) : Finset (Node m) := if b then d.EB else d.EA

/-- The damaged nodes of a side. -/
def fD (b : Bool) : Finset (Node m) := if b then d.DB else d.DA

/-- **A covered delivery**: each block is covered by its flagged and damaged nodes. -/
def Covered : Prop := ∀ b, Cov m (d.fE b ∪ d.fD b) (d.fr b)

end Del

/-! ### One level of the factory -/

section Build

variable {σ}

/-- The last encoder step. -/
def lastS : Fin (σ.e + 1) := Fin.last σ.e

/-- The control block of the check `CNOT` of block `X`: `A'` for `A`, `A'`; `B` for `B`, `B'`. -/
def chkCtl : Fin 4 → Fin 4
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | _ => 2

/-- The target block of the check `CNOT` of block `X`: `A` for `A`, `A'`; `B'` for `B`, `B'`. -/
def chkTgt : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 0
  | 2 => 3
  | _ => 3

/-- The block `X` is the target of its check `CNOT`. -/
def isTgt : Fin 4 → Bool
  | 0 => true
  | 1 => false
  | 2 => false
  | _ => true

/-- The component of a pair: `false` the first, `true` the second. -/
def pick {α : Type*} (b : Bool) (p : α × α) : α := if b then p.2 else p.1

/-- The `CNOT` slot of the check of block `X` at `j`. -/
def chkSlot {M : Type} {n : ℕ} (a : Fin 2) (X : Fin 4) (j : M) : CS M n :=
  if (X : ℕ) < 2 then .chkA a j else .chkB a j

/-- The `CNOT` slot read by a record (none for a readout). -/
def slot {M : Type} {n : ℕ} : Rc M n → Option (CS M n)
  | .tp (.enc a X s _) => some (.enc a X s)
  | .tp (.chk a X j) => some (chkSlot a X j)
  | .tp (.fin _ j) => some (.fin j)
  | .rd _ _ _ => none

/-- The attempt of a record (none for the final step, which follows the selection). -/
def att {M : Type} {n : ℕ} : Rc M n → Option (Fin 2)
  | .tp (.enc a _ _ _) => some a
  | .tp (.chk a _ _) => some a
  | .tp (.fin _ _) => none
  | .rd a _ _ => some a

/-- The sub-block of a record. -/
def posR {M : Type} {n : ℕ} : Rc M n → M
  | .tp (.enc _ _ _ j) => j
  | .tp (.chk _ _ j) => j
  | .tp (.fin _ j) => j
  | .rd _ _ j => j

variable (m : ℕ) (rep : Symp (KA m) F2 →ₗ[F2] Symp (Pos m) F2) (εp : PL σ m → V)
  (byp : Rec σ m → Symp (KA m) F2) (core : Fin 2 × Fin 4 → Symp (Lev m × KA m) F2)
  (S : TRec σ m → Del m)

/-- The frame of the Bell-measurement faults of a record. -/
def mframe (r : Rec σ m) : Symp (Pos m) F2 := fr0 fun x => εp (.inl (r, x))

/-- The frames of the faults of a `CNOT` slot on its control and its target. -/
def cframe (c : CS (Lev m) (σ.e + 1)) : Symp (Pos m) F2 × Symp (Pos m) F2 :=
  (fr0 fun x => εp (.inr (c, x)), fr1 fun x => εp (.inr (c, x)))

/-- The output frames of the step before step `s` of the encoder of `(a, X)` (zero before the
first step: the first step prepares fresh blocks from the second halves of its Bell pairs). -/
def prevE (a : Fin 2) (X : Fin 4) (s : Fin (σ.e + 1)) : Lev m → Symp (Pos m) F2 := fun j =>
  if h : (s : ℕ) = 0 then 0 else (S (.enc a X ⟨s - 1, by omega⟩ j)).dB

/-- **The record fault of a record** (`sl`: the selected attempt, read by the final step): the
output frames of the previous step through the `CNOT` of the step, the `CNOT` faults, the first
block of the Bell pair and the Bell-measurement faults. -/
def recU (sl : Fin 2) : Rec σ m → Symp (Pos m) F2
  | .tp (.enc a X s j) => layer (σ.ec m X s) (prevE m S a X s) j +
      inj (σ.ec m X s) (cframe m εp (.enc a X s)) j + (S (.enc a X s j)).dA +
      mframe m εp (.tp (.enc a X s j))
  | .tp (.chk a X j) => pick (isTgt X) (cnotFrame (S (.enc a (chkCtl X) lastS j)).dB
        (S (.enc a (chkTgt X) lastS j)).dB) + pick (isTgt X) (cframe m εp (chkSlot a X j)) +
      (S (.chk a X j)).dA + mframe m εp (.tp (.chk a X j))
  | .tp (.fin b j) => pick b (cnotFrame (S (.chk sl 0 j)).dB (S (.chk sl 2 j)).dB) +
      pick b (cframe m εp (.fin j)) + (S (.fin b j)).dA + mframe m εp (.tp (.fin b j))
  | .rd a Y j => (S (.chk a (if Y then 3 else 1) j)).dB + mframe m εp (.rd a Y j)

/-- **The feeding factories of a record** and the block of each that enters its record: its own
Bell pair (first block) and the factories of the output frames it reads (second blocks). -/
def feed (sl : Fin 2) : Rec σ m → Finset (TRec σ m × Bool)
  | .tp (.enc a X s j) => insert (.enc a X s j, false)
      (if h : (s : ℕ) = 0 then ∅ else
        (nb (σ.ec m X s) j).image fun j' => (.enc a X ⟨s - 1, by omega⟩ j', true))
  | .tp (.chk a X j) =>
      {(.chk a X j, false), (.enc a (chkCtl X) lastS j, true), (.enc a (chkTgt X) lastS j, true)}
  | .tp (.fin b j) => {(.fin b j, false), (.chk sl 0 j, true), (.chk sl 2 j, true)}
  | .rd a Y j => {(.chk a (if Y then 3 else 1) j, true)}

/-- The qubits of the faulty physical locations of a record. -/
def wfault (r : Rec σ m) : Finset (Pos m) :=
  univ.filter fun x => εp (.inl (r, x)) ≠ 0 ∨ ∃ c ∈ slot r, εp (.inr (c, x)) ≠ 0

/-- **The flagged nodes of a record**: those of the blocks of its feeding factories. -/
def recE (sl : Fin 2) (r : Rec σ m) : Finset (Node m) :=
  (feed m sl r).biUnion fun f => (S f.1).fE f.2

/-- **The damaged nodes of a record**: those of its feeding factories, and the qubits of its
faulty physical locations. -/
def recD (sl : Fin 2) (r : Rec σ m) : Finset (Node m) :=
  (feed m sl r).biUnion (fun f => (S f.1).fD f.2) ∪ (wfault m εp r).image (leaf m)

/-- **Knill's flagged decoding of a record.** -/
noncomputable def decR (sl : Fin 2) (r : Rec σ m) : Option (Symp (KA m) F2) :=
  decF knillCorr m (recE m S sl r) (recU m εp S sl r)

open scoped Classical in
/-- The logical error left by a record: zero when its decoding is correct, the adversarial
by-product otherwise. -/
noncomputable def injE (sl : Fin 2) (r : Rec σ m) : Symp (KA m) F2 :=
  if decR m εp S sl r = some 0 then 0 else byp r

/-- Some inner record (not of the last step) of the encoder of `(a, X)` fails. -/
def coreFail (a : Fin 2) (X : Fin 4) : Prop :=
  ∃ s j, s ≠ lastS ∧ decR m εp S 0 (.tp (.enc a X s j)) ≠ some 0

open scoped Classical in
/-- **The output error of the encoder of `(a, X)`**: arbitrary when an inner record fails (the
error spreads over the block through the encoder's `CNOT`s), plus the errors of its last step,
each on its own sub-block. -/
noncomputable def encOut (a : Fin 2) (X : Fin 4) : Symp (Lev m × KA m) F2 :=
  (if coreFail m εp S a X then core (a, X) else 0) +
    assemble fun j => injE m εp byp S 0 (.tp (.enc a X lastS j))

/-- **The verified preparation of attempt `a` at the level of sub-blocks**
(`KnillConcat.VFaults`): the errors left by its records. The final `CNOT` follows the
selection and is added in `KnillConcat.Nested.outL`. -/
noncomputable def vf (a : Fin 2) : VFaults (Lev m) (KA m) where
  encA := encOut m εp byp core S a 0
  encA' := encOut m εp byp core S a 1
  encB := encOut m εp byp core S a 2
  encB' := encOut m εp byp core S a 3
  cnA' := assemble fun j => injE m εp byp S 0 (.tp (.chk a 1 j))
  cnA := assemble fun j => injE m εp byp S 0 (.tp (.chk a 0 j))
  cnB := assemble fun j => injE m εp byp S 0 (.tp (.chk a 2 j))
  cnB' := assemble fun j => injE m εp byp S 0 (.tp (.chk a 3 j))
  msA' := assemble fun j => injE m εp byp S 0 (.rd a false j)
  msB' := assemble fun j => injE m εp byp S 0 (.rd a true j)
  fA := 0
  fB := 0

/-- **Attempt `a` is good**: its verification accepts and none of its records is flagged. -/
def ok (a : Fin 2) : Prop :=
  (vf m εp byp core S a).Accepted (top m) ∧ ∀ r : Rec σ m, att r = some a → decR m εp S 0 r ≠ none

open scoped Classical in
/-- The selected attempt: the first good one. -/
noncomputable def sel : Fin 2 := if ok m εp byp core S 0 then 0 else 1

/-- Both attempts are rejected. -/
def rej : Prop := ¬ ok m εp byp core S 0 ∧ ¬ ok m εp byp core S 1

/-- **The delivered logical frame of the Bell pair** at the level of sub-blocks: the selected
attempt, followed by the final `CNOT` with the errors of its records. -/
noncomputable def outL : Symp (Lev m × KA m) F2 × Symp (Lev m × KA m) F2 :=
  (vf m εp byp core S (sel m εp byp core S)).out +
    (assemble fun j => injE m εp byp S (sel m εp byp core S) (.tp (.fin false j)),
      assemble fun j => injE m εp byp S (sel m εp byp core S) (.tp (.fin true j)))

/-- **Compatibility of a record with a target** `(X, p)` of the selected attempt `sl`: the
failures of records compatible with one target damage the delivered pair only on the sub-block
`p`. The encoder `X` (if any) may fail anywhere; the other records must be at `p` (for the
encoders, only their last step). -/
def Compat {M : Type} {n : ℕ} (sl : Fin 2) (t : Option (Fin 4) × M) : Rc M n → Prop
  | .tp (.enc a X s j) => a = sl ∧ (t.1 = some X ∨ ((s : ℕ) = n - 1 ∧ j = t.2))
  | .tp (.chk a _ j) => a = sl ∧ j = t.2
  | .tp (.fin _ j) => j = t.2
  | .rd a _ j => a = sl ∧ j = t.2

/-- **The relevant failed records**: the failed records of the selected attempt and of the final
step. -/
def Fl (r : Rec σ m) : Prop :=
  decR m εp S (sel m εp byp core S) r ≠ some 0 ∧
    (att r = some (sel m εp byp core S) ∨ att r = none)

/-- **The failures fit one target.** -/
def single : Prop :=
  ∃ t : Option (Fin 4) × Lev m, ∀ r, Fl m εp byp core S r → Compat (sel m εp byp core S) t r

/-- A default sub-block. -/
def lev0 (m : ℕ) : Lev m := ⟨0, by cases m <;> simp [Km]⟩

open scoped Classical in
/-- The chosen target. -/
noncomputable def tgt : Option (Fin 4) × Lev m :=
  if h : single m εp byp core S then h.choose else (none, lev0 m)

/-- **The specification of the representative of the delivered pair**: on the sub-block of the
target, equal to the delivered frame up to the Bell stabilizer, and zero without failures. -/
def RepSpec (v : Symp (Lev m × KA m) F2 × Symp (Lev m × KA m) F2) : Prop :=
  OnBlocks {(tgt m εp byp core S).2} v.1 ∧ OnBlocks {(tgt m εp byp core S).2} v.2 ∧
    (top m).TrivBell ((outL m εp byp core S).1 + v.1) ((outL m εp byp core S).2 + v.2) ∧
    ((∀ r, ¬ Fl m εp byp core S r) → v = 0)

open scoped Classical in
/-- **The representative of the delivered pair** modulo its Bell stabilizer (the delivered frame
itself when no representative is available). -/
noncomputable def vrep : Symp (Lev m × KA m) F2 × Symp (Lev m × KA m) F2 :=
  if h : ∃ v, RepSpec m εp byp core S v then h.choose else outL m εp byp core S

open scoped Classical in
/-- The sub-blocks with a flagged final record. -/
noncomputable def flagJ : Finset (Lev m) :=
  univ.filter fun j => decR m εp S (sel m εp byp core S) (.tp (.fin false j)) = none ∨
    decR m εp S (sel m εp byp core S) (.tp (.fin true j)) = none

open scoped Classical in
/-- **The flagged nodes of a delivered block** (`b`: `false` for `A`, `true` for `B`): the whole
block when both attempts are rejected, the sub-blocks with a flagged final record, and the flags
of the output frames of the final step below their sub-blocks. -/
noncomputable def delE (b : Bool) : Finset (Node (m + 1)) :=
  (if rej m εp byp core S then {root (m + 1)} else ∅) ∪
    (flagJ m εp byp core S).image (fun j => child j (root m)) ∪
    univ.biUnion fun j => ((S (.fin b j)).EB).image (child j)

open scoped Classical in
/-- **The damaged nodes of a delivered block**: the whole block when the failures do not fit one
target, the sub-block of the target when some relevant failure is not flagged, and the damage of
the output frames of the final step below their sub-blocks. -/
noncomputable def delD (b : Bool) : Finset (Node (m + 1)) :=
  (if single m εp byp core S then ∅ else {root (m + 1)}) ∪
    (if single m εp byp core S ∧ ∃ r, Fl m εp byp core S r ∧
        decR m εp S (sel m εp byp core S) r ≠ none
      then {child (tgt m εp byp core S).2 (root m)} else ∅) ∪
    univ.biUnion fun j => ((S (.fin b j)).DB).image (child j)

/-- **The delivery of a factory of level `m + 1`**: the representative of the delivered pair on
the sub-blocks, glued with the output frames of the final step (the second blocks of its Bell
pairs). -/
noncomputable def build : Del (m + 1) where
  dA := glue fun j => rep (blockOf (vrep m εp byp core S).1 j) + (S (.fin false j)).dB
  dB := glue fun j => rep (blockOf (vrep m εp byp core S).2 j) + (S (.fin true j)).dB
  EA := delE m εp byp core S false
  DA := delD m εp byp core S false
  EB := delE m εp byp core S true
  DB := delD m εp byp core S true

end Build

/-! ### The nested factories -/

/-- A linear logical representative map of every level. -/
noncomputable def repm (m : ℕ) : Symp (KA m) F2 →ₗ[F2] Symp (Pos m) F2 :=
  Classical.choose (exists_rep m)

theorem repm_isRep (m : ℕ) : IsRep (repm m) := Classical.choose_spec (exists_rep m)

/-- The location values of the factory of a teleportation record. -/
def subε {m : ℕ} (ε : FLoc σ (m + 1) → V) (f : TRec σ m) : FLoc σ m → V :=
  fun l => ε (.inl (f, l))

open scoped Classical in
/-- **The delivery of the nested factory of level `m`** from its location values and its
adversarial data: a physical Bell pair at level `0`; at level `m + 1`, `KnillConcat.Nested.build`
on the deliveries of the factories of its teleportation records. -/
noncomputable def fac : (m : ℕ) → (FLoc σ m → V) → Adv σ m → Del m
  | 0, ε, _ =>
    { dA := fr0 fun _ : Pos 0 => ε false
      dB := fr0 fun _ : Pos 0 => ε true
      EA := ∅
      DA := if ε false = 0 then ∅ else {root 0}
      EB := ∅
      DB := if ε true = 0 then ∅ else {root 0} }
  | m + 1, ε, adv => build m (repm m) (fun l => ε (.inr l)) adv.1 adv.2.1
      (fun f => fac m (subε σ ε f) (adv.2.2 f))

/-! ### Covered frames under the Clifford layers -/

theorem cov_px : ∀ {n : ℕ} {D : Finset (Node n)} {u : Symp (Pos n) F2}, Cov n D u →
    Cov n D (px u)
  | 0, _, _, h => h.imp (fun h0 => by rw [h0, map_zero]) id
  | _ + 1, _, _, h => h.imp id fun hj j => by rw [res_px]; exact cov_px (hj j)

theorem cov_pz {n : ℕ} {D : Finset (Node n)} {u : Symp (Pos n) F2} (h : Cov n D u) :
    Cov n D (pz u) := by
  rw [pz_eq]
  simpa only [union_self] using h.add (cov_px h)

theorem cov_add' {n : ℕ} {D : Finset (Node n)} {u v : Symp (Pos n) F2} (hu : Cov n D u)
    (hv : Cov n D v) : Cov n D (u + v) := by
  simpa only [union_self] using hu.add hv

theorem cov_cnotFrame {n : ℕ} {D : Finset (Node n)} {u v : Symp (Pos n) F2} (hu : Cov n D u)
    (hv : Cov n D v) : Cov n D (cnotFrame u v).1 ∧ Cov n D (cnotFrame u v).2 := by
  rw [cnotFrame_eq]
  exact ⟨cov_add' hu (cov_pz hv), cov_add' hv (cov_px hu)⟩

theorem cov_pick {n : ℕ} {D : Finset (Node n)} {u v : Symp (Pos n) F2} (hu : Cov n D u)
    (hv : Cov n D v) (b : Bool) : Cov n D (pick b (u, v)) := by
  cases b
  · exact hu
  · exact hv

theorem cov_layer {n k : ℕ} {D : Finset (Node n)} (cn : Option (Fin k × Fin k))
    {f : Fin k → Symp (Pos n) F2} (b : Fin k) (h : ∀ b' ∈ nb cn b, Cov n D (f b')) :
    Cov n D (layer cn f b) := by
  rcases cn with _ | ⟨c, t⟩
  · exact h b (by simp [nb])
  · simp only [layer]
    by_cases hc : b = c
    · subst hc
      simp only [↓reduceIte]
      exact (cov_cnotFrame (h b (by simp [nb])) (h t (by simp [nb]))).1
    · by_cases ht : b = t
      · subst ht
        simp only [hc, ↓reduceIte]
        exact (cov_cnotFrame (h c (by simp [nb])) (h b (by simp [nb]))).2
      · simp only [hc, ht, ↓reduceIte]
        exact h b (by simp [nb, hc, ht])

theorem cov_inj {n k : ℕ} {D : Finset (Node n)} (cn : Option (Fin k × Fin k))
    {f : Symp (Pos n) F2 × Symp (Pos n) F2} (h1 : Cov n D f.1) (h2 : Cov n D f.2) (b : Fin k) :
    Cov n D (inj cn f b) := by
  rcases cn with _ | ⟨c, t⟩
  · exact cov_zero n D
  · simp only [inj]
    split_ifs
    · exact h1
    · exact h2
    · exact cov_zero n D

/-- A frame whose support sits at damaged qubits is covered. -/
theorem cov_of_support {n : ℕ} {D : Finset (Node n)} {u : Symp (Pos n) F2}
    (h : ∀ x ∈ Symp.support u, leaf n x ∈ D) : Cov n D u :=
  Cov.mono (fun β hβ => by
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hβ
    exact h x hx) (cov_support n u)

/-! ### The record faults are covered -/

section Cover

variable {σ} (m : ℕ) (εp : PL σ m → V) (S : TRec σ m → Del m)

theorem cov_of_feed {sl : Fin 2} {r : Rec σ m} (hS : ∀ f, (S f).Covered) {f : TRec σ m × Bool}
    (hf : f ∈ feed m sl r) :
    Cov m (recE m S sl r ∪ recD m εp S sl r) ((S f.1).fr f.2) :=
  Cov.mono (union_subset_union (subset_biUnion_of_mem _ hf)
    (subset_union_left.trans' (subset_biUnion_of_mem _ hf))) (hS f.1 f.2)

theorem cov_of_wfault {sl : Fin 2} {r : Rec σ m} {u : Symp (Pos m) F2}
    (h : ∀ x ∈ Symp.support u, x ∈ wfault m εp r) :
    Cov m (recE m S sl r ∪ recD m εp S sl r) u :=
  cov_of_support fun x hx => mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (h x hx)))

theorem cov_mframe (sl : Fin 2) (r : Rec σ m) :
    Cov m (recE m S sl r ∪ recD m εp S sl r) (mframe m εp r) :=
  cov_of_wfault m εp S fun _ hx => mem_filter.2 ⟨mem_univ _,
    Or.inl (ne_zero_of_mem_support_fr0 (f := fun y => εp (.inl (r, y))) hx)⟩

theorem cov_cframe (sl : Fin 2) {r : Rec σ m} {c : CS (Lev m) (σ.e + 1)} (hc : slot r = some c) :
    Cov m (recE m S sl r ∪ recD m εp S sl r) (cframe m εp c).1 ∧
      Cov m (recE m S sl r ∪ recD m εp S sl r) (cframe m εp c).2 :=
  ⟨cov_of_wfault m εp S fun _ hx => mem_filter.2 ⟨mem_univ _,
      Or.inr ⟨c, by rw [hc]; rfl,
        ne_zero_of_mem_support_fr0 (f := fun y => εp (.inr (c, y))) hx⟩⟩,
    cov_of_wfault m εp S fun _ hx => mem_filter.2 ⟨mem_univ _,
      Or.inr ⟨c, by rw [hc]; rfl,
        ne_zero_of_mem_support_fr1 (f := fun y => εp (.inr (c, y))) hx⟩⟩⟩

/-- **The record fault of every record is covered** by its flagged and damaged nodes, when the
deliveries of the factories below are covered. -/
theorem cov_recU (hS : ∀ f, (S f).Covered) (sl : Fin 2) (r : Rec σ m) :
    Cov m (recE m S sl r ∪ recD m εp S sl r) (recU m εp S sl r) := by
  have hm := cov_mframe m εp S sl r
  rcases r with (⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b, j⟩) | ⟨a, Y, j⟩
  · have hA := cov_of_feed m εp S hS (sl := sl) (r := .tp (.enc a X s j))
      (f := (.enc a X s j, false)) (by unfold feed; exact mem_insert_self _ _)
    have hc := cov_cframe m εp S sl (r := .tp (.enc a X s j)) rfl
    refine cov_add' (cov_add' (cov_add' (cov_layer _ j fun j' hj' => ?_)
      (cov_inj _ hc.1 hc.2 j)) hA) hm
    unfold prevE
    split_ifs with h0
    · exact cov_zero _ _
    · exact cov_of_feed m εp S hS (f := (.enc a X ⟨s - 1, by omega⟩ j', true)) (by
        simp only [feed, h0, ↓reduceDIte]
        exact mem_insert_of_mem (mem_image_of_mem _ hj'))
  · have hA := cov_of_feed m εp S hS (sl := sl) (r := .tp (.chk a X j))
      (f := (.chk a X j, false)) (by simp [feed])
    have h1 := cov_of_feed m εp S hS (sl := sl) (r := .tp (.chk a X j))
      (f := (.enc a (chkCtl X) lastS j, true)) (by simp [feed])
    have h2 := cov_of_feed m εp S hS (sl := sl) (r := .tp (.chk a X j))
      (f := (.enc a (chkTgt X) lastS j, true)) (by simp [feed])
    have hcn := cov_cnotFrame h1 h2
    have hc := cov_cframe m εp S sl (r := .tp (.chk a X j)) rfl
    exact cov_add' (cov_add' (cov_add' (cov_pick hcn.1 hcn.2 _) (cov_pick hc.1 hc.2 _)) hA) hm
  · have hA := cov_of_feed m εp S hS (sl := sl) (r := .tp (.fin b j))
      (f := (.fin b j, false)) (by simp [feed])
    have h1 := cov_of_feed m εp S hS (sl := sl) (r := .tp (.fin b j))
      (f := (.chk sl 0 j, true)) (by simp [feed])
    have h2 := cov_of_feed m εp S hS (sl := sl) (r := .tp (.fin b j))
      (f := (.chk sl 2 j, true)) (by simp [feed])
    have hcn := cov_cnotFrame h1 h2
    have hc := cov_cframe m εp S sl (r := .tp (.fin b j)) rfl
    exact cov_add' (cov_add' (cov_add' (cov_pick hcn.1 hcn.2 _) (cov_pick hc.1 hc.2 _)) hA) hm
  · have h1 := cov_of_feed m εp S hS (sl := sl) (r := .rd a Y j)
      (f := (.chk a (if Y then 3 else 1) j, true)) (by simp [feed])
    exact cov_add' h1 hm

end Cover

/-! ### The representative of the delivered pair -/

section Rep

variable {σ} (m : ℕ) (rep : Symp (KA m) F2 →ₗ[F2] Symp (Pos m) F2) (εp : PL σ m → V)
  (byp : Rec σ m → Symp (KA m) F2) (core : Fin 2 × Fin 4 → Symp (Lev m × KA m) F2)
  (S : TRec σ m → Del m)

theorem feed_att {r : Rec σ m} (hr : att r ≠ none) (sl : Fin 2) :
    feed m sl r = feed m 0 r := by
  rcases r with (⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b, j⟩) | ⟨a, Y, j⟩ <;>
    first | rfl | exact absurd rfl hr

theorem recU_att {r : Rec σ m} (hr : att r ≠ none) (sl : Fin 2) :
    recU m εp S sl r = recU m εp S 0 r := by
  rcases r with (⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b, j⟩) | ⟨a, Y, j⟩ <;>
    first | rfl | exact absurd rfl hr

theorem decR_att {r : Rec σ m} (hr : att r ≠ none) (sl : Fin 2) :
    decR m εp S sl r = decR m εp S 0 r := by
  simp only [decR, recE, feed_att m hr sl, recU_att m εp S hr sl]

theorem injE_eq_zero {sl : Fin 2} {r : Rec σ m} (h : decR m εp S sl r = some 0) :
    injE m εp byp S sl r = 0 := by
  simp [injE, h]

/-- A good attempt is selected unless both are rejected. -/
theorem ok_sel (h : ¬ rej m εp byp core S) : ok m εp byp core S (sel m εp byp core S) := by
  classical
  unfold sel
  split_ifs with h0
  · exact h0
  · by_contra h1
    exact h ⟨h0, h1⟩

theorem compat_tgt (h : single m εp byp core S) (r : Rec σ m) (hr : Fl m εp byp core S r) :
    Compat (sel m εp byp core S) (tgt m εp byp core S) r := by
  classical
  unfold tgt
  simp only [h, ↓reduceDIte]
  exact h.choose_spec r hr

/-- The failure of an attempt record makes it relevant if its attempt is selected. -/
theorem fl_of_att {r : Rec σ m} (ha : att r = some (sel m εp byp core S))
    (hf : decR m εp S 0 r ≠ some 0) : Fl m εp byp core S r :=
  ⟨by rwa [decR_att m εp S (by rw [ha]; exact Option.some_ne_none _)], Or.inl ha⟩

/-- **The fields of the selected attempt sit at the target**, except the arbitrary encoder. -/
theorem onPos_vf (h : single m εp byp core S) :
    (vf m εp byp core S (sel m εp byp core S)).OnPos (tgt m εp byp core S).1
      (tgt m εp byp core S).2 := by
  classical
  set a := sel m εp byp core S
  set t := tgt m εp byp core S
  have hC := compat_tgt m εp byp core S h
  -- a record of the selected attempt that fails is compatible with the target
  have hz : ∀ r : Rec σ m, att r = some a → ¬ Compat a t r →
      injE m εp byp S 0 r = 0 := fun r ha hn => by
    by_contra hne
    exact hn (hC _ (fl_of_att m εp byp core S ha fun h0 => hne (injE_eq_zero m εp byp S h0)))
  have hasm : ∀ (f : Lev m → Rec σ m), (∀ j, att (f j) = some a) →
      (∀ j, j ≠ t.2 → ¬ Compat a t (f j)) →
      OnBlocks {t.2} (assemble fun j => injE m εp byp S 0 (f j)) := fun f ha hn =>
    onBlocks_assemble fun j hj => hz (f j) (ha j) (hn j (by simpa using hj))
  have henc : ∀ X : Fin 4, t.1 ≠ some X → OnBlocks {t.2} (encOut m εp byp core S a X) := by
    intro X hX
    have hcore : ¬ coreFail m εp S a X := by
      rintro ⟨s, j, hs, hf⟩
      have hc := hC _ (fl_of_att m εp byp core S (r := .tp (.enc a X s j)) rfl hf)
      rcases hc.2 with h1 | ⟨h1, -⟩
      · exact hX h1
      · exact hs (Fin.ext (by simp [lastS, h1]))
    simp only [encOut, hcore, ↓reduceIte, zero_add]
    exact hasm _ (fun _ => rfl) fun j hj hc => by
      rcases hc.2 with h1 | ⟨-, h1⟩
      · exact hX h1
      · exact hj h1
  have hchk : ∀ X : Fin 4, OnBlocks {t.2} (assemble fun j =>
      injE m εp byp S 0 (.tp (.chk a X j))) :=
    fun X => hasm _ (fun _ => rfl) fun j hj hc => hj hc.2
  have hrd : ∀ Y : Bool, OnBlocks {t.2} (assemble fun j => injE m εp byp S 0 (.rd a Y j)) :=
    fun Y => hasm _ (fun _ => rfl) fun j hj hc => hj hc.2
  exact ⟨henc 0, henc 1, henc 2, henc 3, hchk 1, hchk 0, hchk 2, hchk 3, hrd false, hrd true,
    onBlocks_zero _, onBlocks_zero _⟩

/-- **An attempt without failed records delivers the ideal pair.** -/
theorem vf_out_eq_zero {a : Fin 2}
    (h : ∀ r : Rec σ m, att r = some a → decR m εp S 0 r = some 0) :
    (vf m εp byp core S a).out = 0 := by
  have hz : ∀ r : Rec σ m, att r = some a → injE m εp byp S 0 r = 0 := fun r hr =>
    injE_eq_zero m εp byp S (h r hr)
  have hcore : ∀ X, ¬ coreFail m εp S a X := fun X ⟨s, j, _, hf⟩ => hf (h _ rfl)
  have hE : ∀ X, encOut m εp byp core S a X = 0 := fun X => by
    simp only [encOut, hcore, ↓reduceIte, zero_add]
    rw [show (fun j => injE m εp byp S 0 (.tp (.enc a X lastS j))) = fun _ => 0 from
      funext fun j => hz _ rfl, assemble_zero]
  have hC : ∀ X, (assemble fun j => injE m εp byp S 0 (.tp (.chk a X j))) = 0 := fun X => by
    rw [show (fun j => injE m εp byp S 0 (.tp (.chk a X j))) = fun _ => 0 from
      funext fun j => hz _ rfl, assemble_zero]
  simp only [VFaults.out, VFaults.outA, VFaults.outB, vf, hE, hC, cnotFrame_eq, map_zero,
    add_zero]
  rfl

/-- **A representative of the delivered pair exists** when the failures fit one target and an
attempt is selected. -/
theorem exists_repSpec (h : single m εp byp core S) (hr : ¬ rej m εp byp core S) :
    ∃ v, RepSpec m εp byp core S v := by
  classical
  by_cases hF : ∀ r, ¬ Fl m εp byp core S r
  · -- no relevant failure: the delivered frame vanishes
    have hout : outL m εp byp core S = 0 := by
      have h0 := vf_out_eq_zero m εp byp core S (a := sel m εp byp core S) fun r ha => by
        by_contra hne
        exact hF r (fl_of_att m εp byp core S ha hne)
      have hzf : ∀ (b : Bool) j, injE m εp byp S (sel m εp byp core S) (.tp (.fin b j)) = 0 :=
        fun b j => by
          by_contra hne
          exact hF _ ⟨fun h0 => hne (injE_eq_zero m εp byp S h0), Or.inr rfl⟩
      simp only [outL, h0, hzf, assemble_zero, zero_add]
      rfl
    refine ⟨0, onBlocks_zero _, onBlocks_zero _, ?_, fun _ => rfl⟩
    rw [hout]
    simpa using TopCode.trivBell_zero
  · push Not at hF
    have hacc := (ok_sel m εp byp core S hr).1
    obtain ⟨vA, vB, hvA, hvB, hB⟩ := VFaults.out_of_onPos (top_isCSS m) (top_completes m)
      (onPos_vf m εp byp core S h) hacc
    have hC := compat_tgt m εp byp core S h
    have hfin : ∀ b : Bool, OnBlocks {(tgt m εp byp core S).2}
        (assemble fun j => injE m εp byp S (sel m εp byp core S) (.tp (.fin b j))) := fun b =>
      onBlocks_assemble fun j hj => by
        by_contra hne
        exact (by simpa using hj : j ≠ (tgt m εp byp core S).2)
          (hC _ ⟨fun h0 => hne (injE_eq_zero m εp byp S h0), Or.inr rfl⟩)
    refine ⟨(vA + assemble fun j => injE m εp byp S (sel m εp byp core S) (.tp (.fin false j)),
      vB + assemble fun j => injE m εp byp S (sel m εp byp core S) (.tp (.fin true j))),
      hvA.add (hfin false), hvB.add (hfin true), ?_, fun h0 => absurd hF (by
        push Not; exact h0)⟩
    convert hB using 1
    · simp only [outL, Prod.fst_add]
      f2_abel
    · simp only [outL, Prod.snd_add]
      f2_abel

theorem repSpec_vrep (h : single m εp byp core S) (hr : ¬ rej m εp byp core S) :
    RepSpec m εp byp core S (vrep m εp byp core S) := by
  classical
  have hex := exists_repSpec m εp byp core S h hr
  unfold vrep
  simp only [hex, ↓reduceDIte]
  exact hex.choose_spec

theorem build_fE (b : Bool) :
    (build m rep εp byp core S).fE b = delE m εp byp core S b := by
  cases b <;> rfl

theorem build_fD (b : Bool) :
    (build m rep εp byp core S).fD b = delD m εp byp core S b := by
  cases b <;> rfl

theorem build_fr (b : Bool) :
    (build m rep εp byp core S).fr b =
      glue fun j => rep (blockOf (pick b (vrep m εp byp core S)) j) + (S (.fin b j)).dB := by
  cases b <;> rfl

/-- **The delivery of a factory is covered** by its flagged and damaged nodes, when the
deliveries of the factories below are covered. -/
theorem build_covered (hS : ∀ f, (S f).Covered) : (build m rep εp byp core S).Covered := by
  classical
  intro b
  rw [build_fE, build_fD, build_fr]
  have hsub : ∀ j, Cov m (nsub j (delE m εp byp core S b ∪ delD m εp byp core S b))
      (S (.fin b j)).dB := fun j => by
    refine Cov.mono (fun β hβ => ?_) (hS (.fin b j) true)
    have h1 : (S (.fin b j)).fE true ∪ (S (.fin b j)).fD true =
        (S (.fin b j)).EB ∪ (S (.fin b j)).DB := rfl
    rw [h1, mem_union] at hβ
    rw [mem_nsub]
    simp only [delE, delD, mem_union]
    rcases hβ with hβ | hβ
    · exact Or.inl (Or.inr (mem_biUnion.2 ⟨j, mem_univ _, mem_image_of_mem _ hβ⟩))
    · exact Or.inr (Or.inr (mem_biUnion.2 ⟨j, mem_univ _, mem_image_of_mem _ hβ⟩))
  by_cases hr : rej m εp byp core S ∨ ¬ single m εp byp core S
  · refine cov_of_root _ _ ?_
    rcases hr with h | h
    · exact mem_union_left _ (by simp [delE, h])
    · exact mem_union_right _ (by simp [delD, h])
  push Not at hr
  obtain ⟨hr, hs⟩ := hr
  have hspec := repSpec_vrep m εp byp core S hs hr
  set p := (tgt m εp byp core S).2
  have hp : ∀ v : Symp (Lev m × KA m) F2,
      ((∀ r, ¬ Fl m εp byp core S r) → v = 0) →
      v = 0 ∨ child p (root m) ∈ delE m εp byp core S b ∪ delD m εp byp core S b := by
    intro v hv
    by_cases hF : ∀ r, ¬ Fl m εp byp core S r
    · exact Or.inl (hv hF)
    push Not at hF
    obtain ⟨r, hr'⟩ := hF
    right
    by_cases hw : decR m εp S (sel m εp byp core S) r ≠ none
    · refine mem_union_right _ (mem_union_left _ (mem_union_right _ ?_))
      rw [ite_eq_left_of_eq_true _ _ (eq_true ⟨hs, r, hr', hw⟩)]
      exact mem_singleton_self _
    · push Not at hw
      rcases hr'.2 with ha | ha
      · exact absurd hw ((ok_sel m εp byp core S hr).2 r ha ∘ fun h => by
          rwa [decR_att m εp S (by rw [ha]; exact Option.some_ne_none _)] at h)
      · rcases r with (⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b', j⟩) | ⟨a, Y, j⟩ <;>
          simp only [att, reduceCtorEq] at ha
        have hj : j = p := compat_tgt m εp byp core S hs _ hr'
        have hfl : j ∈ flagJ m εp byp core S := by
          simp only [flagJ, mem_filter, mem_univ, true_and]
          cases b' <;> simp [hw]
        refine mem_union_left _ ?_
        rw [← hj]
        simp only [delE, mem_union]
        exact Or.inl (Or.inr (mem_image_of_mem _ hfl))
  cases b
  · exact cov_glue_rep rep hspec.1 (hp _ fun h => by rw [hspec.2.2.2 h]; rfl) hsub
  · exact cov_glue_rep rep hspec.2.1 (hp _ fun h => by rw [hspec.2.2.2 h]; rfl) hsub

end Rep

/-- **Every delivery of the nested factories is covered.** -/
theorem fac_covered : ∀ (m : ℕ) (ε : FLoc σ m → V) (adv : Adv σ m), (fac σ m ε adv).Covered
  | 0, ε, _ => fun b => by
    cases b
    · by_cases h : ε false = 0
      · refine Or.inl ?_
        simp only [fac, Del.fr, Bool.false_eq_true, ↓reduceIte, h]
        funext s
        rcases s with x | x <;> rfl
      · exact Or.inr (by simp [fac, Del.fE, Del.fD, h])
    · by_cases h : ε true = 0
      · refine Or.inl ?_
        simp only [fac, Del.fr, ↓reduceIte, h]
        funext s
        rcases s with x | x <;> rfl
      · exact Or.inr (by simp [fac, Del.fE, Del.fD, h])
  | m + 1, ε, adv => build_covered m (repm m) _ _ _ _ fun f => fac_covered m _ _

/-! ### Gadgets and their static data -/

/-- **The gadgets of level `n` in a factory of level `K`**: the own records of the factory (when
`K = n + 1`) and the gadgets of the factories of its teleportation records. -/
def RIn (n : ℕ) : ℕ → Type
  | 0 => Empty
  | k + 1 => ({_u : Unit // k = n} × Rec σ k) ⊕ (TRec σ k × RIn n k)

instance instFintypeRIn (n : ℕ) : ∀ k, Fintype (RIn σ n k)
  | 0 => inferInstanceAs (Fintype Empty)
  | k + 1 => letI := instFintypeRIn n k
    inferInstanceAs (Fintype (({_u : Unit // k = n} × Rec σ k) ⊕ (TRec σ k × RIn σ n k)))

instance instDecidableEqRIn (n : ℕ) : ∀ k, DecidableEq (RIn σ n k)
  | 0 => inferInstanceAs (DecidableEq Empty)
  | k + 1 => letI := instDecidableEqRIn n k
    inferInstanceAs (DecidableEq (({_u : Unit // k = n} × Rec σ k) ⊕ (TRec σ k × RIn σ n k)))

variable {σ}

/-- The locations of the factory of a teleportation record, inside the factory. -/
def lin {k : ℕ} (f : TRec σ k) : FLoc σ k ↪ FLoc σ (k + 1) :=
  ⟨fun l => Sum.inl (f, l), fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

/-- The physical locations of a factory, inside the factory. -/
def lph {k : ℕ} : PL σ k ↪ FLoc σ (k + 1) := ⟨fun l => Sum.inr l, fun _ _ h => Sum.inr.inj h⟩

/-- The gadgets of the factory of a teleportation record, inside the factory. -/
def gup {n k : ℕ} (f : TRec σ k) : RIn σ n k ↪ RIn σ n (k + 1) :=
  ⟨fun g => Sum.inr (f, g), fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩

/-- An own record of a factory of level `k + 1`, as a gadget of level `n = k`. -/
def gown {n k : ℕ} (h : k = n) (r : Rec σ k) : RIn σ n (k + 1) := Sum.inl (⟨(), h⟩, r)

theorem gown_injective {n k : ℕ} (h : k = n) : Function.Injective (gown (σ := σ) h) :=
  fun _ _ e => congrArg Prod.snd (Sum.inl.inj e)

/-- The qubit of a physical location. -/
def plPos {k : ℕ} : PL σ k → Pos k := Sum.elim Prod.snd Prod.snd

/-- **The static feeding factories of a record**: those of `KnillConcat.Nested.feed`, with both
attempts for the final step. -/
def feedS {k : ℕ} : Rec σ k → Finset (TRec σ k × Bool)
  | .tp (.enc a X s j) => feed k 0 (.tp (.enc a X s j))
  | .tp (.chk a X j) => feed k 0 (.tp (.chk a X j))
  | .tp (.fin b j) => feed k 0 (.tp (.fin b j)) ∪ feed k 1 (.tp (.fin b j))
  | .rd a Y j => feed k 0 (.rd a Y j)

theorem feed_subset_feedS {k : ℕ} (sl : Fin 2) (r : Rec σ k) : feed k sl r ⊆ feedS r := by
  rcases r with (⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b, j⟩) | ⟨a, Y, j⟩
  · exact (feed_att k (r := .tp (.enc a X s j)) (Option.some_ne_none _) sl).subset
  · exact (feed_att k (r := .tp (.chk a X j)) (Option.some_ne_none _) sl).subset
  · fin_cases sl
    · exact subset_union_left
    · exact subset_union_right
  · exact (feed_att k (r := .rd a Y j) (Option.some_ne_none _) sl).subset

open scoped Classical in
/-- **The physical window of a record**: its Bell measurement and its `CNOT` slot, at every
qubit. -/
noncomputable def win {k : ℕ} (r : Rec σ k) : Finset (PL σ k) :=
  univ.filter fun l => Sum.elim (fun p => p.1 = r) (fun p => slot r = some p.1) l

/-- **The region of an own record**: its window and all locations of its static feeding
factories. -/
noncomputable def oreg {k : ℕ} (r : Rec σ k) : Finset (FLoc σ (k + 1)) :=
  (win r).map lph ∪ (feedS r).biUnion fun f => univ.map (lin f.1)

/-- A record may damage the sub-block `j`: every encoder record (its encoder may be the
arbitrary one), and the other records at `j`. -/
def CompatPos {M : Type} {n : ℕ} (j : M) : Rc M n → Prop
  | .tp (.enc _ _ _ _) => True
  | .tp (.chk _ _ j') => j' = j
  | .tp (.fin _ j') => j' = j
  | .rd _ _ j' => j' = j

open scoped Classical in
/-- **The physical sources of the marks of a delivered block**: the qubit of a physical Bell pair;
below a sub-block `j`, those of the final factory at `j`, and at level `1` the regions of the own
records that may damage the qubit `j`. -/
noncomputable def srcPhys : (k : ℕ) → Bool → Node k → Finset (FLoc σ k)
  | 0, b, _ => {b}
  | _ + 1, _, none => ∅
  | k + 1, b, some (j, β) => (srcPhys k true β).map (lin (.fin b j)) ∪
      (if k = 0 then (univ.filter (CompatPos j)).biUnion oreg else ∅)

open scoped Classical in
/-- **The local sources of the marks of a delivered block**: at a sub-block `j`, the own records
that may damage it; below, those of the final factory at `j`. -/
noncomputable def srcLoc : (k : ℕ) → Bool → (β : Node k) → Finset (RIn σ (nlev k β) k)
  | 0, _, _ => ∅
  | _ + 1, _, none => ∅
  | k + 1, b, some (j, β) => (srcLoc k true β).map (gup (.fin b j)) ∪
      (if h : β = root k then (univ.filter (CompatPos j)).map
        ⟨gown (n := nlev k β) (by rw [h, nlev_root]), gown_injective _⟩ else ∅)

/-- The two singleton halves of a pair of own records. -/
def pairEmb {k : ℕ} : Rec σ k × Rec σ k ↪ Finset (RIn σ k (k + 1)) × Finset (RIn σ k (k + 1)) :=
  ⟨fun p => ({gown rfl p.1}, {gown rfl p.2}), fun p q h => by
    simp only [Prod.mk.injEq, singleton_inj] at h
    exact Prod.ext (gown_injective rfl h.1) (gown_injective rfl h.2)⟩

/-- The lifted Bell pairs. -/
def mapPairE {α β : Type*} (e : α ↪ β) : Finset α × Finset α ↪ Finset β × Finset β :=
  ⟨fun SS => (SS.1.map e, SS.2.map e), fun SS TT h => by
    simp only [Prod.mk.injEq, map_inj] at h
    exact Prod.ext h.1 h.2⟩

open scoped Classical in
/-- **The Bell-pair sources of the marks of a delivered block**: at the block, the pairs of own
records with disjoint regions; below a sub-block `j`, those of the final factory at `j`. -/
noncomputable def srcBell : (k : ℕ) → Bool → (β : Node k) →
    Finset (Finset (RIn σ (nlev k β - 1) k) × Finset (RIn σ (nlev k β - 1) k))
  | 0, _, _ => ∅
  | k + 1, _, none =>
      (univ.filter fun p : Rec σ k × Rec σ k => Disjoint (oreg p.1) (oreg p.2)).map pairEmb
  | k + 1, b, some (j, β) => (srcBell k true β).map (mapPairE (gup (.fin b j)))

open scoped Classical in
theorem srcPhys_some {k : ℕ} (b : Bool) (j : Lev k) (β : Node k) :
    srcPhys (σ := σ) (k + 1) b (child j β) = (srcPhys k true β).map (lin (.fin b j)) ∪
      (if k = 0 then (univ.filter (CompatPos j)).biUnion oreg else ∅) :=
  srcPhys.eq_3 _ _ _ _

open scoped Classical in
theorem srcLoc_some {k : ℕ} (b : Bool) (j : Lev k) (β : Node k) :
    srcLoc (σ := σ) (k + 1) b (child j β) = (srcLoc k true β).map (gup (.fin b j)) ∪
      (if h : β = root k then (univ.filter (CompatPos j)).map
        ⟨gown (n := nlev k β) (by rw [h, nlev_root]), gown_injective _⟩ else ∅) :=
  srcLoc.eq_3 _ _ _ _

open scoped Classical in
theorem srcBell_root {k : ℕ} (b : Bool) :
    srcBell (σ := σ) (k + 1) b (root (k + 1)) =
      (univ.filter fun p : Rec σ k × Rec σ k => Disjoint (oreg p.1) (oreg p.2)).map pairEmb :=
  srcBell.eq_2 _ _

theorem srcBell_some {k : ℕ} (b : Bool) (j : Lev k) (β : Node k) :
    srcBell (σ := σ) (k + 1) b (child j β) = (srcBell k true β).map (mapPairE (gup (.fin b j))) :=
  srcBell.eq_3 _ _ _ _

/-- The local gadgets of a node of the block of an own record: the sources of its feeding
factories. -/
noncomputable def oloc {k : ℕ} (r : Rec σ k) (β : Node k) : Finset (RIn σ (nlev k β) (k + 1)) :=
  (feedS r).biUnion fun f => (srcLoc k f.2 β).map (gup f.1)

/-- The Bell pairs of a node of the block of an own record. -/
noncomputable def obell {k : ℕ} (r : Rec σ k) (β : Node k) :
    Finset (Finset (RIn σ (nlev k β - 1) (k + 1)) × Finset (RIn σ (nlev k β - 1) (k + 1))) :=
  (feedS r).biUnion fun f => (srcBell k f.2 β).map (mapPairE (gup f.1))

open scoped Classical in
/-- The physical locations of a node of the block of an own record: the sources of its feeding
factories and, at a qubit, its window at the qubit. -/
noncomputable def ophys {k : ℕ} (r : Rec σ k) (β : Node k) : Finset (FLoc σ (k + 1)) :=
  (feedS r).biUnion (fun f => (srcPhys k f.2 β).map (lin f.1)) ∪
    ((win r).filter fun l => leaf k (plPos l) = β).map lph

/-! ### The data of every gadget -/

/-- The location values of the physical locations of a factory. -/
def εph {k : ℕ} (ε : FLoc σ (k + 1) → V) : PL σ k → V := fun l => ε (lph l)

/-- The deliveries of the factories of the teleportation records of a factory. -/
noncomputable def subDel {k : ℕ} (ε : FLoc σ (k + 1) → V) (adv : Adv σ (k + 1))
    (f : TRec σ k) : Del k :=
  fac σ k (subε σ ε f) (adv.2.2 f)

/-- The selected attempt of a factory. -/
noncomputable def osel {k : ℕ} (ε : FLoc σ (k + 1) → V) (adv : Adv σ (k + 1)) : Fin 2 :=
  sel k (εph ε) adv.1 adv.2.1 (subDel ε adv)

theorem fac_succ {k : ℕ} (ε : FLoc σ (k + 1) → V) (adv : Adv σ (k + 1)) :
    fac σ (k + 1) ε adv = build k (repm k) (εph ε) adv.1 adv.2.1 (subDel ε adv) := rfl

/-- The flagged nodes of an own record (at the level of its gadget). -/
noncomputable def ownE {k n : ℕ} (h : k = n) (ε : FLoc σ (k + 1) → V) (adv : Adv σ (k + 1))
    (r : Rec σ k) : Finset (Node n) := by
  subst h
  exact recE k (subDel ε adv) (osel ε adv) r

/-- The damaged nodes of an own record. -/
noncomputable def ownD {k n : ℕ} (h : k = n) (ε : FLoc σ (k + 1) → V) (adv : Adv σ (k + 1))
    (r : Rec σ k) : Finset (Node n) := by
  subst h
  exact recD k (εph ε) (subDel ε adv) (osel ε adv) r

/-- The record fault of an own record. -/
noncomputable def ownU {k n : ℕ} (h : k = n) (ε : FLoc σ (k + 1) → V) (adv : Adv σ (k + 1))
    (r : Rec σ k) : Symp (Pos n) F2 := by
  subst h
  exact recU k (εph ε) (subDel ε adv) (osel ε adv) r

/-- The local gadgets of an own record. -/
noncomputable def ownLoc {k n : ℕ} (h : k = n) (r : Rec σ k) (β : Node n) :
    Finset (RIn σ (nlev n β) (k + 1)) := by
  subst h
  exact oloc r β

/-- The Bell pairs of an own record. -/
noncomputable def ownBell {k n : ℕ} (h : k = n) (r : Rec σ k) (β : Node n) :
    Finset (Finset (RIn σ (nlev n β - 1) (k + 1)) × Finset (RIn σ (nlev n β - 1) (k + 1))) := by
  subst h
  exact obell r β

/-- The physical locations of an own record. -/
noncomputable def ownPhys {k n : ℕ} (h : k = n) (r : Rec σ k) (β : Node n) :
    Finset (FLoc σ (k + 1)) := by
  subst h
  exact ophys r β

/-- **The region of a gadget.** -/
noncomputable def gReg {n : ℕ} : (K : ℕ) → RIn σ n K → Finset (FLoc σ K)
  | 0, g => g.elim
  | _ + 1, .inl (_, r) => oreg r
  | K + 1, .inr (f, g) => (gReg K g).map (lin f)

/-- **The local gadgets of a node of the block of a gadget.** -/
noncomputable def gLoc {n : ℕ} : (K : ℕ) → RIn σ n K → (β : Node n) →
    Finset (RIn σ (nlev n β) K)
  | 0, g, _ => g.elim
  | _ + 1, .inl (⟨_, h⟩, r), β => ownLoc h r β
  | K + 1, .inr (f, g), β => (gLoc K g β).map (gup f)

/-- **The Bell pairs of a node of the block of a gadget.** -/
noncomputable def gBell {n : ℕ} : (K : ℕ) → RIn σ n K → (β : Node n) →
    Finset (Finset (RIn σ (nlev n β - 1) K) × Finset (RIn σ (nlev n β - 1) K))
  | 0, g, _ => g.elim
  | _ + 1, .inl (⟨_, h⟩, r), β => ownBell h r β
  | K + 1, .inr (f, g), β => (gBell K g β).map (mapPairE (gup f))

/-- **The physical locations of a node of the block of a gadget.** -/
noncomputable def gPhys {n : ℕ} : (K : ℕ) → RIn σ n K → Node n → Finset (FLoc σ K)
  | 0, g, _ => g.elim
  | _ + 1, .inl (⟨_, h⟩, r), β => ownPhys h r β
  | K + 1, .inr (f, g), β => (gPhys K g β).map (lin f)

/-- **The flagged nodes of the block of a gadget** on the location values `ε`. -/
noncomputable def gE {n : ℕ} : (K : ℕ) → (FLoc σ K → V) → Adv σ K → RIn σ n K →
    Finset (Node n)
  | 0, _, _, g => g.elim
  | _ + 1, ε, adv, .inl (⟨_, h⟩, r) => ownE h ε adv r
  | K + 1, ε, adv, .inr (f, g) => gE K (subε σ ε f) (adv.2.2 f) g

/-- **The damaged nodes of the block of a gadget.** -/
noncomputable def gD {n : ℕ} : (K : ℕ) → (FLoc σ K → V) → Adv σ K → RIn σ n K →
    Finset (Node n)
  | 0, _, _, g => g.elim
  | _ + 1, ε, adv, .inl (⟨_, h⟩, r) => ownD h ε adv r
  | K + 1, ε, adv, .inr (f, g) => gD K (subε σ ε f) (adv.2.2 f) g

/-- **The record fault of a gadget.** -/
noncomputable def gU {n : ℕ} : (K : ℕ) → (FLoc σ K → V) → Adv σ K → RIn σ n K →
    Symp (Pos n) F2
  | 0, _, _, g => g.elim
  | _ + 1, ε, adv, .inl (⟨_, h⟩, r) => ownU h ε adv r
  | K + 1, ε, adv, .inr (f, g) => gU K (subε σ ε f) (adv.2.2 f) g

/-- The decoding of a gadget fails. -/
def gFail {n : ℕ} (K : ℕ) (ε : FLoc σ K → V) (adv : Adv σ K) (g : RIn σ n K) : Prop :=
  decF knillCorr n (gE K ε adv g) (gU K ε adv g) ≠ some 0

/-- The decoding of a gadget is wrong. -/
def gWrong {n : ℕ} (K : ℕ) (ε : FLoc σ K → V) (adv : Adv σ K) (g : RIn σ n K) : Prop :=
  decF knillCorr n (gE K ε adv g) (gU K ε adv g) ≠ none ∧
    decF knillCorr n (gE K ε adv g) (gU K ε adv g) ≠ some 0

theorem gFail_up {n K : ℕ} (ε : FLoc σ (K + 1) → V) (adv : Adv σ (K + 1)) (f : TRec σ K)
    (g : RIn σ n K) :
    gFail (K + 1) ε adv (gup f g) ↔ gFail K (subε σ ε f) (adv.2.2 f) g := Iff.rfl

theorem gWrong_up {n K : ℕ} (ε : FLoc σ (K + 1) → V) (adv : Adv σ (K + 1)) (f : TRec σ K)
    (g : RIn σ n K) :
    gWrong (K + 1) ε adv (gup f g) ↔ gWrong K (subε σ ε f) (adv.2.2 f) g := Iff.rfl

theorem gReg_up {n K : ℕ} (f : TRec σ K) (g : RIn σ n K) :
    gReg (K + 1) (gup f g) = (gReg K g).map (lin f) := rfl

theorem gReg_own {n K : ℕ} (h : K = n) (r : Rec σ K) : gReg (K + 1) (gown h r) = oreg r := rfl

theorem gFail_own {K n : ℕ} (h : K = n) (ε : FLoc σ (K + 1) → V) (adv : Adv σ (K + 1))
    (r : Rec σ K) :
    gFail (K + 1) ε adv (gown h r) ↔ decR K (εph ε) (subDel ε adv) (osel ε adv) r ≠ some 0 := by
  subst h
  rfl

theorem gWrong_own {K n : ℕ} (h : K = n) (ε : FLoc σ (K + 1) → V) (adv : Adv σ (K + 1))
    (r : Rec σ K) :
    gWrong (K + 1) ε adv (gown h r) ↔ decR K (εph ε) (subDel ε adv) (osel ε adv) r ≠ none ∧
      decR K (εph ε) (subDel ε adv) (osel ε adv) r ≠ some 0 := by
  subst h
  rfl

/-! ### Overlapping records -/

section Overlap

variable {k : ℕ}

/-- The factories feeding a record statically. -/
def feedT (r : Rec σ k) : Finset (TRec σ k) := (feedS r).image Prod.fst

theorem mem_feedT_of_mem_feed {sl : Fin 2} {r : Rec σ k} {f : TRec σ k × Bool}
    (hf : f ∈ feed k sl r) : f.1 ∈ feedT r :=
  mem_image_of_mem _ (feed_subset_feedS sl r hf)

theorem lph_ne_lin {p : PL σ k} {f : TRec σ k} {l : FLoc σ k} : lph p ≠ lin f l :=
  fun h => by
    change (Sum.inr p : (TRec σ k × FLoc σ k) ⊕ PL σ k) = Sum.inl (f, l) at h
    exact Sum.inr_ne_inl h

theorem lin_eq_lin {f f' : TRec σ k} {l l' : FLoc σ k} (h : lin f l = lin f' l') : f = f' :=
  congrArg Prod.fst (Sum.inl.inj h)

theorem mem_oreg {r : Rec σ k} {l : FLoc σ (k + 1)} :
    l ∈ oreg r ↔ (∃ p ∈ win r, lph p = l) ∨ ∃ f ∈ feedT r, ∃ l', lin f l' = l := by
  simp only [oreg, feedT, mem_union, mem_map, mem_biUnion, mem_univ, true_and, mem_image]
  constructor
  · rintro (h | ⟨f, hf, l', rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨f.1, ⟨f, hf, rfl⟩, l', rfl⟩
  · rintro (h | ⟨f, ⟨g, hg, rfl⟩, l', rfl⟩)
    · exact Or.inl h
    · exact Or.inr ⟨g, hg, l', rfl⟩

theorem lin_mem_oreg {r : Rec σ k} {f : TRec σ k} (hf : f ∈ feedT r) (l : FLoc σ k) :
    lin f l ∈ oreg r := mem_oreg.2 (Or.inr ⟨f, hf, l, rfl⟩)

theorem map_lin_subset_oreg {r : Rec σ k} {f : TRec σ k} (hf : f ∈ feedT r)
    (s : Finset (FLoc σ k)) : s.map (lin f) ⊆ oreg r := fun l hl => by
  obtain ⟨l', -, rfl⟩ := mem_map.1 hl
  exact lin_mem_oreg hf l'

theorem lph_mem_oreg {r : Rec σ k} {p : PL σ k} (hp : p ∈ win r) : lph p ∈ oreg r :=
  mem_oreg.2 (Or.inl ⟨p, hp, rfl⟩)

theorem mem_win {r : Rec σ k} {p : PL σ k} :
    p ∈ win r ↔ Sum.elim (fun q => q.1 = r) (fun q => slot r = some q.1) p := by
  classical
  simp [win]

/-- **Two records with overlapping regions** are equal, share a `CNOT` slot or share a feeding
factory. -/
theorem overlap {r r' : Rec σ k} (h : ¬ Disjoint (oreg r) (oreg r')) :
    r = r' ∨ (∃ c, slot r = some c ∧ slot r' = some c) ∨ ∃ f, f ∈ feedT r ∧ f ∈ feedT r' := by
  obtain ⟨l, hl, hl'⟩ := not_disjoint_iff.1 h
  rcases mem_oreg.1 hl with ⟨p, hp, rfl⟩ | ⟨f, hf, l₁, rfl⟩ <;>
    rcases mem_oreg.1 hl' with ⟨p', hp', e⟩ | ⟨f', hf', l₂, e⟩
  · have hpp : p' = p := lph.injective e
    subst hpp
    rcases p' with q | q
    · exact Or.inl ((mem_win.1 hp).symm.trans (mem_win.1 hp'))
    · exact Or.inr (Or.inl ⟨q.1, mem_win.1 hp, mem_win.1 hp'⟩)
  · exact absurd e.symm lph_ne_lin
  · exact absurd e lph_ne_lin
  · have := lin_eq_lin e
    subst this
    exact Or.inr (Or.inr ⟨f', hf, hf'⟩)

theorem mem_feedT_enc {f : TRec σ k} {a : Fin 2} {X : Fin 4} {s : Fin (σ.e + 1)} {j : Lev k}
    (h : f ∈ feedT (.tp (.enc a X s j))) :
    f = .enc a X s j ∨ ∃ (_hs : (s : ℕ) ≠ 0) (j' : Lev k), f = .enc a X ⟨s - 1, by omega⟩ j' := by
  simp only [feedT, feedS, feed, mem_image] at h
  obtain ⟨⟨g, b⟩, hg, rfl⟩ := h
  rcases mem_insert.1 hg with hg | hg
  · exact Or.inl (congrArg Prod.fst hg)
  · split_ifs at hg with h0
    · exact absurd hg (notMem_empty _)
    · obtain ⟨j', -, e⟩ := mem_image.1 hg
      exact Or.inr ⟨h0, j', (congrArg Prod.fst e).symm⟩

theorem mem_feedT_chk {f : TRec σ k} {a : Fin 2} {X : Fin 4} {j : Lev k}
    (h : f ∈ feedT (.tp (.chk a X j))) :
    f = .chk a X j ∨ ∃ X', f = .enc a X' lastS j := by
  simp only [feedT, feedS, feed, mem_image, mem_insert, mem_singleton] at h
  obtain ⟨⟨g, b⟩, hg, rfl⟩ := h
  rcases hg with hg | hg | hg <;> simp only [Prod.mk.injEq] at hg <;> rw [hg.1]
  · exact Or.inl rfl
  · exact Or.inr ⟨_, rfl⟩
  · exact Or.inr ⟨_, rfl⟩

theorem mem_feedT_fin {f : TRec σ k} {b : Bool} {j : Lev k}
    (h : f ∈ feedT (.tp (.fin b j))) : f = .fin b j ∨ ∃ a X, f = .chk a X j := by
  simp only [feedT, feedS, feed, mem_image, mem_union, mem_insert, mem_singleton] at h
  obtain ⟨⟨g, b'⟩, hg, rfl⟩ := h
  rcases hg with (hg | hg | hg) | (hg | hg | hg) <;> simp only [Prod.mk.injEq] at hg <;>
    rw [hg.1]
  · exact Or.inl rfl
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨_, _, rfl⟩
  · exact Or.inr ⟨_, _, rfl⟩

theorem mem_feedT_rd {f : TRec σ k} {a : Fin 2} {Y : Bool} {j : Lev k}
    (h : f ∈ feedT (.rd a Y j)) : ∃ X, f = .chk a X j := by
  simp only [feedT, feedS, feed, mem_image, mem_singleton] at h
  obtain ⟨⟨g, b'⟩, hg, rfl⟩ := h
  simp only [Prod.mk.injEq] at hg
  exact ⟨_, hg.1⟩

/-- An enc record feeding a check is the last step of an encoder at the check's sub-block. -/
theorem enc_of_feedT_chk {a a' : Fin 2} {X X' : Fin 4} {s : Fin (σ.e + 1)} {j j' : Lev k}
    {f : TRec σ k} (h1 : f ∈ feedT (.tp (.enc a X s j))) (h2 : f ∈ feedT (.tp (.chk a' X' j'))) :
    a = a' ∧ s = lastS ∧ j = j' := by
  rcases mem_feedT_chk h2 with rfl | ⟨X'', rfl⟩
  · rcases mem_feedT_enc h1 with h | ⟨_, _, h⟩ <;> exact absurd h (by simp)
  · rcases mem_feedT_enc h1 with h | ⟨_, _, h⟩
    · simp only [TR.enc.injEq] at h
      exact ⟨h.1.symm, h.2.2.1.symm, h.2.2.2.symm⟩
    · simp only [TR.enc.injEq] at h
      have h3 := congrArg Fin.val h.2.2.1
      simp only [lastS, Fin.val_last] at h3
      have := s.isLt
      omega

/-- The sub-block of a non-encoder record, and the attempt of a record, as seen by a feeding
factory. -/
def posT : TRec σ k → Lev k
  | .enc _ _ _ j => j
  | .chk _ _ j => j
  | .fin _ j => j

theorem posT_of_feedT {f : TRec σ k} {r : Rec σ k} (hr : ∀ a X s j, r ≠ .tp (.enc a X s j))
    (h : f ∈ feedT r) : posT f = posR r := by
  rcases r with (⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b, j⟩) | ⟨a, Y, j⟩
  · exact absurd rfl (hr a X s j)
  · rcases mem_feedT_chk h with rfl | ⟨X', rfl⟩ <;> rfl
  · rcases mem_feedT_fin h with rfl | ⟨a, X, rfl⟩ <;> rfl
  · obtain ⟨X, rfl⟩ := mem_feedT_rd h
    rfl

/-- **Records of two different attempts have disjoint regions.** -/
theorem disjoint_oreg_att {r r' : Rec σ k} {a a' : Fin 2} (hr : att r = some a)
    (hr' : att r' = some a') (ha : a ≠ a') : Disjoint (oreg r) (oreg r') := by
  by_contra h
  have attF : ∀ (r : Rec σ k) (a : Fin 2), att r = some a → ∀ f ∈ feedT r,
      ∃ X j, f = .chk a X j ∨ ∃ s, f = .enc a X s j := by
    intro r a hr f hf
    rcases r with (⟨a₀, X, s, j⟩ | ⟨a₀, X, j⟩ | ⟨b, j⟩) | ⟨a₀, Y, j⟩ <;>
      simp only [att, Option.some.injEq, reduceCtorEq] at hr
    · subst hr
      rcases mem_feedT_enc hf with rfl | ⟨-, j', rfl⟩
      · exact ⟨X, j, Or.inr ⟨s, rfl⟩⟩
      · exact ⟨X, j', Or.inr ⟨_, rfl⟩⟩
    · subst hr
      rcases mem_feedT_chk hf with rfl | ⟨X', rfl⟩
      · exact ⟨X, j, Or.inl rfl⟩
      · exact ⟨X', j, Or.inr ⟨_, rfl⟩⟩
    · subst hr
      obtain ⟨X, rfl⟩ := mem_feedT_rd hf
      exact ⟨X, j, Or.inl rfl⟩
  rcases overlap h with rfl | ⟨c, hc, hc'⟩ | ⟨f, hf, hf'⟩
  · rw [hr] at hr'
    exact ha (Option.some.inj hr')
  · rcases r with (⟨a₀, X, s, j⟩ | ⟨a₀, X, j⟩ | ⟨b, j⟩) | ⟨a₀, Y, j⟩ <;>
      simp only [att, Option.some.injEq, reduceCtorEq] at hr <;>
      rcases r' with (⟨a₁, X', s', j'⟩ | ⟨a₁, X', j'⟩ | ⟨b', j'⟩) | ⟨a₁, Y', j'⟩ <;>
      simp only [att, Option.some.injEq, reduceCtorEq] at hr' <;>
      simp only [slot, chkSlot, Option.some.injEq, reduceCtorEq] at hc hc' <;>
      subst hc <;> subst hr <;> subst hr' <;> (try split_ifs at hc') <;>
      simp_all
  · obtain ⟨X, j, hX⟩ := attF r a hr f hf
    obtain ⟨X', j', hX'⟩ := attF r' a' hr' f hf'
    rcases hX with rfl | ⟨s, rfl⟩ <;> rcases hX' with h' | ⟨s', h'⟩ <;>
      simp only [TR.chk.injEq, TR.enc.injEq, reduceCtorEq] at h' <;> exact ha h'.1

end Overlap

section Overlap2

variable {k : ℕ}

theorem enc_overlap {a a' : Fin 2} {X X' : Fin 4} {s s' : Fin (σ.e + 1)} {j j' : Lev k}
    (h : ¬ Disjoint (oreg (σ := σ) (.tp (.enc a X s j))) (oreg (.tp (.enc a' X' s' j')))) :
    a = a' ∧ X = X' := by
  rcases overlap h with e | ⟨c, hc, hc'⟩ | ⟨f, hf, hf'⟩
  · simp only [Rc.tp.injEq, TR.enc.injEq] at e
    exact ⟨e.1, e.2.1⟩
  · simp only [slot, Option.some.injEq] at hc hc'
    rw [← hc'] at hc
    simp only [CS.enc.injEq] at hc
    exact ⟨hc.1, hc.2.1⟩
  · have e1 : ∃ s₁ j₁, f = .enc a X s₁ j₁ := by
      rcases mem_feedT_enc hf with rfl | ⟨_, j₁, rfl⟩
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    have e2 : ∃ s₁ j₁, f = .enc a' X' s₁ j₁ := by
      rcases mem_feedT_enc hf' with rfl | ⟨_, j₁, rfl⟩
      · exact ⟨_, _, rfl⟩
      · exact ⟨_, _, rfl⟩
    obtain ⟨s₁, j₁, rfl⟩ := e1
    obtain ⟨s₂, j₂, e⟩ := e2
    simp only [TR.enc.injEq] at e
    exact ⟨e.1, e.2.1⟩

/-- A non-encoder record. -/
def NonEnc (r : Rec σ k) : Prop := ∀ a X s j, r ≠ .tp (.enc a X s j)

/-- The sub-block of a `CNOT` slot outside the encoders. -/
def slotPos {M : Type} {n : ℕ} : CS M n → Option M
  | .enc _ _ _ => none
  | .chkA _ j => some j
  | .chkB _ j => some j
  | .fin j => some j

theorem slotPos_of_slot {r : Rec σ k} (hr : NonEnc r) {c : CS (Lev k) (σ.e + 1)}
    (hc : slot r = some c) : slotPos c = some (posR r) := by
  rcases r with (⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b, j⟩) | ⟨a, Y, j⟩
  · exact absurd rfl (hr a X s j)
  · simp only [slot, Option.some.injEq] at hc
    subst hc
    unfold chkSlot
    split_ifs <;> rfl
  · simp only [slot, Option.some.injEq] at hc
    subst hc
    rfl
  · simp [slot] at hc

theorem slot_pos {r r' : Rec σ k} (hr : NonEnc r) (hr' : NonEnc r') {c : CS (Lev k) (σ.e + 1)}
    (hc : slot r = some c) (hc' : slot r' = some c) : posR r = posR r' :=
  Option.some.inj ((slotPos_of_slot hr hc).symm.trans (slotPos_of_slot hr' hc'))

/-- A non-encoder record and an encoder record with overlapping regions: the encoder record is
the last step of its encoder at the sub-block of the other, in the same attempt. -/
theorem enc_nonEnc_overlap {r : Rec σ k} (hr : NonEnc r) {a : Fin 2} {X : Fin 4}
    {s : Fin (σ.e + 1)} {j : Lev k}
    (h : ¬ Disjoint (oreg (.tp (.enc a X s j))) (oreg r)) :
    att r = some a ∧ s = lastS ∧ j = posR r := by
  rcases overlap h with e | ⟨c, hc, hc'⟩ | ⟨f, hf, hf'⟩
  · exact absurd e.symm (hr a X s j)
  · simp only [slot, Option.some.injEq] at hc
    subst hc
    rcases r with (⟨a', X', s', j'⟩ | ⟨a', X', j'⟩ | ⟨b', j'⟩) | ⟨a', Y', j'⟩
    · exact absurd rfl (hr _ _ _ _)
    all_goals simp only [slot, chkSlot, Option.some.injEq, reduceCtorEq] at hc'
    split_ifs at hc'
  · rcases r with (⟨a', X', s', j'⟩ | ⟨a', X', j'⟩ | ⟨b', j'⟩) | ⟨a', Y', j'⟩
    · exact absurd rfl (hr _ _ _ _)
    · obtain ⟨h1, h2, h3⟩ := enc_of_feedT_chk hf hf'
      exact ⟨by rw [h1]; rfl, h2, h3⟩
    · rcases mem_feedT_enc hf with rfl | ⟨_, _, rfl⟩ <;>
        rcases mem_feedT_fin hf' with e | ⟨_, _, e⟩ <;> exact absurd e (by simp)
    · rcases mem_feedT_enc hf with rfl | ⟨_, _, rfl⟩ <;>
        obtain ⟨_, e⟩ := mem_feedT_rd hf' <;> exact absurd e (by simp)

/-- Two non-encoder records with overlapping regions sit at the same sub-block. -/
theorem nonEnc_overlap {r r' : Rec σ k} (hr : NonEnc r) (hr' : NonEnc r')
    (h : ¬ Disjoint (oreg r) (oreg r')) : posR r = posR r' := by
  rcases overlap h with rfl | ⟨c, hc, hc'⟩ | ⟨f, hf, hf'⟩
  · rfl
  · exact slot_pos hr hr' hc hc'
  · exact (posT_of_feedT hr hf).symm.trans (posT_of_feedT hr' hf')

end Overlap2

section Single

variable (m : ℕ) (εp : PL σ m → V) (byp : Rec σ m → Symp (KA m) F2)
  (core : Fin 2 × Fin 4 → Symp (Lev m × KA m) F2) (S : TRec σ m → Del m)

theorem att_of_fl {r : Rec σ m} (h : Fl m εp byp core S r) {a : Fin 2} (ha : att r = some a) :
    a = sel m εp byp core S := by
  rcases h.2 with h | h <;> rw [ha] at h
  · exact Option.some.inj h
  · exact absurd h (Option.some_ne_none _)

/-- **Pairwise overlapping failures fit one target**: if the regions of any two relevant failed
records overlap, the failures fit one target. -/
theorem single_of_pairwise
    (H : ∀ r₁ r₂, Fl m εp byp core S r₁ → Fl m εp byp core S r₂ →
      ¬ Disjoint (oreg r₁) (oreg r₂)) : single m εp byp core S := by
  classical
  by_cases hne : ∃ r₀, Fl m εp byp core S r₀ ∧ NonEnc r₀
  · obtain ⟨r₀, h₀, hn₀⟩ := hne
    refine ⟨(none, posR r₀), fun r hr => ?_⟩
    rcases r with (⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b, j⟩) | ⟨a, Y, j⟩
    · obtain ⟨h1, h2, h3⟩ := enc_nonEnc_overlap hn₀ (H _ _ hr h₀)
      refine ⟨att_of_fl m εp byp core S hr rfl, Or.inr ⟨by simp [h2, lastS], h3⟩⟩
    · have hp := nonEnc_overlap (fun _ _ _ _ => by simp) hn₀ (H _ _ hr h₀)
      exact ⟨att_of_fl m εp byp core S hr rfl, hp⟩
    · exact nonEnc_overlap (fun _ _ _ _ => by simp) hn₀ (H _ _ hr h₀)
    · have hp := nonEnc_overlap (fun _ _ _ _ => by simp) hn₀ (H _ _ hr h₀)
      exact ⟨att_of_fl m εp byp core S hr rfl, hp⟩
  · push Not at hne
    have henc : ∀ r, Fl m εp byp core S r → ∃ a X s j, r = .tp (.enc a X s j) := fun r hr => by
      by_contra hc
      push Not at hc
      exact hne r hr (fun a X s j e => hc a X s j e)
    by_cases hex : ∃ r₀, Fl m εp byp core S r₀
    · obtain ⟨r₀, h₀⟩ := hex
      obtain ⟨a₀, X₀, s₀, j₀, rfl⟩ := henc r₀ h₀
      refine ⟨(some X₀, j₀), fun r hr => ?_⟩
      obtain ⟨a, X, s, j, rfl⟩ := henc r hr
      obtain ⟨-, hX⟩ := enc_overlap (H _ _ hr h₀)
      exact ⟨att_of_fl m εp byp core S hr rfl, Or.inl (by rw [hX])⟩
    · push Not at hex
      exact ⟨(none, lev0 m), fun r hr => absurd hr (hex r)⟩

/-- **Failures that do not fit one target contain two failed records with disjoint regions.** -/
theorem exists_disjoint_of_not_single (h : ¬ single m εp byp core S) :
    ∃ r₁ r₂, Fl m εp byp core S r₁ ∧ Fl m εp byp core S r₂ ∧
      Disjoint (oreg r₁) (oreg r₂) := by
  by_contra hc
  push Not at hc
  exact h (single_of_pairwise m εp byp core S fun r₁ r₂ h₁ h₂ => hc r₁ r₂ h₁ h₂)

/-- **A rejected attempt has a failed record.** -/
theorem exists_fail_of_not_ok {a : Fin 2} (h : ¬ ok m εp byp core S a) :
    ∃ r, att r = some a ∧ decR m εp S 0 r ≠ some 0 := by
  by_contra hc
  push Not at hc
  apply h
  have hz : ∀ r : Rec σ m, att r = some a → injE m εp byp S 0 r = 0 := fun r hr =>
    injE_eq_zero m εp byp S (hc r hr)
  have hcore : ∀ X, ¬ coreFail m εp S a X := fun X ⟨s, j, _, hf⟩ => hf (hc _ rfl)
  have hE : ∀ X, encOut m εp byp core S a X = 0 := fun X => by
    simp only [encOut, hcore, ↓reduceIte, zero_add]
    rw [show (fun j => injE m εp byp S 0 (.tp (.enc a X lastS j))) = fun _ => 0 from
      funext fun j => hz _ rfl, assemble_zero]
  have hA : ∀ (f : Lev m → Rec σ m), (∀ j, att (f j) = some a) →
      (assemble fun j => injE m εp byp S 0 (f j)) = 0 := fun f hf => by
    rw [show (fun j => injE m εp byp S 0 (f j)) = fun _ => 0 from
      funext fun j => hz _ (hf j), assemble_zero]
  refine ⟨VFaults.accepted_of_none (top m) fun u => ?_, fun r hr e => by
    rw [hc r hr] at e
    exact Option.some_ne_none _ e⟩
  rcases u with u | ⟨i, j⟩
  · fin_cases u <;> simp [VFaults.Faulty, vf, hE]
  · have h1 := hA (fun j => .tp (.chk a 0 j)) fun _ => rfl
    have h2 := hA (fun j => .tp (.chk a 1 j)) fun _ => rfl
    have h3 := hA (fun j => .tp (.chk a 2 j)) fun _ => rfl
    have h4 := hA (fun j => .tp (.chk a 3 j)) fun _ => rfl
    have h5 := hA (fun j => .rd a false j) fun _ => rfl
    have h6 := hA (fun j => .rd a true j) fun _ => rfl
    fin_cases i <;> simp [VFaults.Faulty, vf, h1, h2, h3, h4, h5, h6]

end Single

/-! ### Causes of marks -/

section Cause

variable {K n : ℕ} (ε : FLoc σ K → V) (adv : Adv σ K)

/-- **A cause of the mark `μ` inside `Q`** from the sources `lo` (local gadgets), `be` (Bell
pairs) and `ph` (physical locations) of its node: a location with a nonzero value, a failed
(wrong, for a damaged mark) local gadget, or a Bell pair with a failed gadget in each half; the
regions inside `Q`. -/
def CauseS (lo : (β : Node n) → Finset (RIn σ (nlev n β) K))
    (be : (β : Node n) →
      Finset (Finset (RIn σ (nlev n β - 1) K) × Finset (RIn σ (nlev n β - 1) K)))
    (ph : Node n → Finset (FLoc σ K)) (μ : Mark n) (Q : Finset (FLoc σ K)) : Prop :=
  (nlev n μ.1 = 0 ∧ ∃ l ∈ ph μ.1, ε l ≠ 0 ∧ l ∈ Q) ∨
  (nlev n μ.1 ≠ 0 ∧
    ((nlev n μ.1 < n ∧ ∃ h ∈ lo μ.1,
        (if μ.2 then gWrong K ε adv h else gFail K ε adv h) ∧ gReg K h ⊆ Q) ∨
      ∃ SS ∈ be μ.1, (∃ h ∈ SS.1, gFail K ε adv h ∧ gReg K h ⊆ Q) ∧
        ∃ h ∈ SS.2, gFail K ε adv h ∧ gReg K h ⊆ Q))

/-- **The marks that hold have causes**, in regions inside `Z` that are disjoint at separated
nodes. -/
def Caused (E D : Finset (Node n)) (lo : (β : Node n) → Finset (RIn σ (nlev n β) K))
    (be : (β : Node n) →
      Finset (Finset (RIn σ (nlev n β - 1) K) × Finset (RIn σ (nlev n β - 1) K)))
    (ph : Node n → Finset (FLoc σ K)) (Z : Finset (FLoc σ K)) : Prop :=
  ∃ κ : Mark n → Finset (FLoc σ K),
    (∀ μ, Holds E D μ → CauseS ε adv lo be ph μ (κ μ) ∧ κ μ ⊆ Z) ∧
    ∀ μ μ', Holds E D μ → Holds E D μ' → Sep n μ.1 μ'.1 → Disjoint (κ μ) (κ μ')

variable {ε adv}

theorem CauseS.mono {lo lo' : (β : Node n) → Finset (RIn σ (nlev n β) K)}
    {be be' : (β : Node n) →
      Finset (Finset (RIn σ (nlev n β - 1) K) × Finset (RIn σ (nlev n β - 1) K))}
    {ph ph' : Node n → Finset (FLoc σ K)} {μ : Mark n} {Q Q' : Finset (FLoc σ K)}
    (h : CauseS ε adv lo be ph μ Q) (hlo : lo μ.1 ⊆ lo' μ.1) (hbe : be μ.1 ⊆ be' μ.1)
    (hph : ph μ.1 ⊆ ph' μ.1) (hQ : Q ⊆ Q') : CauseS ε adv lo' be' ph' μ Q' := by
  rcases h with ⟨h0, l, hl, hε, hlQ⟩ | ⟨h0, ⟨hr, h, hh, hf, hQ'⟩ | ⟨SS, hSS, ⟨h1, hh1, hf1, hQ1⟩,
    h2, hh2, hf2, hQ2⟩⟩
  · exact Or.inl ⟨h0, l, hph hl, hε, hQ hlQ⟩
  · exact Or.inr ⟨h0, Or.inl ⟨hr, h, hlo hh, hf, hQ'.trans hQ⟩⟩
  · exact Or.inr ⟨h0, Or.inr ⟨SS, hbe hSS, ⟨h1, hh1, hf1, hQ1.trans hQ⟩,
      h2, hh2, hf2, hQ2.trans hQ⟩⟩

/-- **Causes lift to the factory above.** -/
theorem CauseS.up {ε : FLoc σ (K + 1) → V} {adv : Adv σ (K + 1)} {f : TRec σ K}
    {lo : (β : Node n) → Finset (RIn σ (nlev n β) K)}
    {be : (β : Node n) →
      Finset (Finset (RIn σ (nlev n β - 1) K) × Finset (RIn σ (nlev n β - 1) K))}
    {ph : Node n → Finset (FLoc σ K)} {μ : Mark n} {Q : Finset (FLoc σ K)}
    (h : CauseS (subε σ ε f) (adv.2.2 f) lo be ph μ Q) :
    CauseS ε adv (fun β => (lo β).map (gup f)) (fun β => (be β).map (mapPairE (gup f)))
      (fun β => (ph β).map (lin f)) μ (Q.map (lin f)) := by
  rcases h with ⟨h0, l, hl, hε, hlQ⟩ | ⟨h0, ⟨hr, h, hh, hf, hQ'⟩ | ⟨SS, hSS, ⟨h1, hh1, hf1, hQ1⟩,
    h2, hh2, hf2, hQ2⟩⟩
  · exact Or.inl ⟨h0, lin f l, mem_map_of_mem _ hl, hε, mem_map_of_mem _ hlQ⟩
  · refine Or.inr ⟨h0, Or.inl ⟨hr, gup f h, mem_map_of_mem _ hh, ?_, ?_⟩⟩
    · cases hb : μ.2 <;> simp only [hb] at hf ⊢ <;> exact hf
    · rw [gReg_up]
      exact map_subset_map.2 hQ'
  · refine Or.inr ⟨h0, Or.inr ⟨mapPairE (gup f) SS, mem_map_of_mem _ hSS,
      ⟨gup f h1, mem_map_of_mem _ hh1, hf1, ?_⟩, gup f h2, mem_map_of_mem _ hh2, hf2, ?_⟩⟩
    · rw [gReg_up]
      exact map_subset_map.2 hQ1
    · rw [gReg_up]
      exact map_subset_map.2 hQ2

/-- **Causes lift to the factory above, below a sub-block of a delivered block.** -/
theorem CauseS.upChild {k : ℕ} {ε : FLoc σ (k + 1) → V} {adv : Adv σ (k + 1)} {f : TRec σ k}
    {j : Lev k} {lo : (β : Node k) → Finset (RIn σ (nlev k β) k)}
    {be : (β : Node k) →
      Finset (Finset (RIn σ (nlev k β - 1) k) × Finset (RIn σ (nlev k β - 1) k))}
    {ph : Node k → Finset (FLoc σ k)}
    {lo' : (β : Node (k + 1)) → Finset (RIn σ (nlev (k + 1) β) (k + 1))}
    {be' : (β : Node (k + 1)) → Finset (Finset (RIn σ (nlev (k + 1) β - 1) (k + 1)) ×
      Finset (RIn σ (nlev (k + 1) β - 1) (k + 1)))}
    {ph' : Node (k + 1) → Finset (FLoc σ (k + 1))} {β : Node k} {bb : Bool}
    {Q : Finset (FLoc σ k)}
    (h : CauseS (subε σ ε f) (adv.2.2 f) lo be ph (β, bb) Q)
    (hlo : (lo β).map (gup f) ⊆ lo' (child j β))
    (hbe : (be β).map (mapPairE (gup f)) ⊆ be' (child j β))
    (hph : (ph β).map (lin f) ⊆ ph' (child j β)) :
    CauseS ε adv lo' be' ph' (child j β, bb) (Q.map (lin f)) := by
  rcases h with ⟨h0, l, hl, hε, hlQ⟩ | ⟨h0, ⟨hr, h, hh, hf, hQ'⟩ | ⟨SS, hSS, ⟨h1, hh1, hf1, hQ1⟩,
    h2, hh2, hf2, hQ2⟩⟩
  · exact Or.inl ⟨h0, lin f l, hph (mem_map_of_mem _ hl), hε, mem_map_of_mem _ hlQ⟩
  · refine Or.inr ⟨h0, Or.inl ⟨Nat.lt_succ_of_lt hr, gup f h, hlo (mem_map_of_mem _ hh), ?_, ?_⟩⟩
    · cases bb <;> exact hf
    · exact map_subset_map.2 hQ'
  · refine Or.inr ⟨h0, Or.inr ⟨mapPairE (gup f) SS, hbe (mem_map_of_mem _ hSS),
      ⟨gup f h1, mem_map_of_mem _ hh1, hf1, ?_⟩, gup f h2, mem_map_of_mem _ hh2, hf2, ?_⟩⟩
    · exact map_subset_map.2 hQ1
    · exact map_subset_map.2 hQ2

end Cause

/-! ### The marks of a delivered block have causes -/

section DelCause

variable {k : ℕ} (ε : FLoc σ (k + 1) → V) (adv : Adv σ (k + 1))

/-- The sub-block `j` carries an own mark of the factory (`bb`: damaged): a flagged final record
at `j`, or a relevant unflagged failure with target `j`. -/
def OwnM (j : Lev k) (bb : Bool) : Prop :=
  (bb = false ∧ j ∈ flagJ k (εph ε) adv.1 adv.2.1 (subDel ε adv)) ∨
    (single k (εph ε) adv.1 adv.2.1 (subDel ε adv) ∧
      (∃ r, Fl k (εph ε) adv.1 adv.2.1 (subDel ε adv) r ∧
        decR k (εph ε) (subDel ε adv) (osel ε adv) r ≠ none) ∧
      j = (tgt k (εph ε) adv.1 adv.2.1 (subDel ε adv)).2)

theorem holds_del_root {b bb : Bool}
    (h : Holds (delE k (εph ε) adv.1 adv.2.1 (subDel ε adv) b)
      (delD k (εph ε) adv.1 adv.2.1 (subDel ε adv) b) (root (k + 1), bb)) :
    rej k (εph ε) adv.1 adv.2.1 (subDel ε adv) ∨
      ¬ single k (εph ε) adv.1 adv.2.1 (subDel ε adv) := by
  classical
  have hE : root (k + 1) ∈ delE k (εph ε) adv.1 adv.2.1 (subDel ε adv) b →
      rej k (εph ε) adv.1 adv.2.1 (subDel ε adv) := by
    intro hm
    simp only [delE, mem_union, mem_image, mem_biUnion, mem_univ, true_and] at hm
    rcases hm with (hm | ⟨j, -, hj⟩) | ⟨j, β, -, hj⟩
    · by_contra hr
      simp [hr] at hm
    · exact absurd hj (child_ne_root _ _)
    · exact absurd hj (child_ne_root _ _)
  have hD : root (k + 1) ∈ delD k (εph ε) adv.1 adv.2.1 (subDel ε adv) b →
      ¬ single k (εph ε) adv.1 adv.2.1 (subDel ε adv) := by
    intro hm hs
    simp only [delD, hs, ↓reduceIte, mem_union, notMem_empty, false_or, true_and,
      mem_biUnion, mem_univ, mem_image] at hm
    rcases hm with hm | ⟨j, β, -, hj⟩
    · split_ifs at hm
      · exact absurd (mem_singleton.1 hm).symm (child_ne_root _ _)
      · exact absurd hm (notMem_empty _)
    · exact absurd hj (child_ne_root _ _)
  cases bb
  · rcases h with h | h
    · exact Or.inl (hE h)
    · exact Or.inr (hD h)
  · exact Or.inr (hD h)

theorem holds_del_child {b bb : Bool} {j : Lev k} {β : Node k}
    (h : Holds (delE k (εph ε) adv.1 adv.2.1 (subDel ε adv) b)
      (delD k (εph ε) adv.1 adv.2.1 (subDel ε adv) b) (child j β, bb)) :
    (β = root k ∧ OwnM ε adv j bb) ∨
      Holds ((subDel ε adv (.fin b j)).fE true) ((subDel ε adv (.fin b j)).fD true) (β, bb) := by
  classical
  have hE : child j β ∈ delE k (εph ε) adv.1 adv.2.1 (subDel ε adv) b →
      (β = root k ∧ j ∈ flagJ k (εph ε) adv.1 adv.2.1 (subDel ε adv)) ∨
        β ∈ (subDel ε adv (.fin b j)).EB := by
    intro hm
    simp only [delE, mem_union, mem_image, mem_biUnion, mem_univ, true_and] at hm
    rcases hm with (hm | ⟨j', hj', e⟩) | ⟨j', β', hβ', e⟩
    · split_ifs at hm
      · exact absurd (mem_singleton.1 hm) (child_ne_root _ _)
      · exact absurd hm (notMem_empty _)
    · obtain ⟨rfl, rfl⟩ := child_inj e
      exact Or.inl ⟨rfl, hj'⟩
    · obtain ⟨rfl, rfl⟩ := child_inj e
      exact Or.inr hβ'
  have hD : child j β ∈ delD k (εph ε) adv.1 adv.2.1 (subDel ε adv) b →
      (β = root k ∧ OwnM ε adv j true) ∨ β ∈ (subDel ε adv (.fin b j)).DB := by
    intro hm
    simp only [delD, mem_union, mem_image, mem_biUnion, mem_univ, true_and] at hm
    rcases hm with (hm | hm) | ⟨j', β', hβ', e⟩
    · split_ifs at hm
      · exact absurd hm (notMem_empty _)
      · exact absurd (mem_singleton.1 hm) (child_ne_root _ _)
    · split_ifs at hm with hc
      · obtain ⟨rfl, rfl⟩ := child_inj (mem_singleton.1 hm)
        exact Or.inl ⟨rfl, Or.inr ⟨hc.1, hc.2, rfl⟩⟩
      · exact absurd hm (notMem_empty _)
    · obtain ⟨rfl, rfl⟩ := child_inj e
      exact Or.inr hβ'
  have hOwn : ∀ bb', OwnM ε adv j true → OwnM ε adv j bb' := fun bb' h' => by
    rcases h' with ⟨h1, -⟩ | h'
    · exact absurd h1 (by simp)
    · exact Or.inr h'
  cases bb
  · rcases h with h | h
    · rcases hE h with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨h1, Or.inl ⟨rfl, h2⟩⟩
      · exact Or.inr (Or.inl h1)
    · rcases hD h with ⟨h1, h2⟩ | h1
      · exact Or.inl ⟨h1, hOwn _ h2⟩
      · exact Or.inr (Or.inr h1)
  · rcases hD h with ⟨h1, h2⟩ | h1
    · exact Or.inl ⟨h1, h2⟩
    · exact Or.inr h1

end DelCause

section DelCause2

variable {k : ℕ}

theorem compatPos_of_compat {M : Type} {n : ℕ} {sl : Fin 2} {t : Option (Fin 4) × M}
    {r : Rc M n} (h : Compat sl t r) : CompatPos t.2 r := by
  rcases r with (⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b, j⟩) | ⟨a, Y, j⟩
  · trivial
  · exact h.2
  · exact h
  · exact h.2

theorem disjoint_map_lin {f f' : TRec σ k} (h : f ≠ f') (s s' : Finset (FLoc σ k)) :
    Disjoint (s.map (lin f)) (s'.map (lin f')) := by
  refine disjoint_left.2 fun l hl hl' => ?_
  obtain ⟨l₁, -, rfl⟩ := mem_map.1 hl
  obtain ⟨l₂, -, e⟩ := mem_map.1 hl'
  exact h (lin_eq_lin e).symm

/-- **A record that may damage the sub-block `j` stays away from the final factories at other
sub-blocks.** -/
theorem disjoint_oreg_fin {r : Rec σ k} {j j' : Lev k} (hr : CompatPos j r) (hj : j ≠ j')
    (b : Bool) (s' : Finset (FLoc σ k)) : Disjoint (oreg r) (s'.map (lin (.fin b j'))) := by
  refine disjoint_left.2 fun l hl hl' => ?_
  obtain ⟨l₂, -, rfl⟩ := mem_map.1 hl'
  rcases mem_oreg.1 hl with ⟨p, -, e⟩ | ⟨f, hf, l₁, e⟩
  · exact lph_ne_lin e
  · have hf' := lin_eq_lin e
    subst hf'
    rcases r with (⟨a, X, s, j₀⟩ | ⟨a, X, j₀⟩ | ⟨b₀, j₀⟩) | ⟨a, Y, j₀⟩
    · rcases mem_feedT_enc hf with e | ⟨_, _, e⟩ <;> exact absurd e (by simp)
    · rcases mem_feedT_chk hf with e | ⟨_, e⟩ <;> exact absurd e (by simp)
    · rcases mem_feedT_fin hf with e | ⟨_, _, e⟩
      · simp only [TR.fin.injEq] at e
        exact hj (hr.symm.trans e.2.symm)
      · exact absurd e (by simp)
    · obtain ⟨_, e⟩ := mem_feedT_rd hf
      exact absurd e (by simp)

/-- **A failed record of a level-`1` factory has a location with a nonzero value in its
region.** -/
theorem exists_bad_of_fail0 (ε : FLoc σ (0 + 1) → V) (adv : Adv σ (0 + 1)) (sl : Fin 2)
    (r : Rec σ 0) (h : decR 0 (εph ε) (subDel ε adv) sl r ≠ some 0) :
    ∃ l ∈ oreg r, ε l ≠ 0 := by
  classical
  have hcov := cov_recU 0 (εph ε) (subDel ε adv) (fun f => fac_covered σ 0 _ _) sl r
  have hE : recE 0 (subDel ε adv) sl r = ∅ := by
    refine eq_empty_of_forall_notMem fun β hβ => ?_
    obtain ⟨f, -, hβ⟩ := mem_biUnion.1 hβ
    cases hb : f.2 <;> simp [Del.fE, subDel, fac, hb] at hβ
  have hdec : decR 0 (εph ε) (subDel ε adv) sl r =
      some (recU 0 (εph ε) (subDel ε adv) sl r) := by
    unfold decR
    rw [hE]
    rfl
  rw [hdec] at h
  have hu : recU 0 (εph ε) (subDel ε adv) sl r ≠ 0 := fun h0 => h (by rw [h0]; rfl)
  have hroot := (hcov.resolve_left hu)
  rw [hE, empty_union] at hroot
  rcases mem_union.1 hroot with hβ | hβ
  · obtain ⟨f, hf, hβ⟩ := mem_biUnion.1 hβ
    have hne : subε σ ε f.1 f.2 ≠ 0 := by
      intro h0
      cases hb : f.2 <;> simp_all [Del.fD, subDel, fac]
    exact ⟨lin f.1 f.2, lin_mem_oreg (mem_feedT_of_mem_feed hf) _, hne⟩
  · obtain ⟨x, hx, -⟩ := mem_image.1 hβ
    rcases (mem_filter.1 hx).2 with hx | ⟨c, hc, hx⟩
    · exact ⟨lph (.inl (r, x)), lph_mem_oreg (mem_win.2 rfl), hx⟩
    · exact ⟨lph (.inr (c, x)), lph_mem_oreg (mem_win.2 (by simpa using hc)), hx⟩

variable (ε : FLoc σ (k + 1) → V) (adv : Adv σ (k + 1))

/-- **The cause of a damaged block**: two failed own records with disjoint regions, a Bell pair
of the block. -/
theorem cause_root (b bb : Bool) {r₁ r₂ : Rec σ k} (hd : Disjoint (oreg r₁) (oreg r₂))
    (h₁ : decR k (εph ε) (subDel ε adv) (osel ε adv) r₁ ≠ some 0)
    (h₂ : decR k (εph ε) (subDel ε adv) (osel ε adv) r₂ ≠ some 0) :
    CauseS ε adv (srcLoc (k + 1) b) (srcBell (k + 1) b) (srcPhys (k + 1) b)
      (root (k + 1), bb) univ := by
  classical
  have hmem : pairEmb (r₁, r₂) ∈ srcBell (σ := σ) (k + 1) b (root (k + 1)) := by
    rw [srcBell_root]
    exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hd⟩)
  exact Or.inr ⟨Nat.succ_ne_zero k, Or.inr ⟨_, hmem, ⟨gown rfl r₁, mem_singleton_self _,
    (gFail_own rfl ε adv r₁).2 h₁, subset_univ _⟩,
    gown rfl r₂, mem_singleton_self _, (gFail_own rfl ε adv r₂).2 h₂, subset_univ _⟩⟩

/-- **A damaged block has two failed own records with disjoint regions.** -/
theorem exists_root_cause {b bb : Bool}
    (hμ : Holds (delE k (εph ε) adv.1 adv.2.1 (subDel ε adv) b)
      (delD k (εph ε) adv.1 adv.2.1 (subDel ε adv) b) (root (k + 1), bb)) :
    ∃ r₁ r₂ : Rec σ k, Disjoint (oreg r₁) (oreg r₂) ∧
      decR k (εph ε) (subDel ε adv) (osel ε adv) r₁ ≠ some 0 ∧
      decR k (εph ε) (subDel ε adv) (osel ε adv) r₂ ≠ some 0 := by
  rcases holds_del_root ε adv hμ with hr | hr
  · obtain ⟨r₀, ha₀, hf₀⟩ := exists_fail_of_not_ok k _ _ _ _ hr.1
    obtain ⟨r₁, ha₁, hf₁⟩ := exists_fail_of_not_ok k _ _ _ _ hr.2
    refine ⟨r₀, r₁, disjoint_oreg_att ha₀ ha₁ (by decide), ?_, ?_⟩
    · rwa [osel, decR_att k _ _ (by rw [ha₀]; exact Option.some_ne_none _)]
    · rwa [osel, decR_att k _ _ (by rw [ha₁]; exact Option.some_ne_none _)]
  · obtain ⟨r₁, r₂, h₁, h₂, hd⟩ := exists_disjoint_of_not_single k _ _ _ _ hr
    exact ⟨r₁, r₂, hd, h₁.1, h₂.1⟩

/-- **The cause of an own mark of a sub-block**: a failed own record that may damage it. -/
theorem cause_own (b bb : Bool) (j : Lev k) {r : Rec σ k} (hcp : CompatPos j r)
    (hfl : if bb then decR k (εph ε) (subDel ε adv) (osel ε adv) r ≠ none ∧
        decR k (εph ε) (subDel ε adv) (osel ε adv) r ≠ some 0
      else decR k (εph ε) (subDel ε adv) (osel ε adv) r ≠ some 0) :
    CauseS ε adv (srcLoc (k + 1) b) (srcBell (k + 1) b) (srcPhys (k + 1) b)
      (child j (root k), bb) (oreg r) := by
  classical
  have hfail : decR k (εph ε) (subDel ε adv) (osel ε adv) r ≠ some 0 := by
    cases bb
    · exact hfl
    · exact hfl.2
  by_cases hk : k = 0
  · subst hk
    obtain ⟨l, hl, hε⟩ := exists_bad_of_fail0 ε adv _ _ hfail
    refine Or.inl ⟨rfl, l, ?_, hε, hl⟩
    refine mem_union_right _ ?_
    rw [ite_eq_left rfl]
    exact mem_biUnion.2 ⟨r, mem_filter.2 ⟨mem_univ _, hcp⟩, hl⟩
  · have hnl : nlev (k + 1) (child j (root k)) = k := nlev_root k
    have hmem : gown (n := nlev k (root k)) (by rw [nlev_root]) r ∈
        srcLoc (k + 1) b (child j (root k)) := by
      refine mem_union_right _ ?_
      rw [dite_eq_left rfl]
      exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, hcp⟩)
    refine Or.inr ⟨by rw [hnl]; exact hk, Or.inl ⟨by rw [hnl]; omega, _, hmem, ?_,
      fun l hl => hl⟩⟩
    cases bb
    · exact (gFail_own _ ε adv _).2 hfl
    · exact (gWrong_own _ ε adv _).2 hfl

theorem osel_eq : osel ε adv = sel k (εph ε) adv.1 adv.2.1 (subDel ε adv) := rfl

open scoped Classical in
/-- **The own record charged with an own mark**: a flagged final record at a flagged sub-block,
the chosen unflagged relevant failure otherwise. -/
noncomputable def ownRec (j : Lev k) (bb : Bool) : Rec σ k :=
  if bb = false ∧ j ∈ flagJ k (εph ε) adv.1 adv.2.1 (subDel ε adv) then
    (if decR k (εph ε) (subDel ε adv) (osel ε adv) (.tp (.fin false j)) = none
      then .tp (.fin false j) else .tp (.fin true j))
  else (if h : ∃ r, Fl k (εph ε) adv.1 adv.2.1 (subDel ε adv) r ∧
      decR k (εph ε) (subDel ε adv) (osel ε adv) r ≠ none then h.choose else .rd 0 false (lev0 k))

theorem ownRec_flag {j : Lev k} {bb : Bool}
    (hj : bb = false ∧ j ∈ flagJ k (εph ε) adv.1 adv.2.1 (subDel ε adv)) :
    decR k (εph ε) (subDel ε adv) (osel ε adv) (ownRec ε adv j bb) = none ∧
      NonEnc (ownRec ε adv j bb) ∧ posR (ownRec ε adv j bb) = j ∧
      att (ownRec ε adv j bb) = none := by
  classical
  have hj' : decR k (εph ε) (subDel ε adv) (osel ε adv) (.tp (.fin false j)) = none ∨
      decR k (εph ε) (subDel ε adv) (osel ε adv) (.tp (.fin true j)) = none := by
    have h2 := hj.2
    unfold flagJ at h2
    exact (mem_filter.1 h2).2
  unfold ownRec
  rw [ite_eq_left hj]
  by_cases h0 : decR k (εph ε) (subDel ε adv) (osel ε adv) (.tp (.fin false j)) = none
  · rw [ite_eq_left h0]
    exact ⟨h0, fun _ _ _ _ => by simp, rfl, rfl⟩
  · rw [ite_eq_right h0]
    exact ⟨hj'.resolve_left h0, fun _ _ _ _ => by simp, rfl, rfl⟩

theorem ownRec_wrong {j : Lev k} {bb : Bool}
    (hj : ¬ (bb = false ∧ j ∈ flagJ k (εph ε) adv.1 adv.2.1 (subDel ε adv)))
    (ho : OwnM ε adv j bb) :
    Fl k (εph ε) adv.1 adv.2.1 (subDel ε adv) (ownRec ε adv j bb) ∧
      decR k (εph ε) (subDel ε adv) (osel ε adv) (ownRec ε adv j bb) ≠ none ∧
      single k (εph ε) adv.1 adv.2.1 (subDel ε adv) ∧
      j = (tgt k (εph ε) adv.1 adv.2.1 (subDel ε adv)).2 := by
  classical
  obtain ⟨hs, hex, ht⟩ := ho.resolve_left hj
  unfold ownRec
  rw [ite_eq_right hj, dite_eq_left hex]
  exact ⟨hex.choose_spec.1, hex.choose_spec.2, hs, ht⟩

/-- **The facts of an own mark**: the charged record may damage the sub-block and failed
(wrongly, for a damaged mark). -/
theorem ownRec_spec {j : Lev k} {bb : Bool} (ho : OwnM ε adv j bb) :
    CompatPos j (ownRec ε adv j bb) ∧
    (if bb then decR k (εph ε) (subDel ε adv) (osel ε adv) (ownRec ε adv j bb) ≠ none ∧
        decR k (εph ε) (subDel ε adv) (osel ε adv) (ownRec ε adv j bb) ≠ some 0
      else decR k (εph ε) (subDel ε adv) (osel ε adv) (ownRec ε adv j bb) ≠ some 0) := by
  by_cases hc : bb = false ∧ j ∈ flagJ k (εph ε) adv.1 adv.2.1 (subDel ε adv)
  · obtain ⟨h1, h2, h3, -⟩ := ownRec_flag ε adv hc
    obtain ⟨rfl, -⟩ := hc
    refine ⟨?_, by simp only [Bool.false_eq_true, ↓reduceIte, h1]; exact
      (Option.some_ne_none _).symm⟩
    rcases hr : ownRec ε adv j false with (⟨a, X, s, j'⟩ | ⟨a, X, j'⟩ | ⟨b', j'⟩) | ⟨a, Y, j'⟩
    · exact absurd hr (h2 a X s j')
    all_goals rw [hr] at h3; exact h3
  · obtain ⟨h1, h2, hs, ht⟩ := ownRec_wrong ε adv hc ho
    have hcp := compatPos_of_compat (compat_tgt _ _ _ _ _ hs _ h1)
    rw [← ht] at hcp
    refine ⟨hcp, ?_⟩
    cases bb
    · exact h1.1
    · exact ⟨h2, h1.1⟩

/-- **The marks of a delivered block have causes** (one level of the recursion): if the marks of
the deliveries of the factories below have causes, so do those of the delivery of the factory. -/
theorem del_caused_succ
    (IH : ∀ f b', Caused (subε σ ε f) (adv.2.2 f) ((subDel ε adv f).fE b')
      ((subDel ε adv f).fD b') (srcLoc k b') (srcBell k b') (srcPhys k b') univ) (b : Bool) :
    Caused ε adv ((fac σ (k + 1) ε adv).fE b) ((fac σ (k + 1) ε adv).fD b)
      (srcLoc (k + 1) b) (srcBell (k + 1) b) (srcPhys (k + 1) b) univ := by
  classical
  rw [fac_succ, build_fE, build_fD]
  choose κs hκs hdis using fun j : Lev k => IH (.fin b j) true
  -- a flagged sub-block is the target when the failures fit one target
  have hflag : ∀ j, j ∈ flagJ k (εph ε) adv.1 adv.2.1 (subDel ε adv) →
      single k (εph ε) adv.1 adv.2.1 (subDel ε adv) →
      j = (tgt k (εph ε) adv.1 adv.2.1 (subDel ε adv)).2 := fun j hj hs => by
    have hj' : decR k (εph ε) (subDel ε adv) (osel ε adv) (.tp (.fin false j)) = none ∨
        decR k (εph ε) (subDel ε adv) (osel ε adv) (.tp (.fin true j)) = none := by
      unfold flagJ at hj
      exact (mem_filter.1 hj).2
    have hfl : ∀ b', decR k (εph ε) (subDel ε adv) (osel ε adv) (.tp (.fin b' j)) = none →
        j = (tgt k (εph ε) adv.1 adv.2.1 (subDel ε adv)).2 := fun b' h0 =>
      compat_tgt _ _ _ _ _ hs (.tp (.fin b' j))
        ⟨by rw [← osel_eq, h0]; exact (Option.some_ne_none _).symm, Or.inr rfl⟩
    rcases hj' with h0 | h0
    · exact hfl false h0
    · exact hfl true h0
  obtain ⟨κ, hκr, hκc⟩ : ∃ κ : Mark (k + 1) → Finset (FLoc σ (k + 1)),
      (∀ bb, κ (root (k + 1), bb) = univ) ∧
      ∀ j β bb, κ (child j β, bb) = if β = root k ∧ OwnM ε adv j bb then
        oreg (ownRec ε adv j bb)
        else (κs j (β, bb)).map (lin (.fin b j)) :=
    ⟨fun μ => Option.elim (μ.1 : Option (Lev k × Node k)) univ fun p =>
      if p.2 = root k ∧ OwnM ε adv p.1 μ.2 then oreg (ownRec ε adv p.1 μ.2)
      else (κs p.1 (p.2, μ.2)).map (lin (.fin b p.1)), fun _ => rfl, fun _ _ _ => rfl⟩
  refine ⟨κ, fun μ hμ => ⟨?_, subset_univ _⟩, ?_⟩
  · -- every mark that holds has a cause
    obtain ⟨β, bb⟩ := μ
    rcases β with _ | ⟨j, β⟩
    · obtain ⟨r₁, r₂, hd, h₁, h₂⟩ := exists_root_cause ε adv hμ
      rw [show (none : Node (k + 1)) = root (k + 1) from rfl, hκr]
      exact cause_root ε adv b bb hd h₁ h₂
    · rw [show (some (j, β) : Node (k + 1)) = child j β from rfl, hκc]
      by_cases hc : β = root k ∧ OwnM ε adv j bb
      · rw [ite_eq_left hc]
        obtain ⟨rfl, ho⟩ := hc
        exact cause_own ε adv b bb j (ownRec_spec ε adv ho).1 (ownRec_spec ε adv ho).2
      · rw [ite_eq_right hc]
        have hsub := (holds_del_child ε adv hμ).resolve_left hc
        exact (hκs j (β, bb) hsub).1.upChild
          (by rw [srcLoc_some]; exact subset_union_left) (by rw [srcBell_some])
          (by rw [srcPhys_some]; exact subset_union_left)
  · -- the causes of separated marks are disjoint
    rintro ⟨β₁, bb₁⟩ ⟨β₂, bb₂⟩ h₁ h₂ hsep
    rcases β₁ with _ | ⟨j₁, γ₁⟩
    · exact absurd hsep (not_sep_of_nodeLe (root_nodeLe _ _))
    rcases β₂ with _ | ⟨j₂, γ₂⟩
    · exact absurd hsep.symm (not_sep_of_nodeLe (root_nodeLe _ _))
    change Sep (k + 1) (child j₁ γ₁) (child j₂ γ₂) at hsep
    change Holds _ _ (child j₁ γ₁, bb₁) at h₁
    change Holds _ _ (child j₂ γ₂, bb₂) at h₂
    rw [show (some (j₁, γ₁) : Node (k + 1)) = child j₁ γ₁ from rfl, hκc,
      show (some (j₂, γ₂) : Node (k + 1)) = child j₂ γ₂ from rfl, hκc]
    by_cases hj : j₁ = j₂
    · subst hj
      have hs := sep_child_iff.1 hsep
      have hn₁ : γ₁ ≠ root k := fun e => by
        rw [e] at hs
        exact not_sep_of_nodeLe (root_nodeLe _ _) hs
      have hn₂ : γ₂ ≠ root k := fun e => by
        rw [e] at hs
        exact not_sep_of_nodeLe (root_nodeLe _ _) hs.symm
      rw [ite_eq_right (fun h => hn₁ h.1), ite_eq_right (fun h => hn₂ h.1)]
      exact (disjoint_map _).2 (hdis j₁ (γ₁, bb₁) (γ₂, bb₂)
        ((holds_del_child ε adv h₁).resolve_left fun h => hn₁ h.1)
        ((holds_del_child ε adv h₂).resolve_left fun h => hn₂ h.1) hs)
    · by_cases hc₁ : γ₁ = root k ∧ OwnM ε adv j₁ bb₁ <;>
        by_cases hc₂ : γ₂ = root k ∧ OwnM ε adv j₂ bb₂
      · rw [ite_eq_left hc₁, ite_eq_left hc₂]
        by_cases hf₁ : bb₁ = false ∧ j₁ ∈ flagJ k (εph ε) adv.1 adv.2.1 (subDel ε adv) <;>
          by_cases hf₂ : bb₂ = false ∧ j₂ ∈ flagJ k (εph ε) adv.1 adv.2.1 (subDel ε adv)
        · obtain ⟨-, hn₁, hp₁, -⟩ := ownRec_flag ε adv hf₁
          obtain ⟨-, hn₂, hp₂, -⟩ := ownRec_flag ε adv hf₂
          by_contra hd
          exact hj (hp₁.symm.trans ((nonEnc_overlap hn₁ hn₂ hd).trans hp₂))
        · obtain ⟨-, -, hs, ht⟩ := ownRec_wrong ε adv hf₂ hc₂.2
          exact absurd ((hflag j₁ hf₁.2 hs).trans ht.symm) hj
        · obtain ⟨-, -, hs, ht⟩ := ownRec_wrong ε adv hf₁ hc₁.2
          exact absurd (ht.trans (hflag j₂ hf₂.2 hs).symm) hj
        · exact absurd ((ownRec_wrong ε adv hf₁ hc₁.2).2.2.2.trans
            (ownRec_wrong ε adv hf₂ hc₂.2).2.2.2.symm) hj
      · rw [ite_eq_left hc₁, ite_eq_right hc₂]
        exact disjoint_oreg_fin (ownRec_spec ε adv hc₁.2).1 hj b _
      · rw [ite_eq_right hc₁, ite_eq_left hc₂]
        exact (disjoint_oreg_fin (ownRec_spec ε adv hc₂.2).1 (Ne.symm hj) b _).symm
      · rw [ite_eq_right hc₁, ite_eq_right hc₂]
        exact disjoint_map_lin (fun e => hj (by simpa using e)) _ _

end DelCause2

/-- **The marks of every delivered block have causes.** -/
theorem del_caused : ∀ (k : ℕ) (ε : FLoc σ k → V) (adv : Adv σ k) (b : Bool),
    Caused ε adv ((fac σ k ε adv).fE b) ((fac σ k ε adv).fD b) (srcLoc k b) (srcBell k b)
      (srcPhys k b) univ
  | 0, ε, adv, b => by
    classical
    refine ⟨fun _ => {b}, fun μ hμ => ⟨Or.inl ⟨rfl, b, ?_, ?_, mem_singleton_self _⟩,
      subset_univ _⟩, fun μ μ' _ _ hsep => absurd trivial hsep.1⟩
    · rw [srcPhys.eq_1]
      exact mem_singleton_self _
    · have hD : μ.1 ∈ (fac σ 0 ε adv).fD b := by
        rcases μ with ⟨β, _ | _⟩
        · rcases hμ with h | h
          · cases b <;> simp [Del.fE, fac] at h
          · exact h
        · exact hμ
      intro h0
      cases b <;> simp [Del.fD, fac, h0] at hD
  | k + 1, ε, adv, b =>
    del_caused_succ ε adv (fun f b' => del_caused k (subε σ ε f) (adv.2.2 f) b') b

/-! ### The marks of a record have causes -/

section RecCause

variable {k : ℕ}

/-- The own Bell pair of a record (none for a readout). -/
def selfT : Rec σ k → Option (TRec σ k)
  | .tp t => some t
  | .rd _ _ _ => none

theorem feed_side {sl : Fin 2} {r : Rec σ k} {f : TRec σ k} {b : Bool} (h : (f, b) ∈ feed k sl r) :
    (b = false ↔ some f = selfT r) := by
  rcases r with (⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b₀, j⟩) | ⟨a, Y, j⟩
  · simp only [feed, mem_insert, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · simp [selfT]
    · split_ifs at h with h0
      · exact absurd h (notMem_empty _)
      · obtain ⟨j', -, e⟩ := mem_image.1 h
        simp only [Prod.mk.injEq] at e
        obtain ⟨rfl, rfl⟩ := e
        simp only [selfT, Option.some.injEq, TR.enc.injEq, Bool.true_eq_false, false_iff]
        intro h'
        have := congrArg Fin.val h'.2.2.1
        simp only at this
        omega
  · simp only [feed, mem_insert, mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [selfT]
  · simp only [feed, mem_insert, mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [selfT]
  · simp only [feed, mem_singleton, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    simp [selfT]

theorem feed_unique {sl : Fin 2} {r : Rec σ k} {f f' : TRec σ k × Bool} (hf : f ∈ feed k sl r)
    (hf' : f' ∈ feed k sl r) (h : f.1 = f'.1) : f = f' := by
  obtain ⟨f, b⟩ := f
  obtain ⟨f', b'⟩ := f'
  simp only at h
  subst h
  have h1 := feed_side hf
  have h2 := feed_side hf'
  cases b <;> cases b' <;> simp_all

variable (ε : FLoc σ (k + 1) → V) (adv : Adv σ (k + 1))

/-- **The marks of every record have causes**, from those of its feeding factories and its
window, with regions inside its region. -/
theorem rec_caused (r : Rec σ k) :
    Caused ε adv (recE k (subDel ε adv) (osel ε adv) r)
      (recD k (εph ε) (subDel ε adv) (osel ε adv) r) (oloc r) (obell r) (ophys r) (oreg r) := by
  classical
  choose κs hκs hdis using fun (f : TRec σ k) (b' : Bool) =>
    del_caused k (subε σ ε f) (adv.2.2 f) b'
  set F := feed k (osel ε adv) r
  have hfeed : ∀ μ : Mark k, Holds (recE k (subDel ε adv) (osel ε adv) r)
      (recD k (εph ε) (subDel ε adv) (osel ε adv) r) μ →
      (∃ f ∈ F, Holds ((subDel ε adv f.1).fE f.2) ((subDel ε adv f.1).fD f.2) μ) ∨
        ∃ p ∈ win r, εph ε p ≠ 0 ∧ leaf k (plPos p) = μ.1 := by
    intro μ hμ
    have hD : μ.1 ∈ recD k (εph ε) (subDel ε adv) (osel ε adv) r →
        (∃ f ∈ F, μ.1 ∈ (subDel ε adv f.1).fD f.2) ∨
          ∃ p ∈ win r, εph ε p ≠ 0 ∧ leaf k (plPos p) = μ.1 := by
      intro h
      rcases mem_union.1 h with h | h
      · obtain ⟨f, hf, h⟩ := mem_biUnion.1 h
        exact Or.inl ⟨f, hf, h⟩
      · obtain ⟨x, hx, e⟩ := mem_image.1 h
        rcases (mem_filter.1 hx).2 with hx | ⟨c, hc, hx⟩
        · exact Or.inr ⟨.inl (r, x), mem_win.2 rfl, hx, e⟩
        · exact Or.inr ⟨.inr (c, x), mem_win.2 (by simpa using hc), hx, e⟩
    obtain ⟨β, bb⟩ := μ
    cases bb
    · rcases hμ with h | h
      · obtain ⟨f, hf, h⟩ := mem_biUnion.1 h
        exact Or.inl ⟨f, hf, Or.inl h⟩
      · rcases hD h with ⟨f, hf, h⟩ | h
        · exact Or.inl ⟨f, hf, Or.inr h⟩
        · exact Or.inr h
    · rcases hD hμ with ⟨f, hf, h⟩ | h
      · exact Or.inl ⟨f, hf, h⟩
      · exact Or.inr h
  refine ⟨fun μ => if h : ∃ f ∈ F, Holds ((subDel ε adv f.1).fE f.2) ((subDel ε adv f.1).fD f.2) μ
      then (κs h.choose.1 h.choose.2 μ).map (lin h.choose.1)
      else if h' : ∃ p ∈ win r, εph ε p ≠ 0 ∧ leaf k (plPos p) = μ.1 then {lph h'.choose}
      else ∅, fun μ hμ => ?_, fun μ μ' hμ hμ' hsep => ?_⟩
  · beta_reduce
    by_cases h : ∃ f ∈ F, Holds ((subDel ε adv f.1).fE f.2) ((subDel ε adv f.1).fD f.2) μ
    · rw [dite_eq_left h]
      obtain ⟨hf, hh⟩ := h.choose_spec
      have hfS := feed_subset_feedS (osel ε adv) r hf
      refine ⟨(CauseS.up (hκs h.choose.1 h.choose.2 μ hh).1).mono ?_ ?_ ?_ subset_rfl,
        map_lin_subset_oreg (mem_feedT_of_mem_feed hf) _⟩
      · exact subset_biUnion_of_mem (fun g => (srcLoc k g.2 μ.1).map (gup g.1)) hfS
      · exact subset_biUnion_of_mem (fun g => (srcBell k g.2 μ.1).map (mapPairE (gup g.1))) hfS
      · exact (subset_biUnion_of_mem (fun g => (srcPhys k g.2 μ.1).map (lin g.1)) hfS).trans
          subset_union_left
    · rw [dite_eq_right h]
      have h' := (hfeed μ hμ).resolve_left h
      rw [dite_eq_left h']
      obtain ⟨hp, hε, he⟩ := h'.choose_spec
      refine ⟨Or.inl ⟨by rw [← he]; exact nlev_leaf k _, lph h'.choose, ?_, hε,
        mem_singleton_self _⟩, singleton_subset_iff.2 (lph_mem_oreg hp)⟩
      exact mem_union_right _ (mem_map_of_mem _ (mem_filter.2 ⟨hp, he⟩))
  · beta_reduce
    by_cases h₁ : ∃ f ∈ F, Holds ((subDel ε adv f.1).fE f.2) ((subDel ε adv f.1).fD f.2) μ <;>
      by_cases h₂ : ∃ f ∈ F, Holds ((subDel ε adv f.1).fE f.2) ((subDel ε adv f.1).fD f.2) μ'
    · rw [dite_eq_left h₁, dite_eq_left h₂]
      by_cases e : h₁.choose.1 = h₂.choose.1
      · have e' := feed_unique h₁.choose_spec.1 h₂.choose_spec.1 e
        have hh₂ := h₂.choose_spec.2
        rw [← e'] at hh₂ ⊢
        exact (disjoint_map _).2 (hdis h₁.choose.1 h₁.choose.2 μ μ' h₁.choose_spec.2 hh₂ hsep)
      · exact disjoint_map_lin e _ _
    · rw [dite_eq_left h₁, dite_eq_right h₂]
      split_ifs
      · exact disjoint_left.2 fun l hl hl' => by
          obtain ⟨l₁, -, rfl⟩ := mem_map.1 hl
          exact lph_ne_lin (mem_singleton.1 hl').symm
      · exact disjoint_empty_right _
    · rw [dite_eq_right h₁, dite_eq_left h₂]
      split_ifs
      · exact disjoint_left.2 fun l hl hl' => by
          obtain ⟨l₁, -, rfl⟩ := mem_map.1 hl'
          exact lph_ne_lin (mem_singleton.1 hl).symm
      · exact disjoint_empty_left _
    · rw [dite_eq_right h₁, dite_eq_right h₂]
      have g₁ := (hfeed μ hμ).resolve_left h₁
      have g₂ := (hfeed μ' hμ').resolve_left h₂
      rw [dite_eq_left g₁, dite_eq_left g₂]
      refine disjoint_singleton.2 fun e => ?_
      have e' := lph.injective e
      have heq : μ.1 = μ'.1 := g₁.choose_spec.2.2.symm.trans
        ((congrArg (fun p => leaf k (plPos p)) e').trans g₂.choose_spec.2.2)
      rw [heq] at hsep
      exact hsep.1 (nodeLe_refl k _)

end RecCause

/-! ### The layout of the nested factories -/

section Layout

/-- **The halves of every Bell-pair source have disjoint regions.** -/
theorem srcBell_disjoint : ∀ (k : ℕ) (b : Bool) (β : Node k), ∀ SS ∈ srcBell (σ := σ) k b β,
    ∀ h ∈ SS.1, ∀ h' ∈ SS.2, Disjoint (gReg k h) (gReg k h')
  | 0, _, _, SS, hSS, _, _, _, _ => by
    rw [srcBell.eq_1] at hSS
    exact absurd hSS (notMem_empty _)
  | k + 1, b, none, SS, hSS, h, hh, h', hh' => by
    rw [srcBell.eq_2] at hSS
    obtain ⟨⟨r₁, r₂⟩, hp, rfl⟩ := mem_map.1 hSS
    have e₁ : h = gown rfl r₁ := mem_singleton.1 hh
    have e₂ : h' = gown rfl r₂ := mem_singleton.1 hh'
    subst e₁ e₂
    exact (mem_filter.1 hp).2
  | k + 1, b, some (j, β), SS, hSS, h, hh, h', hh' => by
    rw [srcBell.eq_3] at hSS
    obtain ⟨SS', hSS', rfl⟩ := mem_map.1 hSS
    obtain ⟨g, hg, rfl⟩ := mem_map.1 hh
    obtain ⟨g', hg', rfl⟩ := mem_map.1 hh'
    exact (disjoint_map _).2 (srcBell_disjoint k true β SS' hSS' g hg g' hg')

theorem Caused.up {K n : ℕ} {ε : FLoc σ (K + 1) → V} {adv : Adv σ (K + 1)} {f : TRec σ K}
    {E D : Finset (Node n)} {lo : (β : Node n) → Finset (RIn σ (nlev n β) K)}
    {be : (β : Node n) →
      Finset (Finset (RIn σ (nlev n β - 1) K) × Finset (RIn σ (nlev n β - 1) K))}
    {ph : Node n → Finset (FLoc σ K)} {Z : Finset (FLoc σ K)}
    (h : Caused (subε σ ε f) (adv.2.2 f) E D lo be ph Z) :
    Caused ε adv E D (fun β => (lo β).map (gup f)) (fun β => (be β).map (mapPairE (gup f)))
      (fun β => (ph β).map (lin f)) (Z.map (lin f)) := by
  obtain ⟨κ, hκ, hd⟩ := h
  exact ⟨fun μ => (κ μ).map (lin f), fun μ hμ => ⟨(hκ μ hμ).1.up, map_subset_map.2 (hκ μ hμ).2⟩,
    fun μ μ' h h' hs => (disjoint_map _).2 (hd μ μ' h h' hs)⟩

/-- **The properties of the gadgets of a factory of level `K`**: physical locations, local
gadgets and Bell pairs inside the region of the gadget (the halves of a Bell pair in disjoint
regions); on every location values, a covered record fault and marks with causes inside the
region, disjoint at separated nodes. -/
def Good (K : ℕ) : Prop := ∀ (n : ℕ) (g : RIn σ n K),
  (∀ β, gPhys K g β ⊆ gReg K g) ∧
  (∀ β, ∀ h ∈ gLoc K g β, gReg K h ⊆ gReg K g) ∧
  (∀ β, ∀ SS ∈ gBell K g β, (∀ h ∈ SS.1, gReg K h ⊆ gReg K g) ∧
    (∀ h ∈ SS.2, gReg K h ⊆ gReg K g) ∧ ∀ h ∈ SS.1, ∀ h' ∈ SS.2, Disjoint (gReg K h) (gReg K h')) ∧
  ∀ (ε : FLoc σ K → V) (adv : Adv σ K),
    Cov n (gE K ε adv g ∪ gD K ε adv g) (gU K ε adv g) ∧
    Caused ε adv (gE K ε adv g) (gD K ε adv g) (gLoc K g) (gBell K g) (gPhys K g) (gReg K g)

theorem good_own {K : ℕ} (r : Rec σ K) :
    (∀ β, ophys r β ⊆ oreg r) ∧ (∀ β, ∀ h ∈ oloc r β, gReg (K + 1) h ⊆ oreg r) ∧
    (∀ β, ∀ SS ∈ obell r β, (∀ h ∈ SS.1, gReg (K + 1) h ⊆ oreg r) ∧
      (∀ h ∈ SS.2, gReg (K + 1) h ⊆ oreg r) ∧
      ∀ h ∈ SS.1, ∀ h' ∈ SS.2, Disjoint (gReg (K + 1) h) (gReg (K + 1) h')) := by
  have hT : ∀ f ∈ feedS r, f.1 ∈ feedT r := fun f hf => mem_image_of_mem _ hf
  refine ⟨fun β l hl => ?_, fun β h hh => ?_, fun β SS hSS => ?_⟩
  · rcases mem_union.1 hl with hl | hl
    · obtain ⟨f, hf, hl⟩ := mem_biUnion.1 hl
      exact map_lin_subset_oreg (hT f hf) _ hl
    · obtain ⟨p, hp, rfl⟩ := mem_map.1 hl
      exact lph_mem_oreg (mem_filter.1 hp).1
  · obtain ⟨f, hf, hh⟩ := mem_biUnion.1 hh
    obtain ⟨h', -, rfl⟩ := mem_map.1 hh
    exact map_lin_subset_oreg (hT f hf) _
  · obtain ⟨f, hf, hSS⟩ := mem_biUnion.1 hSS
    obtain ⟨SS', hSS', rfl⟩ := mem_map.1 hSS
    refine ⟨fun h hh => ?_, fun h hh => ?_, fun h hh h' hh' => ?_⟩
    · obtain ⟨g, -, rfl⟩ := mem_map.1 hh
      exact map_lin_subset_oreg (hT f hf) _
    · obtain ⟨g, -, rfl⟩ := mem_map.1 hh
      exact map_lin_subset_oreg (hT f hf) _
    · obtain ⟨g, hg, rfl⟩ := mem_map.1 hh
      obtain ⟨g', hg', rfl⟩ := mem_map.1 hh'
      exact (disjoint_map _).2 (srcBell_disjoint K f.2 β SS' hSS' g hg g' hg')

/-- **Every gadget of the nested factories is good.** -/
theorem good : ∀ K, Good (σ := σ) K
  | 0 => fun _ g => g.elim
  | K + 1 => fun n g => by
    rcases g with ⟨⟨⟨⟩, h⟩, r⟩ | ⟨f, g⟩
    · subst h
      obtain ⟨h1, h2, h3⟩ := good_own r
      exact ⟨h1, h2, h3, fun ε adv => ⟨cov_recU K (εph ε) (subDel ε adv)
        (fun f => fac_covered σ K _ _) _ r, rec_caused ε adv r⟩⟩
    · obtain ⟨h1, h2, h3, h4⟩ := good K n g
      refine ⟨fun β => map_subset_map.2 (h1 β), fun β h hh => ?_, fun β SS hSS => ?_,
        fun ε adv => ⟨(h4 (subε σ ε f) (adv.2.2 f)).1, (h4 (subε σ ε f) (adv.2.2 f)).2.up⟩⟩
      · obtain ⟨h', hh', rfl⟩ := mem_map.1 hh
        exact map_subset_map.2 (h2 β h' hh')
      · obtain ⟨SS', hSS', rfl⟩ := mem_map.1 hSS
        obtain ⟨a1, a2, a3⟩ := h3 β SS' hSS'
        refine ⟨fun h hh => ?_, fun h hh => ?_, fun h hh h' hh' => ?_⟩
        · obtain ⟨g', hg', rfl⟩ := mem_map.1 hh
          exact map_subset_map.2 (a1 g' hg')
        · obtain ⟨g', hg', rfl⟩ := mem_map.1 hh
          exact map_subset_map.2 (a2 g' hg')
        · obtain ⟨g', hg', rfl⟩ := mem_map.1 hh
          obtain ⟨g'', hg'', rfl⟩ := mem_map.1 hh'
          exact (disjoint_map _).2 (a3 g' hg' g'' hg'')

variable (K : ℕ) (real : Finset (FLoc σ K) → (FLoc σ K → V) × Adv σ K)

/-- **The recursive layout of the nested factories of level `K`**: the gadgets are the records
of all levels, with their regions, local gadgets, Bell pairs and physical locations derived from
the circuit, and their flagged nodes, damaged nodes and record faults on the fault path `Ψ` given
by the realization `real`. -/
noncomputable def layout : RecLayout (FLoc σ K) fun n => RIn σ n K where
  reg g _ := gReg K g
  loc g β := gLoc K g β
  bell g β := gBell K g β
  phys g β := gPhys K g β
  E g Ψ := gE K (real Ψ).1 (real Ψ).2 g
  D g Ψ := gD K (real Ψ).1 (real Ψ).2 g
  u g Ψ := gU K (real Ψ).1 (real Ψ).2 g

/-- **The nested factories satisfy the dynamic layout conditions** (`KnillConcat.RecLayout.SoundD`),
for every realization of the fault paths whose faults sit at faulty locations. -/
theorem layout_soundD (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) :
    (layout K real).SoundD := by
  have hG := good (σ := σ) K
  refine ⟨fun m g Ψ => ((hG m g).2.2.2 _ _).1, fun m g β => (hG m g).1 β,
    fun m g β => (hG m g).2.1 β, fun m g β => (hG m g).2.2.1 β, fun m g Ψ => ?_⟩
  obtain ⟨κ, hκ, hd⟩ := ((hG m g).2.2.2 (real Ψ).1 (real Ψ).2).2
  refine ⟨κ, fun μ hμ => ?_, hd⟩
  rcases (hκ μ hμ).1 with ⟨h0, l, hl, hε, hlQ⟩ | ⟨h0, h1⟩
  · exact Or.inl ⟨h0, l, hl, hreal Ψ l hε, hlQ⟩
  · exact Or.inr ⟨h0, h1⟩

end Layout

/-! ### The counts -/

section Counts

/-- The teleportation records as a sum type. -/
def trEquiv (M : Type) (n : ℕ) :
    TR M n ≃ (Fin 2 × Fin 4 × Fin n × M) ⊕ ((Fin 2 × Fin 4 × M) ⊕ (Bool × M)) where
  toFun
    | .enc a X s j => .inl (a, X, s, j)
    | .chk a X j => .inr (.inl (a, X, j))
    | .fin b j => .inr (.inr (b, j))
  invFun
    | .inl (a, X, s, j) => .enc a X s j
    | .inr (.inl (a, X, j)) => .chk a X j
    | .inr (.inr (b, j)) => .fin b j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b, j⟩ <;> rfl

/-- The records as a sum type. -/
def rcEquiv (M : Type) (n : ℕ) : Rc M n ≃ TR M n ⊕ (Fin 2 × Bool × M) where
  toFun
    | .tp t => .inl t
    | .rd a Y j => .inr (a, Y, j)
  invFun
    | .inl t => .tp t
    | .inr (a, Y, j) => .rd a Y j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with t | ⟨a, Y, j⟩ <;> rfl

theorem card_rec (k : ℕ) : Fintype.card (Rec σ k) = Km k * (8 * (σ.e + 1) + 14) := by
  rw [Fintype.card_congr (rcEquiv _ _), Fintype.card_sum, Fintype.card_congr (trEquiv _ _)]
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  ring

/-- **The bound on the records of one factory**: `4 (8 (e + 1) + 14)`. -/
def recB (σ : Sched) : ℕ := 4 * (8 * (σ.e + 1) + 14)

theorem card_rec_le (k : ℕ) : Fintype.card (Rec σ k) ≤ recB σ := by
  rw [card_rec, recB]
  have : Km k ≤ 4 := by cases k <;> simp [Km]
  exact Nat.mul_le_mul_right _ this

theorem card_srcLoc_le : ∀ (k : ℕ) (b : Bool) (β : Node k), #(srcLoc (σ := σ) k b β) ≤ recB σ
  | 0, _, _ => by rw [srcLoc.eq_1]; simp
  | k + 1, b, none => by rw [srcLoc.eq_2]; simp
  | k + 1, b, some (j, β) => by
    classical
    rw [srcLoc.eq_3]
    by_cases hβ : β = root k
    · subst hβ
      rw [dite_eq_left rfl]
      have h0 : #(srcLoc (σ := σ) k true (root k)) = 0 := by
        rcases k with _ | k
        · rw [srcLoc.eq_1]; rfl
        · rw [show root (k + 1) = none from rfl, srcLoc.eq_2]; rfl
      refine (card_union_le _ _).trans ?_
      erw [card_map, h0, zero_add, card_map]
      exact (card_le_univ _).trans (card_rec_le k)
    · rw [dite_eq_right hβ, union_empty]
      erw [card_map]
      exact card_srcLoc_le k true β

theorem card_srcBell_le : ∀ (k : ℕ) (b : Bool) (β : Node k),
    #(srcBell (σ := σ) k b β) ≤ recB σ ^ 2
  | 0, _, _ => by rw [srcBell.eq_1]; simp
  | k + 1, b, none => by
    rw [srcBell.eq_2]
    erw [card_map]
    refine (card_le_univ _).trans ?_
    rw [Fintype.card_prod, sq]
    exact Nat.mul_le_mul (card_rec_le k) (card_rec_le k)
  | k + 1, b, some (j, β) => by
    rw [srcBell.eq_3]
    erw [card_map]
    exact card_srcBell_le k true β

theorem half_srcBell : ∀ (k : ℕ) (b : Bool) (β : Node k), ∀ SS ∈ srcBell (σ := σ) k b β,
    #SS.1 = 1 ∧ #SS.2 = 1
  | 0, _, _, SS, hSS => by rw [srcBell.eq_1] at hSS; exact absurd hSS (notMem_empty _)
  | k + 1, b, none, SS, hSS => by
    rw [srcBell.eq_2] at hSS
    obtain ⟨p, -, rfl⟩ := mem_map.1 hSS
    exact ⟨card_singleton _, card_singleton _⟩
  | k + 1, b, some (j, β), SS, hSS => by
    rw [srcBell.eq_3] at hSS
    obtain ⟨SS', hSS', rfl⟩ := mem_map.1 hSS
    obtain ⟨h1, h2⟩ := half_srcBell k true β SS' hSS'
    exact ⟨(card_map _).trans h1, (card_map _).trans h2⟩

/-- **The bound on the physical sources of a qubit**: `1 + |FLoc 1|`. -/
noncomputable def physB (σ : Sched) : ℕ := 1 + Fintype.card (FLoc σ 1)

theorem card_srcPhys_le : ∀ (k : ℕ) (b : Bool) (β : Node k), nlev k β = 0 →
    #(srcPhys (σ := σ) k b β) ≤ physB σ
  | 0, b, _, _ => by
    rw [srcPhys.eq_1]
    exact (card_singleton (α := FLoc σ 0) b).le.trans (by unfold physB; omega)
  | k + 1, b, none, h => absurd h (Nat.succ_ne_zero k)
  | k + 1, b, some (j, β), h => by
    classical
    rw [srcPhys.eq_3]
    refine (card_union_le _ _).trans ?_
    erw [card_map]
    by_cases hk : k = 0
    · subst hk
      rw [ite_eq_left rfl]
      have h1 : #(srcPhys (σ := σ) 0 true β) = 1 := by
        rw [srcPhys.eq_1]
        exact card_singleton (α := FLoc σ 0) true
      have h2 := card_le_univ ((univ.filter (CompatPos j)).biUnion (oreg (σ := σ) (k := 0)))
      have e : Fintype.card (FLoc σ (0 + 1)) = Fintype.card (FLoc σ 1) := rfl
      unfold physB
      omega
    · rw [ite_eq_right hk, card_empty, add_zero]
      exact card_srcPhys_le k true β h

theorem card_feed_le {k : ℕ} (sl : Fin 2) (r : Rec σ k) : #(feed k sl r) ≤ 3 := by
  rcases r with (⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b, j⟩) | ⟨a, Y, j⟩
  · unfold feed
    refine (card_insert_le _ _).trans ?_
    split_ifs
    · simp
    · exact Nat.succ_le_succ (card_image_le.trans (card_nb_le _ _))
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  · exact (card_insert_le _ _).trans (Nat.succ_le_succ ((card_insert_le _ _).trans (by simp)))
  · simp [feed]

/-- **A record reads at most five factories**: its own Bell pair and, for a final record, the
four check factories at its sub-block in the two attempts. -/
theorem card_feedS_le5 {k : ℕ} (r : Rec σ k) : #(feedS r) ≤ 5 := by
  classical
  rcases r with (⟨a, X, s, j⟩ | ⟨a, X, j⟩ | ⟨b, j⟩) | ⟨a, Y, j⟩
  · exact (card_feed_le 0 _).trans (by norm_num)
  · exact (card_feed_le 0 _).trans (by norm_num)
  · have hsub : feedS (σ := σ) (k := k) (.tp (.fin b j)) ⊆
        insert (.fin b j, false) (insert (.chk 0 0 j, true) (insert (.chk 0 2 j, true)
          (insert (.chk 1 0 j, true) {(.chk 1 2 j, true)}))) := by
      intro x hx
      simp only [feedS, feed, mem_union, mem_insert, mem_singleton] at hx ⊢
      rcases hx with (h | h | h) | (h | h | h) <;> simp [h]
    refine (card_le_card hsub).trans ?_
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    refine (card_insert_le _ _).trans (Nat.succ_le_succ ?_)
    simp
  · exact (card_feed_le 0 _).trans (by norm_num)

theorem card_feedS_le {k : ℕ} (r : Rec σ k) : #(feedS r) ≤ 6 :=
  (card_feedS_le5 r).trans (by norm_num)

theorem card_win_leaf_le {k : ℕ} (r : Rec σ k) (β : Node k) :
    #((win r).filter fun l => leaf k (plPos l) = β) ≤ 2 := by
  classical
  have hinj : Set.InjOn (fun l : PL σ k => l.isLeft)
      ((win r).filter fun l => leaf k (plPos l) = β) := by
    intro l hl l' hl' e
    simp only [coe_filter, Set.mem_ofPred_eq] at hl hl'
    have hx : plPos l = plPos l' := leaf_injective k (hl.2.trans hl'.2.symm)
    rcases l with ⟨r₁, x⟩ | ⟨c, x⟩ <;> rcases l' with ⟨r₂, x'⟩ | ⟨c', x'⟩ <;>
      simp only [Sum.isLeft_inl, Sum.isLeft_inr, reduceCtorEq] at e
    · have h1 := mem_win.1 hl.1
      have h2 := mem_win.1 hl'.1
      simp only [Sum.elim_inl] at h1 h2
      simp only [plPos, Sum.elim_inl] at hx
      rw [h1, h2, hx]
    · have h1 := mem_win.1 hl.1
      have h2 := mem_win.1 hl'.1
      simp only [Sum.elim_inr] at h1 h2
      simp only [plPos, Sum.elim_inr] at hx
      rw [h1] at h2
      rw [Option.some.inj h2, hx]
  have := card_le_card_of_injOn (fun l : PL σ k => l.isLeft) (t := (univ : Finset Bool))
    (fun _ _ => mem_coe.2 (mem_univ _)) hinj
  simpa using this

/-- **The local gadgets of a node, in a factory**, from a bound `B` on the local sources of the
node in one feeding factory: at most `5 B` (a record reads at most five factories,
`KnillConcat.Nested.card_feedS_le5`). -/
theorem card_gLoc_le_of {n : ℕ} {β : Node n} {B : ℕ}
    (hsrc : ∀ b, #(srcLoc (σ := σ) n b β) ≤ B) : ∀ (K : ℕ) (g : RIn σ n K),
    #(gLoc K g β) ≤ 5 * B
  | 0, g => g.elim
  | K + 1, .inl (⟨⟨⟩, h⟩, r) => by
    subst h
    change #(oloc r β) ≤ _
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ B fun f _ => ?_).trans ?_)
    · rw [card_map]
      exact hsrc f.2
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_feedS_le5 r)
  | K + 1, .inr (f, g) => by
    change #((gLoc K g β).map (gup f)) ≤ _
    rw [card_map]
    exact card_gLoc_le_of hsrc K g

theorem card_gLoc_le (K n : ℕ) (g : RIn σ n K) (β : Node n) : #(gLoc K g β) ≤ 6 * recB σ :=
  (card_gLoc_le_of (fun b => card_srcLoc_le n b β) K g).trans (by omega)

/-- **The Bell pairs of a node, in a factory**: at most `5 recB ^ 2`. -/
theorem card_gBell_le5 : ∀ (K n : ℕ) (g : RIn σ n K) (β : Node n),
    #(gBell K g β) ≤ 5 * recB σ ^ 2
  | 0, _, g, _ => g.elim
  | K + 1, n, .inl (⟨⟨⟩, h⟩, r), β => by
    subst h
    change #(obell r β) ≤ _
    refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (recB σ ^ 2) fun f _ => ?_).trans ?_)
    · rw [card_map]
      exact card_srcBell_le K f.2 β
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_feedS_le5 r)
  | K + 1, n, .inr (f, g), β => by
    change #((gBell K g β).map (mapPairE (gup f))) ≤ _
    rw [card_map]
    exact card_gBell_le5 K n g β

theorem card_gBell_le (K n : ℕ) (g : RIn σ n K) (β : Node n) :
    #(gBell K g β) ≤ 6 * recB σ ^ 2 :=
  (card_gBell_le5 K n g β).trans (Nat.mul_le_mul_right _ (by norm_num))

theorem half_gBell : ∀ (K n : ℕ) (g : RIn σ n K) (β : Node n), ∀ SS ∈ gBell K g β,
    #SS.1 = 1 ∧ #SS.2 = 1
  | 0, _, g, _ => g.elim
  | K + 1, n, .inl (⟨⟨⟩, h⟩, r), β => by
    subst h
    intro SS hSS
    change SS ∈ obell r β at hSS
    obtain ⟨f, -, hSS⟩ := mem_biUnion.1 hSS
    obtain ⟨SS', hSS', rfl⟩ := mem_map.1 hSS
    obtain ⟨h1, h2⟩ := half_srcBell K f.2 β SS' hSS'
    exact ⟨(card_map _).trans h1, (card_map _).trans h2⟩
  | K + 1, n, .inr (f, g), β => by
    intro SS hSS
    change SS ∈ (gBell K g β).map (mapPairE (gup f)) at hSS
    obtain ⟨SS', hSS', rfl⟩ := mem_map.1 hSS
    obtain ⟨h1, h2⟩ := half_gBell K n g β SS' hSS'
    exact ⟨(card_map _).trans h1, (card_map _).trans h2⟩

/-- **The physical locations of a qubit, in a factory**: at most `5 physB + 2`. -/
theorem card_gPhys_le5 : ∀ (K n : ℕ) (g : RIn σ n K) (β : Node n), nlev n β = 0 →
    #(gPhys K g β) ≤ 5 * physB σ + 2
  | 0, _, g, _, _ => g.elim
  | K + 1, n, .inl (⟨⟨⟩, h⟩, r), β, hβ => by
    subst h
    change #(ophys r β) ≤ _
    refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
    · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (physB σ) fun f _ => ?_).trans ?_)
      · rw [card_map]
        exact card_srcPhys_le K f.2 β hβ
      · rw [smul_eq_mul]
        exact Nat.mul_le_mul_right _ (card_feedS_le5 r)
    · rw [card_map]
      exact card_win_leaf_le r β
  | K + 1, n, .inr (f, g), β, hβ => by
    change #((gPhys K g β).map (lin f)) ≤ _
    rw [card_map]
    exact card_gPhys_le5 K n g β hβ

theorem card_gPhys_le (K n : ℕ) (g : RIn σ n K) (β : Node n) (hβ : nlev n β = 0) :
    #(gPhys K g β) ≤ 6 * physB σ + 2 :=
  (card_gPhys_le5 K n g β hβ).trans (by omega)

variable {K : ℕ} {real : Finset (FLoc σ K) → (FLoc σ K → V) × Adv σ K}

/-- **The counts of the layout of the nested factories**: at most `6 recB` local gadgets and
`6 recB ^ 2` Bell pairs (with singleton halves) per node, and at most `6 physB + 2` physical
locations per qubit, at rate at most `q` each. -/
theorem layout_counts {p : FLoc σ K → ℝ} {q : ℝ} (hp0 : ∀ l, 0 ≤ p l) (hq : ∀ l, p l ≤ q)
    (hq0 : 0 ≤ q) :
    (layout K real).Counts p (6 * recB σ) (6 * recB σ ^ 2) ((6 * physB σ + 2) * q) where
  rate_nonneg := hp0
  r_nonneg := mul_nonneg (by positivity) hq0
  loc_le m g β := card_gLoc_le K m g β
  bell_le m g β := card_gBell_le K m g β
  half_le m g β SS hSS := by
    have h := half_gBell K m g β SS hSS
    have h1 : 1 ≤ RecLayout.hsz (6 * recB σ) (nlev m β - 1) := by
      unfold RecLayout.hsz
      split_ifs <;> omega
    exact ⟨by rw [h.1]; exact h1, by rw [h.2]; exact h1⟩
  phys_le m g β hβ := by
    refine (sum_le_card_nsmul _ _ q fun l _ => hq l).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast card_gPhys_le K m g β hβ) hq0

end Counts

/-! ### The threshold of the nested factories -/

section Threshold

variable {K : ℕ} {real : Finset (FLoc σ K) → (FLoc σ K → V) × Adv σ K}
  {w : Finset (FLoc σ K) → ℝ} {p : FLoc σ K → ℝ} {q : ℝ}

/-- The failure of a gadget of the layout is the failure of its flagged decoding. -/
theorem layout_fail_iff {n : ℕ} (g : RIn σ n K) (Ψ : Finset (FLoc σ K)) :
    (layout K real).Fail g Ψ ↔ gFail K (real Ψ).1 (real Ψ).2 g := Iff.rfl

open scoped Classical in
/-- **The threshold of the nested factories**: under local stochastic noise of rate at most `q`
per location, the flagged decoding of every record of level `n` of the nested factories fails
with probability at most `(kb c d r n).1` (wrong at most `(kb c d r n).2`), with
`c = 6 recB`, `d = 6 recB ^ 2`, `r = (6 physB + 2) q`. -/
theorem prob_fail_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) {n : ℕ} (g : RIn σ n K) :
    ∑ Ψ with gFail K (real Ψ).1 (real Ψ).2 g, w Ψ ≤
        (kb (6 * recB σ) (6 * recB σ ^ 2) ((6 * physB σ + 2) * q) n).1 ∧
      ∑ Ψ with gWrong K (real Ψ).1 (real Ψ).2 g, w Ψ ≤
        (kb (6 * recB σ) (6 * recB σ ^ 2) ((6 * physB σ + 2) * q) n).2 := by
  have h := RecLayout.prob_fail_leD hw (layout_counts hw.rate_nonneg hq hq0)
    (layout_soundD K real hreal) g
  push_cast at h
  exact h

open scoped Classical in
/-- **The threshold of the nested factories at odd levels**: with `c = 6 recB`,
`d = 6 recB ^ 2`, `κ = kκ c d` and `r = (6 physB + 2) q`, if `κ (4 + d) r ≤ 1` the flagged
decoding of every record of level `2 k + 1` fails with probability at most
`(κ (4 + d) r) ^ (2 ^ k) / κ`, which tends to `0` doubly exponentially below the threshold. -/
theorem prob_fail_odd_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ)
    (hr1 : kκ (6 * recB σ : ℕ) (6 * recB σ ^ 2 : ℕ) *
      ((4 + (6 * recB σ ^ 2 : ℕ)) * ((6 * physB σ + 2) * q)) ≤ 1) (k : ℕ)
    (g : RIn σ (2 * k + 1) K) :
    ∑ Ψ with gFail K (real Ψ).1 (real Ψ).2 g, w Ψ ≤
      (kκ (6 * recB σ : ℕ) (6 * recB σ ^ 2 : ℕ) *
        ((4 + (6 * recB σ ^ 2 : ℕ)) * ((6 * physB σ + 2) * q))) ^ (2 ^ k) /
        kκ (6 * recB σ : ℕ) (6 * recB σ ^ 2 : ℕ) := by
  have h := RecLayout.prob_fail_odd_leD hw (layout_counts hw.rate_nonneg hq hq0)
    (layout_soundD K real hreal) (r := (6 * physB σ + 2) * q) (by exact_mod_cast hr1) k g
  exact h

open scoped Classical in
/-- **Failed records with disjoint regions are jointly rare** (the input of the next level). -/
theorem prob_all_fail_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) {ι : Type*} (T : Finset ι) (lev : ι → ℕ)
    (g : (i : ι) → RIn σ (lev i) K)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (gReg K (g i)) (gReg K (g j))) :
    ∑ Ψ with ∀ i ∈ T, gFail K (real Ψ).1 (real Ψ).2 (g i), w Ψ ≤
      ∏ i ∈ T, (kb (6 * recB σ) (6 * recB σ ^ 2) ((6 * physB σ + 2) * q) (lev i)).1 := by
  have h := RecLayout.prob_all_fail_leD hw (layout_counts hw.rate_nonneg hq hq0)
    (layout_soundD K real hreal) T lev g hdisj
  push_cast at h
  exact h

open scoped Classical in
/-- **The delivered Bell pair of the top factory is damaged as a whole rarely**: both blocks of
the Bell pair of level `k + 1` delivered by the top factory have their root marked (flagged:
both attempts rejected; damaged: the failures do not fit one target) with probability at most
`recB ^ 2 X ^ 2`, `X` the failure bound of a level-`k` record. A single failed record damages
at most one sub-block of each block. -/
theorem prob_root_le {k : ℕ}
    {real : Finset (FLoc σ (k + 1)) → (FLoc σ (k + 1) → V) × Adv σ (k + 1)}
    {w : Finset (FLoc σ (k + 1)) → ℝ} {p : FLoc σ (k + 1) → ℝ}
    (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) (b bb : Bool) :
    ∑ Ψ with Holds ((fac σ (k + 1) (real Ψ).1 (real Ψ).2).fE b)
        ((fac σ (k + 1) (real Ψ).1 (real Ψ).2).fD b) (root (k + 1), bb), w Ψ ≤
      (recB σ ^ 2 : ℕ) *
        (kb (6 * recB σ) (6 * recB σ ^ 2) ((6 * physB σ + 2) * q) k).1 ^ 2 := by
  set X := (kb (6 * recB σ) (6 * recB σ ^ 2) ((6 * physB σ + 2) * q) k).1
  let I := {pr : Rec σ k × Rec σ k // Disjoint (oreg pr.1) (oreg pr.2)}
  let E : I → Finset (FLoc σ (k + 1)) → Prop := fun i Ψ =>
    gFail (k + 1) (real Ψ).1 (real Ψ).2 (gown rfl i.val.1) ∧
      gFail (k + 1) (real Ψ).1 (real Ψ).2 (gown rfl i.val.2)
  classical
  have hstep := sum_filter_le_sum_of_exists hw.nonneg (fun Ψ => Holds
    ((fac σ (k + 1) (real Ψ).1 (real Ψ).2).fE b) ((fac σ (k + 1) (real Ψ).1 (real Ψ).2).fD b)
    (root (k + 1), bb)) E fun Ψ hΨ => by
    simp only [fac_succ, build_fE, build_fD] at hΨ
    obtain ⟨r₁, r₂, hd, h₁, h₂⟩ := exists_root_cause (real Ψ).1 (real Ψ).2 hΨ
    exact ⟨⟨(r₁, r₂), hd⟩, (gFail_own rfl _ _ r₁).2 h₁, (gFail_own rfl _ _ r₂).2 h₂⟩
  refine hstep.trans ?_
  have hX : ∀ i : I, ∑ Ψ with E i Ψ, w Ψ ≤ X ^ 2 := by
    intro i
    have h := prob_all_fail_le hw hq hq0 hreal (univ : Finset (Fin 2)) (fun _ => k)
      (fun t => gown rfl (if t = 0 then i.val.1 else i.val.2)) (fun s _ t _ hst => by
        fin_cases s <;> fin_cases t
        · exact absurd rfl hst
        · exact i.property
        · exact i.property.symm
        · exact absurd rfl hst)
    simpa [prod_const, X] using h
  have hX0 : 0 ≤ X := (kb_nonneg (by positivity) (by positivity)
    (mul_nonneg (by positivity) hq0) k).1
  calc ∑ i : I, ∑ Ψ with E i Ψ, w Ψ ≤ ∑ _i : I, X ^ 2 := sum_le_sum fun i _ => hX i
    _ = Fintype.card I * X ^ 2 := by rw [sum_const, card_univ, nsmul_eq_mul]
    _ ≤ (recB σ ^ 2 : ℕ) * X ^ 2 := by
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      have h1 : Fintype.card I ≤ Fintype.card (Rec σ k × Rec σ k) := Fintype.card_subtype_le _
      rw [Fintype.card_prod] at h1
      have h2 := Nat.mul_le_mul (card_rec_le (σ := σ) k) (card_rec_le (σ := σ) k)
      exact_mod_cast h1.trans (by rw [sq]; exact h2)

end Threshold

/-! ### A satisfiable instance -/

/-- The zero adversarial data. -/
def advZero : ∀ K, Adv σ K
  | 0 => ()
  | K + 1 => (fun _ => 0, fun _ => 0, fun _ => advZero K)

/-- The fault-free realization. -/
def realZero (K : ℕ) (_ : Finset (FLoc σ K)) : (FLoc σ K → V) × Adv σ K :=
  (0, advZero (σ := σ) K)

/-- **The hypotheses are satisfiable**: the fault-free realization (all location values zero)
places its faults at faulty locations, independent noise of rate `q ≤ 1` is local stochastic,
and there is an encoder schedule (one step, no `CNOT`). -/
theorem instance_holds (K : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ Ψ (l : FLoc σ K), (realZero (σ := σ) K Ψ).1 l ≠ 0 → l ∈ Ψ) ∧
    IsLocalStochastic (faultWeight fun _ : FLoc σ K => q) (fun _ => q) ∧
    Nonempty Sched :=
  ⟨fun _ _ h => absurd rfl h, isLocalStochastic_faultWeight (fun _ => hq0) (fun _ => hq1),
    ⟨⟨0, fun _ _ _ => none⟩⟩⟩

end Nested

end KnillConcat
