/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KnillNestedFactory

/-!
# Knill's `C4/C6` scheme: a computation fed by the nested factories, and its threshold

`FTQCLean.FT.KnillNestedFactory` derives the layout and the threshold of the nested Bell-pair
factories of Knill's scheme (Knill, Nature 434, 39 (2005); Gottesman, Section 16.1, titled only;
book lines L8921, L13867, L15313), and `FTQCLean.FT.KnillComputation` runs a Clifford computation
on level-`n` blocks through ideal Bell pairs with Pauli errors. This file assembles the two: a
**top-level computation** whose every Bell pair is delivered by a nested factory of level `n`,
with one layout for all the records of the scheme (top-level and inside every factory) and one
threshold theorem.

## The circuit model

* A **schedule** (`KnillConcat.Top.Sch`) on `k` slots and `T` steps: at every step one transversal
  `CNOT` (or none) between two slots, then every slot either is **teleported** (Knill error
  correction through the Bell pair of its step, possibly twisted by a logical Clifford gate) or
  is **measured and re-prepared** (`kd t b = true`): its block is read out transversally in the
  `Z` basis and replaced by the second block of the Bell pair of its step, whose first block is
  read out in the `Z` basis as well (a fresh block in a known logical state).
* Every step and slot has its own **nested factory** of level `n`
  (`KnillConcat.Nested.fac`), with its own locations (`KnillConcat.Top.TL`: the factory
  locations, the readout or Bell-measurement location of every record at every qubit and the
  `CNOT` location of every step at every qubit).
* **Records** (`KnillConcat.Top.TRc`): the main record of a step and slot (the Bell record, or
  the readout of the incoming block) and the readout of the first block of its Bell pair. The
  record fault (`KnillConcat.Top.recU`) is that of `FTQCLean.FT.KnillComputation`: the output
  frames of the previous step (the second blocks of the previous Bell pairs) through the `CNOT`
  layer, the `CNOT` faults, the first Bell block and the measurement faults. Every record is
  decoded by Knill's flagged decoder with the flags of the deliveries feeding it.

## Main results

* `KnillConcat.Top.cov_recU`: every record fault is covered by its flagged and damaged nodes.
* `KnillConcat.Top.rec_caused`: every mark of a record has a cause (a faulty location, a failed
  gadget or a Bell pair with two failed gadgets of a feeding factory, or a faulty location of its
  window) inside its region, the causes of marks at separated nodes being disjoint.
* `KnillConcat.Top.layout`, `KnillConcat.Top.layout_soundD` (**the layout of the whole scheme is
  derived**): the top-level records and all the records of all levels of all the factories form a
  `KnillConcat.RecLayout` satisfying `KnillConcat.RecLayout.SoundD`.
* `KnillConcat.Top.layout_counts`: the counts of the factories, `c = 6 recB`, `d = 6 recB ^ 2`,
  `r = (6 physB + 2) q`, hold for the whole scheme.
* `KnillConcat.Top.prob_rec_fail_le`, `KnillConcat.Top.prob_fail_le`,
  `KnillConcat.Top.prob_fail_odd_le` (**the threshold of Knill's scheme for a computation fed by
  the nested factories**): under local stochastic noise of rate at most `q` per location, some
  physical record of the computation fails with probability at most `2 T k X_n`, `X_n` the
  failure bound of a level-`n` record of the layout; at `n = 2 K + 1`, at most
  `2 T k (κ (4 + d) r) ^ (2 ^ K) / κ` when `κ (4 + d) r ≤ 1`.
* `KnillConcat.Top.physB_eq`, `KnillConcat.Top.threshold_e2` (**an explicit threshold**):
  `physB = 104 (e + 1) + 157`; for three-step encoders (`e = 2`) the threshold condition
  `κ (4 + d) r ≤ 1` holds for every `q ≤ 10 ^ (-42)`. The constant is crude (uniform counts
  `c = 912`, `d = 138624`); Knill's numerical thresholds are far higher.
* `KnillConcat.Top.instance_holds`: the hypotheses are satisfiable.

The correctness of the decoded values on the complementary event, with adaptive Clifford gates,
mid-circuit measurements and magic-state injection, is in `FTQCLean.FT.KnillUniversal`.

## Restrictions

* The restrictions of the nested factories (`FTQCLean.FT.KnillNestedFactory`): adversarial
  logical errors of failed records, the encoders' logical gates not modelled (in particular the
  twisted Bell pairs of gate teleportation are produced by the same circuit as untwisted ones,
  with the same frames), software Pauli corrections, no idle locations, two attempts.
* One transversal `CNOT` per step (any Clifford circuit is a sequence of steps); the `CNOT`
  pattern and the kinds of the steps are fixed in advance, only the logical Clifford gates may be
  chosen adaptively (`FTQCLean.FT.KnillUniversal`).
* A slot that is teleported at step `0` starts from an error-free block in its reference state;
  a physical program prepares every slot at step `0`.
* The readout record of the first block is a physical record only at the steps where the slot
  is measured (`KnillConcat.Top.Phys`); the success event asks only the physical records to
  decode correctly, and the union bound runs over all `2 T k` records.
-/

open Finset KnillHTower PauliFrame

namespace KnillConcat

namespace Top

open Nested

/-! ### The schedule, the records and the locations -/

/-- **A schedule of a top-level computation** on `k` slots and `T` steps: the transversal `CNOT`
of every step (control and target slots, or none), and the kind of every slot at every step
(`false`: teleported, `true`: measured and re-prepared). -/
structure Sch (T k : ℕ) where
  /-- The transversal `CNOT` of each step. -/
  cn : Fin T → Option (Fin k × Fin k)
  /-- The kind of each slot at each step: `true` when it is measured and re-prepared. -/
  kd : Fin T → Fin k → Bool

/-- **The records of the computation**: the main record of a step and slot (`false`: the Bell
record of a teleportation, or the readout of the measured block) and the readout of the first
block of its Bell pair (`true`). -/
abbrev TRc (T k : ℕ) : Type := Fin T × Fin k × Bool

/-- The factories of the computation: one per step and slot. -/
abbrev FI (T k : ℕ) : Type := Fin T × Fin k

/-- **The physical locations of the computation**: the measurement of a record at a qubit, and
the `CNOT` of a step at a qubit. -/
abbrev TP (n T k : ℕ) : Type := (TRc T k × Pos n) ⊕ (Fin T × Pos n)

/-- **The locations of the whole scheme**: those of the factories, and the physical locations of
the computation. -/
abbrev TL (σ : Sched) (n T k : ℕ) : Type := (FI T k × FLoc σ n) ⊕ TP n T k

instance instFintypeTL (σ : Sched) (n T k : ℕ) : Fintype (TL σ n T k) :=
  inferInstanceAs (Fintype ((FI T k × FLoc σ n) ⊕ TP n T k))

instance instDecidableEqTL (σ : Sched) (n T k : ℕ) : DecidableEq (TL σ n T k) :=
  @instDecidableEqSum _ _ (inferInstanceAs (DecidableEq (FI T k × FLoc σ n)))
    (inferInstanceAs (DecidableEq (TP n T k)))

variable {σ : Sched} {n T k : ℕ}

/-- The locations of a factory, inside the scheme. -/
def tin (i : FI T k) : FLoc σ n ↪ TL σ n T k :=
  ⟨fun l => Sum.inl (i, l), fun _ _ h => congrArg Prod.snd (Sum.inl.inj h)⟩

/-- The physical locations of the computation, inside the scheme. -/
def tph : TP n T k ↪ TL σ n T k := ⟨fun l => Sum.inr l, fun _ _ h => Sum.inr.inj h⟩

theorem tph_ne_tin {p : TP n T k} {i : FI T k} {l : FLoc σ n} : tph p ≠ tin i l := fun h => by
  change (Sum.inr p : (FI T k × FLoc σ n) ⊕ TP n T k) = Sum.inl (i, l) at h
  exact Sum.inr_ne_inl h

theorem tin_eq_tin {i i' : FI T k} {l l' : FLoc σ n} (h : tin (σ := σ) i l = tin i' l') :
    i = i' :=
  congrArg Prod.fst (Sum.inl.inj h)

/-- The location values of a factory. -/
def εF (ε : TL σ n T k → V) (i : FI T k) : FLoc σ n → V := fun l => ε (tin i l)

/-- The location values of the physical locations of the computation. -/
def εP (ε : TL σ n T k → V) : TP n T k → V := fun l => ε (tph l)

/-- **The deliveries of the factories** on the location values `ε` and the adversarial data. -/
noncomputable def dl (ε : TL σ n T k → V) (adv : FI T k → Adv σ n) (i : FI T k) : Del n :=
  fac σ n (εF ε i) (adv i)

/-! ### The record faults -/

section Records

variable (P : Sch T k) (εp : TP n T k → V) (S : FI T k → Del n)

/-- The step before step `t` (at step `0`, step `0` itself; never used there). -/
def prevStep (t : Fin T) : Fin T := ⟨t - 1, by omega⟩

/-- **The output frames of the step before `t`**: the second blocks of the Bell pairs of the
previous step (zero at step `0`). -/
def prevT (t : Fin T) : Fin k → Symp (Pos n) F2 := fun b =>
  if (t : ℕ) = 0 then 0 else (S (prevStep t, b)).dB

/-- The frame of the measurement faults of a record. -/
def mfr (r : TRc T k) : Symp (Pos n) F2 := fr0 fun x => εp (.inl (r, x))

/-- The frames of the faults of the `CNOT` of a step on its control and its target. -/
def cfr (t : Fin T) : Symp (Pos n) F2 × Symp (Pos n) F2 :=
  (fr0 fun x => εp (.inr (t, x)), fr1 fun x => εp (.inr (t, x)))

/-- The errors entering slot `b` at step `t`: the previous output frames through the `CNOT`
layer, and the `CNOT` faults. -/
def preT (t : Fin T) (b : Fin k) : Symp (Pos n) F2 :=
  layer (P.cn t) (prevT S t) b + inj (P.cn t) (cfr εp t) b

/-- **The record fault of a record**: for a teleportation, the incoming errors, the first Bell
block and the Bell-measurement faults; for a measured slot, the `X` part of the incoming errors
and of the readout faults; for the readout of the first Bell block, the `X` part of its errors
and of the readout faults. -/
def recU : TRc T k → Symp (Pos n) F2
  | (t, b, false) => if P.kd t b then px (preT P εp S t b + mfr εp (t, b, false))
      else preT P εp S t b + (S (t, b)).dA + mfr εp (t, b, false)
  | (t, b, true) => px ((S (t, b)).dA + mfr εp (t, b, true))

/-- **The feeding factories of a record** and the block of each that enters it: the own Bell
pair (first block) unless the slot is measured, and the factories of the previous step whose
output frames reach the slot through the `CNOT` layer (second blocks); for the readout of the
first Bell block, its own factory. -/
def feed : TRc T k → Finset (FI T k × Bool)
  | (t, b, false) => (if P.kd t b then ∅ else {((t, b), false)}) ∪
      (if (t : ℕ) = 0 then ∅ else (nb (P.cn t) b).image fun b' => ((prevStep t, b'), true))
  | (t, b, true) => {((t, b), false)}

/-- The qubits of the faulty physical locations of a record: its measurement and, for a main
record, the `CNOT` of its step. -/
def wfault (r : TRc T k) : Finset (Pos n) :=
  univ.filter fun x => εp (.inl (r, x)) ≠ 0 ∨ (r.2.2 = false ∧ εp (.inr (r.1, x)) ≠ 0)

/-- **The flagged nodes of a record**: those of the blocks of its feeding factories. -/
def recE (r : TRc T k) : Finset (Node n) :=
  (feed P r).biUnion fun f => (S f.1).fE f.2

/-- **The damaged nodes of a record**: those of its feeding factories, and the qubits of its
faulty physical locations. -/
def recD (r : TRc T k) : Finset (Node n) :=
  (feed P r).biUnion (fun f => (S f.1).fD f.2) ∪ (wfault εp r).image (leaf n)

/-- **Knill's flagged decoding of a record.** -/
noncomputable def decR (r : TRc T k) : Option (Symp (KA n) F2) :=
  decF knillCorr n (recE P S r) (recU P εp S r)

theorem mem_feed_false {t : Fin T} {b : Fin k} {f : FI T k × Bool}
    (hf : f ∈ feed P (t, b, false)) :
    (P.kd t b = false ∧ f = ((t, b), false)) ∨
      ((t : ℕ) ≠ 0 ∧ ∃ b' ∈ nb (P.cn t) b, f = ((prevStep t, b'), true)) := by
  simp only [feed, mem_union] at hf
  rcases hf with hf | hf
  · split_ifs at hf with h
    · exact absurd hf (notMem_empty _)
    · exact Or.inl ⟨by simpa using h, mem_singleton.1 hf⟩
  · split_ifs at hf with h
    · exact absurd hf (notMem_empty _)
    · obtain ⟨b', hb', rfl⟩ := mem_image.1 hf
      exact Or.inr ⟨h, b', hb', rfl⟩

theorem card_feed_le (r : TRc T k) : #(feed P r) ≤ 3 := by
  obtain ⟨t, b, _ | _⟩ := r
  · refine (card_union_le _ _).trans ?_
    have h1 : #(if P.kd t b then (∅ : Finset (FI T k × Bool)) else {((t, b), false)}) ≤ 1 := by
      split_ifs <;> simp
    have h2 : #(if (t : ℕ) = 0 then (∅ : Finset (FI T k × Bool)) else
        (nb (P.cn t) b).image fun b' => ((prevStep t, b'), true)) ≤ 2 := by
      split_ifs
      · simp
      · exact card_image_le.trans (card_nb_le _ _)
    change #(if P.kd t b then (∅ : Finset (FI T k × Bool)) else {((t, b), false)}) +
      #(if (t : ℕ) = 0 then (∅ : Finset (FI T k × Bool)) else
        (nb (P.cn t) b).image fun b' => ((prevStep t, b'), true)) ≤ 3
    omega
  · simp [feed]

/-- **The blocks feeding a record come from distinct factories**: a factory feeds a record with
one block only. -/
theorem feed_unique {r : TRc T k} {f f' : FI T k × Bool} (hf : f ∈ feed P r)
    (hf' : f' ∈ feed P r) (h : f.1 = f'.1) : f = f' := by
  obtain ⟨t, b, _ | _⟩ := r
  · rcases mem_feed_false P hf with ⟨-, rfl⟩ | ⟨h0, b₁, -, rfl⟩ <;>
      rcases mem_feed_false P hf' with ⟨-, rfl⟩ | ⟨h0', b₂, -, rfl⟩
    · rfl
    · have := congrArg (fun i : FI T k => (i.1 : ℕ)) h
      simp only [prevStep] at this
      omega
    · have := congrArg (fun i : FI T k => (i.1 : ℕ)) h
      simp only [prevStep] at this
      omega
    · simp only [Prod.mk.injEq] at h
      rw [h.2]
  · simp only [feed, mem_singleton] at hf hf'
    rw [hf, hf']

end Records

/-! ### The record faults are covered -/

section Cover

variable (P : Sch T k) (εp : TP n T k → V) (S : FI T k → Del n)

theorem cov_of_feed {r : TRc T k} (hS : ∀ i, (S i).Covered) {f : FI T k × Bool}
    (hf : f ∈ feed P r) : Cov n (recE P S r ∪ recD P εp S r) ((S f.1).fr f.2) :=
  Cov.mono (union_subset_union (subset_biUnion_of_mem _ hf)
    (subset_union_left.trans' (subset_biUnion_of_mem _ hf))) (hS f.1 f.2)

theorem cov_of_wfault {r : TRc T k} {u : Symp (Pos n) F2}
    (h : ∀ x ∈ Symp.support u, x ∈ wfault εp r) :
    Cov n (recE P S r ∪ recD P εp S r) u :=
  cov_of_support fun x hx => mem_union_right _ (mem_union_right _ (mem_image_of_mem _ (h x hx)))

theorem cov_mfr (r : TRc T k) : Cov n (recE P S r ∪ recD P εp S r) (mfr εp r) :=
  cov_of_wfault P εp S fun _ hx => mem_filter.2 ⟨mem_univ _,
    Or.inl (ne_zero_of_mem_support_fr0 (f := fun y => εp (.inl (r, y))) hx)⟩

theorem cov_cfr {t : Fin T} {b : Fin k} :
    Cov n (recE P S (t, b, false) ∪ recD P εp S (t, b, false)) (cfr εp t).1 ∧
      Cov n (recE P S (t, b, false) ∪ recD P εp S (t, b, false)) (cfr εp t).2 :=
  ⟨cov_of_wfault P εp S fun _ hx => mem_filter.2 ⟨mem_univ _,
      Or.inr ⟨rfl, ne_zero_of_mem_support_fr0 (f := fun y => εp (.inr (t, y))) hx⟩⟩,
    cov_of_wfault P εp S fun _ hx => mem_filter.2 ⟨mem_univ _,
      Or.inr ⟨rfl, ne_zero_of_mem_support_fr1 (f := fun y => εp (.inr (t, y))) hx⟩⟩⟩

theorem cov_preT (hS : ∀ i, (S i).Covered) (t : Fin T) (b : Fin k) :
    Cov n (recE P S (t, b, false) ∪ recD P εp S (t, b, false)) (preT P εp S t b) := by
  have hc := cov_cfr P εp S (t := t) (b := b)
  refine cov_add' (cov_layer _ b fun b' hb' => ?_) (cov_inj _ hc.1 hc.2 b)
  unfold prevT
  split_ifs with h0
  · exact cov_zero _ _
  · refine cov_of_feed P εp S hS (f := ((prevStep t, b'), true)) ?_
    simp only [feed, h0, ↓reduceIte]
    exact mem_union_right _ (mem_image_of_mem _ hb')

/-- **The record fault of every record is covered** by its flagged and damaged nodes, when the
deliveries of the factories are covered. -/
theorem cov_recU (hS : ∀ i, (S i).Covered) (r : TRc T k) :
    Cov n (recE P S r ∪ recD P εp S r) (recU P εp S r) := by
  obtain ⟨t, b, _ | _⟩ := r
  · have hp := cov_preT P εp S hS t b
    have hm := cov_mfr P εp S (t, b, false)
    change Cov n _ (if P.kd t b then px (preT P εp S t b + mfr εp (t, b, false))
      else preT P εp S t b + (S (t, b)).dA + mfr εp (t, b, false))
    split_ifs with hk
    · exact cov_px (cov_add' hp hm)
    · have hA := cov_of_feed P εp S hS (r := (t, b, false)) (f := ((t, b), false)) (by
        simp only [feed, hk]
        exact mem_union_left _ (mem_singleton_self _))
      exact cov_add' (cov_add' hp hA) hm
  · have hA := cov_of_feed P εp S hS (r := (t, b, true)) (f := ((t, b), false)) (by simp [feed])
    exact cov_px (cov_add' hA (cov_mfr P εp S (t, b, true)))

end Cover

/-! ### The gadgets of the scheme and their static data -/

/-- **The gadgets of level `j` of the scheme**: the records of the computation (of level `n`) and
the gadgets of level `j` of the factories. -/
def TG (σ : Sched) (n T k : ℕ) (j : ℕ) : Type :=
  ({_u : Unit // n = j} × TRc T k) ⊕ (FI T k × RIn σ j n)

instance instFintypeTG (j : ℕ) : Fintype (TG σ n T k j) :=
  inferInstanceAs (Fintype (({_u : Unit // n = j} × TRc T k) ⊕ (FI T k × RIn σ j n)))

instance instDecidableEqTG (j : ℕ) : DecidableEq (TG σ n T k j) :=
  inferInstanceAs (DecidableEq (({_u : Unit // n = j} × TRc T k) ⊕ (FI T k × RIn σ j n)))

/-- The gadgets of a factory, inside the scheme. -/
def tup {j : ℕ} (i : FI T k) : RIn σ j n ↪ TG σ n T k j :=
  ⟨fun g => Sum.inr (i, g), fun _ _ h => congrArg Prod.snd (Sum.inr.inj h)⟩

/-- A record of the computation, as a gadget of level `n`. -/
def town (r : TRc T k) : TG σ n T k n := Sum.inl (⟨(), rfl⟩, r)

/-- The qubit of a physical location of the computation. -/
def tpPos : TP n T k → Pos n := Sum.elim Prod.snd Prod.snd

open scoped Classical in
/-- **The physical window of a record**: its measurement and, for a main record, the `CNOT` of
its step, at every qubit. -/
noncomputable def twin (r : TRc T k) : Finset (TP n T k) :=
  univ.filter fun l => Sum.elim (fun p => p.1 = r) (fun p => r.2.2 = false ∧ p.1 = r.1) l

theorem mem_twin {r : TRc T k} {p : TP n T k} :
    p ∈ twin r ↔ Sum.elim (fun q => q.1 = r) (fun q => r.2.2 = false ∧ q.1 = r.1) p := by
  classical
  simp [twin]

variable (P : Sch T k)

/-- **The region of a record**: its window and all the locations of its feeding factories. -/
noncomputable def treg (r : TRc T k) : Finset (TL σ n T k) :=
  (twin r).map tph ∪ (feed P r).biUnion fun f => univ.map (tin f.1)

/-- The local gadgets of a node of the block of a record: the sources of its feeding
factories. -/
noncomputable def tloc (r : TRc T k) (β : Node n) : Finset (TG σ n T k (nlev n β)) :=
  (feed P r).biUnion fun f => (srcLoc n f.2 β).map (tup f.1)

/-- The Bell pairs of a node of the block of a record. -/
noncomputable def tbell (r : TRc T k) (β : Node n) :
    Finset (Finset (TG σ n T k (nlev n β - 1)) × Finset (TG σ n T k (nlev n β - 1))) :=
  (feed P r).biUnion fun f => (srcBell n f.2 β).map (mapPairE (tup f.1))

open scoped Classical in
/-- The physical locations of a node of the block of a record: the sources of its feeding
factories and, at a qubit, its window at the qubit. -/
noncomputable def tphys (r : TRc T k) (β : Node n) : Finset (TL σ n T k) :=
  (feed P r).biUnion (fun f => (srcPhys n f.2 β).map (tin f.1)) ∪
    ((twin r).filter fun l => leaf n (tpPos l) = β).map tph

/-- **The region of a gadget.** -/
noncomputable def gRg {j : ℕ} : TG σ n T k j → Finset (TL σ n T k)
  | .inl (_, r) => treg P r
  | .inr (i, g) => (gReg n g).map (tin i)

/-- **The local gadgets of a node of the block of a gadget.** -/
noncomputable def gLc {j : ℕ} : TG σ n T k j → (β : Node j) → Finset (TG σ n T k (nlev j β))
  | .inl (⟨_, h⟩, r), β => by subst h; exact tloc P r β
  | .inr (i, g), β => (gLoc n g β).map (tup i)

/-- **The Bell pairs of a node of the block of a gadget.** -/
noncomputable def gBl {j : ℕ} : TG σ n T k j → (β : Node j) →
    Finset (Finset (TG σ n T k (nlev j β - 1)) × Finset (TG σ n T k (nlev j β - 1)))
  | .inl (⟨_, h⟩, r), β => by subst h; exact tbell P r β
  | .inr (i, g), β => (gBell n g β).map (mapPairE (tup i))

/-- **The physical locations of a node of the block of a gadget.** -/
noncomputable def gPh {j : ℕ} : TG σ n T k j → Node j → Finset (TL σ n T k)
  | .inl (⟨_, h⟩, r), β => by subst h; exact tphys P r β
  | .inr (i, g), β => (gPhys n g β).map (tin i)

/-- **The flagged nodes of the block of a gadget** on the location values `ε`. -/
noncomputable def gEt {j : ℕ} (ε : TL σ n T k → V) (adv : FI T k → Adv σ n) :
    TG σ n T k j → Finset (Node j)
  | .inl (⟨_, h⟩, r) => by subst h; exact recE P (dl ε adv) r
  | .inr (i, g) => gE n (εF ε i) (adv i) g

/-- **The damaged nodes of the block of a gadget.** -/
noncomputable def gDt {j : ℕ} (ε : TL σ n T k → V) (adv : FI T k → Adv σ n) :
    TG σ n T k j → Finset (Node j)
  | .inl (⟨_, h⟩, r) => by subst h; exact recD P (εP ε) (dl ε adv) r
  | .inr (i, g) => gD n (εF ε i) (adv i) g

/-- **The record fault of a gadget.** -/
noncomputable def gUt {j : ℕ} (ε : TL σ n T k → V) (adv : FI T k → Adv σ n) :
    TG σ n T k j → Symp (Pos j) F2
  | .inl (⟨_, h⟩, r) => by subst h; exact recU P (εP ε) (dl ε adv) r
  | .inr (i, g) => gU n (εF ε i) (adv i) g

/-- **The layout of the whole scheme**: the records of the computation and all the records of all
the factories, with their regions, local gadgets, Bell pairs and physical locations derived from
the circuit, and their flags, damaged nodes and record faults on the fault path `Ψ` given by the
realization `real` (location values and adversarial data). -/
noncomputable def layout
    (real : Finset (TL σ n T k) → (TL σ n T k → V) × (FI T k → Adv σ n)) :
    RecLayout (TL σ n T k) (TG σ n T k) where
  reg g _ := gRg P g
  loc g β := gLc P g β
  bell g β := gBl P g β
  phys g β := gPh P g β
  E g Ψ := gEt P (real Ψ).1 (real Ψ).2 g
  D g Ψ := gDt P (real Ψ).1 (real Ψ).2 g
  u g Ψ := gUt P (real Ψ).1 (real Ψ).2 g

variable {P} {real : Finset (TL σ n T k) → (TL σ n T k → V) × (FI T k → Adv σ n)}

theorem fail_tup {j : ℕ} (i : FI T k) (g : RIn σ j n) (Ψ : Finset (TL σ n T k)) :
    (layout P real).Fail (tup i g) Ψ ↔ gFail n (εF (real Ψ).1 i) ((real Ψ).2 i) g := Iff.rfl

theorem wrong_tup {j : ℕ} (i : FI T k) (g : RIn σ j n) (Ψ : Finset (TL σ n T k)) :
    (layout P real).Wrong (tup i g) Ψ ↔ gWrong n (εF (real Ψ).1 i) ((real Ψ).2 i) g := Iff.rfl

theorem greg_tup {j : ℕ} (i : FI T k) (g : RIn σ j n) :
    (layout P real).greg (tup i g) = (gReg n g).map (tin i) := rfl

/-- **The failure of a record of the computation** in the layout is the failure of its flagged
decoding. -/
theorem fail_town (r : TRc T k) (Ψ : Finset (TL σ n T k)) :
    (layout P real).Fail (town r) Ψ ↔
      decR P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) r ≠ some 0 := Iff.rfl

/-! ### Causes in the factories lift to the scheme -/

/-- **A cause inside a factory is a cause in the scheme**, for a gadget whose sources contain
those of the cause. -/
theorem causeIn_of_causeS {Ψ : Finset (TL σ n T k)} (hreal : ∀ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ)
    {j : ℕ} {i : FI T k} {lo : (β : Node j) → Finset (RIn σ (nlev j β) n)}
    {be : (β : Node j) →
      Finset (Finset (RIn σ (nlev j β - 1) n) × Finset (RIn σ (nlev j β - 1) n))}
    {ph : Node j → Finset (FLoc σ n)} {μ : Mark j} {Q : Finset (FLoc σ n)}
    (h : CauseS (εF (real Ψ).1 i) ((real Ψ).2 i) lo be ph μ Q) (g : TG σ n T k j)
    (hlo : (lo μ.1).map (tup i) ⊆ (layout P real).loc g μ.1)
    (hbe : (be μ.1).map (mapPairE (tup i)) ⊆ (layout P real).bell g μ.1)
    (hph : (ph μ.1).map (tin i) ⊆ (layout P real).phys g μ.1) :
    (layout P real).CauseIn g Ψ μ (Q.map (tin i)) := by
  rcases h with ⟨h0, l, hl, hε, hlQ⟩ | ⟨h0, ⟨hr, h, hh, hf, hQ'⟩ | ⟨SS, hSS, ⟨h1, hh1, hf1, hQ1⟩,
    h2, hh2, hf2, hQ2⟩⟩
  · exact Or.inl ⟨h0, tin i l, hph (mem_map_of_mem _ hl), hreal _ hε, mem_map_of_mem _ hlQ⟩
  · refine Or.inr ⟨h0, Or.inl ⟨hr, tup i h, hlo (mem_map_of_mem _ hh), ?_,
      map_subset_map.2 hQ'⟩⟩
    cases hb : μ.2 <;> simp only [hb] at hf ⊢ <;> exact hf
  · exact Or.inr ⟨h0, Or.inr ⟨mapPairE (tup i) SS, hbe (mem_map_of_mem _ hSS),
      ⟨tup i h1, mem_map_of_mem _ hh1, hf1, map_subset_map.2 hQ1⟩,
      tup i h2, mem_map_of_mem _ hh2, hf2, map_subset_map.2 hQ2⟩⟩

/-! ### The marks of a record have causes -/

section RecCause

theorem disjoint_map_tin {i i' : FI T k} (h : i ≠ i') (s s' : Finset (FLoc σ n)) :
    Disjoint (s.map (tin (T := T) i)) (s'.map (tin i')) :=
  disjoint_left.2 fun l hl hl' => by
    obtain ⟨l₁, -, rfl⟩ := mem_map.1 hl
    obtain ⟨l₂, -, e⟩ := mem_map.1 hl'
    exact h (tin_eq_tin e).symm

theorem map_tin_subset_treg {r : TRc T k} {f : FI T k × Bool} (hf : f ∈ feed P r)
    (s : Finset (FLoc σ n)) : s.map (tin f.1) ⊆ treg P r :=
  (map_subset_map.2 (subset_univ s)).trans
    (subset_union_right.trans' (subset_biUnion_of_mem (fun f => univ.map (tin f.1)) hf))

theorem tph_mem_treg {r : TRc T k} {p : TP n T k} (hp : p ∈ twin r) :
    tph (σ := σ) p ∈ treg P r :=
  mem_union_left _ (mem_map_of_mem _ hp)

variable (P)

theorem loc_town (r : TRc T k) (β : Node n) :
    (layout P real).loc (town r) β = tloc P r β := rfl

theorem bell_town (r : TRc T k) (β : Node n) :
    (layout P real).bell (town r) β = tbell P r β := rfl

theorem phys_town (r : TRc T k) (β : Node n) :
    (layout P real).phys (town r) β = tphys P r β := rfl

theorem greg_town (r : TRc T k) : (layout P real).greg (town r) = treg P r := rfl

theorem E_town (r : TRc T k) (Ψ : Finset (TL σ n T k)) :
    (layout P real).E (town r) Ψ = recE P (dl (real Ψ).1 (real Ψ).2) r := rfl

theorem D_town (r : TRc T k) (Ψ : Finset (TL σ n T k)) :
    (layout P real).D (town r) Ψ = recD P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) r := rfl

/-- **The marks of every record have causes**, from those of its feeding factories and its
window, in regions inside its region that are disjoint at separated nodes. -/
theorem rec_caused {Ψ : Finset (TL σ n T k)} (hreal : ∀ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ)
    (r : TRc T k) :
    ∃ κ : Mark n → Finset (TL σ n T k),
      (∀ μ, Holds ((layout P real).E (town r) Ψ) ((layout P real).D (town r) Ψ) μ →
        (layout P real).CauseIn (town r) Ψ μ (κ μ) ∧ κ μ ⊆ treg P r) ∧
      ∀ μ μ', Holds ((layout P real).E (town r) Ψ) ((layout P real).D (town r) Ψ) μ →
        Holds ((layout P real).E (town r) Ψ) ((layout P real).D (town r) Ψ) μ' →
        Sep n μ.1 μ'.1 → Disjoint (κ μ) (κ μ') := by
  classical
  rw [E_town, D_town]
  set ε := (real Ψ).1
  set adv := (real Ψ).2
  choose κs hκs hdis using fun (i : FI T k) (b' : Bool) => del_caused n (εF ε i) (adv i) b'
  set F := feed P r
  have hfeed : ∀ μ : Mark n, Holds (recE P (dl ε adv) r) (recD P (εP ε) (dl ε adv) r) μ →
      (∃ f ∈ F, Holds ((dl ε adv f.1).fE f.2) ((dl ε adv f.1).fD f.2) μ) ∨
        ∃ p ∈ twin r, εP ε p ≠ 0 ∧ leaf n (tpPos p) = μ.1 := by
    intro μ hμ
    have hD : μ.1 ∈ recD P (εP ε) (dl ε adv) r →
        (∃ f ∈ F, μ.1 ∈ (dl ε adv f.1).fD f.2) ∨
          ∃ p ∈ twin r, εP ε p ≠ 0 ∧ leaf n (tpPos p) = μ.1 := by
      intro h
      rcases mem_union.1 h with h | h
      · obtain ⟨f, hf, h⟩ := mem_biUnion.1 h
        exact Or.inl ⟨f, hf, h⟩
      · obtain ⟨x, hx, e⟩ := mem_image.1 h
        rcases (mem_filter.1 hx).2 with hx | ⟨h0, hx⟩
        · exact Or.inr ⟨.inl (r, x), mem_twin.2 rfl, hx, e⟩
        · exact Or.inr ⟨.inr (r.1, x), mem_twin.2 ⟨h0, rfl⟩, hx, e⟩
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
  refine ⟨fun μ => if h : ∃ f ∈ F, Holds ((dl ε adv f.1).fE f.2) ((dl ε adv f.1).fD f.2) μ
      then (κs h.choose.1 h.choose.2 μ).map (tin h.choose.1)
      else if h' : ∃ p ∈ twin r, εP ε p ≠ 0 ∧ leaf n (tpPos p) = μ.1 then {tph h'.choose}
      else ∅, fun μ hμ => ?_, fun μ μ' hμ hμ' hsep => ?_⟩
  · beta_reduce
    by_cases h : ∃ f ∈ F, Holds ((dl ε adv f.1).fE f.2) ((dl ε adv f.1).fD f.2) μ
    · rw [dite_eq_left h]
      obtain ⟨hf, hh⟩ := h.choose_spec
      refine ⟨causeIn_of_causeS hreal (hκs h.choose.1 h.choose.2 μ hh).1 (town r) ?_ ?_ ?_,
        map_tin_subset_treg hf _⟩
      · rw [loc_town]
        exact subset_biUnion_of_mem (fun g => (srcLoc n g.2 μ.1).map (tup g.1)) hf
      · rw [bell_town]
        exact subset_biUnion_of_mem (fun g => (srcBell n g.2 μ.1).map (mapPairE (tup g.1))) hf
      · rw [phys_town]
        exact (subset_biUnion_of_mem (fun g => (srcPhys n g.2 μ.1).map (tin g.1)) hf).trans
          subset_union_left
    · rw [dite_eq_right h]
      have h' := (hfeed μ hμ).resolve_left h
      rw [dite_eq_left h']
      obtain ⟨hp, hε, he⟩ := h'.choose_spec
      refine ⟨Or.inl ⟨by rw [← he]; exact nlev_leaf n _, tph h'.choose, ?_, hreal _ hε,
        mem_singleton_self _⟩, singleton_subset_iff.2 (tph_mem_treg hp)⟩
      rw [phys_town]
      exact mem_union_right _ (mem_map_of_mem _ (mem_filter.2 ⟨hp, he⟩))
  · beta_reduce
    by_cases h₁ : ∃ f ∈ F, Holds ((dl ε adv f.1).fE f.2) ((dl ε adv f.1).fD f.2) μ <;>
      by_cases h₂ : ∃ f ∈ F, Holds ((dl ε adv f.1).fE f.2) ((dl ε adv f.1).fD f.2) μ'
    · rw [dite_eq_left h₁, dite_eq_left h₂]
      by_cases e : h₁.choose.1 = h₂.choose.1
      · have e' := feed_unique P h₁.choose_spec.1 h₂.choose_spec.1 e
        have hh₂ := h₂.choose_spec.2
        rw [← e'] at hh₂ ⊢
        exact (disjoint_map _).2 (hdis h₁.choose.1 h₁.choose.2 μ μ' h₁.choose_spec.2 hh₂ hsep)
      · exact disjoint_map_tin e _ _
    · rw [dite_eq_left h₁, dite_eq_right h₂]
      split_ifs
      · exact disjoint_left.2 fun l hl hl' => by
          obtain ⟨l₁, -, rfl⟩ := mem_map.1 hl
          exact tph_ne_tin (mem_singleton.1 hl').symm
      · exact disjoint_empty_right _
    · rw [dite_eq_right h₁, dite_eq_left h₂]
      split_ifs
      · exact disjoint_left.2 fun l hl hl' => by
          obtain ⟨l₁, -, rfl⟩ := mem_map.1 hl'
          exact tph_ne_tin (mem_singleton.1 hl).symm
      · exact disjoint_empty_left _
    · rw [dite_eq_right h₁, dite_eq_right h₂]
      have g₁ := (hfeed μ hμ).resolve_left h₁
      have g₂ := (hfeed μ' hμ').resolve_left h₂
      rw [dite_eq_left g₁, dite_eq_left g₂]
      refine disjoint_singleton.2 fun e => ?_
      have e' := tph.injective e
      have heq : μ.1 = μ'.1 := g₁.choose_spec.2.2.symm.trans
        ((congrArg (fun p => leaf n (tpPos p)) e').trans g₂.choose_spec.2.2)
      rw [heq] at hsep
      exact hsep.1 (nodeLe_refl n _)

end RecCause

/-! ### The layout of the scheme is sound -/

section Sound

variable (P)

/-- **The layout of the whole scheme satisfies the dynamic layout conditions**
(`KnillConcat.RecLayout.SoundD`), for every realization whose faults sit at faulty locations. -/
theorem layout_soundD (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) :
    (layout P real).SoundD where
  cov m g Ψ := by
    rcases g with ⟨⟨⟨⟩, h⟩, r⟩ | ⟨i, g⟩
    · subst h
      exact cov_recU P _ _ (fun i => fac_covered σ n _ _) r
    · exact ((good n m g).2.2.2 _ _).1
  phys_sub m g β := by
    rcases g with ⟨⟨⟨⟩, h⟩, r⟩ | ⟨i, g⟩
    · subst h
      change tphys P r β ⊆ treg P r
      intro l hl
      rcases mem_union.1 hl with hl | hl
      · obtain ⟨f, hf, hl⟩ := mem_biUnion.1 hl
        exact map_tin_subset_treg hf _ hl
      · obtain ⟨p, hp, rfl⟩ := mem_map.1 hl
        exact tph_mem_treg (mem_filter.1 hp).1
    · exact map_subset_map.2 ((good n m g).1 β)
  loc_sub m g β h hh := by
    rcases g with ⟨⟨⟨⟩, e⟩, r⟩ | ⟨i, g⟩
    · subst e
      change h ∈ tloc P r β at hh
      obtain ⟨f, hf, hh⟩ := mem_biUnion.1 hh
      obtain ⟨h', -, rfl⟩ := mem_map.1 hh
      exact map_tin_subset_treg hf _
    · change h ∈ (gLoc n g β).map (tup i) at hh
      obtain ⟨h', hh', rfl⟩ := mem_map.1 hh
      exact map_subset_map.2 ((good n m g).2.1 β h' hh')
  bell_sub m g β SS hSS := by
    rcases g with ⟨⟨⟨⟩, e⟩, r⟩ | ⟨i, g⟩
    · subst e
      change SS ∈ tbell P r β at hSS
      obtain ⟨f, hf, hSS⟩ := mem_biUnion.1 hSS
      obtain ⟨SS', hSS', rfl⟩ := mem_map.1 hSS
      refine ⟨fun h hh => ?_, fun h hh => ?_, fun h hh h' hh' => ?_⟩
      · obtain ⟨g, -, rfl⟩ := mem_map.1 hh
        exact map_tin_subset_treg hf _
      · obtain ⟨g, -, rfl⟩ := mem_map.1 hh
        exact map_tin_subset_treg hf _
      · obtain ⟨g, hg, rfl⟩ := mem_map.1 hh
        obtain ⟨g', hg', rfl⟩ := mem_map.1 hh'
        exact (disjoint_map _).2 (srcBell_disjoint n f.2 β SS' hSS' g hg g' hg')
    · change SS ∈ (gBell n g β).map (mapPairE (tup i)) at hSS
      obtain ⟨SS', hSS', rfl⟩ := mem_map.1 hSS
      obtain ⟨a1, a2, a3⟩ := (good n m g).2.2.1 β SS' hSS'
      refine ⟨fun h hh => ?_, fun h hh => ?_, fun h hh h' hh' => ?_⟩
      · obtain ⟨g', hg', rfl⟩ := mem_map.1 hh
        exact map_subset_map.2 (a1 g' hg')
      · obtain ⟨g', hg', rfl⟩ := mem_map.1 hh
        exact map_subset_map.2 (a2 g' hg')
      · obtain ⟨g', hg', rfl⟩ := mem_map.1 hh
        obtain ⟨g'', hg'', rfl⟩ := mem_map.1 hh'
        exact (disjoint_map _).2 (a3 g' hg' g'' hg'')
  cause m g Ψ := by
    rcases g with ⟨⟨⟨⟩, h⟩, r⟩ | ⟨i, g⟩
    · subst h
      obtain ⟨κ, hκ, hd⟩ := rec_caused P (hreal Ψ) r
      exact ⟨κ, fun μ hμ => (hκ μ hμ).1, hd⟩
    · obtain ⟨κ, hκ, hd⟩ := ((good n m g).2.2.2 (εF (real Ψ).1 i) ((real Ψ).2 i)).2
      exact ⟨fun μ => (κ μ).map (tin i), fun μ hμ =>
        causeIn_of_causeS (hreal Ψ) (hκ μ hμ).1 (tup i g) subset_rfl subset_rfl subset_rfl,
        fun μ μ' h h' hs => (disjoint_map _).2 (hd μ μ' h h' hs)⟩

end Sound

/-! ### The counts -/

section Counts

variable (P)

/-- **The local gadgets of a node of a record**, from a bound `B` on the local sources of the
node in one feeding factory: at most `3 B`. -/
theorem card_tloc_le_of (r : TRc T k) (β : Node n) {B : ℕ}
    (hsrc : ∀ b, #(srcLoc (σ := σ) n b β) ≤ B) : #(tloc (σ := σ) P r β) ≤ 3 * B := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ B fun f _ => ?_).trans ?_)
  · rw [card_map]
    exact hsrc f.2
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_feed_le P r)

theorem card_tloc_le (r : TRc T k) (β : Node n) : #(tloc (σ := σ) P r β) ≤ 3 * recB σ :=
  card_tloc_le_of P r β fun b => card_srcLoc_le n b β

theorem card_tbell_le (r : TRc T k) (β : Node n) : #(tbell (σ := σ) P r β) ≤ 3 * recB σ ^ 2 := by
  refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (recB σ ^ 2) fun f _ => ?_).trans ?_)
  · rw [card_map]
    exact card_srcBell_le n f.2 β
  · rw [smul_eq_mul]
    exact Nat.mul_le_mul_right _ (card_feed_le P r)

theorem card_twin_leaf_le (r : TRc T k) (β : Node n) :
    #((twin r).filter fun l : TP n T k => leaf n (tpPos l) = β) ≤ 2 := by
  classical
  have hinj : Set.InjOn (fun l : TP n T k => l.isLeft)
      ((twin r).filter fun l => leaf n (tpPos l) = β) := by
    intro l hl l' hl' e
    simp only [coe_filter, Set.mem_ofPred_eq] at hl hl'
    have hx : tpPos l = tpPos l' := leaf_injective n (hl.2.trans hl'.2.symm)
    rcases l with ⟨r₁, x⟩ | ⟨c, x⟩ <;> rcases l' with ⟨r₂, x'⟩ | ⟨c', x'⟩ <;>
      simp only [Sum.isLeft_inl, Sum.isLeft_inr, reduceCtorEq] at e
    · have h1 := mem_twin.1 hl.1
      have h2 := mem_twin.1 hl'.1
      simp only [Sum.elim_inl] at h1 h2
      simp only [tpPos, Sum.elim_inl] at hx
      rw [h1, h2, hx]
    · have h1 := mem_twin.1 hl.1
      have h2 := mem_twin.1 hl'.1
      simp only [Sum.elim_inr] at h1 h2
      simp only [tpPos, Sum.elim_inr] at hx
      rw [h1.2, h2.2, hx]
  have := card_le_card_of_injOn (fun l : TP n T k => l.isLeft) (t := (univ : Finset Bool))
    (fun _ _ => mem_coe.2 (mem_univ _)) hinj
  simpa using this

theorem card_tphys_le (r : TRc T k) (β : Node n) (hβ : nlev n β = 0) :
    #(tphys (σ := σ) P r β) ≤ 3 * physB σ + 2 := by
  refine (card_union_le _ _).trans (Nat.add_le_add ?_ ?_)
  · refine card_biUnion_le.trans ((sum_le_card_nsmul _ _ (physB σ) fun f _ => ?_).trans ?_)
    · rw [card_map]
      exact card_srcPhys_le n f.2 β hβ
    · rw [smul_eq_mul]
      exact Nat.mul_le_mul_right _ (card_feed_le P r)
  · rw [card_map]
    exact card_twin_leaf_le r β

/-- **The Bell pairs of the layout of the scheme have singleton halves**: one record of a
feeding factory in each half (the pairs of own records of `KnillConcat.Nested.srcBell`). -/
theorem layout_half_singleton {m : ℕ} (g : TG σ n T k m) (β : Node m)
    {SS : Finset (TG σ n T k (nlev m β - 1)) × Finset (TG σ n T k (nlev m β - 1))}
    (hSS : SS ∈ (layout P real).bell g β) : #SS.1 = 1 ∧ #SS.2 = 1 := by
  rcases g with ⟨⟨⟨⟩, e⟩, r⟩ | ⟨i, g⟩
  · subst e
    change SS ∈ tbell P r β at hSS
    obtain ⟨f, -, hSS⟩ := mem_biUnion.1 hSS
    obtain ⟨SS', hSS', rfl⟩ := mem_map.1 hSS
    obtain ⟨h1, h2⟩ := half_srcBell n f.2 β SS' hSS'
    exact ⟨(card_map _).trans h1, (card_map _).trans h2⟩
  · change SS ∈ (gBell n g β).map (mapPairE (tup i)) at hSS
    obtain ⟨SS', hSS', rfl⟩ := mem_map.1 hSS
    obtain ⟨h1, h2⟩ := half_gBell n m g β SS' hSS'
    exact ⟨(card_map _).trans h1, (card_map _).trans h2⟩

/-- **The counts of the layout of the scheme** are those of the factories: at most `6 recB`
local gadgets and `6 recB ^ 2` Bell pairs (with singleton halves) per node, and at most
`6 physB + 2` physical locations per qubit, at rate at most `q` each. -/
theorem layout_counts {p : TL σ n T k → ℝ} {q : ℝ} (hp0 : ∀ l, 0 ≤ p l) (hq : ∀ l, p l ≤ q)
    (hq0 : 0 ≤ q) :
    (layout P real).Counts p (6 * recB σ) (6 * recB σ ^ 2) ((6 * physB σ + 2) * q) where
  rate_nonneg := hp0
  r_nonneg := mul_nonneg (by positivity) hq0
  loc_le m g β := by
    rcases g with ⟨⟨⟨⟩, h⟩, r⟩ | ⟨i, g⟩
    · subst h
      change #(tloc P r β) ≤ _
      exact (card_tloc_le P r β).trans (by omega)
    · change #((gLoc n g β).map (tup i)) ≤ _
      rw [card_map]
      exact card_gLoc_le n m g β
  bell_le m g β := by
    rcases g with ⟨⟨⟨⟩, h⟩, r⟩ | ⟨i, g⟩
    · subst h
      change #(tbell P r β) ≤ _
      exact (card_tbell_le P r β).trans (by omega)
    · change #((gBell n g β).map (mapPairE (tup i))) ≤ _
      rw [card_map]
      exact card_gBell_le n m g β
  half_le m g β SS hSS := by
    have h := layout_half_singleton P g β hSS
    have h1 : 1 ≤ RecLayout.hsz (6 * recB σ) (nlev m β - 1) := by
      unfold RecLayout.hsz
      split_ifs <;> omega
    exact ⟨by rw [h.1]; exact h1, by rw [h.2]; exact h1⟩
  phys_le m g β hβ := by
    have hc : #((layout P real).phys g β) ≤ 6 * physB σ + 2 := by
      rcases g with ⟨⟨⟨⟩, h⟩, r⟩ | ⟨i, g⟩
      · subst h
        exact (card_tphys_le P r β hβ).trans (by omega)
      · change #((gPhys n g β).map (tin i)) ≤ _
        rw [card_map]
        exact card_gPhys_le n m g β hβ
    refine (sum_le_card_nsmul _ _ q fun l _ => hq l).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) hq0

end Counts

/-! ### The threshold of the scheme -/

section Threshold

variable {w : Finset (TL σ n T k) → ℝ} {p : TL σ n T k → ℝ} {q : ℝ}

/-- **The physical records** of a schedule: the main records, and the readouts of the first Bell
blocks at the steps where the slot is measured. -/
def Phys (P : Sch T k) (r : TRc T k) : Prop := r.2.2 = false ∨ P.kd r.1 r.2.1 = true

/-- **A successful run**: every physical record decodes correctly. -/
def Success (P : Sch T k) (ε : TL σ n T k → V) (adv : FI T k → Adv σ n) : Prop :=
  ∀ r, Phys P r → decR P (εP ε) (dl ε adv) r = some 0

variable (P)

open scoped Classical in
/-- **Every gadget of the scheme fails rarely**: under local stochastic noise of rate at most `q`
per location, the flagged decoding of a level-`j` gadget (a record of the computation, `j = n`,
or a record of a factory) fails with probability at most `(kb c d r j).1` (wrong at most
`(kb c d r j).2`), `c = 6 recB`, `d = 6 recB ^ 2`, `r = (6 physB + 2) q`. -/
theorem prob_gadget_fail_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) {j : ℕ} (g : TG σ n T k j) :
    ∑ Ψ with (layout P real).Fail g Ψ, w Ψ ≤
        (kb (6 * recB σ) (6 * recB σ ^ 2) ((6 * physB σ + 2) * q) j).1 ∧
      ∑ Ψ with (layout P real).Wrong g Ψ, w Ψ ≤
        (kb (6 * recB σ) (6 * recB σ ^ 2) ((6 * physB σ + 2) * q) j).2 := by
  have h := RecLayout.prob_fail_leD hw (layout_counts P hw.rate_nonneg hq hq0)
    (layout_soundD P hreal) g
  push_cast at h
  exact h

open scoped Classical in
/-- **Every record of the computation fails rarely**: its flagged decoding fails with
probability at most `X_n = (kb c d r n).1`. -/
theorem prob_rec_fail_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) (r : TRc T k) :
    ∑ Ψ with decR P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) r ≠ some 0, w Ψ ≤
      (kb (6 * recB σ) (6 * recB σ ^ 2) ((6 * physB σ + 2) * q) n).1 := by
  have h := (prob_gadget_fail_le P hw hq hq0 hreal (town r)).1
  simp only [fail_town] at h
  convert h using 0

open scoped Classical in
/-- **A run fails rarely if every record does**: if the flagged decoding of every record fails
with probability at most `X`, a run of `T` steps on `k` slots fails (some physical record does
not decode correctly) with probability at most `2 T k X`. -/
theorem prob_fail_le_of {X : ℝ} (hw : IsLocalStochastic w p)
    (hrec : ∀ r : TRc T k,
      ∑ Ψ with decR P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) r ≠ some 0, w Ψ ≤ X) :
    ∑ Ψ with ¬ Success P (real Ψ).1 (real Ψ).2, w Ψ ≤ 2 * T * k * X := by
  have hstep := sum_filter_le_sum_of_exists hw.nonneg (fun Ψ => ¬ Success P (real Ψ).1 (real Ψ).2)
    (fun (r : TRc T k) Ψ => decR P (εP (real Ψ).1) (dl (real Ψ).1 (real Ψ).2) r ≠ some 0)
    fun Ψ hΨ => by
      simp only [Success, not_forall] at hΨ
      obtain ⟨r, -, hr⟩ := hΨ
      exact ⟨r, hr⟩
  refine hstep.trans ((sum_le_sum fun r _ => hrec r).trans (le_of_eq ?_))
  rw [sum_const, card_univ, nsmul_eq_mul]
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_bool]
  push_cast
  ring

open scoped Classical in
/-- **The threshold theorem of Knill's scheme for a computation fed by the nested factories.**
Under local stochastic noise of rate at most `q` per location (of the factories and of the
computation), a run of `T` steps on `k` slots of level-`n` blocks fails (some physical record
does not decode correctly) with probability at most `2 T k X_n`, `X_n = (kb c d r n).1`. -/
theorem prob_fail_le (hw : IsLocalStochastic w p) (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q)
    (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ) :
    ∑ Ψ with ¬ Success P (real Ψ).1 (real Ψ).2, w Ψ ≤
      2 * T * k * (kb (6 * recB σ) (6 * recB σ ^ 2) ((6 * physB σ + 2) * q) n).1 :=
  prob_fail_le_of P hw (prob_rec_fail_le P hw hq hq0 hreal)

open scoped Classical in
/-- **The threshold of Knill's scheme at odd levels.** With `c = 6 recB`, `d = 6 recB ^ 2`,
`κ = kκ c d` and `r = (6 physB + 2) q`, if `κ (4 + d) r ≤ 1` a run of `T` steps on `k` slots of
level-`(2 K + 1)` blocks fails with probability at most `2 T k (κ (4 + d) r) ^ (2 ^ K) / κ`,
which tends to `0` doubly exponentially in `K` below the threshold. -/
theorem prob_fail_odd_le (K : ℕ) (hn : n = 2 * K + 1) (hw : IsLocalStochastic w p)
    (hq : ∀ l, p l ≤ q) (hq0 : 0 ≤ q) (hreal : ∀ Ψ l, (real Ψ).1 l ≠ 0 → l ∈ Ψ)
    (hr1 : kκ (6 * recB σ : ℕ) (6 * recB σ ^ 2 : ℕ) *
      ((4 + (6 * recB σ ^ 2 : ℕ)) * ((6 * physB σ + 2) * q)) ≤ 1) :
    ∑ Ψ with ¬ Success P (real Ψ).1 (real Ψ).2, w Ψ ≤
      2 * T * k * ((kκ (6 * recB σ : ℕ) (6 * recB σ ^ 2 : ℕ) *
        ((4 + (6 * recB σ ^ 2 : ℕ)) * ((6 * physB σ + 2) * q))) ^ (2 ^ K) /
        kκ (6 * recB σ : ℕ) (6 * recB σ ^ 2 : ℕ)) := by
  subst hn
  refine (prob_fail_le P hw hq hq0 hreal).trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  have h := (kb_odd_le (Nat.cast_nonneg (6 * recB σ)) (Nat.cast_nonneg (6 * recB σ ^ 2))
    (mul_nonneg (by positivity) hq0) hr1 K).1
  push_cast at h ⊢
  exact h

end Threshold

/-! ### Explicit constants -/

section Constants

/-- The `CNOT` slots of a factory as a sum type. -/
def csEquiv (M : Type) (n : ℕ) :
    CS M n ≃ (Fin 2 × Fin 4 × Fin n) ⊕ ((Fin 2 × M) ⊕ ((Fin 2 × M) ⊕ M)) where
  toFun
    | .enc a X s => .inl (a, X, s)
    | .chkA a j => .inr (.inl (a, j))
    | .chkB a j => .inr (.inr (.inl (a, j)))
    | .fin j => .inr (.inr (.inr j))
  invFun
    | .inl (a, X, s) => .enc a X s
    | .inr (.inl (a, j)) => .chkA a j
    | .inr (.inr (.inl (a, j))) => .chkB a j
    | .inr (.inr (.inr j)) => .fin j
  left_inv x := by cases x <;> rfl
  right_inv x := by rcases x with ⟨a, X, s⟩ | ⟨a, j⟩ | ⟨a, j⟩ | j <;> rfl

/-- **The number of physical sources of a qubit**: `physB = 104 (e + 1) + 157` (the locations of a
factory of level `1`, plus one). -/
theorem physB_eq (σ : Sched) : physB σ = 104 * (σ.e + 1) + 157 := by
  have hF : Fintype.card (FLoc σ 1) = Fintype.card ((TRec σ 0 × FLoc σ 0) ⊕ PL σ 0) :=
    Fintype.card_congr (Equiv.refl _)
  have h0 : Fintype.card (FLoc σ 0) = 2 := Fintype.card_bool
  have hP : Fintype.card (Pos 0) = 1 := Fintype.card_unique
  have hL : Fintype.card (Lev 0) = 4 := card_lev_zero
  have hT : Fintype.card (TRec σ 0) = 4 * (8 * (σ.e + 1) + 10) := by
    rw [Fintype.card_congr (trEquiv _ _)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, hL]
    ring
  have hC : Fintype.card (CS (Lev 0) (σ.e + 1)) = 8 * (σ.e + 1) + 20 := by
    rw [Fintype.card_congr (csEquiv _ _)]
    simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, hL]
    ring
  unfold physB
  rw [hF]
  simp only [Fintype.card_sum, Fintype.card_prod, h0, hP, hT, hC, card_rec, Km]
  ring

/-- **An explicit threshold for three-step encoders** (`e = 2`): the threshold condition of
`KnillConcat.Top.prob_fail_odd_le` holds for every rate `q ≤ 10 ^ (-42)`. The constant is
crude: it comes from the uniform counts of the layout (`c = 912` local gadgets and
`d = 138624` Bell pairs per node, `2816` physical locations per qubit). -/
theorem threshold_e2 (σ : Sched) (he : σ.e = 2) {q : ℝ} (hq : q ≤ 1 / 10 ^ 42) :
    kκ (6 * recB σ : ℕ) (6 * recB σ ^ 2 : ℕ) *
      ((4 + (6 * recB σ ^ 2 : ℕ)) * ((6 * physB σ + 2) * q)) ≤ 1 := by
  rw [physB_eq, recB, he]
  norm_num [kκ, kμ]
  nlinarith

end Constants

/-! ### A satisfiable instance -/

/-- The fault-free realization of the scheme. -/
def realZero (σ : Sched) (n T k : ℕ) (_ : Finset (TL σ n T k)) :
    (TL σ n T k → V) × (FI T k → Adv σ n) :=
  (0, fun _ => advZero (σ := σ) n)

/-- **The hypotheses are satisfiable**: the fault-free realization places its faults at faulty
locations, independent noise of rate `q ≤ 1` is local stochastic, and there are schedules. -/
theorem instance_holds (σ : Sched) (n T k : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ Ψ (l : TL σ n T k), (realZero σ n T k Ψ).1 l ≠ 0 → l ∈ Ψ) ∧
    IsLocalStochastic (faultWeight fun _ : TL σ n T k => q) (fun _ => q) ∧
    Nonempty (Sch T k) :=
  ⟨fun _ _ h => absurd rfl h, isLocalStochastic_faultWeight (fun _ => hq0) (fun _ => hq1),
    ⟨⟨fun _ => none, fun _ _ => true⟩⟩⟩

end Top

end KnillConcat
