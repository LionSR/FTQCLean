/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Circuit.QuantumRecordInstrument
import FTQCLean.FT.ExRec.Hilbert.Memory.ClassicalMemory

/-!
# The operator families of the extended rectangles as Kraus families

The library describes a completely positive map by a finite family of Kraus operators,
`KrausFamily α β`, and an instrument with a classical record by such a family with a function on
its indices (`FTQCLean.RecordedKraus`). The Hilbert-space towers of extended rectangles are
written with `HilbertStrip.KFam X`, the square case, and with the memory-controlled instruments
`HilbertStrip.CKFam X M`. This file identifies the two descriptions, and gives a circuit with a
noiseless classical memory its meaning as one Kraus family with a record.

## Main definitions

* `HilbertStrip.KFam.toKraus`, `HilbertStrip.KFam.ofKraus`: a family as a `KrausFamily X X` and
  back; the two are inverse to each other by definition.
* `KrausFamily.IsProj`: a projective instrument between two spaces.
* `HilbertStrip.CKFam.kraus`: the Kraus family of a memory-controlled instrument at a value of
  the memory; the memory after it is a record of the family.
* `HilbertStrip.CMCircuit.kraus`, `HilbertStrip.CMCircuit.finalMem`: the Kraus family of a circuit
  with a noiseless classical memory, and the final memory as its record.

## Main results

* `HilbertStrip.KFam.app_eq_map`, `HilbertStrip.KFam.isTP_iff`, `HilbertStrip.KFam.isProj_iff`:
  the maps, trace preservation and projectivity agree.
* `HilbertStrip.CKFam.step_eq_outcome`: the step of a memory-controlled instrument on
  classical-quantum states is the sum of the recorded outcomes of its families.
* `HilbertStrip.CMCircuit.idealState_eq_outcome`, `HilbertStrip.CMCircuit.ideal_eq_outcome`: the
  final state and the outcome distribution of the ideal circuit are those of its Kraus family.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3.
-/

open Finset Matrix FTQCLean.RecordedKraus

namespace KrausFamily

variable {α β : Type}

/-- **A projective instrument**: a trace-preserving family of nonzero Kraus operators whose
initial projections `K a† K a` are orthogonal to each other (a projective measurement followed,
for every outcome, by a partial isometry). -/
structure IsProj [Fintype α] [DecidableEq α] [Fintype β] (K : KrausFamily α β) : Prop where
  tp : K.IsTP
  ne : ∀ a, K.op a ≠ 0
  orth : ∀ a b, a ≠ b → (K.op a)ᴴ * K.op a * ((K.op b)ᴴ * K.op b) = 0

end KrausFamily

namespace HilbertStrip

/-! ### Families of square operators -/

namespace KFam

variable {X Y : Type}

/-- The Kraus family of a family of square operators. -/
def toKraus (F : KFam X) : KrausFamily X X :=
  ⟨F.idx, F.op⟩

/-- A Kraus family from a space to itself as a family of square operators. -/
def ofKraus (K : KrausFamily X X) : KFam X :=
  ⟨K.Index, K.op⟩

@[simp]
theorem ofKraus_toKraus (F : KFam X) : ofKraus F.toKraus = F := rfl

@[simp]
theorem toKraus_ofKraus (K : KrausFamily X X) : (ofKraus K).toKraus = K := rfl

@[simp]
theorem toKraus_op (F : KFam X) (k : F.idx) : F.toKraus.op k = F.op k := rfl

/-- **The two descriptions define the same map.** -/
theorem app_eq_map [Fintype X] (F : KFam X) (ρ : Matrix X X ℂ) : F.app ρ = F.toKraus.map ρ := rfl

/-- **Trace preservation agrees.** -/
theorem isTP_iff [Fintype X] [DecidableEq X] (F : KFam X) : F.IsTP ↔ F.toKraus.IsTP := Iff.rfl

/-- **Projectivity agrees.** -/
theorem isProj_iff [Fintype X] [DecidableEq X] (F : KFam X) : F.IsProj ↔ F.toKraus.IsProj :=
  ⟨fun h => ⟨h.tp, h.ne, h.orth⟩, fun h => ⟨h.tp, h.ne, h.orth⟩⟩

theorem toKraus_one [DecidableEq X] : (one : KFam X).toKraus = KrausFamily.single 1 := rfl

theorem toKraus_unitFam (U : Matrix X X ℂ) : (unitFam U).toKraus = KrausFamily.single U := rfl

/-- **The composition of two families composes their maps.** -/
theorem map_toKraus_comp [Fintype X] (F G : KFam X) (ρ : Matrix X X ℂ) :
    (F.comp G).toKraus.map ρ = F.toKraus.map (G.toKraus.map ρ) :=
  app_comp F G ρ

end KFam

/-! ### Memory-controlled instruments -/

namespace CKFam

variable {X M : Type}

/-- **The Kraus family of a memory-controlled instrument** when the memory is `m`. The memory
after it, `F.nxt m`, is a record of the family. -/
def kraus (F : CKFam X M) (m : M) : KrausFamily X X :=
  (F.fam m).toKraus

theorem kraus_one [DecidableEq X] (m : M) : (one : CKFam X M).kraus m = KrausFamily.single 1 :=
  rfl

/-- **The composition is the feed-forward of Kraus families**: the second instrument is chosen by
the memory after the first. -/
theorem kraus_comp [Fintype X] (G F : CKFam X M) (m : M) :
    (G.comp F).kraus m = onOutcome (F.kraus m) (F.nxt m) G.kraus :=
  rfl

theorem isTP_iff [Fintype X] [DecidableEq X] (F : CKFam X M) :
    F.IsTP ↔ ∀ m, (F.kraus m).IsTP :=
  Iff.rfl

/-- **The step on classical-quantum states**: the branch of the memory `m'` is the sum over the
memories `m` of the outcome `m'` of the family at `m`. -/
theorem step_eq_outcome [Fintype X] [Fintype M] [DecidableEq M] (F : CKFam X M)
    (ρ : M → Matrix X X ℂ) (m' : M) :
    F.step ρ m' = ∑ m, outcome (F.kraus m) (F.nxt m) (ρ m) m' :=
  Finset.sum_congr rfl fun _ _ => (Finset.sum_filter _ _).symm

/-- The step on a state with the memory `m`. -/
theorem step_single [Fintype X] [Fintype M] [DecidableEq M] (F : CKFam X M) (m : M)
    (ρ : Matrix X X ℂ) (m' : M) :
    F.step (Pi.single m ρ) m' = outcome (F.kraus m) (F.nxt m) ρ m' := by
  rw [step_eq_outcome, Finset.sum_eq_single m (fun b _ hb => ?_) fun h => absurd (mem_univ _) h,
    Pi.single_eq_same]
  rw [Pi.single_eq_of_ne hb]
  exact Finset.sum_eq_zero fun k _ => by simp [branch]

end CKFam

/-! ### Circuits with a noiseless classical memory -/

namespace CMCircuit

variable {n : ℕ} {L M Out : Type} [Fintype L] [DecidableEq L] (C : CMCircuit n L M Out)

/-- **The ideal circuit as one memory-controlled instrument**: its locations in time order. -/
def total : CKFam L M :=
  CKFam.chain C.idealN 0 (n + 2)

/-- **The Kraus family of the ideal circuit**: an operator for every sequence of outcomes, the
product of the Kraus operators of the locations chosen by the memory, started from the initial
memory. -/
def kraus : KrausFamily L L :=
  C.total.kraus C.m0

/-- **The final memory** for a sequence of outcomes: the record of the family `kraus`. -/
def finalMem : C.kraus.Index → M :=
  C.total.nxt C.m0

theorem isTP_gateK (j : Fin (n + 2)) (m : M) : (C.gateK j m).toKraus.IsTP :=
  (C.gate_proj j m).tp

theorem isProj_gateK (j : Fin (n + 2)) (m : M) : (C.gateK j m).toKraus.IsProj :=
  (KFam.isProj_iff _).1 (C.gate_proj j m)

theorem isTP_idealN (t : ℕ) : (C.idealN t).IsTP := by
  unfold idealN
  split_ifs with h
  · exact fun m => (C.gate_proj ⟨t, h⟩ m).tp
  · exact CKFam.isTP_one

/-- **The Kraus family of a circuit is trace preserving.** -/
theorem isTP_kraus : C.kraus.IsTP :=
  CKFam.isTP_chain C.isTP_idealN 0 (n + 2) C.m0

variable [Fintype M] [DecidableEq M]

/-- **The final classical-quantum state of the ideal circuit is the recorded output of its Kraus
family**, the record being the final memory. -/
theorem idealState_eq_outcome (m : M) :
    C.idealState (n + 2) m = outcome C.kraus C.finalMem C.inState m :=
  CKFam.step_single C.total C.m0 C.inState m

/-- **The outcome distribution of the ideal circuit is that of its Kraus family** with the final
memory as record, followed by the computational-basis readout. -/
theorem ideal_eq_outcome [DecidableEq Out] (o : Out) :
    C.ideal o = ∑ m, ∑ x with C.read m x = o,
      (outcome C.kraus C.finalMem C.inState m x x).re := by
  simp only [ideal, idealState_eq_outcome]

/-- The final state of the register, whatever the memory is. -/
theorem map_kraus : C.kraus.map C.inState = ∑ m, C.idealState (n + 2) m := by
  simp only [idealState_eq_outcome]
  exact (sum_outcome C.kraus C.finalMem C.inState).symm

end CMCircuit

end HilbertStrip
