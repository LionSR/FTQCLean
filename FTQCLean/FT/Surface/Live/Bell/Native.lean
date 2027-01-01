/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Bell.Controller

/-!
# Physical occurrence ledger for a Bell terminal

One joint stamp covers both outputs of a CNOT. A product of local
matrices recovers the complete terminal instrument for every pair
of destructive words.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Bell

/-!
## Physical occurrences of the live terminal

For each coordinate there are three preparation or wait slots, two
layers each consisting of a two-wire CNOT and a separate idle, three
destructive-read or idle slots and one feedback slot. Either CNOT
takes a single joint label for both output Paulis. The ideal encoded
plus and zero resets are followed by the indicated preparation faults.
-/

section Locations

open Memory.Extraction (Stamp)

inductive Pulse
  | waitInput | plus | zero
  | waitFirst | create
  | consume | waitNext
  | readX | readZ | waitOutput
  | feedback
  deriving DecidableEq, Fintype

theorem pulse_count : Fintype.card Pulse = 11 := by decide

abbrev PairMark := F2 × F2

variable {I : Type}

def layer (u v w : I → PairMark) : Marks I :=
  ((fun q => (u q).1, fun q => (v q).1, fun q => (w q).1),
    (fun q => (u q).2, fun q => (v q).2, fun q => (w q).2))

def packet (f : I → Pulse → Stamp) : Draw I where
  prep := layer (fun q => (f q .waitInput).1) (fun q => (f q .plus).1)
    (fun q => (f q .zero).1)
  first := layer (fun q => (f q .waitFirst).1) (fun q => (f q .create).1)
    (fun q => (f q .create).2)
  next := layer (fun q => (f q .consume).1) (fun q => (f q .consume).2)
    (fun q => (f q .waitNext).1)
  readout := layer (fun q => (f q .readX).1) (fun q => (f q .readZ).1)
    (fun q => (f q .waitOutput).1)
  feedback := (fun q => (f q .feedback).1.1, fun q => (f q .feedback).1.2)

theorem packet_clear (f : I → Pulse → Stamp) (q : I) (h : ∀ t, f q t = 0) :
    (packet f).arrive.1 q = 0 ∧ (packet f).arrive.2 q = 0 ∧
      (packet f).release.1 q = 0 ∧ (packet f).release.2 q = 0 := by
  simp [Draw.arrive, Draw.release, Draw.total, packet, layer, carryNext, carryFirst,
    incoming, residual, consume, create, h]

end Locations

/-!
## The transversal CNOTs and destructive reads are local products

Both sides of a CNOT appear in one two-wire matrix. The other wire
is an idle in that layer. Reading X uses the single-qubit Hadamard
basis, reading Z uses the computational basis, and the surviving
output is untouched during that measurement.
-/

section Transversal

open ManyBody QuantumCircuit
open Memory.Extraction (Stamp onsite_h)

namespace Native

variable {I : Type} [Fintype I]

def bits (a b : F2) (t : Bool) := if t then b else a

theorem cnot (a b u v : F2) :
    Clifford.cnot false true (bits a b) (bits u v) =
      if a = u ∧ b = v + u then 1 else 0 := by
  have eq : bits a b = Function.update (bits u v) true (bits u v true + bits u v false) ↔
      a = u ∧ b = v + u := by
    constructor
    · intro h
      exact ⟨congrFun h false, congrFun h true⟩
    · rintro ⟨rfl, rfl⟩
      funext t
      cases t <;> rfl
  simp only [Clifford.cnot, Matrix.of_apply, eq]

theorem first (y x : Triple I) :
    perm create y x =
      ∏ i, (1 : Matrix F2 F2 ℂ) (y.1 i) (x.1 i) *
        Clifford.cnot false true (bits (y.2.1 i) (y.2.2 i)) (bits (x.2.1 i) (x.2.2 i)) := by
  simp only [prod_mul_distrib, Matrix.one_apply, cnot, Fintype.prod_boole,
    forall_and, ← funext_iff]
  simp only [perm, signed, create, Matrix.of_apply, Prod.ext_iff, Pi.add_def, Pi.zero_apply]
  split_ifs <;> simp_all [F2.sign]

theorem second (y x : Triple I) :
    perm consume y x =
      ∏ i, Clifford.cnot false true (bits (y.1 i) (y.2.1 i)) (bits (x.1 i) (x.2.1 i)) *
        (1 : Matrix F2 F2 ℂ) (y.2.2 i) (x.2.2 i) := by
  simp only [prod_mul_distrib, Matrix.one_apply, cnot, Fintype.prod_boole,
    forall_and, ← funext_iff]
  simp only [perm, signed, consume, Matrix.of_apply, Prod.ext_iff, Pi.add_def, Pi.zero_apply]
  split_ifs <;> simp_all [F2.sign]

theorem measure (r : Mask I) (b : I → F2) (x : Triple I) :
    read r b x =
      ∏ i, Qubit.hadamard (r.2 i) (x.1 i) *
        (1 : Matrix F2 F2 ℂ) (r.1 i) (x.2.1 i) *
        (1 : Matrix F2 F2 ℂ) (b i) (x.2.2 i) := by
  simp only [read, Matrix.of_apply, onsite_h, Matrix.piKronecker_apply,
    prod_mul_distrib, Matrix.one_apply, Fintype.prod_boole, ← funext_iff]
  split_ifs <;> simp_all

end Native

end Transversal

/-!
## Tensor factorization of the marks and feedback

A stamped Pauli uses Z before X here. Products preserve the phase
convention exactly. Feedback depends on the complete measured
record, but its quantum operations are single-wire Paulis.
-/

section TensorMarks

open ManyBody QuantumCircuit
open Memory.Extraction (Stamp onsite_h)

namespace Native

variable {I : Type} [Fintype I] [DecidableEq I]

noncomputable def atom (e : PairMark) : Matrix F2 F2 ℂ :=
  Matrix.of fun y x => (-1 : ℂ) ^ (e.2.val * x.val) * if y = x + e.1 then 1 else 0

theorem pauli (a : Mask I) (y x : I → F2) :
    pa a y x = ∏ i, atom (a.1 i, a.2 i) (y i) (x i) := by
  rw [pa_apply]
  simp only [atom, Matrix.of_apply, prod_mul_distrib, Toric.Extraction.prod_character]
  by_cases h : y = x + a.1
  · subst y
    simp
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have e : y i ≠ x i + a.1 i := hi
    rw [prod_eq_zero (mem_univ i) (by simp [e]), mul_zero]

theorem three (e : Marks I) (y x : Triple I) :
    faults e y x =
      pa (e.1.1, e.2.1) y.1 x.1 *
      pa (e.1.2.1, e.2.2.1) y.2.1 x.2.1 *
      pa (e.1.2.2, e.2.2.2) y.2.2 x.2.2 := by
  simp only [faults, signed, Matrix.of_apply, pairing, pa_apply, Prod.ext_iff,
    Prod.fst_add, Prod.snd_add, sign_add]
  split_ifs <;> simp_all

omit [DecidableEq I] in
theorem marked (u v w : I → PairMark) (y x : Triple I) :
    faults (layer u v w) y x = ∏ i,
      atom (u i) (y.1 i) (x.1 i) *
      atom (v i) (y.2.1 i) (x.2.1 i) *
      atom (w i) (y.2.2 i) (x.2.2 i) := by
  classical
  simp only [three, layer, pauli, prod_mul_distrib]

end Native

end TensorMarks

/-!
## Each terminal location and each live wire

The first two ancilla preparations are ideal encoded inputs followed
by one noisy mark per coordinate. Both CNOT layers have one idle
each. The measurement layer keeps the output alive. Feedback uses
only the surviving output. Its controls are classical and noiseless.
-/

section Slots

open ManyBody QuantumCircuit
open Memory.Extraction (Stamp onsite_h)

namespace Native

inductive Stage
  | load | create | consume | read | feedback
  deriving DecidableEq, Fintype

inductive Wire
  | data | plus | output
  deriving DecidableEq, Fintype

def owner : Stage → Wire → Option (Pulse × Bool)
  | .load, .data => some (.waitInput, false)
  | .load, .plus => some (.plus, false)
  | .load, .output => some (.zero, false)
  | .create, .data => some (.waitFirst, false)
  | .create, .plus => some (.create, false)
  | .create, .output => some (.create, true)
  | .consume, .data => some (.consume, false)
  | .consume, .plus => some (.consume, true)
  | .consume, .output => some (.waitNext, false)
  | .read, .data => some (.readX, false)
  | .read, .plus => some (.readZ, false)
  | .read, .output => some (.waitOutput, false)
  | .feedback, .output => some (.feedback, false)
  | .feedback, _ => none

theorem live : ∀ a w, (owner a w).isSome = true ↔
    (a ≠ .feedback ∨ w = .output) := by decide

theorem occurs : ∀ (p : Pulse) (b : Bool), (∃ a w, owner a w = some (p, b)) ↔
    (b = false ∨ p = .create ∨ p = .consume) := by decide

theorem unique {s t : Stage} {u v : Wire} {p : Pulse} {b : Bool}
    (h : owner s u = some (p, b)) (k : owner t v = some (p, b)) :
    s = t ∧ u = v := by
  have same : ∀ a x d y, (owner a x).isSome = true → owner a x = owner d y →
      a = d ∧ x = y := by decide
  exact same _ _ _ _ (by rw [h]; rfl) (h.trans k.symm)

theorem shared : ∀ a x d y, (owner a x).isSome = true →
    (owner a x).map Prod.fst = (owner d y).map Prod.fst → a = d := by decide

end Native

end Slots

/-!
## Wire matrices for the Bell terminal

These operators use the local gates of the project and the unique
address of each marked wire. They act on a triple of patch words,
then destroy the first two words and correct the third.
-/

section BasisLayers

open ManyBody QuantumCircuit
open Memory.Extraction (Stamp onsite_h)

namespace Native

variable {I : Type} [Fintype I] [DecidableEq I]

def atWire (f : I → Pulse → Stamp) (s : Stage) (w : Wire) (i : I) : PairMark :=
  match owner s w with
  | none => 0
  | some (p, b) => if b then (f i p).2 else (f i p).1

noncomputable def noise (f : I → Pulse → Stamp) (s : Stage) :
    Matrix (Triple I) (Triple I) ℂ :=
  Matrix.of fun y x => ∏ i,
    atom (atWire f s .data i) (y.1 i) (x.1 i) *
    atom (atWire f s .plus i) (y.2.1 i) (x.2.1 i) *
    atom (atWire f s .output i) (y.2.2 i) (x.2.2 i)

noncomputable def make (I : Type) [Fintype I] : Matrix (Triple I) (Triple I) ℂ :=
  Matrix.of fun y x => ∏ i, (1 : Matrix F2 F2 ℂ) (y.1 i) (x.1 i) *
    Clifford.cnot false true (bits (y.2.1 i) (y.2.2 i)) (bits (x.2.1 i) (x.2.2 i))

noncomputable def mix (I : Type) [Fintype I] : Matrix (Triple I) (Triple I) ℂ :=
  Matrix.of fun y x => ∏ i,
    Clifford.cnot false true (bits (y.1 i) (y.2.1 i)) (bits (x.1 i) (x.2.1 i)) *
    (1 : Matrix F2 F2 ℂ) (y.2.2 i) (x.2.2 i)

noncomputable def destroy (r : Mask I) : Matrix (I → F2) (Triple I) ℂ :=
  Matrix.of fun b x => ∏ i, Qubit.hadamard (r.2 i) (x.1 i) *
    (1 : Matrix F2 F2 ℂ) (r.1 i) (x.2.1 i) * (1 : Matrix F2 F2 ℂ) (b i) (x.2.2 i)

noncomputable def single (e : I → PairMark) : QubitOp I :=
  Matrix.of fun y x => ∏ i, atom (e i) (y i) (x i)

omit [DecidableEq I] in
theorem noise_eq (f : I → Pulse → Stamp) (s : Stage) :
    faults (layer (atWire f s .data) (atWire f s .plus) (atWire f s .output)) =
      noise f s := Matrix.ext fun y x => marked _ _ _ y x

theorem single_eq (e : I → PairMark) : pa (fun i => (e i).1, fun i => (e i).2) = single e :=
  Matrix.ext fun y x => pauli _ y x

end Native

end BasisLayers

/-!
## The local circuit evaluates the same terminal on every tape

Only loadPair supplies encoded states. The two CNOT matchings, all
physical noise, the destructive measurements and the single feedback
layer are products of the indicated local operators. No equality up
to phase, code-space premise or assumption on the draw is required.
-/

section Native

open ManyBody QuantumCircuit
open Memory.Extraction (Stamp onsite_h)

namespace Native

variable {m : ℕ} (f : Patches m → Pulse → Stamp)

noncomputable def run (c : Sheet m → Sheet m) (r : Sheet m) :=
  let e := c r + r
  let U := loadPair (pairKet m .plus) (pairKet m .zero)
  let V := noise f .read * (noise f .consume * (mix (Patches m) *
    (noise f .create * (make (Patches m) * noise f .load)))) * U
  single (atWire f .feedback .output) *
    (single (fun i => (e.1 i, e.2 i)) * (destroy r * V))

theorem run_eq (c : Sheet m → Sheet m) (r : Sheet m) :
    run f c r = (packet f).terminal c r := by
  have a : make (Patches m) = perm create := Matrix.ext fun y x => (first y x).symm
  have b : mix (Patches m) = perm consume := Matrix.ext fun y x => (second y x).symm
  have d : destroy r = read r := Matrix.ext fun y x => (measure r y x).symm
  unfold run
  simp only [← noise_eq, ← single_eq, a, b, d]
  rfl

theorem complete (c : Sheet m → Sheet m) : Kraus.IsTP (run f c) := by
  rw [show run f c = (packet f).terminal c from funext (run_eq f c)]
  exact Draw.terminal_tp _ _

end Native

end Native

end LatticeSurgery.Seam.Parallel.Bell
