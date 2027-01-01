/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.KrausBridge
import FTQCLean.FT.Generic.Kit.Base

/-!
# The Kraus family of a program

The locations of an alphabet (`HilbertMB.Kit.Alphabet`) are Kraus families, and a program over it
(`HilbertMB.Kit.Prog`), started from a value of its classical memory, is one Kraus family on its
systems whose record is the final memory. The circuit of the program has the same family.

## Main definitions

* `HilbertMB.Kit.Alphabet.kraus`: the Kraus family of a letter with a parameter.
* `HilbertMB.Kit.Prog.kraus`, `HilbertMB.Kit.Prog.finalMem`: the Kraus family of a program and its
  record.

## Main results

* `HilbertMB.Kit.Prog.kraus_cm`: the circuit of a program, with any input, initial memory and
  readout, has the Kraus family of the program.
* `HilbertMB.Kit.Prog.isTP_kraus`: it is trace preserving.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3.
-/

open Finset Matrix HilbertStrip

namespace HilbertMB

namespace Kit

variable {Lb : Type} [Fintype Lb] [DecidableEq Lb] (A : Alphabet Lb)

/-- **The Kraus family of a letter** `σ` with the parameter `p`, on the systems of the letter. -/
def Alphabet.kraus (σ : A.Sh) (p : A.P σ) : KrausFamily (Fin (A.ar σ) → Lb) (Fin (A.ar σ) → Lb) :=
  ⟨A.O σ, A.gate σ p⟩

/-- **The letters of an alphabet are projective instruments.** -/
theorem Alphabet.isProj_kraus (σ : A.Sh) (p : A.P σ) : (A.kraus σ p).IsProj :=
  (KFam.isProj_iff _).1 (A.gate_proj σ p)

namespace Prog

variable {A} {V Mm : Type} [Fintype V] [DecidableEq V] {n : ℕ} (P : Prog A V Mm n)

/-- The location `i` of a program as a memory-controlled instrument on all its systems. -/
noncomputable def loc (i : Fin (n + 2)) : CKFam (V → Lb) Mm where
  fam m := ⟨A.O (P.sh i), fun o => lift (P.pos i) (A.gate (P.sh i) (P.sel i m) o)⟩
  nxt m o := P.upd i m (A.vis (P.sh i) o)

/-- **A program as one memory-controlled instrument**: its locations in time order. -/
noncomputable def total : CKFam (V → Lb) Mm :=
  CKFam.chain (fun t => if h : t < n + 2 then P.loc ⟨t, h⟩ else CKFam.one) 0 (n + 2)

/-- **The Kraus family of a program** started with the memory `m`: an operator for every sequence
of outcomes of its locations. -/
noncomputable def kraus (m : Mm) : KrausFamily (V → Lb) (V → Lb) :=
  P.total.kraus m

/-- **The final memory** of a program started with the memory `m`, for a sequence of outcomes: the
record of the family `kraus`. -/
noncomputable def finalMem (m : Mm) : (P.kraus m).Index → Mm :=
  P.total.nxt m

variable {Out : Type} (ψ : (V → Lb) → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) (m0 : Mm)
  (read : Mm → (V → Lb) → Out)

theorem total_cm : (P.cm ψ hψ m0 read).total = P.total := rfl

/-- **The circuit of a program has the Kraus family of the program**, whatever the input and the
readout are. -/
theorem kraus_cm : (P.cm ψ hψ m0 read).kraus = P.kraus m0 := rfl

theorem finalMem_cm : (P.cm ψ hψ m0 read).finalMem = P.finalMem m0 := rfl

/-- **The Kraus family of a program is trace preserving.** -/
theorem isTP_kraus [Nonempty Lb] (m : Mm) : (P.kraus m).IsTP := by
  have : Inhabited Lb := Classical.inhabited_of_nonempty inferInstance
  exact (P.cm0 m).isTP_kraus

end Prog

/-- The circuit over an alphabet has the Kraus family of its program. -/
theorem ACircuit.kraus_cm {A : Alphabet Lb} {n : ℕ} {B M Out : Type} [Fintype B] [DecidableEq B]
    (C : ACircuit A n B M Out) : C.cm.kraus = C.prog.kraus C.m0 := rfl

end Kit

end HilbertMB
