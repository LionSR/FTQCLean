/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.Steane.Code

/-!
# A Steane error-correction fragment with verified ancillas

The error-correction fragment of the gadgets of the Steane code: Steane error correction (Gottesman,
Section 12.3) for the Steane code, with encoded ancillas prepared by the non-fault-tolerant
encoders and verified by comparison with further encoded ancillas, the scheme of Steane
(quant-ph/9708021) and Aliferis–Gottesman–Preskill (quant-ph/0504218, Section 7).

The fragment acts on the data block (qubits `0, …, 6`) and five ancilla blocks `A`, `A₀`, `B`,
`B₀`, `B₁` (qubits `7 + 7 j + i`), in this order (150 locations):

1. encode `|+̄⟩` on `A` and on `A₀`, apply transversal `CNOT` from `A₀` to `A`, measure `A₀`
   in the `X` basis (the class of the outcome checks `A` for `Z` errors);
2. apply transversal `CNOT` from the data to `A`, measure `A` in the `Z` basis (the syndrome of
   the outcome is the `X` syndrome of the data);
3. encode `|0̄⟩` on `B` and on `B₀`, apply transversal `CNOT` from `B` to `B₀`, measure `B₀` in
   the `Z` basis; encode `|0̄⟩` on `B₁`, apply transversal `CNOT` from `B` to `B₁`, measure `B₁`
   in the `Z` basis (the classes of the two outcomes check `B` for `X` errors);
4. apply transversal `CNOT` from `B` to the data, measure `B` in the `X` basis (the syndrome of
   the outcome is the `Z` syndrome of the data).

The tracked frame (`Steane.ecT`) corrects the data by the Hamming decoder of the two
syndromes; when the two checks of `B` agree, it also corrects the `X` error they reveal (an
`X` error of `B` propagates to the data by the last `CNOT`); and when the check of `A` reveals
a logical `Z` together with the syndrome that the `Z` syndrome of the data shows, it corrects
the logical `Z` (a `Z` error of `A` propagates to the data by the `CNOT` of step 2). A single
check suffices for `A`, two are needed for `B`: an `X` error of `B` met by a fault in its only
check would otherwise be either missed or confused with a check fault.

The design was found and checked by an exhaustive search over single faults; here it is checked
again by the kernel on the bit-mask simulation (`Steane.branchOK_ec`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Sections 12.3
(Steane error correction) and 13.1 (verified ancillas); Aliferis–Gottesman–Preskill,
quant-ph/0504218, Section 7.
-/

open Finset PauliFrame

namespace FTQCLean.Tower.Steane

open Reflect

/-! ### The instruction list -/

/-- The pairs (control, target) of the `CNOT`s of the encoder of `|0̄⟩` of the Steane code: the
positions `3`, `5`, `6` start in `|+⟩` and are copied onto the supports of the rows of
`Hamming743.checkMatrix`. -/
def encPairs : List (ℕ × ℕ) :=
  [(3, 0), (3, 1), (3, 2), (5, 0), (5, 1), (5, 4), (6, 0), (6, 2), (6, 4)]

/-- The encoder of `|0̄⟩` on the qubits `base, …, base + 6` (16 locations). -/
def encZero (base : ℕ) : List RawOp :=
  (List.range 7).map (fun i =>
    ⟨if i = 3 ∨ i = 5 ∨ i = 6 then .prepPlus else .prep0, base + i, base + i⟩) ++
  encPairs.map fun p => ⟨.cnot, base + p.1, base + p.2⟩

/-- The encoder of `|+̄⟩` on the qubits `base, …, base + 6` (16 locations): the encoder of `|0̄⟩`
conjugated by transversal Hadamard. -/
def encPlus (base : ℕ) : List RawOp :=
  (List.range 7).map (fun i =>
    ⟨if i = 3 ∨ i = 5 ∨ i = 6 then .prep0 else .prepPlus, base + i, base + i⟩) ++
  encPairs.map fun p => ⟨.cnot, base + p.2, base + p.1⟩

/-- A transversal `CNOT` from the block at `c` to the block at `t`. -/
def transv (c t : ℕ) : List RawOp := (List.range 7).map fun i => ⟨.cnot, c + i, t + i⟩

/-- A transversal measurement of the block at `base`. -/
def measAll (k : Kind) (base : ℕ) : List RawOp :=
  (List.range 7).map fun i => ⟨k, base + i, base + i⟩

/-- The error-correction fragment as a list of instructions. -/
def ecOps : List RawOp :=
  encPlus 7 ++ encPlus 14 ++ transv 14 7 ++ measAll .measX 14 ++ transv 0 7 ++
    measAll .measZ 7 ++ encZero 21 ++ encZero 28 ++ transv 21 28 ++ measAll .measZ 28 ++
    encZero 35 ++ transv 21 35 ++ measAll .measZ 35 ++ transv 21 0 ++ measAll .measX 21

theorem length_ecOps : ecOps.length = 150 := by decide +kernel

/-- The numbering of the qubits of the error-correction fragment: the data qubits first. -/
def numE : Num (Fin 7 ⊕ Fin 35) where
  ι q := match q with
    | .inl b => b.val
    | .inr a => 7 + a.val
  dq n := if h : n < 7 then .inl ⟨n, h⟩ else .inr ⟨(n - 7) % 35, Nat.mod_lt _ (by norm_num)⟩
  dq_ι q := by
    rcases q with b | a
    · simp [b.isLt]
    · simp [Nat.mod_eq_of_lt a.isLt]

theorem valid_ecOps : ∀ o ∈ ecOps, numE.Valid o := by
  have : ecOps.all (fun o => decide (numE.Valid o)) = true := by decide +kernel
  simpa using this

/-- The error-correction fragment. -/
def ecFrag : Frag (Fin 7 ⊕ Fin 35) := numE.frag ecOps valid_ecOps

/-! ### The decoder -/

/-- A word of the class `c` (syndrome `c % 8`, parity `c / 8`): the word of weight at most one
with syndrome `c % 8`, complemented when its parity is wrong. -/
def repC (c : ℕ) : ℕ := if c / 8 % 2 = (if c % 8 = 0 then 0 else 1) then decN c else decN c ^^^ 127

/-- The correction of error correction from the syndrome `a` of `A`, the class `a0` of its check,
the syndrome `b` of `B` and the classes `b0`, `b1` of its two checks. -/
def ecCorr (a a0 b b0 b1 : ℕ) : ℕ × ℕ :=
  (decN a ^^^ (if b0 = b1 then repC b0 else 0),
    decN b ^^^ (if a0 = b % 8 ∧ b % 8 ≠ 0 then 127 else 0))

/-- The entry of a record at a position (`0` past the end). -/
def readAt (ρ : Fin ecOps.length → F2) (m : ℕ) : F2 := if h : m < ecOps.length then ρ ⟨m, h⟩ else 0

/-- The outcomes of the seven measurements of a block, from the position `start` on. -/
def strV (ρ : Fin ecOps.length → F2) (start : ℕ) : Fin 7 → F2 := fun i => readAt ρ (start + i)

/-- The correction computed from a record. -/
def ecT (ρ : Fin ecOps.length → F2) : Symp (Fin 7) F2 :=
  numB.dec (ecCorr (cls (strV ρ 53)) (cls (strV ρ 39)) (cls (strV ρ 143)) (cls (strV ρ 99))
    (cls (strV ρ 129)))

/-- The flip of the record of the fragment caused by an error `e` on the data block entering
it: the `X` part on the measurements of `A`, the `Z` part on those of `B`. -/
def rinE (e : Symp (Fin 7) F2) : Fin ecOps.length → F2 := fun m =>
  if h : 53 ≤ m.val ∧ m.val < 60 then Symp.x e ⟨m.val - 53, by omega⟩
  else if h' : 143 ≤ m.val ∧ m.val < 150 then Symp.z e ⟨m.val - 143, by omega⟩ else 0

/-- The tracked frame after error correction, from the tracked frame `f` before it and the
record: `f` is carried along, and the record is read as the record of the error `f` plus the
physical error. -/
def ecTrack (f : Symp (Fin 7) F2) (ρ : Fin ecOps.length → F2) : Symp (Fin 7) F2 :=
  f + ecT (ρ + rinE f)

/-! ### The finite checks -/

/-- The ECRP check of one branch: the final data error `(x, z)`, the classes read from the
record, and every input syndrome pair `(sx, sz)`; with `k` the branch has a fault. -/
def ecrpOK (k : Bool) (x z a a0 b b0 b1 : ℕ) : Bool :=
  (List.range 8).all fun sx =>
    force (clsOf (decN sx ^^^ x ^^^ (ecCorr (a ^^^ sx) a0 b b0 b1).1).testBit) fun cx =>
      (List.range 8).all fun sz =>
        let cz := clsOf (decN sz ^^^ z ^^^ (ecCorr a a0 (b ^^^ sz) b0 b1).2).testBit
        if k then S1 cx cz else cx % 8 == 0 && cz % 8 == 0

/-- The ECCP check of one faulty branch with an error-free input. -/
def eccpOK (x z a a0 b b0 b1 : ℕ) : Bool :=
  inW1V (clsOf (x ^^^ (ecCorr a a0 b b0 b1).1).testBit)
    (clsOf (z ^^^ (ecCorr a a0 b b0 b1).2).testBit)

/-- The class of the outcomes of the block measured at the positions `start, …, start + 6`,
read from the list of flips in reverse order of a fragment of `150` locations. -/
def clsAt (bs : List Bool) (start : ℕ) : ℕ := clsOf fun i => bs.getD (149 - (start + i)) false

/-- Both checks of a simulated branch. -/
def branchOK (r : (ℕ × ℕ) × List Bool) : Bool :=
  match r with
  | ((x, z), bs) =>
    force (clsAt bs 53) fun a => force (clsAt bs 39) fun a0 =>
      force (clsAt bs 143) fun b => force (clsAt bs 99) fun b0 =>
        force (clsAt bs 129) fun b1 =>
          ecrpOK true x z a a0 b b0 b1 && eccpOK x z a a0 b b0 b1

/-- **The check of all single faults.** -/
def ecFaultCheck : Bool :=
  (List.range ecOps.length).all fun l =>
    (masksAt (ecOps.getD l ⟨.wait, 0, 0⟩)).all fun p =>
      branchOK (run (pairs ecOps (single l p)) (0, 0))


end FTQCLean.Tower.Steane
