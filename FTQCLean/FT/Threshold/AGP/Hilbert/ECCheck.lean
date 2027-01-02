/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.ECLocal
import FTQCLean.FT.Threshold.AGP.Hilbert.ECDual

/-!
# One fault in the EC gadget with attempts: the decided check

A fault of the EC gadget of `AGP.Compile.ecLoc` is a Pauli operator `v` on the qubits of one of
its locations `p`, inserted after it, with the outcome bit of `p` flipped or not. It flips later
outcome bits and leaves a Pauli operator on the data (Section 6.4 and the Pauli frames of
Section 10.1.3). The EC gadget corrects the syndrome it reads (Definitions 10.17 and 10.18) when
two conditions hold for every such fault, the chosen attempts being those whose verifier words,
flipped by the fault, are the first codewords (Section 14.5.2):

* the syndromes left on the data by the flips of the syndrome words and the data operator are
  light: one of them is trivial or they are equal (`MemTower.IsLight`);
* the data operator, corrected by the leader of its syndrome and of the flipped syndrome, is in
  the dual of the Hamming code, separately for the `X` and the `Z` parts.

These are decided here for the `18` choices of the attempts and of the order of the ancillas, on
packed bit vectors: one backward sweep through the `342` locations computes, for every location,
the linear forms that give the chosen attempts, the flipped syndromes and the data syndromes of a
Pauli operator inserted after it (`CSSTower.dualRowN`), and the operators on the qubits of the
location are enumerated.

## Main statements

* `AGP.Compile.ecGood_eq_true`: the decided check, for every choice of the attempts and of the
  order of the ancillas.
* `AGP.Compile.testBit_patAt`, `AGP.Compile.testBit_D0`: the packed weights are the weights of
  the forms described above.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 5.1, 6.4, 10.1.3 and 14.5.2; Definitions 10.17 and 10.18.
-/

open Finset

namespace AGP

namespace Compile

open CSSTower HilbertMB.MemTower

/-! ### The linear forms

Bits `0–18` of a packed value are read on the `X` side, bits `32–50` on the `Z` side. On the `X`
side, bit `4 a + r` is the overlap of the flipped verifier word of the `|0̄⟩` ancilla of the
attempt `a` with the `r`-th word of `rowsL`, bits `12–14` the flipped syndrome of the `|+̄⟩` slot
(the `X` part of the syndrome read), bits `15–17` the syndrome of the `X` part of the data
operator and bit `18` its parity. The `Z` side is the same with the `|+̄⟩` verifiers, the `|0̄⟩`
slot and the `Z` part. -/

/-- **The weight of the flip of the local location `k` in the form `φ`.** -/
def wt (φ k : ℕ) : Bool :=
  if φ < 12 then flagAt (258 + φ / 4) 3 (rowsL.getD (φ % 4) 0) k
  else if φ < 15 then flagAt 335 1 (rowsL.getD (φ - 12) 0) k
  else if 32 ≤ φ ∧ φ < 44 then flagAt (279 + (φ - 32) / 4) 3 (rowsL.getD ((φ - 32) % 4) 0) k
  else if 44 ≤ φ ∧ φ < 47 then flagAt 328 1 (rowsL.getD (φ - 44) 0) k
  else false

/-- The bits of the `t`-th bits of the words of `rowsL`. -/
def rowPat (t : ℕ) : ℕ :=
  (if (120 : ℕ).testBit t then 1 else 0) + (if (102 : ℕ).testBit t then 2 else 0) +
    (if (85 : ℕ).testBit t then 4 else 0) + 8

/-- **The weights of the flip of the local location `k`**, packed: bit `φ` is `wt φ k`. -/
def patAt (k : ℕ) : ℕ :=
  if 258 ≤ k ∧ k < 279 then rowPat ((k - 258) / 3) <<< (4 * ((k - 258) % 3))
  else if 279 ≤ k ∧ k < 300 then rowPat ((k - 279) / 3) <<< (32 + 4 * ((k - 279) % 3))
  else if 328 ≤ k ∧ k < 335 then (rowPat (k - 328) % 8) <<< 44
  else if 335 ≤ k ∧ k < 342 then (rowPat (k - 335) % 8) <<< 12
  else 0

/-- The weights of the `X` part of the final data qubit `t` in the forms of the `X` side. -/
def dPat (t : ℕ) : ℕ :=
  ((rowPat t % 8) <<< 15) + 2 ^ 18

/-- **The weights of the final Pauli operator**, packed: the `X` part of the data qubit `t < 7`
in the forms `15–18`, its `Z` part in the forms `47–50`. -/
def D0 : ℕ × ℕ :=
  ((List.range 7).foldr (fun t acc => acc ||| (dPat t <<< (64 * t))) 0,
    (List.range 7).foldr (fun t acc => acc ||| ((dPat t <<< 32) <<< (64 * t))) 0)

/-! ### The check -/

/-- The verifier word of the attempt `a` is a codeword, read off bits `o + 4 a` to `o + 4 a + 3`. -/
def accO (o F a : ℕ) : Bool :=
  !(F.testBit (o + 4 * a) || F.testBit (o + 4 * a + 1) || F.testBit (o + 4 * a + 2) ||
    F.testBit (o + 4 * a + 3))

/-- The chosen attempt: the first whose verifier word is a codeword, the last if none is. -/
def selO (o F : ℕ) : ℕ :=
  if accO o F 0 then 0 else if accO o F 1 then 1 else 2

/-- Bit `i` of the syndrome left on the data. -/
def sigB (o F i : ℕ) : Bool :=
  xor (F.testBit (o + 12 + i)) (F.testBit (o + 15 + i))

/-- The syndrome left on the data, as a number below `8`. -/
def sigO (o F : ℕ) : ℕ :=
  (if sigB o F 0 then 1 else 0) + (if sigB o F 1 then 2 else 0) + (if sigB o F 2 then 4 else 0)

/-- The data operator corrected by the two leaders has even parity. -/
def l2O (o F : ℕ) : Bool :=
  !(xor (xor (sigB o F 0 || sigB o F 1 || sigB o F 2)
    (F.testBit (o + 12) || F.testBit (o + 13) || F.testBit (o + 14))) (F.testBit (o + 18)))

/-- **The attempt qubits a switch may move** at the local location `k`: the qubit `k - 300` of
every attempt of `|0̄⟩` at the locations `300–306`, the qubit `k - 307` of every attempt of `|+̄⟩`
at `307–313` (Section 14.5.2). A fault at a switch may act on all of them. -/
def extraQ (k : ℕ) : List ℕ :=
  if 300 ≤ k ∧ k < 307 then [21 + (k - 300), 49 + (k - 300), 77 + (k - 300)]
  else if 307 ≤ k ∧ k < 314 then [35 + (k - 307), 63 + (k - 307), 91 + (k - 307)]
  else []

/-- **The qubits a fault at the local location `k` acts on**: those of the location and the
attempt qubits its switch may move. -/
def faultQ (k : ℕ) (i : RLoc (Fin 105)) : List ℕ :=
  (i.qubitList.map Fin.val ++ extraQ k).dedup

/-- **The check at the local location `k`**, the forms after it being packed in `P`: the rows of
the qubits of a fault there are on their sides, and every operator on them, with the outcome of
`k` flipped or not, that is consistent with the chosen attempts satisfies the two conditions. -/
def chkLoc (a₀ aP k : ℕ) (i : RLoc (Fin 105)) (P : ℕ × ℕ) : Bool :=
  let ql := faultQ k i
  let vx := spanVals (getSlot P.1) ql
  let vz := spanVals (getSlot P.2) ql
  let cx := (vx ++ vx.map (· ^^^ patAt k)).filter fun F => selO 0 F == a₀
  let cz := (vz ++ vz.map (· ^^^ patAt k)).filter fun F => selO 32 F == aP
  let sx := (cx.map (sigO 0)).dedup
  let sz := (cz.map (sigO 32)).dedup
  ql.all (fun q => getSlot P.1 q >>> 32 == 0 && getSlot P.2 q % 2 ^ 32 == 0) &&
    cx.all (l2O 0) && cz.all (l2O 32) &&
    sx.all fun u => sz.all fun w => u == 0 || w == 0 || u == w

/-- **The backward sweep**: the packed forms before the locations of `B` starting at `k`, and
the checks at these locations. -/
def sweepF (a₀ aP : ℕ) : List (RLoc (Fin 105)) → ℕ → (ℕ × ℕ) × Bool
  | [], _ => (D0, true)
  | i :: B, k =>
    let r := sweepF a₀ aP B (k + 1)
    (i.dualStepN (patAt k) r.1, chkLoc a₀ aP k i r.1 && r.2)

/-- The slot of a packed value has no bit in the forms of the verifier words. -/
def verClear (n : ℕ) : Bool :=
  n % 2 ^ 12 == 0 && (n >>> 32) % 2 ^ 12 == 0

/-- **The check of the gadget**: the check at every location, and the forms of the verifier words
vanish before the gadget, whatever Pauli operator is there. -/
def ecGood (z : Bool) (a₀ aP : ℕ) : Bool :=
  let r := sweepF a₀ aP (ecLoc z a₀ aP) 0
  r.2 && (List.range 105).all fun q => verClear (getSlot r.1.1 q) && verClear (getSlot r.1.2 q)

/-! The check for each of the `18` choices, one declaration each to keep the kernel's memory
small. -/

theorem ecGood_false_0_0 : ecGood false 0 0 = true := by
  decide +kernel

theorem ecGood_false_0_1 : ecGood false 0 1 = true := by
  decide +kernel

theorem ecGood_false_0_2 : ecGood false 0 2 = true := by
  decide +kernel

theorem ecGood_false_1_0 : ecGood false 1 0 = true := by
  decide +kernel

theorem ecGood_false_1_1 : ecGood false 1 1 = true := by
  decide +kernel

theorem ecGood_false_1_2 : ecGood false 1 2 = true := by
  decide +kernel

theorem ecGood_false_2_0 : ecGood false 2 0 = true := by
  decide +kernel

theorem ecGood_false_2_1 : ecGood false 2 1 = true := by
  decide +kernel

theorem ecGood_false_2_2 : ecGood false 2 2 = true := by
  decide +kernel

theorem ecGood_true_0_0 : ecGood true 0 0 = true := by
  decide +kernel

theorem ecGood_true_0_1 : ecGood true 0 1 = true := by
  decide +kernel

theorem ecGood_true_0_2 : ecGood true 0 2 = true := by
  decide +kernel

theorem ecGood_true_1_0 : ecGood true 1 0 = true := by
  decide +kernel

theorem ecGood_true_1_1 : ecGood true 1 1 = true := by
  decide +kernel

theorem ecGood_true_1_2 : ecGood true 1 2 = true := by
  decide +kernel

theorem ecGood_true_2_0 : ecGood true 2 0 = true := by
  decide +kernel

theorem ecGood_true_2_1 : ecGood true 2 1 = true := by
  decide +kernel

theorem ecGood_true_2_2 : ecGood true 2 2 = true := by
  decide +kernel

/-- **The check holds for every choice of the attempts and of the order of the ancillas.** -/
theorem ecGood_eq_true : ∀ (z : Bool) {a₀ aP : ℕ}, a₀ < 3 → aP < 3 → ecGood z a₀ aP = true
  | false, 0, 0, _, _ => ecGood_false_0_0
  | false, 0, 1, _, _ => ecGood_false_0_1
  | false, 0, 2, _, _ => ecGood_false_0_2
  | false, 1, 0, _, _ => ecGood_false_1_0
  | false, 1, 1, _, _ => ecGood_false_1_1
  | false, 1, 2, _, _ => ecGood_false_1_2
  | false, 2, 0, _, _ => ecGood_false_2_0
  | false, 2, 1, _, _ => ecGood_false_2_1
  | false, 2, 2, _, _ => ecGood_false_2_2
  | true, 0, 0, _, _ => ecGood_true_0_0
  | true, 0, 1, _, _ => ecGood_true_0_1
  | true, 0, 2, _, _ => ecGood_true_0_2
  | true, 1, 0, _, _ => ecGood_true_1_0
  | true, 1, 1, _, _ => ecGood_true_1_1
  | true, 1, 2, _, _ => ecGood_true_1_2
  | true, 2, 0, _, _ => ecGood_true_2_0
  | true, 2, 1, _, _ => ecGood_true_2_1
  | true, 2, 2, _, _ => ecGood_true_2_2
  | _, _ + 3, _, h, _ => absurd h (by omega)
  | _, _, _ + 3, _, h => absurd h (by omega)

/-- The packed weights of the flips are the weights `wt`. -/
theorem testBit_patAt : ∀ k < 342, ∀ φ < 64, (patAt k).testBit φ = wt φ k := by
  decide +kernel

theorem patAt_lt_of_lt : ∀ k < 342, patAt k < 2 ^ 64 := by
  decide +kernel

theorem patAt_lt (k : ℕ) : patAt k < 2 ^ 64 := by
  by_cases hk : k < 342
  · exact patAt_lt_of_lt k hk
  · have h1 : ¬(258 ≤ k ∧ k < 279) := by omega
    have h2 : ¬(279 ≤ k ∧ k < 300) := by omega
    have h3 : ¬(328 ≤ k ∧ k < 335) := by omega
    have h4 : ¬(335 ≤ k ∧ k < 342) := by omega
    rw [patAt, ite_eq_right h1, ite_eq_right h2, ite_eq_right h3, ite_eq_right h4]
    positivity

/-- The weight of the `X` part of the final qubit `q` in the form `φ` of the `X` side. -/
def dX (φ q : ℕ) : Bool :=
  decide (q < 7) && ((decide (15 ≤ φ ∧ φ < 18) && (rowsL.getD (φ - 15) 0).testBit q) ||
    decide (φ = 18))

/-- **The packed weights of the final Pauli operator** are `dX` on the `X` side and on the
`Z` side. -/
theorem testBit_D0 : ∀ q < 105, ∀ φ < 64, D0.1.testBit (64 * q + φ) = dX φ q ∧
    D0.2.testBit (64 * q + φ) = (decide (32 ≤ φ) && dX (φ - 32) q) := by
  decide +kernel

end Compile

end AGP
