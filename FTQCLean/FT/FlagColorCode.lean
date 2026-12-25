/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagTwoFlags
import FTQCLean.FT.FlagCodeCertificate
import FTQCLean.Stabilizer.ColorCode
import FTQCLean.FT.FlagSurfaceCircuits

/-!
# Flag fault-tolerant error correction of the `[[19, 1, 5]]` color code for two faults

The `6.6.6` triangular color code `ColorCode2D.tri19` has three hexagons and six squares; each
face carries an `X`-type and a `Z`-type check. A single flag does not protect a hexagon against
two faults (`FTQCLean.FT.FlagWeightFive`), so the hexagons are measured with two interleaved
flags (`FTQCLean.FT.FlagTwoFlags`) and the squares with the two-ancilla circuit of Chao and
Reichardt. With the block-restart protocol of `FTQCLean.FT.FlagShorEC` this gives fault-tolerant
error correction (ECRP and ECCP) for two faults (`Tri19Flag.flagShorEC_isFTEC`), without
hypotheses.

## The proof of distinguishability

The flagged errors are the exact data errors of the flagged fault configurations. Their `X` and
`Z` parts are recorded as patterns on the gates by a finite core for each circuit
(`TwoFlag.core_masks`, `FlagCircuit.core_masks_four`), and then as *codes*: the syndrome and the
parity of the part, as a number below `1024` (`Tri19Flag.code`). Since the code is self-dual on
an odd number of qubits with one logical qubit, a part with trivial syndrome is a stabilizer
unless its code is `512` (`Tri19Flag.mem_of_code_ne`). The tables of codes
(`Tri19Flag.hookTable`, `Tri19Flag.dataTable`, `yOne`, `yTwo`) and the finite conditions of
`FTQCLean.FT.FlagCodeCertificate` are checked by evaluation.

The gate orders are those of the faces in `ColorCode2D.tri19`. A computer search (not part of
the proof) finds that every gate order works.

## Main statements

* `PauliFrame.TwoFlag.core_masks`, `PauliFrame.FlagCircuit.core_masks_four`: the flagged
  patterns of at most two faults.
* `PauliFrame.Tri19Flag.mem_of_code_ne`: the logical criterion.
* `PauliFrame.Tri19Flag.flagDistinguishable`: flag distinguishability for two faults.
* `PauliFrame.Tri19Flag.flagShorEC_isFTEC`: flag FT error correction for two faults.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246 (flag circuits for color codes); the
two-ancilla circuit: R. Chao, B. W. Reichardt, Phys. Rev. Lett. 121, 050502 (2018),
arXiv:1705.02329.
-/

open Finset

namespace PauliFrame

/-- The binary number of a pattern on `w` gates. -/
def encW {w : ℕ} (a : Fin w → F2) : ℕ := ∑ k : Fin w, (a k).val * 2 ^ (k : ℕ)

/-- The indicator pattern of a set of gates. -/
def indPat {w : ℕ} (D : Finset (Fin w)) : Fin w → F2 := fun k => if k ∈ D then 1 else 0

/-- The flag value as a number: flag `0` at place `1`, flag `1` at place `2`. -/
def fcode (c : Fin 2 → F2) : ℕ := (c 0).val + 2 * (c 1).val

namespace TwoFlag

/-- The hook patterns (as bits of a number indexed by the pattern) of `m ∈ {1, 2}` faults with
flags `c` on six gates, data faults on the faulty gates included. -/
def hookMask (c m : ℕ) : ℕ :=
  if m = 1 then
    (match c with
      | 1 => 5764607523034234881
      | 2 => 281479271677953
      | 3 => 1225260573621485568
      | _ => 0)
  else if m = 2 then
    (match c with
      | 1 => 17676997978990121247
      | 2 => 15066512279908503895
      | 3 => 8581346312329482445
      | _ => 0)
  else 0

/-- The patterns of the data faults on the faulty gates, for `m ∈ {1, 2}` faults with flags `c`
on six gates. -/
def dataMask (c m : ℕ) : ℕ :=
  if m = 1 then
    (match c with
      | 1 => 5
      | 2 => 65537
      | 3 => 273
      | _ => 0)
  else if m = 2 then
    (match c with
      | 1 => 21492991327
      | 2 => 281479289963863
      | 3 => 1172544231287
      | _ => 0)
  else 0

/-- The pattern with the binary digits of `n`. -/
private def dec (w n : ℕ) : Fin w → F2 := fun k => if n.testBit k then 1 else 0

private theorem testBit_encW {w : ℕ} (a : Fin w → F2) (j : ℕ) :
    (encW a).testBit j = if h : j < w then decide (a ⟨j, h⟩ ≠ 0) else false := by
  rw [encW, SyndromePacking.testBit_bitmask_sum]
  split_ifs with h
  · rcases F2.eq_zero_or_eq_one (a ⟨j, h⟩) with h0 | h0 <;> simp [h0]
  · rfl

private theorem dec_encW {w : ℕ} (a : Fin w → F2) : dec w (encW a) = a := by
  funext k
  simp only [dec, testBit_encW, k.isLt, dite_true, decide_eq_true_eq]
  rcases F2.eq_zero_or_eq_one (a k) with h0 | h0 <;> simp [h0]

private theorem encW_lt_pow {w : ℕ} (a : Fin w → F2) : encW a < 2 ^ w :=
  SyndromePacking.bitmask_sum_lt_two_pow a

private theorem encW_add {w : ℕ} (a b : Fin w → F2) :
    encW (a + b) = encW a ^^^ encW b := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_xor, testBit_encW, testBit_encW, testBit_encW]
  split_ifs with h
  · simp only [Pi.add_apply]
    rcases F2.eq_zero_or_eq_one (a ⟨j, h⟩) with h0 | h0 <;>
      rcases F2.eq_zero_or_eq_one (b ⟨j, h⟩) with h1 | h1 <;>
      simp [h0, h1, show (1 : F2) + 1 = 0 by decide]
  · rfl

/-- The number of binary digits `1` of `n` below place `w`. -/
private def pc (w n : ℕ) : ℕ :=
  Nat.rec (motive := fun _ => ℕ) 0 (fun k r => Nat.add r (Nat.land 1 (Nat.shiftRight n k))) w

private theorem pc_succ (w n : ℕ) : pc (w + 1) n = pc w n + if n.testBit w then 1 else 0 := by
  change Nat.add (pc w n) (1 &&& n >>> w) = _
  rw [Nat.one_and_eq_mod_two, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  rcases Nat.mod_two_eq_zero_or_one (n / 2 ^ w) with h | h <;> simp [h]

private theorem card_filter_eq_pc {w : ℕ} (P : Fin w → Prop) [DecidablePred P] (n : ℕ)
    (h : ∀ k : Fin w, P k ↔ n.testBit k = true) : #(univ.filter P) = pc w n := by
  rw [card_filter]
  rw [sum_congr rfl fun k _ => if_congr (h k) rfl rfl]
  clear h
  induction w with
  | zero => rfl
  | succ w ih => rw [Fin.sum_univ_castSucc, pc_succ, ← ih (fun _ => True)]; rfl

private theorem pc_le_pc_or (w x y : ℕ) : pc w x ≤ pc w (x ||| y) := by
  induction w with
  | zero => exact le_rfl
  | succ w ih =>
    simp only [pc_succ, Nat.testBit_or]
    cases x.testBit w <;> cases y.testBit w <;> simp <;> omega

private theorem card_eq_pc {w : ℕ} (S : Finset (Fin w)) : #S = pc w (encW (indPat S)) := by
  rw [← card_filter_eq_pc (· ∈ S), filter_mem_eq_inter, univ_inter]
  intro k
  simp [testBit_encW, k.isLt, indPat]

/-- The exclusive or of the entries of `l` at the binary digits `1` of `n`. -/
private def xorBits : List ℕ → ℕ → ℕ
  | [], _ => 0
  | c :: l, n => (if n % 2 = 1 then c else 0) ^^^ xorBits l (n / 2)


private theorem fcode_eq_encW (c : Fin 2 → F2) : fcode c = encW c := by
  simp only [fcode, encW, Fin.sum_univ_two, Fin.val_zero, Fin.val_one, pow_zero, pow_one]
  ring

private theorem flagOf_split (kx : Fin 6 → F2) (cA cF : Fin 4 → F2) (pF fF : Fin 2 → F2) :
    flagOf 6 kx cA cF pF fF =
      pF + fF + flagOf 6 kx 0 0 0 0 + flagOf 6 0 cA 0 0 0 + flagOf 6 0 0 cF 0 0 := by
  funext j
  simp only [flagOf, Pi.add_apply, Pi.zero_apply, ite_self, sum_const_zero, add_zero, zero_add]
  abel

private theorem hookPatOf_split (kx : Fin 6 → F2) (cA : Fin 4 → F2) :
    hookPatOf 6 kx cA = hookPatOf 6 kx 0 + hookPatOf 6 0 cA := by
  simp only [hookPatOf, Pi.zero_apply, zero_smul, sum_const_zero, add_zero, zero_add]

private theorem fcode_flagOf (kx : Fin 6 → F2) (cA cF : Fin 4 → F2) (pF fF : Fin 2 → F2) :
    fcode (flagOf 6 kx cA cF pF fF) = encW pF ^^^ encW fF ^^^
      xorBits [0, 1, 3, 3, 2, 0] (encW kx) ^^^ xorBits [1, 3, 2, 0] (encW cA) ^^^
        xorBits [1, 2, 1, 2] (encW cF) := by
  have hK : ∀ n : Fin 64, fcode (flagOf 6 (dec 6 n) 0 0 0 0) = xorBits [0, 1, 3, 3, 2, 0] n := by
    decide +kernel
  have hA : ∀ n : Fin 16, fcode (flagOf 6 0 (dec 4 n) 0 0 0) = xorBits [1, 3, 2, 0] n := by
    decide +kernel
  have hB : ∀ n : Fin 16, fcode (flagOf 6 0 0 (dec 4 n) 0 0) = xorBits [1, 2, 1, 2] n := by
    decide +kernel
  have h1 := hK ⟨_, encW_lt_pow kx⟩
  have h2 := hA ⟨_, encW_lt_pow cA⟩
  have h3 := hB ⟨_, encW_lt_pow cF⟩
  simp only [dec_encW, fcode_eq_encW] at h1 h2 h3
  rw [flagOf_split, fcode_eq_encW, encW_add, encW_add, encW_add, encW_add, h1, h2, h3]

private theorem encW_hookPatOf (kx : Fin 6 → F2) (cA : Fin 4 → F2) (D : Finset (Fin 6)) :
    encW (hookPatOf 6 kx cA + indPat D) =
      xorBits [62, 60, 56, 48, 32, 0] (encW kx) ^^^ xorBits [62, 60, 48, 32] (encW cA) ^^^
        encW (indPat D) := by
  have hK : ∀ n : Fin 64, encW (hookPatOf 6 (dec 6 n) 0) = xorBits [62, 60, 56, 48, 32, 0] n := by
    decide +kernel
  have hA : ∀ n : Fin 16, encW (hookPatOf 6 0 (dec 4 n)) = xorBits [62, 60, 48, 32] n := by
    decide +kernel
  have h1 := hK ⟨_, encW_lt_pow kx⟩
  have h2 := hA ⟨_, encW_lt_pow cA⟩
  simp only [dec_encW] at h1 h2
  rw [hookPatOf_split, encW_add, encW_add, h1, h2]
private theorem card_ne_zero_eq_pc {w : ℕ} (x : Fin w → F2) :
    #(univ.filter fun k => x k ≠ 0) = pc w (encW x) :=
  card_filter_eq_pc _ _ fun k => by simp [testBit_encW, k.isLt]

private theorem or_encW_eq {w : ℕ} {x : Fin w → F2} {S : Finset (Fin w)}
    (h : ∀ k, x k ≠ 0 → k ∈ S) : encW x ||| encW (indPat S) = encW (indPat S) := by
  refine Nat.eq_of_testBit_eq fun j => ?_
  rw [Nat.testBit_or, testBit_encW, testBit_encW]
  split_ifs with hj
  · by_cases hx : x ⟨j, hj⟩ = 0
    · simp [hx]
    · simp [hx, indPat, h _ hx]
  · rfl

/-- The numbers below `2 ^ w` with at most `t` binary digits `1` below place `w`. -/
private def sm (w t : ℕ) : List ℕ := (List.range (2 ^ w)).filter fun n => pc w n ≤ t

private theorem mem_sm {w t n : ℕ} : n ∈ sm w t ↔ n < 2 ^ w ∧ pc w n ≤ t := by
  simp [sm]

private def allR {α : Type} (l : List α) (p : α → Bool) : Bool :=
  List.rec true (fun a _ r => p a && r) l

private theorem all_eq_allR {α : Type} : @List.all α = allR := by
  funext l p
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.all_cons, ih]; rfl

private def chk : Bool :=
  allR [0, 1, 2] fun i => allR (sm 6 2) fun s => !(pc 6 s == i) ||
  allR (sm 6 2) fun k => !(k ||| s == s) ||
  allR (sm 4 (2 - i)) fun a => allR (sm 4 (2 - i)) fun b => !decide (pc 4 (a ||| b) ≤ 2 - i) ||
  allR (sm 2 2) fun p => allR (sm 2 2) fun q =>
    !decide (i + pc 4 (a ||| b) + pc 2 p + pc 2 q ≤ 2) ||
    (p ^^^ q ^^^ xorBits [0, 1, 3, 3, 2, 0] k ^^^ xorBits [1, 3, 2, 0] a ^^^
        xorBits [1, 2, 1, 2] b == 0) ||
    allR (sm 6 2) fun d => !(d ||| s == s) ||
      ((hookMask (p ^^^ q ^^^ xorBits [0, 1, 3, 3, 2, 0] k ^^^ xorBits [1, 3, 2, 0] a ^^^
        xorBits [1, 2, 1, 2] b) (i + pc 4 (a ||| b) + pc 2 p + pc 2 q)).testBit
          (xorBits [62, 60, 56, 48, 32, 0] k ^^^ xorBits [62, 60, 48, 32] a ^^^ d) &&
      (dataMask (p ^^^ q ^^^ xorBits [0, 1, 3, 3, 2, 0] k ^^^ xorBits [1, 3, 2, 0] a ^^^
        xorBits [1, 2, 1, 2] b) (i + pc 4 (a ||| b) + pc 2 p + pc 2 q)).testBit d)

set_option maxHeartbeats 0 in
-- The kernel enumerates every fault configuration of at most two locations.
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
/-- **The flagged patterns** of at most two faults on six gates with two interleaved flags:
the hook pattern with data faults on the faulty gates, and the data faults alone, lie in the
tables `hookMask`, `dataMask` of the flags and the number of faults. -/
theorem core_masks : ∀ S : Finset (Fin 6), S.card ≤ 2 →
    ∀ kx : Fin 6 → F2, (∀ k, kx k ≠ 0 → k ∈ S) →
    ∀ cA cF : Fin 4 → F2, S.card + nzc cA cF ≤ 2 →
    ∀ pF fF : Fin 2 → F2, S.card + nzc cA cF + hammingNorm pF + hammingNorm fF ≤ 2 →
    flagOf 6 kx cA cF pF fF ≠ 0 → ∀ D ∈ S.powerset,
    (hookMask (fcode (flagOf 6 kx cA cF pF fF))
      (S.card + nzc cA cF + hammingNorm pF + hammingNorm fF)).testBit
        (encW (hookPatOf 6 kx cA + indPat D)) = true ∧
    (dataMask (fcode (flagOf 6 kx cA cF pF fF))
      (S.card + nzc cA cF + hammingNorm pF + hammingNorm fF)).testBit (encW (indPat D)) = true := by
  have hC : ∀ i ∈ [0, 1, 2], ∀ s ∈ sm 6 2, pc 6 s = i → ∀ k ∈ sm 6 2, k ||| s = s →
      ∀ a ∈ sm 4 (2 - i), ∀ b ∈ sm 4 (2 - i), pc 4 (a ||| b) ≤ 2 - i →
      ∀ p ∈ sm 2 2, ∀ q ∈ sm 2 2, i + pc 4 (a ||| b) + pc 2 p + pc 2 q ≤ 2 →
      p ^^^ q ^^^ xorBits [0, 1, 3, 3, 2, 0] k ^^^ xorBits [1, 3, 2, 0] a ^^^
        xorBits [1, 2, 1, 2] b ≠ 0 → ∀ d ∈ sm 6 2, d ||| s = s →
      (hookMask (p ^^^ q ^^^ xorBits [0, 1, 3, 3, 2, 0] k ^^^ xorBits [1, 3, 2, 0] a ^^^
        xorBits [1, 2, 1, 2] b) (i + pc 4 (a ||| b) + pc 2 p + pc 2 q)).testBit
          (xorBits [62, 60, 56, 48, 32, 0] k ^^^ xorBits [62, 60, 48, 32] a ^^^ d) = true ∧
      (dataMask (p ^^^ q ^^^ xorBits [0, 1, 3, 3, 2, 0] k ^^^ xorBits [1, 3, 2, 0] a ^^^
        xorBits [1, 2, 1, 2] b) (i + pc 4 (a ||| b) + pc 2 p + pc 2 q)).testBit d = true := by
    have h : chk = true := by decide +kernel
    simp only [chk, ← all_eq_allR, List.all_eq_true, Bool.or_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne, decide_eq_false_iff_not, Bool.and_eq_true, beq_iff_eq] at h
    intro i hi s hs hsi k hk hks a ha b hb hab p hp q hq hm hf d hd hds
    rcases h i hi s hs with h | h
    · exact absurd hsi h
    rcases h k hk with h | h
    · exact absurd hks h
    rcases h a ha b hb with h | h
    · exact absurd hab h
    rcases h p hp q hq with (h | h) | h
    · exact absurd hm h
    · exact absurd h hf
    rcases h d hd with h | h
    · exact absurd hds h
    exact h
  intro S hS kx hkx cA cF hc pF fF hcount hfl D hD
  rw [mem_powerset] at hD
  have hD' : ∀ k, indPat D k ≠ 0 → k ∈ S := fun k hk => hD (by simpa [indPat] using hk)
  have hn : nzc cA cF = pc 4 (encW cA ||| encW cF) :=
    card_filter_eq_pc _ _ fun k => by simp [testBit_encW, k.isLt, Nat.testBit_or]
  have hp : ∀ x : Fin 2 → F2, hammingNorm x = pc 2 (encW x) := fun x => card_ne_zero_eq_pc x
  have hs := card_eq_pc S
  replace hfl : fcode (flagOf 6 kx cA cF pF fF) ≠ 0 := fun h => hfl <| by
    rw [← dec_encW (flagOf 6 kx cA cF pF fF), ← fcode_eq_encW, h]
    funext j
    simp [dec]
  rw [fcode_flagOf] at hfl ⊢
  rw [encW_hookPatOf, hs, hn, hp, hp]
  rw [hs, hn, hp, hp] at hcount
  rw [hs, hn] at hc
  rw [hs] at hS
  have ha := pc_le_pc_or 4 (encW cA) (encW cF)
  have hb := pc_le_pc_or 4 (encW cF) (encW cA)
  rw [Nat.lor_comm] at hb
  have hk := or_encW_eq hkx
  have hd := or_encW_eq hD'
  have hk' := pc_le_pc_or 6 (encW kx) (encW (indPat S))
  have hd' := pc_le_pc_or 6 (encW (indPat D)) (encW (indPat S))
  rw [hk] at hk'
  rw [hd] at hd'
  exact hC _ (by simp; omega) _ (mem_sm.2 ⟨encW_lt_pow _, hS⟩) rfl
    _ (mem_sm.2 ⟨encW_lt_pow _, by omega⟩) hk
    _ (mem_sm.2 ⟨encW_lt_pow _, by omega⟩) _ (mem_sm.2 ⟨encW_lt_pow _, by omega⟩) (by omega)
    _ (mem_sm.2 ⟨encW_lt_pow _, by omega⟩) _ (mem_sm.2 ⟨encW_lt_pow _, by omega⟩) hcount hfl
    _ (mem_sm.2 ⟨encW_lt_pow _, by omega⟩) hd


end TwoFlag

namespace FlagCircuit

/-- The hook patterns of `m` faults raising the flag on four gates (one flag). -/
def sqHookMask : ℕ → ℕ
  | 1 => 20737
  | 2 => 63455
  | _ => 0

/-- The data-fault patterns of `m` faults raising the flag on four gates (one flag). -/
def sqDataMask : ℕ → ℕ
  | 1 => 21
  | 2 => 5503
  | _ => 0

set_option maxHeartbeats 0 in
-- The kernel enumerates every fault configuration of at most two locations.
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
/-- **Combinatorial core of the flagged errors** of two faults on four gates with one flag. -/
theorem core_masks_four : ∀ S : Finset (Fin 4), S.card ≤ 2 →
    ∀ kx : Fin 4 → F2, (∀ k, kx k ≠ 0 → k ∈ S) →
    ∀ c0 c1 f0 f1 pF fF : F2, S.card + nz2 c0 f0 + nz2 c1 f1 + nz2 pF 0 + nz2 fF 0 ≤ 2 →
    flagOf 4 kx c0 f0 f1 pF fF ≠ 0 → ∀ D ∈ S.powerset,
    (sqHookMask (S.card + nz2 c0 f0 + nz2 c1 f1 + nz2 pF 0 + nz2 fF 0)).testBit
        (encW (hookPatOf 4 kx c0 c1 + indPat D)) = true ∧
    (sqDataMask (S.card + nz2 c0 f0 + nz2 c1 f1 + nz2 pF 0 + nz2 fF 0)).testBit
        (encW (indPat D)) = true := by
  decide +kernel

end FlagCircuit

/-! ### Operations on flag gadgets -/

section Gadgets

variable {ι : Type*} [Fintype ι] {Ψ Λ Λ' : Type*} [Zero Λ] [Zero Λ']

/-- The gadget with its flag values mapped by `f`. -/
def FlagGadget.mapFlag (G : FlagGadget ι Ψ Λ) (f : Λ → Λ') : FlagGadget ι Ψ Λ' where
  out := G.out
  bit := G.bit
  flag ψ := f (G.flag ψ)
  faults := G.faults

/-- A `t`-flag gadget with its flag values mapped injectively, zero to zero. -/
theorem FlagGadget.IsTFlag.mapFlag {G : FlagGadget ι Ψ Λ} {M : Symp ι F2} {t : ℕ}
    {H : Λ → ℕ → Set (Symp ι F2)} (hG : G.IsTFlag M t H) {f : Λ → Λ'}
    (hf : ∀ c, f c = 0 ↔ c = 0) :
    (G.mapFlag f).IsTFlag M t (fun c' v => {h | ∃ c, f c = c' ∧ h ∈ H c v}) where
  zero e ψ h0 := by
    obtain ⟨h1, h2, h3⟩ := hG.zero e ψ h0
    exact ⟨h1, h2, (hf _).2 h3⟩
  unflagged e ψ ht hfl := hG.unflagged e ψ ht ((hf _).1 hfl)
  flagged e ψ ht hfl := by
    obtain ⟨a, h, hh, hout⟩ := hG.flagged e ψ ht fun h0 => hfl ((hf _).2 h0)
    exact ⟨a, h, ⟨_, rfl, hh⟩, hout⟩

/-- Enlarging the flagged errors keeps a `t`-flag gadget. -/
theorem FlagGadget.IsTFlag.mono {G : FlagGadget ι Ψ Λ} {M : Symp ι F2} {t : ℕ}
    {H H' : Λ → ℕ → Set (Symp ι F2)} (hG : G.IsTFlag M t H)
    (hH : ∀ c v, c ≠ 0 → v ≤ t → H c v ⊆ H' c v) : G.IsTFlag M t H' where
  zero := hG.zero
  unflagged := hG.unflagged
  flagged e ψ ht hfl := by
    obtain ⟨a, h, hh, hout⟩ := hG.flagged e ψ ht hfl
    exact ⟨a, h, hH _ _ hfl ht hh, hout⟩

/-- A `t`-flag gadget transported along an equality of fault types. -/
theorem FlagGadget.IsTFlag.cast {Ψ' : Type _} (e : Ψ = Ψ') {G : FlagGadget ι Ψ Λ}
    {M : Symp ι F2} {t : ℕ} {H : Λ → ℕ → Set (Symp ι F2)} (hG : G.IsTFlag M t H) :
    (_root_.cast (congrArg (fun T => FlagGadget ι T Λ) e) G).IsTFlag M t H := by
  subst e
  exact hG

end Gadgets

/-! ### Patterns and their numbers -/

/-- The pattern with the binary digits of `n`. -/
def decodeW (w n : ℕ) : Fin w → F2 := fun k => if n.testBit k then 1 else 0

theorem decodeW_encW {w : ℕ} (a : Fin w → F2) : decodeW w (encW a) = a := by
  funext k
  have h : (encW a).testBit k = decide (a k = 1) := by
    rw [encW, SyndromePacking.testBit_bitmask_sum]
    simp [k.isLt]
  simp only [decodeW, h]
  rcases F2.eq_zero_or_eq_one (a k) with h0 | h1
  · simp [h0]
  · simp [h1]

theorem encW_lt {w : ℕ} (a : Fin w → F2) : encW a < 2 ^ w :=
  SyndromePacking.bitmask_sum_lt_two_pow a

theorem eq_indPat {w : ℕ} (a : Fin w → F2) :
    a = indPat (univ.filter fun k => a k ≠ 0) := by
  funext k
  simp only [indPat, Finset.mem_filter, Finset.mem_univ, true_and]
  rcases F2.eq_zero_or_eq_one (a k) with h | h <;> simp [h]

/-! ### The flagged errors of two faults as patterns -/

/-- The parts of the flagged errors of at most two faults of the circuit with two interleaved
flags on six gates, as patterns: the hook pattern with the data faults, and the data faults
alone, in the tables of the finite core. -/
theorem TwoFlagFaults.patterns (φ : TwoFlagFaults 6) (h2 : φ.count ≤ 2) (hfl : φ.flag ≠ 0) :
    ∃ m, 1 ≤ m ∧ m ≤ φ.count ∧
      (TwoFlag.hookMask (fcode φ.flag) m).testBit (encW (φ.hookPat + Symp.x φ.gateData)) ∧
      (TwoFlag.hookMask (fcode φ.flag) m).testBit (encW (φ.hookPat + Symp.z φ.gateData)) ∧
      (TwoFlag.dataMask (fcode φ.flag) m).testBit (encW (Symp.x φ.gateData)) ∧
      (TwoFlag.dataMask (fcode φ.flag) m).testBit (encW (Symp.z φ.gateData)) := by
  set S := Symp.support φ.gateA ∪ Symp.support φ.gateData with hS
  have hcount : φ.count = hammingNorm ![φ.prepA, φ.flipA] + hammingNorm φ.prepF +
      hammingNorm φ.flipF + S.card + (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card := rfl
  have h3 := TwoFlagFaults.nzc_le φ
  have hkx : ∀ k, Symp.x φ.gateA k ≠ 0 → k ∈ S := fun k hk =>
    Finset.mem_union_left _ (Symp.mem_support.2 (Or.inl hk))
  have hcore := TwoFlag.core_masks S (by omega) (Symp.x φ.gateA) hkx (Symp.x φ.cnotA)
    (Symp.x φ.cnotF) (by omega) φ.prepF φ.flipF (by omega) hfl
  have hDx : (univ.filter fun k => Symp.x φ.gateData k ≠ 0) ∈ S.powerset :=
    Finset.mem_powerset.2 fun k hk => Finset.mem_union_right _
      (Symp.mem_support.2 (Or.inl (Finset.mem_filter.1 hk).2))
  have hDz : (univ.filter fun k => Symp.z φ.gateData k ≠ 0) ∈ S.powerset :=
    Finset.mem_powerset.2 fun k hk => Finset.mem_union_right _
      (Symp.mem_support.2 (Or.inr (Finset.mem_filter.1 hk).2))
  obtain ⟨h1, h2⟩ := hcore _ hDx
  obtain ⟨h3', h4⟩ := hcore _ hDz
  refine ⟨S.card + TwoFlag.nzc (Symp.x φ.cnotA) (Symp.x φ.cnotF) + hammingNorm φ.prepF +
    hammingNorm φ.flipF, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · by_contra h0
    rw [show S.card + TwoFlag.nzc (Symp.x φ.cnotA) (Symp.x φ.cnotF) + hammingNorm φ.prepF +
      hammingNorm φ.flipF = 0 by omega] at h2
    simp [TwoFlag.dataMask] at h2
  · rw [eq_indPat (Symp.x φ.gateData)]
    exact h1
  · rw [eq_indPat (Symp.z φ.gateData)]
    exact h3'
  · rw [eq_indPat (Symp.x φ.gateData)]
    exact h2
  · rw [eq_indPat (Symp.z φ.gateData)]
    exact h4

/-- The parts of the flagged errors of at most two faults of the one-flag circuit on four
gates, as patterns. -/
theorem FlagFaults.patterns_four (φ : FlagFaults 4) (h2 : φ.count ≤ 2) (hfl : φ.flag ≠ 0) :
    ∃ m, 1 ≤ m ∧ m ≤ φ.count ∧
      (FlagCircuit.sqHookMask m).testBit
        (encW (FlagCircuit.hookPat φ + Symp.x φ.gateData)) ∧
      (FlagCircuit.sqHookMask m).testBit
        (encW (FlagCircuit.hookPat φ + Symp.z φ.gateData)) ∧
      (FlagCircuit.sqDataMask m).testBit (encW (Symp.x φ.gateData)) ∧
      (FlagCircuit.sqDataMask m).testBit (encW (Symp.z φ.gateData)) := by
  set S := Symp.support φ.gateA ∪ Symp.support φ.gateData with hS
  have hcount : φ.count = hammingNorm ![φ.prepA, φ.prepF, φ.flipA, φ.flipF] + S.card +
      (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card := rfl
  have h1 := FlagCircuit.nz2_le_hammingNorm φ.prepA φ.prepF φ.flipA φ.flipF
  have h3 := FlagCircuit.nz2_cnot_le φ
  have hkx : ∀ k, Symp.x φ.gateA k ≠ 0 → k ∈ S := fun k hk =>
    Finset.mem_union_left _ (Symp.mem_support.2 (Or.inl hk))
  have hcore := FlagCircuit.core_masks_four S (by omega) (Symp.x φ.gateA) hkx
    (Symp.x φ.cnotA 0) (Symp.x φ.cnotA 1) (Symp.x φ.cnotF 0) (Symp.x φ.cnotF 1) φ.prepF
    φ.flipF (by omega) hfl
  have hDx : (univ.filter fun k => Symp.x φ.gateData k ≠ 0) ∈ S.powerset :=
    Finset.mem_powerset.2 fun k hk => Finset.mem_union_right _
      (Symp.mem_support.2 (Or.inl (Finset.mem_filter.1 hk).2))
  have hDz : (univ.filter fun k => Symp.z φ.gateData k ≠ 0) ∈ S.powerset :=
    Finset.mem_powerset.2 fun k hk => Finset.mem_union_right _
      (Symp.mem_support.2 (Or.inr (Finset.mem_filter.1 hk).2))
  obtain ⟨h1', h2⟩ := hcore _ hDx
  obtain ⟨h3', h4⟩ := hcore _ hDz
  refine ⟨S.card + FlagCircuit.nz2 (Symp.x φ.cnotA 0) (Symp.x φ.cnotF 0) +
    FlagCircuit.nz2 (Symp.x φ.cnotA 1) (Symp.x φ.cnotF 1) + FlagCircuit.nz2 φ.prepF 0 +
    FlagCircuit.nz2 φ.flipF 0, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · by_contra h0
    rw [show S.card + FlagCircuit.nz2 (Symp.x φ.cnotA 0) (Symp.x φ.cnotF 0) +
      FlagCircuit.nz2 (Symp.x φ.cnotA 1) (Symp.x φ.cnotF 1) + FlagCircuit.nz2 φ.prepF 0 +
      FlagCircuit.nz2 φ.flipF 0 = 0 by omega] at h2
    simp [FlagCircuit.sqDataMask] at h2
  · rw [eq_indPat (Symp.x φ.gateData)]
    exact h1'
  · rw [eq_indPat (Symp.z φ.gateData)]
    exact h3'
  · rw [eq_indPat (Symp.x φ.gateData)]
    exact h2
  · rw [eq_indPat (Symp.z φ.gateData)]
    exact h4

/-! ### Parts of low weight -/

/-- A part of weight at most two is zero, a single qubit or a pair. -/
theorem eq_of_hammingNorm_le_two {n : ℕ} {u : Fin n → F2} (hu : hammingNorm u ≤ 2) :
    u = 0 ∨ (∃ i, u = Pi.single i 1) ∨
      (∃ i j, i ≠ j ∧ u = Pi.single i 1 + Pi.single j 1) := by
  have hu' : (univ.filter fun k => u k ≠ 0).card ≤ 2 := hu
  rw [eq_indPat u]
  generalize univ.filter (fun k => u k ≠ 0) = s at hu' ⊢
  interval_cases h : s.card
  · rw [Finset.card_eq_zero.1 h]
    left
    funext k
    simp [indPat]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    refine Or.inr (Or.inl ⟨i, funext fun k => ?_⟩)
    by_cases hk : k = i
    · subst hk; simp [indPat]
    · simp [indPat, hk]
  · obtain ⟨i, j, hij, rfl⟩ := Finset.card_eq_two.1 h
    refine Or.inr (Or.inr ⟨i, j, hij, funext fun k => ?_⟩)
    by_cases hki : k = i
    · subst hki; simp [indPat, hij]
    · by_cases hkj : k = j
      · subst hkj; simp [indPat, hki]
      · simp [indPat, hki, hkj]

/-- A part of weight at most one is zero or a single qubit. -/
theorem eq_of_hammingNorm_le_one {n : ℕ} {u : Fin n → F2} (hu : hammingNorm u ≤ 1) :
    u = 0 ∨ ∃ i, u = Pi.single i 1 := by
  have hu' : (univ.filter fun k => u k ≠ 0).card ≤ 1 := hu
  rw [eq_indPat u]
  generalize univ.filter (fun k => u k ≠ 0) = s at hu' ⊢
  interval_cases h : s.card
  · rw [Finset.card_eq_zero.1 h]
    left
    funext k
    simp [indPat]
  · obtain ⟨i, rfl⟩ := Finset.card_eq_one.1 h
    refine Or.inr ⟨i, funext fun k => ?_⟩
    by_cases hk : k = i
    · subst hk; simp [indPat]
    · simp [indPat, hk]

namespace Tri19Flag

open ColorCode2D Matrix

/-! ### The code of a part: syndrome and parity -/

/-- The nine checks and the all-ones row. -/
def rowK : Matrix (Fin 10) (Fin 19) F2 :=
  Matrix.of fun r i => if h : r.val < 9 then tri19.checkMatrix ⟨r.val, h⟩ i else 1

/-- The code of a part: its syndrome (nine bits) and its parity (bit `9`), in binary. -/
def code (u : Fin 19 → F2) : ℕ := (SyndromePacking.bitmask 10).enc (rowK *ᵥ u)

theorem code_add (u v : Fin 19 → F2) : code (u + v) = code u ^^^ code v := by
  rw [code, Matrix.mulVec_add, ← (SyndromePacking.bitmask 10).add_enc]
  rfl

theorem code_zero : code 0 = 0 := by decide

/-- The code of the transported pattern with the binary digits of `n`. -/
def patCode {w : ℕ} (pos : Fin w → Fin 19) (n : ℕ) : ℕ :=
  code (Symp.x (push pos (Symp.mk (decodeW w n) 0)))

theorem code_x_push {w : ℕ} (pos : Fin w → Fin 19) (v : Symp (Fin w) F2) :
    code (Symp.x (push pos v)) = patCode pos (encW (Symp.x v)) := by
  rw [patCode, decodeW_encW]
  rfl

theorem code_z_push {w : ℕ} (pos : Fin w → Fin 19) (v : Symp (Fin w) F2) :
    code (Symp.z (push pos v)) = patCode pos (encW (Symp.z v)) := by
  rw [patCode, decodeW_encW]
  rfl

theorem rowK_mulVec_eq_zero {c : Fin 19 → F2} (hc : c ∈ tri19.toCSSCode.C_X) : rowK *ᵥ c = 0 := by
  have hdual : c ∈ tri19.toCSSCode.C_Z.dual := tri19.toCSSCode.orth hc
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hdual
  have hone := tri19.one_mem_dual_C_X
  rw [LinearCode.mem_dual] at hone
  funext r
  by_cases hr : r.val < 9
  · have := congrFun hdual ⟨r.val, hr⟩
    simpa [rowK, mulVec, hr, dotProduct] using this
  · have := hone c hc
    simpa [rowK, mulVec, hr, dotProduct] using this

theorem code_one : code 1 = 512 := by decide

/-- **The logical criterion**: a part with trivial syndrome lies in the stabilizer unless its
code is `512` (trivial syndrome, odd parity). -/
theorem mem_of_code_ne (u : Fin 19 → F2) (hu : u ∈ tri19.toCSSCode.C_Z.dual) (hc : code u ≠ 512) :
    u ∈ tri19.toCSSCode.C_X := by
  rw [tri19.C_Z_dual_eq_sup_one (by decide) tri19_numLogical, Submodule.mem_sup] at hu
  obtain ⟨c, hcX, z, hz, rfl⟩ := hu
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.1 hz
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · simpa using hcX
  · exfalso
    apply hc
    have h0 : code c = 0 := by
      rw [code, rowK_mulVec_eq_zero hcX]
      decide
    rw [one_smul, code_add, h0, code_one]
    rfl

theorem mem_x_of_code_ne (u : Fin 19 → F2)
    (hu : Symp.mk u 0 ∈ Symp.dual tri19.toStabCode.hat) (hc : code u ≠ 512) :
    Symp.mk u 0 ∈ tri19.toStabCode.hat := by
  rw [ColorComplex2D.toStabCode, CSSCode.mem_dual_hat_toStabCode, Symp.x_mk] at hu
  rw [ColorComplex2D.toStabCode, CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
  exact ⟨mem_of_code_ne u hu.1 hc, Submodule.zero_mem _⟩

theorem mem_z_of_code_ne (u : Fin 19 → F2)
    (hu : Symp.mk 0 u ∈ Symp.dual tri19.toStabCode.hat) (hc : code u ≠ 512) :
    Symp.mk 0 u ∈ tri19.toStabCode.hat := by
  rw [ColorComplex2D.toStabCode, CSSCode.mem_dual_hat_toStabCode, Symp.z_mk] at hu
  rw [ColorComplex2D.toStabCode, CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
  refine ⟨Submodule.zero_mem _, ?_⟩
  have hu' : u ∈ tri19.toCSSCode.C_Z.dual := hu.2
  exact mem_of_code_ne u hu' hc

/-! ### The tables of codes -/

/-- The codes of the parts of the flagged errors of the circuit of face `f` that carry its
hooks (the `X` parts of an `X`-type check), for flags `c` and at most `v` faults. -/
def hookTable : ℕ → ℕ → ℕ → List ℕ
  | 0, 1, 1 => [0, 10, 519]
  | 0, 1, 2 => [0, 8, 10, 20, 22, 70, 78, 80, 90, 519, 525, 529, 531, 537, 539, 577, 579, 585, 587]
  | 0, 2, 1 => [0, 80, 529]
  | 0, 2, 2 => [0, 2, 10, 22, 28, 30, 80, 88, 90, 519, 525, 529, 531, 537, 577, 579, 585, 599, 605]
  | 0, 3, 1 => [10, 80, 537]
  | 0, 3, 2 => [0, 8, 10, 20, 22, 30, 80, 88, 90, 519, 525, 529, 537, 539, 577, 579, 587, 599, 605]
  | 1, 1, 1 => [0, 20, 519]
  | 1, 1, 2 => [0, 16, 20, 33, 37, 133, 149, 160, 180, 519, 531, 546, 550, 562, 566, 642, 646, 658,
    662]
  | 1, 2, 1 => [0, 160, 546]
  | 1, 2, 2 => [0, 4, 20, 37, 49, 53, 160, 176, 180, 519, 531, 546, 550, 562, 642, 646, 658, 679,
    691]
  | 1, 3, 1 => [20, 160, 562]
  | 1, 3, 2 => [0, 16, 20, 33, 37, 53, 160, 176, 180, 519, 531, 546, 562, 566, 642, 646, 662, 679,
    691]
  | 2, 1, 1 => [0, 10, 519]
  | 2, 1, 2 => [0, 10, 11, 32, 33, 258, 259, 264, 291, 518, 519, 524, 525, 550, 556, 772, 782, 804,
    814]
  | 2, 2, 1 => [0, 264, 524]
  | 2, 2, 2 => [0, 1, 10, 11, 42, 43, 258, 264, 296, 519, 524, 525, 550, 556, 772, 773, 783, 804,
    814]
  | 2, 3, 1 => [10, 264, 556]
  | 2, 3, 2 => [0, 10, 11, 32, 33, 43, 258, 264, 296, 518, 519, 524, 525, 556, 772, 773, 782, 783,
    814]
  | 3, 1, 1 => [0, 68, 525, 584]
  | 3, 1, 2 => [0, 1, 68, 69, 524, 525, 584, 585]
  | 4, 1, 1 => [0, 2, 531, 656]
  | 4, 1, 2 => [0, 2, 129, 131, 529, 531, 656, 658]
  | 5, 1, 1 => [0, 4, 550, 800]
  | 5, 1, 2 => [0, 4, 258, 262, 546, 550, 800, 804]
  | 6, 1, 1 => [0, 8, 576, 585]
  | 6, 1, 2 => [0, 1, 8, 9, 576, 577, 584, 585]
  | 7, 1, 1 => [0, 16, 640, 658]
  | 7, 1, 2 => [0, 2, 16, 18, 640, 642, 656, 658]
  | 8, 1, 1 => [0, 32, 768, 804]
  | 8, 1, 2 => [0, 4, 32, 36, 768, 772, 800, 804]
  | _, _, _ => []

/-- The codes of the parts of the flagged errors of the circuit of face `f` that carry only
data faults, for flags `c` and at most `v` faults. -/
def dataTable : ℕ → ℕ → ℕ → List ℕ
  | 0, 1, 1 => [0, 525]
  | 0, 1, 2 => [0, 8, 10, 28, 30, 68, 76, 82, 519, 525, 529, 531, 577, 585]
  | 0, 2, 1 => [0, 577]
  | 0, 2, 2 => [0, 8, 30, 68, 70, 76, 80, 82, 519, 525, 529, 531, 577, 585]
  | 0, 3, 1 => [0, 531, 585]
  | 0, 3, 2 => [0, 2, 8, 20, 30, 68, 76, 78, 82, 88, 90, 519, 525, 529, 531, 577, 585]
  | 1, 1, 1 => [0, 531]
  | 1, 1, 2 => [0, 16, 20, 49, 53, 129, 145, 164, 519, 531, 546, 550, 642, 658]
  | 1, 2, 1 => [0, 642]
  | 1, 2, 2 => [0, 16, 53, 129, 133, 145, 160, 164, 519, 531, 546, 550, 642, 658]
  | 1, 3, 1 => [0, 550, 658]
  | 1, 3, 2 => [0, 4, 16, 33, 53, 129, 145, 149, 164, 176, 180, 519, 531, 546, 550, 642, 658]
  | 2, 1, 1 => [0, 525]
  | 2, 1, 2 => [0, 1, 10, 32, 43, 265, 290, 297, 519, 524, 525, 550, 772, 804]
  | 2, 2, 1 => [0, 772]
  | 2, 2, 2 => [0, 32, 43, 259, 264, 265, 290, 297, 519, 524, 525, 550, 772, 804]
  | 2, 3, 1 => [0, 550, 804]
  | 2, 3, 2 => [0, 32, 33, 42, 43, 258, 265, 290, 291, 296, 297, 519, 524, 525, 550, 772, 804]
  | 3, 1, 1 => [0, 524, 585]
  | 3, 1, 2 => [0, 1, 68, 69, 524, 525, 584, 585]
  | 4, 1, 1 => [0, 529, 658]
  | 4, 1, 2 => [0, 2, 129, 131, 529, 531, 656, 658]
  | 5, 1, 1 => [0, 546, 804]
  | 5, 1, 2 => [0, 4, 258, 262, 546, 550, 800, 804]
  | 6, 1, 1 => [0, 577, 584]
  | 6, 1, 2 => [0, 1, 8, 9, 576, 577, 584, 585]
  | 7, 1, 1 => [0, 642, 656]
  | 7, 1, 2 => [0, 2, 16, 18, 640, 642, 656, 658]
  | 8, 1, 1 => [0, 772, 800]
  | 8, 1, 2 => [0, 4, 32, 36, 768, 772, 800, 804]
  | _, _, _ => []

/-- The codes of the parts of weight at most one. -/
def yOne : List ℕ := [0, 519, 524, 525, 529, 531, 546, 550, 576, 577, 584, 585, 640, 642, 656, 658,
  768, 772, 800, 804]

/-- The codes of the parts of weight at most two. -/
def yTwo : List ℕ :=
  [0, 1, 2, 4, 8, 9, 10, 11, 16, 18, 20, 22, 28, 29, 30, 31, 32, 33, 36, 37, 42, 43, 46, 47, 49, 51,
  53, 55, 68, 69, 70, 71, 76, 77, 78, 79, 80, 81, 82, 83, 88, 89, 90, 91, 98, 99, 102, 103, 106,
  107, 110, 111, 129, 131, 133, 135, 140, 141, 142, 143, 145, 147, 149, 151, 156, 157, 158, 159,
  160, 162, 164, 166, 176, 178, 180, 182, 192, 193, 194, 195, 200, 201, 202, 203, 208, 209, 210,
  211, 216, 217, 218, 219, 258, 259, 262, 263, 264, 265, 268, 269, 273, 275, 277, 279, 290, 291,
  294, 295, 296, 297, 300, 301, 305, 307, 309, 311, 320, 321, 324, 325, 328, 329, 332, 333, 352,
  353, 356, 357, 360, 361, 364, 365, 384, 386, 388, 390, 400, 402, 404, 406, 416, 418, 420, 422,
  432, 434, 436, 438, 519, 524, 525, 529, 531, 546, 550, 576, 577, 584, 585, 640, 642, 656, 658,
  768, 772, 800, 804]

/-- The codes of the single qubits. -/
private def codeSingle : List ℕ :=
  [519, 525, 531, 550, 585, 577, 529, 658, 642, 546, 804, 772, 524, 584, 656, 800, 576, 640, 768]

private theorem code_single_eq : ∀ i : Fin 19, code (Pi.single i 1) = codeSingle.getD i 0 := by
  decide +kernel

/-- A list of numbers as the set bits of one number, for fast membership tests. -/
private def bitsOf (l : List ℕ) : ℕ := List.rec 0 (fun a _ r => Nat.lor (Nat.pow 2 a) r) l

private theorem testBit_bitsOf (l : List ℕ) (x : ℕ) : (bitsOf l).testBit x = true ↔ x ∈ l := by
  induction l with
  | nil => simp [bitsOf]
  | cons a l ih =>
    change (2 ^ a ||| bitsOf l).testBit x = true ↔ _
    rw [Nat.testBit_lor, Nat.testBit_two_pow, Bool.or_eq_true, ih, List.mem_cons,
      decide_eq_true_iff, eq_comm]

private theorem notMem_of_bitsOf {l : List ℕ} {x : ℕ} (h : (!(bitsOf l).testBit x) = true) :
    x ∉ l := fun hx => by
  rw [(testBit_bitsOf l x).2 hx] at h
  exact absurd h (by decide)

theorem code_single_mem_yOne : ∀ i : Fin 19, code (Pi.single i (1 : F2)) ∈ yOne := by
  simp only [code_single_eq]
  decide +kernel

theorem code_single_mem_yTwo : ∀ i : Fin 19, code (Pi.single i (1 : F2)) ∈ yTwo := by
  simp only [code_single_eq]
  decide +kernel

theorem code_pair_mem_yTwo :
    ∀ i j : Fin 19, code (Pi.single i (1 : F2) + Pi.single j 1) ∈ yTwo := by
  have h : ∀ i j : Fin 19,
      (bitsOf yTwo).testBit (codeSingle.getD i 0 ^^^ codeSingle.getD j 0) = true := by
    decide +kernel
  intro i j
  rw [code_add, code_single_eq, code_single_eq, ← testBit_bitsOf]
  exact h i j

theorem code_mem_yOne {u : Fin 19 → F2} (hu : hammingNorm u ≤ 1) : code u ∈ yOne := by
  rcases eq_of_hammingNorm_le_one hu with rfl | ⟨i, rfl⟩
  · rw [code_zero]; decide
  · exact code_single_mem_yOne i

theorem code_mem_yTwo {u : Fin 19 → F2} (hu : hammingNorm u ≤ 2) : code u ∈ yTwo := by
  rcases eq_of_hammingNorm_le_two hu with rfl | ⟨i, rfl⟩ | ⟨i, j, -, rfl⟩
  · rw [code_zero]; decide
  · exact code_single_mem_yTwo i
  · exact code_pair_mem_yTwo i j

/-! ### The circuits -/

/-- The qubits of the three hexagons, in the order of the gates. -/
def hexPos : ℕ → Fin 6 → Fin 19
  | 0 => ![0, 1, 2, 4, 5, 6]
  | 1 => ![0, 2, 3, 7, 8, 9]
  | _ => ![0, 1, 3, 10, 11, 12]

/-- The qubits of the six squares (faces `3, …, 8`), in the order of the gates. -/
def sqPos : ℕ → Fin 4 → Fin 19
  | 3 => ![1, 4, 12, 13]
  | 4 => ![2, 6, 7, 14]
  | 5 => ![3, 9, 10, 15]
  | 6 => ![4, 5, 13, 16]
  | 7 => ![7, 8, 14, 17]
  | _ => ![10, 11, 15, 18]

theorem hexPos_injective (f : ℕ) : Function.Injective (hexPos f) := by
  unfold hexPos
  split <;> decide

theorem sqPos_injective (f : ℕ) : Function.Injective (sqPos f) := by
  unfold sqPos
  split <;> decide

/-- The controlled Pauli: `X` for an `X`-type check, `Z` for a `Z`-type check. -/
def ctrlOf (w : ℕ) (isX : Bool) : Symp (Fin w) F2 :=
  if isX then Symp.mk 1 0 else Symp.mk 0 1

/-- The measurement circuit data of hexagon `f`. -/
def hexCirc (f : ℕ) (isX : Bool) : FlagCircuit (Fin 19) 6 :=
  ⟨hexPos f, hexPos_injective f, ctrlOf 6 isX⟩

/-- The measurement circuit data of square `f`. -/
def sqCirc (f : ℕ) (isX : Bool) : FlagCircuit (Fin 19) 4 :=
  ⟨sqPos f, sqPos_injective f, ctrlOf 4 isX⟩

theorem mask_ctrlOf_true {w : ℕ} (p : Fin w → F2) : mask p (ctrlOf w true) = Symp.mk p 0 := by
  simp [mask, ctrlOf]

theorem mask_ctrlOf_false {w : ℕ} (p : Fin w → F2) : mask p (ctrlOf w false) = Symp.mk 0 p := by
  simp [mask, ctrlOf]

/-! ### The tables -/

/-- The code of a transported pattern as the exclusive or of the codes of its qubits. -/
private theorem patCode_eq {w : ℕ} (pos : Fin w → Fin 19) (n : ℕ) :
    patCode pos n = ((List.finRange w).map fun k : Fin w =>
      if n.testBit k then codeSingle.getD (pos k : ℕ) 0 else 0).foldr (· ^^^ ·) 0 := by
  have hx : Symp.x (push pos (Symp.mk (decodeW w n) 0)) =
      ((List.finRange w).map fun k => decodeW w n k • Pi.single (pos k) (1 : F2)).sum := by
    rw [← Fin.sum_univ_def]
    funext i
    simp only [push, LinearMap.coe_mk, AddHom.coe_mk, Symp.x_mk, Finset.sum_apply,
      Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    rw [Finset.sum_filter]
    exact Finset.sum_congr rfl fun k _ => if_congr eq_comm rfl rfl
  rw [patCode, hx]
  induction List.finRange w with
  | nil => exact code_zero
  | cons k L ih =>
    have hk : code (decodeW w n k • Pi.single (pos k) (1 : F2)) =
        if n.testBit k then codeSingle.getD (pos k : ℕ) 0 else 0 := by
      by_cases h : n.testBit k
      · rw [ite_eq_left h, ← code_single_eq, decodeW, ite_eq_left h, one_smul]
      · rw [ite_eq_right h, ← code_zero, decodeW, ite_eq_right h, zero_smul]
    rw [List.map_cons, List.sum_cons, code_add, ih, List.map_cons, List.foldr_cons, hk]

theorem hex_hook_table : ∀ f : Fin 3, ∀ fc : Fin 4, ∀ m v : Fin 3, 1 ≤ m.val → m.val ≤ v.val →
    ∀ n : Fin 64, (TwoFlag.hookMask fc m).testBit n = true →
      patCode (hexPos f) n ∈ hookTable f fc v := by
  have h : ∀ f : Fin 3, ∀ fc : Fin 4, ∀ m v : Fin 3, 1 ≤ m.val → m.val ≤ v.val →
      ((List.range 64).all fun n => !(TwoFlag.hookMask fc m).testBit n ||
        (bitsOf (hookTable f fc v)).testBit (((List.finRange 6).map fun k : Fin 6 =>
          if n.testBit k then codeSingle.getD (hexPos f k : ℕ) 0 else 0).foldr (· ^^^ ·) 0)) =
        true := by
    decide +kernel
  intro f fc m v h1 h2 n hn
  have h3 := List.all_eq_true.1 (h f fc m v h1 h2) n (List.mem_range.2 n.isLt)
  rw [hn, Bool.not_true, Bool.false_or] at h3
  rw [patCode_eq, ← testBit_bitsOf]
  exact h3

theorem hex_data_table : ∀ f : Fin 3, ∀ fc : Fin 4, ∀ m v : Fin 3, 1 ≤ m.val → m.val ≤ v.val →
    ∀ n : Fin 64, (TwoFlag.dataMask fc m).testBit n = true →
      patCode (hexPos f) n ∈ dataTable f fc v := by
  have h : ∀ f : Fin 3, ∀ fc : Fin 4, ∀ m v : Fin 3, 1 ≤ m.val → m.val ≤ v.val →
      ((List.range 64).all fun n => !(TwoFlag.dataMask fc m).testBit n ||
        (bitsOf (dataTable f fc v)).testBit (((List.finRange 6).map fun k : Fin 6 =>
          if n.testBit k then codeSingle.getD (hexPos f k : ℕ) 0 else 0).foldr (· ^^^ ·) 0)) =
        true := by
    decide +kernel
  intro f fc m v h1 h2 n hn
  have h3 := List.all_eq_true.1 (h f fc m v h1 h2) n (List.mem_range.2 n.isLt)
  rw [hn, Bool.not_true, Bool.false_or] at h3
  rw [patCode_eq, ← testBit_bitsOf]
  exact h3

theorem sq_hook_table : ∀ f : Fin 6, ∀ m v : Fin 3, 1 ≤ m.val → m.val ≤ v.val →
    ∀ n : Fin 16, (FlagCircuit.sqHookMask m).testBit n = true →
      patCode (sqPos (f + 3)) n ∈ hookTable (f + 3) 1 v := by
  simp only [patCode_eq]
  decide +kernel

theorem sq_data_table : ∀ f : Fin 6, ∀ m v : Fin 3, 1 ≤ m.val → m.val ≤ v.val →
    ∀ n : Fin 16, (FlagCircuit.sqDataMask m).testBit n = true →
      patCode (sqPos (f + 3)) n ∈ dataTable (f + 3) 1 v := by
  simp only [patCode_eq]
  decide +kernel

/-! ### The protocol data -/

/-- The flag of the one-flag circuit as a pair of flags. -/
def emb (b : F2) : Fin 2 → F2 := ![b, 0]

theorem emb_eq_zero (b : F2) : emb b = 0 ↔ b = 0 := by
  constructor
  · intro h
    simpa [emb] using congrFun h 0
  · rintro rfl
    funext i
    fin_cases i <;> rfl

/-- The fault types: generators `j` and `j + 9` measure face `j`; faces `0, 1, 2` are
hexagons. -/
def Ψ (j : ℕ) : Type := if j % 9 < 3 then TwoFlagFaults 6 else FlagFaults 4

/-- Generator `j`: an `X`-type check for `j < 9`, a `Z`-type check for `9 ≤ j < 18`, of face
`j % 9`. -/
def isX (j : ℕ) : Bool := decide (j < 9)

/-- The flag gadget of generator `j`: two interleaved flags on a hexagon, one flag on a
square. -/
def gadget (j : ℕ) : FlagGadget (Fin 19) (Ψ j) (Fin 2 → F2) :=
  if h : j % 9 < 3 then
    _root_.cast (congrArg (fun T => FlagGadget (Fin 19) T (Fin 2 → F2))
      (show TwoFlagFaults 6 = Ψ j by simp only [Ψ, h, ↓reduceIte]))
      (hexCirc (j % 9) (isX j)).twoFlagGadget
  else
    _root_.cast (congrArg (fun T => FlagGadget (Fin 19) T (Fin 2 → F2))
      (show FlagFaults 4 = Ψ j by simp only [Ψ, h, ↓reduceIte]))
      ((sqCirc (j % 9) (isX j)).flagGadget.mapFlag emb)

/-- The measured Pauli of generator `j`. -/
def pauliOf (j : ℕ) : Symp (Fin 19) F2 :=
  if j % 9 < 3 then (hexCirc (j % 9) (isX j)).pauli else (sqCirc (j % 9) (isX j)).pauli

/-- The flagged errors of generator `j`, for nontrivial flags and at most two faults. -/
def flagged (j : ℕ) (c : Fin 2 → F2) (v : ℕ) : Set (Symp (Fin 19) F2) :=
  if j < 18 ∧ c ≠ 0 ∧ v ≤ 2 then
    (if j % 9 < 3 then (hexCirc (j % 9) (isX j)).twoFlagErrors c v
      else {h | ∃ b, emb b = c ∧ h ∈ (sqCirc (j % 9) (isX j)).flaggedErrors b v})
  else ∅

/-- The codes of the `X` parts of the flagged errors. -/
def PX (j : ℕ) (c : Fin 2 → F2) (v : ℕ) : List ℕ :=
  if j < 9 then hookTable (j % 9) (fcode c) v
  else if j < 18 then dataTable (j % 9) (fcode c) v else []

/-- The codes of the `Z` parts of the flagged errors. -/
def PZ (j : ℕ) (c : Fin 2 → F2) (v : ℕ) : List ℕ :=
  if j < 9 then dataTable (j % 9) (fcode c) v
  else if j < 18 then hookTable (j % 9) (fcode c) v else []

/-! ### The gadgets -/

theorem gadget_isTFlag {j : ℕ} (hj : j < 18) :
    (gadget j).IsTFlag (pauliOf j) 2 (flagged j) := by
  unfold gadget pauliOf
  by_cases h : j % 9 < 3
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    refine FlagGadget.IsTFlag.cast (by simp only [Ψ, h, ↓reduceIte])
      (((hexCirc (j % 9) (isX j)).twoFlagGadget_isTFlag (Or.inr rfl)).mono
        fun c v hc hv x hx => ?_)
    simp only [flagged, hj, ne_eq, hc, not_false_eq_true, hv, and_self, ↓reduceIte, h]
    exact hx
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    refine FlagGadget.IsTFlag.cast (by simp only [Ψ, h, ↓reduceIte])
      ((((sqCirc (j % 9) (isX j)).flagGadget_isTFlag_two le_rfl).mapFlag emb_eq_zero).mono
        fun c v hc hv x hx => ?_)
    simp only [flagged, hj, ne_eq, hc, not_false_eq_true, hv, and_self, ↓reduceIte, h]
    exact hx

theorem fcode_lt (c : Fin 2 → F2) : fcode c < 4 := by
  have h0 := ZMod.val_lt (c 0)
  have h1 := ZMod.val_lt (c 1)
  simp only [fcode]
  omega

/-! ### The codes of the parts of the flagged errors -/

/-- **The parts of the flagged errors lie in the tables.** -/
theorem codes_mem {j : ℕ} {c : Fin 2 → F2} {v : ℕ} {h : Symp (Fin 19) F2}
    (hh : h ∈ flagged j c v) : code (Symp.x h) ∈ PX j c v ∧ code (Symp.z h) ∈ PZ j c v := by
  unfold flagged at hh
  split_ifs at hh with hcond hhex
  · obtain ⟨hj, hc, hv⟩ := hcond
    obtain ⟨φ, hcount, rfl, rfl⟩ := hh
    obtain ⟨m, hm1, hmv, hx1, hz1, hx2, hz2⟩ := TwoFlagFaults.patterns φ (by omega) hc
    rw [code_x_push, code_z_push]
    have hmv' : m ≤ v := hcount ▸ hmv
    have hm3 : m < 3 := by omega
    have hv3 : v < 3 := by omega
    have tH := hex_hook_table ⟨j % 9, hhex⟩ ⟨fcode φ.flag, fcode_lt _⟩ ⟨m, hm3⟩ ⟨v, hv3⟩ hm1 hmv'
    have tD := hex_data_table ⟨j % 9, hhex⟩ ⟨fcode φ.flag, fcode_lt _⟩ ⟨m, hm3⟩ ⟨v, hv3⟩ hm1 hmv'
    by_cases hjX : j < 9
    · have hX : isX j = true := by simp [isX, hjX]
      simp only [hexCirc, hX, mask_ctrlOf_true, map_add, Symp.x_mk, Symp.z_mk, zero_add, PX, PZ,
        hjX, ↓reduceIte]
      exact ⟨tH ⟨_, encW_lt (w := 6) _⟩ hx1, tD ⟨_, encW_lt (w := 6) _⟩ hz2⟩
    · have hX : isX j = false := by simp [isX, hjX]
      simp only [hexCirc, hX, mask_ctrlOf_false, map_add, Symp.x_mk, Symp.z_mk, zero_add, PX, PZ,
        hjX, hj, ↓reduceIte]
      exact ⟨tD ⟨_, encW_lt (w := 6) _⟩ hx2, tH ⟨_, encW_lt (w := 6) _⟩ hz1⟩
  · obtain ⟨hj, hc, hv⟩ := hcond
    obtain ⟨b, rfl, φ, hcount, hflag, rfl⟩ := hh
    have hb : b = 1 := by
      rcases F2.eq_zero_or_eq_one b with rfl | h1
      · exact absurd ((emb_eq_zero 0).2 rfl) hc
      · exact h1
    subst hb
    obtain ⟨m, hm1, hmv, hx1, hz1, hx2, hz2⟩ :=
      FlagFaults.patterns_four φ (by omega) (by rw [hflag]; exact one_ne_zero)
    have hfc : fcode (emb 1) = 1 := rfl
    have hf3 : j % 9 - 3 + 3 = j % 9 := by omega
    have hmv' : m ≤ v := hcount ▸ hmv
    have hH := sq_hook_table ⟨j % 9 - 3, by omega⟩ ⟨m, by omega⟩ ⟨v, by omega⟩ hm1 hmv'
    have hD := sq_data_table ⟨j % 9 - 3, by omega⟩ ⟨m, by omega⟩ ⟨v, by omega⟩ hm1 hmv'
    simp only [hf3] at hH hD
    rw [code_x_push, code_z_push]
    by_cases hjX : j < 9
    · have hX : isX j = true := by simp [isX, hjX]
      simp only [sqCirc, hX, mask_ctrlOf_true, map_add, Symp.x_mk, Symp.z_mk, zero_add, PX, PZ,
        hjX, ↓reduceIte, hfc]
      exact ⟨hH ⟨_, encW_lt (w := 4) _⟩ hx1, hD ⟨_, encW_lt (w := 4) _⟩ hz2⟩
    · have hX : isX j = false := by simp [isX, hjX]
      simp only [sqCirc, hX, mask_ctrlOf_false, map_add, Symp.x_mk, Symp.z_mk, zero_add, PX, PZ,
        hjX, hj, ↓reduceIte, hfc]
      exact ⟨hD ⟨_, encW_lt (w := 4) _⟩ hx2, hH ⟨_, encW_lt (w := 4) _⟩ hz1⟩
  · exact absurd hh (Set.notMem_empty _)

/-! ### The finite conditions -/

theorem nil_cond : ∀ a ∈ yTwo, ∀ b ∈ yTwo, a ^^^ b ≠ 512 := by
  have h := List.all_eq_true.1
    (show yTwo.all (fun a => !(bitsOf yTwo).testBit (a ^^^ 512)) = true by decide +kernel)
  intro a ha b hb hab
  refine notMem_of_bitsOf (h a ha) ?_
  rw [← hab, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  exact hb

theorem PX_eq_nil {j : ℕ} (hj : ¬ j < 18) (c : Fin 2 → F2) (v : ℕ) : PX j c v = [] := by
  simp [PX, hj, show ¬ j < 9 by omega]

theorem PZ_eq_nil {j : ℕ} (hj : ¬ j < 18) (c : Fin 2 → F2) (v : ℕ) : PZ j c v = [] := by
  simp [PZ, hj, show ¬ j < 9 by omega]

/-- `PX` with the flag value as a number. -/
private def PXn (j fc v : ℕ) : List ℕ :=
  if j < 9 then hookTable (j % 9) fc v
  else if j < 18 then dataTable (j % 9) fc v else []

/-- `PZ` with the flag value as a number. -/
private def PZn (j fc v : ℕ) : List ℕ :=
  if j < 9 then dataTable (j % 9) fc v
  else if j < 18 then hookTable (j % 9) fc v else []

/-- The conditions on the codes `L1`, `L2` of the flagged errors of one generator and flag value
for at most one and two faults, with membership tested on bits. -/
private def singleCheck (L1 L2 : List ℕ) : Bool :=
  (L1.all fun a => L1.all fun b => !(bitsOf yTwo).testBit (a ^^^ b ^^^ 512)) &&
  (L1.all fun a => L2.all fun b => !(bitsOf yOne).testBit (a ^^^ b ^^^ 512)) &&
  L2.all fun a => !(bitsOf L2).testBit (a ^^^ 512)

private theorem of_singleCheck {L1 L2 : List ℕ} (h : singleCheck L1 L2 = true) :
    (∀ a ∈ L1, ∀ b ∈ L1, a ^^^ b ^^^ 512 ∉ yTwo) ∧
    (∀ a ∈ L1, ∀ b ∈ L2, a ^^^ b ^^^ 512 ∉ yOne) ∧
    (∀ a ∈ L2, ∀ b ∈ L2, a ^^^ b ≠ 512) := by
  simp only [singleCheck, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun a ha b hb => notMem_of_bitsOf (h.1.1 a ha b hb),
    fun a ha b hb => notMem_of_bitsOf (h.1.2 a ha b hb), fun a ha b hb hab => ?_⟩
  refine notMem_of_bitsOf (h.2 a ha) ?_
  rw [← hab, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  exact hb

theorem PX_single : ∀ j : Fin 18, ∀ c : Fin 2 → F2,
    (∀ a ∈ PX j c 1, ∀ b ∈ PX j c 1, a ^^^ b ^^^ 512 ∉ yTwo) ∧
    (∀ a ∈ PX j c 1, ∀ b ∈ PX j c 2, a ^^^ b ^^^ 512 ∉ yOne) ∧
    (∀ a ∈ PX j c 2, ∀ b ∈ PX j c 2, a ^^^ b ≠ 512) := by
  have h : ∀ j : Fin 18, ∀ fc : Fin 4, singleCheck (PXn j fc 1) (PXn j fc 2) = true := by
    decide +kernel
  exact fun j c => of_singleCheck (h j ⟨_, fcode_lt c⟩)

theorem PZ_single : ∀ j : Fin 18, ∀ c : Fin 2 → F2,
    (∀ a ∈ PZ j c 1, ∀ b ∈ PZ j c 1, a ^^^ b ^^^ 512 ∉ yTwo) ∧
    (∀ a ∈ PZ j c 1, ∀ b ∈ PZ j c 2, a ^^^ b ^^^ 512 ∉ yOne) ∧
    (∀ a ∈ PZ j c 2, ∀ b ∈ PZ j c 2, a ^^^ b ≠ 512) := by
  have h : ∀ j : Fin 18, ∀ fc : Fin 4, singleCheck (PZn j fc 1) (PZn j fc 2) = true := by
    decide +kernel
  exact fun j c => of_singleCheck (h j ⟨_, fcode_lt c⟩)

/-- The sums `a ^^^ b` of two codes in the table `P j fc 1` of one fault, over all generators
`j` and flag values `fc`. -/
private def pairSums (P : ℕ → ℕ → ℕ → List ℕ) : List ℕ :=
  (List.range 18).flatMap fun j => (List.range 4).flatMap fun fc =>
    (P j fc 1).flatMap fun a => (P j fc 1).map fun b => a ^^^ b

private theorem mem_pairSums {P : ℕ → ℕ → ℕ → List ℕ} {j fc a b : ℕ} (hj : j < 18)
    (hfc : fc < 4) (ha : a ∈ P j fc 1) (hb : b ∈ P j fc 1) : a ^^^ b ∈ pairSums P := by
  simp only [pairSums, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨j, hj, fc, hfc, a, ha, b, hb, rfl⟩

/-- If no two sums of `pairSums P` differ by `512`, then the pair condition holds: a sum
`a ^^^ b ^^^ a' ^^^ 512` in `P j' fc' 1` would make `a ^^^ b` and its sum with `a'` such a pair. -/
private theorem pair_of_check {P : ℕ → ℕ → ℕ → List ℕ}
    (h : ((pairSums P).all fun x => !(bitsOf (pairSums P)).testBit (x ^^^ 512)) = true)
    {j fc j' fc' : ℕ} (hj : j < 18) (hfc : fc < 4) (hj' : j' < 18) (hfc' : fc' < 4) :
    ∀ a ∈ P j fc 1, ∀ b ∈ P j fc 1, ∀ a' ∈ P j' fc' 1, a ^^^ b ^^^ a' ^^^ 512 ∉ P j' fc' 1 := by
  intro a ha b hb a' ha' hmem
  refine notMem_of_bitsOf (List.all_eq_true.1 h _ (mem_pairSums hj hfc ha hb)) ?_
  have h2 := mem_pairSums hj' hfc' ha' hmem
  rwa [show a ^^^ b ^^^ a' ^^^ 512 = a' ^^^ (a ^^^ b ^^^ 512) by ac_rfl, ← Nat.xor_assoc,
    Nat.xor_self, Nat.zero_xor] at h2

theorem PX_pair : ∀ j : Fin 18, ∀ c : Fin 2 → F2, ∀ j' : Fin 18, ∀ c' : Fin 2 → F2,
    ∀ a ∈ PX j c 1, ∀ b ∈ PX j c 1, ∀ a' ∈ PX j' c' 1, a ^^^ b ^^^ a' ^^^ 512 ∉ PX j' c' 1 :=
  fun j c j' c' => pair_of_check (P := PXn) (by decide +kernel) j.isLt (fcode_lt c) j'.isLt
    (fcode_lt c')

theorem PZ_pair : ∀ j : Fin 18, ∀ c : Fin 2 → F2, ∀ j' : Fin 18, ∀ c' : Fin 2 → F2,
    ∀ a ∈ PZ j c 1, ∀ b ∈ PZ j c 1, ∀ a' ∈ PZ j' c' 1, a ^^^ b ^^^ a' ^^^ 512 ∉ PZ j' c' 1 :=
  fun j c j' c' => pair_of_check (P := PZn) (by decide +kernel) j.isLt (fcode_lt c) j'.isLt
    (fcode_lt c')

theorem codeConditions_X : CodeConditions 512 yOne yTwo PX where
  nil := nil_cond
  one_one j c := by
    by_cases hj : j < 18
    · exact (PX_single ⟨j, hj⟩ c).1
    · simp [PX_eq_nil hj]
  one_two j c := by
    by_cases hj : j < 18
    · exact (PX_single ⟨j, hj⟩ c).2.1
    · simp [PX_eq_nil hj]
  two_two j c := by
    by_cases hj : j < 18
    · exact (PX_single ⟨j, hj⟩ c).2.2
    · simp [PX_eq_nil hj]
  pair j c j' c' := by
    by_cases hj : j < 18
    · by_cases hj' : j' < 18
      · exact PX_pair ⟨j, hj⟩ c ⟨j', hj'⟩ c'
      · simp [PX_eq_nil hj']
    · simp [PX_eq_nil hj]

theorem codeConditions_Z : CodeConditions 512 yOne yTwo PZ where
  nil := nil_cond
  one_one j c := by
    by_cases hj : j < 18
    · exact (PZ_single ⟨j, hj⟩ c).1
    · simp [PZ_eq_nil hj]
  one_two j c := by
    by_cases hj : j < 18
    · exact (PZ_single ⟨j, hj⟩ c).2.1
    · simp [PZ_eq_nil hj]
  two_two j c := by
    by_cases hj : j < 18
    · exact (PZ_single ⟨j, hj⟩ c).2.2
    · simp [PZ_eq_nil hj]
  pair j c j' c' := by
    by_cases hj : j < 18
    · by_cases hj' : j' < 18
      · exact PZ_pair ⟨j, hj⟩ c ⟨j', hj'⟩ c'
      · simp [PZ_eq_nil hj']
    · simp [PZ_eq_nil hj]

/-- **The flagged errors of the circuits are distinguishable for two faults** on the
`[[19, 1, 5]]` color code. -/
theorem flagDistinguishable : FlagDistinguishable tri19.toStabCode.hat flagged 2 :=
  flagDistinguishable_two_of_codes tri19.toCSSCode.isCSSSplit code_add code_add
    (fun _ => code_mem_yOne) (fun _ => code_mem_yTwo) (fun _ => code_mem_yOne)
    (fun _ => code_mem_yTwo) (fun _ _ _ _ hh => (codes_mem hh).1)
    (fun _ _ _ _ hh => (codes_mem hh).2) codeConditions_X codeConditions_Z mem_x_of_code_ne
    mem_z_of_code_ne

/-! ### The measured Paulis -/

theorem pauliOf_rows : ∀ f : Fin 9, pauliOf f = Symp.mk (tri19.checkMatrix.row f) 0 ∧
    pauliOf (f + 9) = Symp.mk 0 (tri19.checkMatrix.row f) := by
  decide +kernel

theorem span_pauliOf :
    Submodule.span F2 (Set.range fun j : Fin 18 => pauliOf j) = tri19.toStabCode.hat := by
  refine span_eq_hat_ofCheck tri19.checkMatrix tri19.checkMatrix
    tri19.checkMatrix_mul_transpose_eq_zero _ ?_ (fun k => ⟨⟨k, by omega⟩, (pauliOf_rows k).1⟩)
    (fun k => ⟨⟨k + 9, by omega⟩, (pauliOf_rows k).2⟩)
  rintro _ ⟨j, rfl⟩
  change pauliOf j ∈ (CSSCode.ofCheck _ _ _).toStabCode.hat
  rw [CSSCode.mem_hat_toStabCode]
  by_cases hj : j.val < 9
  · rw [(pauliOf_rows ⟨j, hj⟩).1, Symp.x_mk, Symp.z_mk]
    exact ⟨LinearCode.row_mem_ofGenerator _ _, Submodule.zero_mem _⟩
  · have h := (pauliOf_rows ⟨j - 9, by omega⟩).2
    rw [show ((⟨j - 9, by omega⟩ : Fin 9) : ℕ) + 9 = j by simp; omega] at h
    rw [h, Symp.x_mk, Symp.z_mk]
    exact ⟨Submodule.zero_mem _, LinearCode.row_mem_ofGenerator _ _⟩

/-! ### Fault-tolerant error correction -/

/-- **Flag fault-tolerant error correction of the `[[19, 1, 5]]` color code for two faults.**
The eighteen checks are measured with two flag qubits on the hexagons (`X`- and `Z`-type,
interleaved flags) and one flag qubit on the squares; the block-restart protocol with blocks of
nine rounds and at most three blocks satisfies ECRP and ECCP for two faults. -/
theorem flagShorEC_isFTEC :
    (flagShorEC gadget 18 pauliOf flagged 2 9 3).IsFTEC tri19.toStabCode.hat 2 :=
  PauliFrame.flagShorEC_isFTEC (tri19.toStabCode.hat_le_dual) span_pauliOf
    (fun _ hj => gadget_isTFlag hj) flagDistinguishable le_rfl le_rfl

end Tri19Flag

end PauliFrame
