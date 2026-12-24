/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagScheduleCheck

/-!
# Flag fault-tolerant error correction of the `[[17, 1, 5]]` color code for two faults

The `4.8.8` triangular color code `ColorCode2D.tri17` has one octagon and seven squares; each
face carries an `X`-type and a `Z`-type check. The octagon is measured with three flags
(`PauliFrame.threeFlagEight`: flag `j` is opened after gate `j` and closed after gate `j + 4`),
the squares with the two-ancilla circuit of Chao and Reichardt. With the block-restart protocol
of `FTQCLean.FT.FlagShorEC` this gives fault-tolerant error correction (ECRP and ECCP) for two
faults (`Tri17Flag.flagShorEC_isFTEC`), without hypotheses.

The proof follows `FTQCLean.FT.FlagColorCode`: the flagged patterns of the octagon circuit are
given by a finite core (`ThreeFlag.core_masks`), the parts of the flagged errors by their codes
(syndrome and parity, below `512`), and a part with trivial syndrome is a stabilizer unless its
code is `256` (`Tri17Flag.mem_of_code_ne`). The gate orders are those of the faces in
`ColorCode2D.tri17`; a computer search (not part of the proof) finds that about half of the
gate orders of the octagon fail.

## Main statements

* `PauliFrame.ThreeFlag.core_masks`: the flagged patterns of at most two faults on the octagon.
* `PauliFrame.Tri17Flag.flagDistinguishable`: flag distinguishability for two faults.
* `PauliFrame.Tri17Flag.flagShorEC_isFTEC`: flag FT error correction for two faults.

Source: C. Chamberland, M. E. Beverland, *Flag fault-tolerant error correction with arbitrary
distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246; the two-ancilla circuit: R. Chao,
B. W. Reichardt, Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329.
-/

open Finset

namespace PauliFrame

namespace ThreeFlag

/-- The flag value as a number: flag `j` at place `2 ^ j`. -/
def fcode3 (c : Fin 3 → F2) : ℕ := (c 0).val + 2 * (c 1).val + 4 * (c 2).val

theorem fcode3_lt (c : Fin 3 → F2) : fcode3 c < 8 := by
  have h0 := ZMod.val_lt (c 0)
  have h1 := ZMod.val_lt (c 1)
  have h2 := ZMod.val_lt (c 2)
  simp only [fcode3]
  omega

/-- The hook patterns (as bits of a number indexed by the pattern) of `m ∈ {1, 2}` faults with
flags `c` on eight gates with three flags, data faults on the faulty gates included. -/
def hookMask (c m : ℕ) : ℕ :=
  if m = 1 then
    (match c with
      | 1 => 36185027886661311069865932815214971204146870208012676262330495002472853012481
      | 2 => 1
      | 3 => 7689318425915528602346510723233181380881209919202693705745230188025481265152
      | 4 => 6277101735386680764176071790128604879565730051895802724353
      | 6 => 26959946673427741530053695850855420096844810838642927925567644762112
      | 7 => 454079722607991439853547252357945145587294035134178494777825274835813531648
      | _ => 0)
  else if m = 2 then
    (match c with
      | 1 => 110958547816215262478380247055266044909841124199354379321351395675255546642719
      | 2 => 94533385380862621843452491009802808122029400882278094199977431808631290003799
      | 3 => 53855382739948083815545828266641701317508328812265943768551650725360933273805
      | 4 => 86844066954947506362279593027038941862723101180392104751003221786658091372823
      | 5 => 36639107609269302515996581802959597114016574272938252906512191559144254210049
      | 6 => 454087217473578035182124645644112827196695004029355196306756188884655165521
      | 7 => 10443840521835873581304979173670398136489200387979601686911102704473325224128
      | _ => 0)
  else 0

/-- The patterns of the data faults on the faulty gates, for `m ∈ {1, 2}` faults with flags `c`
on eight gates with three flags. -/
def dataMask (c m : ℕ) : ℕ :=
  if m = 1 then
    (match c with
      | 1 => 5
      | 2 => 1
      | 3 => 17
      | 4 => 18446744073709551617
      | 6 => 4294967297
      | 7 => 65793
      | _ => 0)
  else if m = 2 then
    (match c with
      | 1 => 1701411834604692317409107040123352319327
      | 2 => 340282367000166625996085689103316746583
      | 3 => 5784800237655955092839149073164957454711
      | 4 => 6277101735386680764176071790207834256152455600687782367511
      | 5 => 92233720441562267925
      | 6 => 1461501637671185285203851458712368991428227171607
      | 7 => 22388197766829304327859767327787673800087319
      | _ => 0)
  else 0

theorem dataMask_zero (c : ℕ) : dataMask c 0 = 0 := rfl

set_option maxHeartbeats 0 in
-- The kernel enumerates every fault configuration of at most two locations.
set_option synthInstance.maxHeartbeats 0 in
set_option synthInstance.maxSize 4096 in
/-- **The flagged patterns** of at most two faults on eight gates with three flags, the faults
given by their supports as in `FlagSchedule.Core`: the hook pattern with data faults on the
faulty gates `D`, and the data faults alone, lie in the tables `hookMask`, `dataMask` of the
flags and the number of faults. -/
theorem core_masks : ∀ S : Finset (Fin 8), S.card ≤ 2 → ∀ T ∈ S.powerset,
    ∀ R : Finset (Fin 6), S.card + R.card ≤ 2 →
    ∀ P Q : Finset (Fin 3), S.card + R.card + P.card + Q.card ≤ 2 →
    ∀ A ∈ R.powerset, ∀ B ∈ R.powerset, A ∪ B = R →
    threeFlagEight.flagOf (FlagSchedule.ind T) (FlagSchedule.ind A) (FlagSchedule.ind B)
      (FlagSchedule.ind P) (FlagSchedule.ind Q) ≠ 0 → ∀ D ∈ S.powerset,
    (hookMask (fcode3 (threeFlagEight.flagOf (FlagSchedule.ind T) (FlagSchedule.ind A)
      (FlagSchedule.ind B) (FlagSchedule.ind P) (FlagSchedule.ind Q)))
      (S.card + R.card + P.card + Q.card)).testBit
        (encW (threeFlagEight.hookPatOf (FlagSchedule.ind T) (FlagSchedule.ind A) +
          indPat D)) = true ∧
    (dataMask (fcode3 (threeFlagEight.flagOf (FlagSchedule.ind T) (FlagSchedule.ind A)
      (FlagSchedule.ind B) (FlagSchedule.ind P) (FlagSchedule.ind Q)))
      (S.card + R.card + P.card + Q.card)).testBit (encW (indPat D)) = true := by
  -- The table check of `FlagSchedule` for each number `m` of faults, with the tables for `m`.
  have hN : ∀ m ≤ 2, threeFlagEight.tableN m (fun f => hookMask f m) (fun f => dataMask f m) =
      true := by
    intro m hm
    interval_cases m <;> decide +kernel
  intro S _ T hT R _ P Q hc A hA B hB hAB hfl D hD
  rw [mem_powerset] at hT hA hB hD
  -- The faults as a fault configuration of the circuit: ancilla faults `T` and data faults `D`
  -- after the gates, faults `A`, `B` after the flag gates, `P`, `Q` on the flags.
  let φ : SchedFaults 8 3 6 := ⟨0, FlagSchedule.ind P, Symp.mk (FlagSchedule.ind T) 0,
    Symp.mk (indPat D) 0, Symp.mk (FlagSchedule.ind A) 0, Symp.mk (FlagSchedule.ind B) 0, 0,
    FlagSchedule.ind Q⟩
  have hS : Symp.support φ.gateA ∪ Symp.support φ.gateData ⊆ S := fun k hk => by
    simp only [φ, mem_union, Symp.mem_support, Symp.mk_inl, Symp.mk_inr, Pi.zero_apply, ne_eq,
      not_true_eq_false, or_false, FlagSchedule.ind, indPat, ite_eq_right_iff, one_ne_zero,
      imp_false, not_not] at hk
    exact hk.elim (fun h => hT h) fun h => hD h
  have hR : Symp.support φ.cnotA ∪ Symp.support φ.cnotF ⊆ R := fun k hk => by
    simp only [φ, mem_union, Symp.mem_support, Symp.mk_inl, Symp.mk_inr, Pi.zero_apply, ne_eq,
      not_true_eq_false, or_false, FlagSchedule.ind, ite_eq_right_iff, one_ne_zero, imp_false,
      not_not] at hk
    exact hk.elim (fun h => hA h) fun h => hB h
  have hcount : φ.count ≤ S.card + R.card + P.card + Q.card := by
    have h0 : hammingNorm ![(0 : F2), 0] = 0 := by decide
    have := card_le_card hS
    have := card_le_card hR
    simp only [SchedFaults.count, φ, h0, FlagSchedule.hammingNorm_ind] at *
    omega
  have hfc : ∀ c : Fin 3 → F2, fcode3 c = encW c := fun c => by
    simp only [fcode3, encW, Fin.sum_univ_three]
    norm_num
    ring
  obtain ⟨h1, -, h2, -⟩ := FlagSchedule.patterns_of_tableN (hN _ (by omega)) φ hcount hfl
  rw [hfc]
  exact ⟨h1, h2⟩

end ThreeFlag

/-- The parts of the flagged errors of at most two faults of the octagon circuit with three
flags, as patterns in the tables of the finite core. -/
theorem SchedFaults.patterns (φ : SchedFaults 8 3 6) (h2 : φ.count ≤ 2)
    (hfl : FlagCircuit.schedFlag threeFlagEight φ ≠ 0) :
    ∃ m, 1 ≤ m ∧ m ≤ φ.count ∧
      (ThreeFlag.hookMask (ThreeFlag.fcode3 (FlagCircuit.schedFlag threeFlagEight φ)) m).testBit
        (encW (FlagCircuit.schedHook threeFlagEight φ + Symp.x φ.gateData)) ∧
      (ThreeFlag.hookMask (ThreeFlag.fcode3 (FlagCircuit.schedFlag threeFlagEight φ)) m).testBit
        (encW (FlagCircuit.schedHook threeFlagEight φ + Symp.z φ.gateData)) ∧
      (ThreeFlag.dataMask (ThreeFlag.fcode3 (FlagCircuit.schedFlag threeFlagEight φ)) m).testBit
        (encW (Symp.x φ.gateData)) ∧
      (ThreeFlag.dataMask (ThreeFlag.fcode3 (FlagCircuit.schedFlag threeFlagEight φ)) m).testBit
        (encW (Symp.z φ.gateData)) := by
  set S := Symp.support φ.gateA ∪ Symp.support φ.gateData with hS
  have hcount : φ.count = hammingNorm ![φ.prepA, φ.flipA] + hammingNorm φ.prepF +
      hammingNorm φ.flipF + S.card + (Symp.support φ.cnotA ∪ Symp.support φ.cnotF).card := rfl
  have h3 := SchedFaults.nzc_le φ
  rw [FlagSchedule.nzc_eq] at h3
  have hP : (univ.filter fun j => φ.prepF j ≠ 0).card = hammingNorm φ.prepF := rfl
  have hQ : (univ.filter fun j => φ.flipF j ≠ 0).card = hammingNorm φ.flipF := rfl
  have hT : (univ.filter fun k => Symp.x φ.gateA k ≠ 0) ∈ S.powerset :=
    Finset.mem_powerset.2 fun k hk => Finset.mem_union_left _
      (Symp.mem_support.2 (Or.inl (Finset.mem_filter.1 hk).2))
  have hcore := ThreeFlag.core_masks S (by omega) _ hT _ (by omega)
    (univ.filter fun j => φ.prepF j ≠ 0) (univ.filter fun j => φ.flipF j ≠ 0) (by omega)
    (univ.filter fun c => Symp.x φ.cnotA c ≠ 0) (Finset.mem_powerset.2 Finset.subset_union_left)
    (univ.filter fun c => Symp.x φ.cnotF c ≠ 0) (Finset.mem_powerset.2 Finset.subset_union_right)
    rfl
  simp only [FlagSchedule.ind_support] at hcore
  have hcore := hcore hfl
  have hDx : (univ.filter fun k => Symp.x φ.gateData k ≠ 0) ∈ S.powerset :=
    Finset.mem_powerset.2 fun k hk => Finset.mem_union_right _
      (Symp.mem_support.2 (Or.inl (Finset.mem_filter.1 hk).2))
  have hDz : (univ.filter fun k => Symp.z φ.gateData k ≠ 0) ∈ S.powerset :=
    Finset.mem_powerset.2 fun k hk => Finset.mem_union_right _
      (Symp.mem_support.2 (Or.inr (Finset.mem_filter.1 hk).2))
  obtain ⟨h1, h2⟩ := hcore _ hDx
  obtain ⟨h3', h4⟩ := hcore _ hDz
  rw [hP, hQ] at h1 h2 h3' h4
  refine ⟨S.card + ((univ.filter fun c => Symp.x φ.cnotA c ≠ 0) ∪
    univ.filter fun c => Symp.x φ.cnotF c ≠ 0).card + hammingNorm φ.prepF +
    hammingNorm φ.flipF, ?_, by omega, ?_, ?_, ?_, ?_⟩
  · by_contra h0
    rw [show S.card + ((univ.filter fun c => Symp.x φ.cnotA c ≠ 0) ∪
      univ.filter fun c => Symp.x φ.cnotF c ≠ 0).card + hammingNorm φ.prepF +
      hammingNorm φ.flipF = 0 by omega] at h2
    rw [ThreeFlag.dataMask_zero, Nat.zero_testBit] at h2
    exact Bool.false_ne_true h2
  · rw [eq_indPat (Symp.x φ.gateData)]
    exact h1
  · rw [eq_indPat (Symp.z φ.gateData)]
    exact h3'
  · rw [eq_indPat (Symp.x φ.gateData)]
    exact h2
  · rw [eq_indPat (Symp.z φ.gateData)]
    exact h4

namespace Tri17Flag

open ColorCode2D Matrix

/-! ### The code of a part: syndrome and parity -/

/-- The eight checks and the all-ones row. -/
def rowK : Matrix (Fin 9) (Fin 17) F2 :=
  Matrix.of fun r i => if h : r.val < 8 then tri17.checkMatrix ⟨r.val, h⟩ i else 1

/-- The code of a part: its syndrome (eight bits) and its parity (bit `8`), in binary. -/
def code (u : Fin 17 → F2) : ℕ := (SyndromePacking.bitmask 9).enc (rowK *ᵥ u)

theorem code_add (u v : Fin 17 → F2) : code (u + v) = code u ^^^ code v := by
  rw [code, Matrix.mulVec_add, ← (SyndromePacking.bitmask 9).add_enc]
  rfl

theorem code_zero : code 0 = 0 := by decide

/-- The code of the transported pattern with the binary digits of `n`. -/
def patCode {w : ℕ} (pos : Fin w → Fin 17) (n : ℕ) : ℕ :=
  code (Symp.x (push pos (Symp.mk (decodeW w n) 0)))

theorem code_x_push {w : ℕ} (pos : Fin w → Fin 17) (v : Symp (Fin w) F2) :
    code (Symp.x (push pos v)) = patCode pos (encW (Symp.x v)) := by
  rw [patCode, decodeW_encW]
  rfl

theorem code_z_push {w : ℕ} (pos : Fin w → Fin 17) (v : Symp (Fin w) F2) :
    code (Symp.z (push pos v)) = patCode pos (encW (Symp.z v)) := by
  rw [patCode, decodeW_encW]
  rfl

theorem rowK_mulVec_eq_zero {c : Fin 17 → F2} (hc : c ∈ tri17.toCSSCode.C_X) : rowK *ᵥ c = 0 := by
  have hdual : c ∈ tri17.toCSSCode.C_Z.dual := tri17.toCSSCode.orth hc
  rw [ColorComplex2D.toCSSCode_C_Z, LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck] at hdual
  have hone := tri17.one_mem_dual_C_X
  rw [LinearCode.mem_dual] at hone
  funext r
  by_cases hr : r.val < 8
  · have := congrFun hdual ⟨r.val, hr⟩
    simpa [rowK, mulVec, hr, dotProduct] using this
  · have := hone c hc
    simpa [rowK, mulVec, hr, dotProduct] using this

theorem code_one : code 1 = 256 := by decide

/-- **The logical criterion**: a part with trivial syndrome lies in the stabilizer unless its
code is `256` (trivial syndrome, odd parity). -/
theorem mem_of_code_ne (u : Fin 17 → F2) (hu : u ∈ tri17.toCSSCode.C_Z.dual) (hc : code u ≠ 256) :
    u ∈ tri17.toCSSCode.C_X := by
  rw [tri17.C_Z_dual_eq_sup_one (by decide) tri17_numLogical, Submodule.mem_sup] at hu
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

theorem mem_x_of_code_ne (u : Fin 17 → F2)
    (hu : Symp.mk u 0 ∈ Symp.dual tri17.toStabCode.hat) (hc : code u ≠ 256) :
    Symp.mk u 0 ∈ tri17.toStabCode.hat := by
  rw [ColorComplex2D.toStabCode, CSSCode.mem_dual_hat_toStabCode, Symp.x_mk] at hu
  rw [ColorComplex2D.toStabCode, CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
  exact ⟨mem_of_code_ne u hu.1 hc, Submodule.zero_mem _⟩

theorem mem_z_of_code_ne (u : Fin 17 → F2)
    (hu : Symp.mk 0 u ∈ Symp.dual tri17.toStabCode.hat) (hc : code u ≠ 256) :
    Symp.mk 0 u ∈ tri17.toStabCode.hat := by
  rw [ColorComplex2D.toStabCode, CSSCode.mem_dual_hat_toStabCode, Symp.z_mk] at hu
  rw [ColorComplex2D.toStabCode, CSSCode.mem_hat_toStabCode, Symp.x_mk, Symp.z_mk]
  refine ⟨Submodule.zero_mem _, ?_⟩
  have hu' : u ∈ tri17.toCSSCode.C_Z.dual := hu.2
  exact mem_of_code_ne u hu' hc

/-! ### The tables of codes -/

/-- The codes of the parts of the flagged errors of the circuit of face `f` that carry its
hooks (the `X` parts of an `X`-type check), for flags `c` and at most `v` faults. -/
def hookTable : ℕ → ℕ → ℕ → List ℕ
  | 0, 1, 1 => [0, 12, 261]
  | 0, 1, 2 => [0, 12, 16, 44, 52, 64, 68, 132, 148, 160, 261, 265, 289, 293, 297, 305, 317, 321,
    325, 329, 333, 385, 397, 401, 413]
  | 0, 2, 1 => [0]
  | 0, 2, 2 => [0, 4, 12, 32, 192, 261, 265, 293, 297, 305, 321, 325, 385, 389, 401]
  | 0, 3, 1 => [12, 293]
  | 0, 3, 2 => [0, 12, 16, 20, 32, 44, 96, 100, 164, 180, 192, 261, 265, 289, 293, 317, 329, 333,
    337, 385, 389, 397, 413]
  | 0, 4, 1 => [0, 4, 325]
  | 0, 4, 2 => [0, 4, 24, 64, 76, 108, 116, 160, 196, 212, 257, 261, 265, 269, 297, 301, 305, 309,
    321, 325, 385, 389, 393, 401, 405]
  | 0, 5, 2 => [0, 4, 8, 12, 20, 64, 160, 257, 261, 289, 293, 325, 329, 389, 393]
  | 0, 6, 1 => [4, 389]
  | 0, 6, 2 => [0, 4, 20, 24, 32, 128, 140, 172, 180, 192, 196, 257, 269, 273, 293, 297, 301, 309,
    321, 325, 389, 393, 405]
  | 0, 7, 1 => [20, 293, 389]
  | 0, 7, 2 => [4, 8, 12, 20, 32, 44, 96, 100, 128, 140, 164, 172, 180, 192, 196, 257, 273, 285,
    289, 293, 317, 329, 337, 341, 389, 393, 405]
  | 1, 1, 1 => [0, 64, 258, 262]
  | 1, 1, 2 => [0, 4, 64, 68, 258, 262, 322, 326]
  | 2, 1, 1 => [0, 64, 261, 326]
  | 2, 1, 2 => [0, 3, 64, 67, 261, 262, 325, 326]
  | 3, 1, 1 => [0, 32, 264, 265]
  | 3, 1, 2 => [0, 1, 32, 33, 264, 265, 296, 297]
  | 4, 1, 1 => [0, 160, 305, 400]
  | 4, 1, 2 => [0, 1, 160, 161, 304, 305, 400, 401]
  | 5, 1, 1 => [0, 24, 297, 304]
  | 5, 1, 2 => [0, 1, 24, 25, 296, 297, 304, 305]
  | 6, 1, 1 => [0, 4, 321, 322]
  | 6, 1, 2 => [0, 3, 4, 7, 321, 322, 325, 326]
  | 7, 1, 1 => [0, 16, 384, 401]
  | 7, 1, 2 => [0, 1, 16, 17, 384, 385, 400, 401]
  | _, _, _ => []

/-- The codes of the parts of the flagged errors of the circuit of face `f` that carry only
data faults, for flags `c` and at most `v` faults. -/
def dataTable : ℕ → ℕ → ℕ → List ℕ
  | 0, 1, 1 => [0, 265]
  | 0, 1, 2 => [0, 12, 16, 32, 56, 72, 76, 136, 152, 176, 261, 265, 297, 305, 321, 325, 385, 401]
  | 0, 2, 1 => [0]
  | 0, 2, 2 => [0, 32, 192, 261, 265, 297, 305, 321, 325, 385, 401]
  | 0, 3, 1 => [0, 297]
  | 0, 3, 2 => [0, 24, 32, 44, 104, 108, 112, 168, 184, 208, 261, 265, 297, 305, 321, 325, 385, 401]
  | 0, 4, 1 => [0, 321]
  | 0, 4, 2 => [0, 4, 24, 68, 72, 104, 112, 184, 192, 208, 261, 265, 297, 305, 321, 325, 385, 401]
  | 0, 5, 2 => [0, 72, 168, 265, 297, 305, 321, 385, 401]
  | 0, 6, 1 => [0, 385]
  | 0, 6, 2 => [0, 16, 56, 132, 136, 152, 168, 176, 192, 196, 261, 265, 297, 305, 321, 325, 385,
    401]
  | 0, 7, 1 => [0, 305, 401]
  | 0, 7, 2 => [0, 16, 24, 52, 56, 104, 112, 116, 136, 148, 152, 160, 176, 184, 208, 212, 261, 265,
    297, 305, 321, 325, 385, 401]
  | 1, 1, 1 => [0, 322, 326]
  | 1, 1, 2 => [0, 4, 64, 68, 258, 262, 322, 326]
  | 2, 1, 1 => [0, 262, 325]
  | 2, 1, 2 => [0, 3, 64, 67, 261, 262, 325, 326]
  | 3, 1, 1 => [0, 296, 297]
  | 3, 1, 2 => [0, 1, 32, 33, 264, 265, 296, 297]
  | 4, 1, 1 => [0, 304, 401]
  | 4, 1, 2 => [0, 1, 160, 161, 304, 305, 400, 401]
  | 5, 1, 1 => [0, 296, 305]
  | 5, 1, 2 => [0, 1, 24, 25, 296, 297, 304, 305]
  | 6, 1, 1 => [0, 325, 326]
  | 6, 1, 2 => [0, 3, 4, 7, 321, 322, 325, 326]
  | 7, 1, 1 => [0, 385, 400]
  | 7, 1, 2 => [0, 1, 16, 17, 384, 385, 400, 401]
  | _, _, _ => []

/-- The codes of the parts of weight at most one. -/
def yOne : List ℕ := [0, 258, 261, 262, 264, 265, 296, 297, 304, 305, 321, 322, 325, 326, 384, 385,
  400, 401]

/-- The codes of the parts of weight at most two. -/
def yTwo : List ℕ :=
  [0, 1, 3, 4, 7, 10, 11, 12, 13, 14, 15, 16, 17, 24, 25, 32, 33, 42, 43, 44, 45, 46, 47, 50, 51,
  52, 53, 54, 55, 56, 57, 64, 67, 68, 71, 72, 73, 74, 75, 76, 77, 78, 79, 104, 105, 106, 107, 108,
  109, 110, 111, 112, 113, 114, 115, 116, 117, 118, 119, 130, 131, 132, 133, 134, 135, 136, 137,
  146, 147, 148, 149, 150, 151, 152, 153, 160, 161, 168, 169, 176, 177, 184, 185, 192, 193, 194,
  195, 196, 197, 198, 199, 208, 209, 210, 211, 212, 213, 214, 215, 258, 261, 262, 264, 265, 296,
  297, 304, 305, 321, 322, 325, 326, 384, 385, 400, 401]

/-- The codes of the single qubits. -/
private def codeSingle : List ℕ :=
  [261, 265, 297, 305, 401, 385, 321, 325, 262, 326, 322, 258, 296, 264, 304, 400, 384]

private theorem code_single_eq : ∀ i : Fin 17, code (Pi.single i 1) = codeSingle.getD i 0 := by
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

theorem code_single_mem_yOne : ∀ i : Fin 17, code (Pi.single i (1 : F2)) ∈ yOne := by
  simp only [code_single_eq]
  decide +kernel

theorem code_single_mem_yTwo : ∀ i : Fin 17, code (Pi.single i (1 : F2)) ∈ yTwo := by
  simp only [code_single_eq]
  decide +kernel

theorem code_pair_mem_yTwo :
    ∀ i j : Fin 17, code (Pi.single i (1 : F2) + Pi.single j 1) ∈ yTwo := by
  have h : ∀ i j : Fin 17,
      (bitsOf yTwo).testBit (codeSingle.getD i 0 ^^^ codeSingle.getD j 0) = true := by
    decide +kernel
  intro i j
  rw [code_add, code_single_eq, code_single_eq, ← testBit_bitsOf]
  exact h i j

theorem code_mem_yOne {u : Fin 17 → F2} (hu : hammingNorm u ≤ 1) : code u ∈ yOne := by
  rcases eq_of_hammingNorm_le_one hu with rfl | ⟨i, rfl⟩
  · rw [code_zero]; decide
  · exact code_single_mem_yOne i

theorem code_mem_yTwo {u : Fin 17 → F2} (hu : hammingNorm u ≤ 2) : code u ∈ yTwo := by
  rcases eq_of_hammingNorm_le_two hu with rfl | ⟨i, rfl⟩ | ⟨i, j, -, rfl⟩
  · rw [code_zero]; decide
  · exact code_single_mem_yTwo i
  · exact code_pair_mem_yTwo i j

/-! ### The circuits -/

/-- The qubits of the octagon, in the order of the gates. -/
def octPos : Fin 8 → Fin 17 := ![0, 1, 2, 3, 4, 5, 6, 7]

/-- The qubits of the seven squares (faces `1, …, 7`), in the order of the gates. -/
def sqPos : ℕ → Fin 4 → Fin 17
  | 1 => ![8, 9, 10, 11]
  | 2 => ![0, 7, 8, 9]
  | 3 => ![1, 2, 12, 13]
  | 4 => ![3, 4, 14, 15]
  | 5 => ![2, 3, 12, 14]
  | 6 => ![6, 7, 9, 10]
  | _ => ![4, 5, 15, 16]

theorem octPos_injective : Function.Injective octPos := by
  unfold octPos
  decide

theorem sqPos_injective (f : ℕ) : Function.Injective (sqPos f) := by
  unfold sqPos
  split <;> decide

/-- The measurement circuit data of the octagon. -/
def octCirc (isX : Bool) : FlagCircuit (Fin 17) 8 :=
  ⟨octPos, octPos_injective, Tri19Flag.ctrlOf 8 isX⟩

/-- The measurement circuit data of square `f`. -/
def sqCirc (f : ℕ) (isX : Bool) : FlagCircuit (Fin 17) 4 :=
  ⟨sqPos f, sqPos_injective f, Tri19Flag.ctrlOf 4 isX⟩

/-! ### The tables -/

/-- The code of a transported pattern as the exclusive or of the codes of its qubits. -/
private theorem patCode_eq {w : ℕ} (pos : Fin w → Fin 17) (n : ℕ) :
    patCode pos n = ((List.finRange w).map fun k : Fin w =>
      if n.testBit k then codeSingle.getD (pos k : ℕ) 0 else 0).foldr (· ^^^ ·) 0 := by
  rw [patCode, x_push_eq_sum, Fin.sum_univ_def]
  induction List.finRange w with
  | nil => exact code_zero
  | cons k L ih =>
    have hk : code (Symp.x (Symp.mk (decodeW w n) 0) k • Pi.single (pos k) (1 : F2)) =
        if n.testBit k then codeSingle.getD (pos k : ℕ) 0 else 0 := by
      rw [Symp.x_mk]
      by_cases h : n.testBit k
      · rw [ite_eq_left h, ← code_single_eq, decodeW, ite_eq_left h, one_smul]
      · rw [ite_eq_right h, ← code_zero, decodeW, ite_eq_right h, zero_smul]
    rw [List.map_cons, List.sum_cons, code_add, ih, List.map_cons, List.foldr_cons, hk]

theorem oct_hook_table : ∀ fc : Fin 8, ∀ m v : Fin 3, 1 ≤ m.val → m.val ≤ v.val →
    ∀ n : Fin 256, (ThreeFlag.hookMask fc m).testBit n = true →
      patCode octPos n ∈ hookTable 0 fc v := by
  have h : ∀ fc : Fin 8, ∀ m v : Fin 3, 1 ≤ m.val → m.val ≤ v.val →
      ((List.range 256).all fun n => !(ThreeFlag.hookMask fc m).testBit n ||
        (bitsOf (hookTable 0 fc v)).testBit (((List.finRange 8).map fun k : Fin 8 =>
          if n.testBit k then codeSingle.getD (octPos k : ℕ) 0 else 0).foldr (· ^^^ ·) 0)) =
        true := by
    decide +kernel
  intro fc m v h1 h2 n hn
  have h3 := List.all_eq_true.1 (h fc m v h1 h2) n (List.mem_range.2 n.isLt)
  rw [hn, Bool.not_true, Bool.false_or] at h3
  rw [patCode_eq, ← testBit_bitsOf]
  exact h3

theorem oct_data_table : ∀ fc : Fin 8, ∀ m v : Fin 3, 1 ≤ m.val → m.val ≤ v.val →
    ∀ n : Fin 256, (ThreeFlag.dataMask fc m).testBit n = true →
      patCode octPos n ∈ dataTable 0 fc v := by
  have h : ∀ fc : Fin 8, ∀ m v : Fin 3, 1 ≤ m.val → m.val ≤ v.val →
      ((List.range 256).all fun n => !(ThreeFlag.dataMask fc m).testBit n ||
        (bitsOf (dataTable 0 fc v)).testBit (((List.finRange 8).map fun k : Fin 8 =>
          if n.testBit k then codeSingle.getD (octPos k : ℕ) 0 else 0).foldr (· ^^^ ·) 0)) =
        true := by
    decide +kernel
  intro fc m v h1 h2 n hn
  have h3 := List.all_eq_true.1 (h fc m v h1 h2) n (List.mem_range.2 n.isLt)
  rw [hn, Bool.not_true, Bool.false_or] at h3
  rw [patCode_eq, ← testBit_bitsOf]
  exact h3

theorem sq_hook_table : ∀ f : Fin 7, ∀ m v : Fin 3, 1 ≤ m.val → m.val ≤ v.val →
    ∀ n : Fin 16, (FlagCircuit.sqHookMask m).testBit n = true →
      patCode (sqPos (f + 1)) n ∈ hookTable (f + 1) 1 v := by
  simp only [patCode_eq]
  decide +kernel

theorem sq_data_table : ∀ f : Fin 7, ∀ m v : Fin 3, 1 ≤ m.val → m.val ≤ v.val →
    ∀ n : Fin 16, (FlagCircuit.sqDataMask m).testBit n = true →
      patCode (sqPos (f + 1)) n ∈ dataTable (f + 1) 1 v := by
  simp only [patCode_eq]
  decide +kernel

/-! ### The protocol data -/

/-- The flag of the one-flag circuit as a triple of flags. -/
def emb3 (b : F2) : Fin 3 → F2 := ![b, 0, 0]

theorem emb3_eq_zero (b : F2) : emb3 b = 0 ↔ b = 0 := by
  constructor
  · intro h
    simpa [emb3] using congrFun h 0
  · rintro rfl
    funext i
    fin_cases i <;> rfl

/-- The fault types: generators `j` and `j + 8` measure face `j`; face `0` is the octagon. -/
def Ψ (j : ℕ) : Type := if j % 8 = 0 then SchedFaults 8 3 6 else FlagFaults 4

/-- Generator `j`: an `X`-type check for `j < 8`, a `Z`-type check for `8 ≤ j < 16`, of face
`j % 8`. -/
def isX (j : ℕ) : Bool := decide (j < 8)

/-- The flag gadget of generator `j`: three flags on the octagon, one flag on a square. -/
def gadget (j : ℕ) : FlagGadget (Fin 17) (Ψ j) (Fin 3 → F2) :=
  if h : j % 8 = 0 then
    _root_.cast (congrArg (fun T => FlagGadget (Fin 17) T (Fin 3 → F2))
      (show SchedFaults 8 3 6 = Ψ j by simp only [Ψ, h, ↓reduceIte]))
      ((octCirc (isX j)).schedGadget threeFlagEight)
  else
    _root_.cast (congrArg (fun T => FlagGadget (Fin 17) T (Fin 3 → F2))
      (show FlagFaults 4 = Ψ j by simp only [Ψ, h, ↓reduceIte]))
      ((sqCirc (j % 8) (isX j)).flagGadget.mapFlag emb3)

/-- The measured Pauli of generator `j`. -/
def pauliOf (j : ℕ) : Symp (Fin 17) F2 :=
  if j % 8 = 0 then (octCirc (isX j)).pauli else (sqCirc (j % 8) (isX j)).pauli

/-- The flagged errors of generator `j`, for nontrivial flags and at most two faults. -/
def flagged (j : ℕ) (c : Fin 3 → F2) (v : ℕ) : Set (Symp (Fin 17) F2) :=
  if j < 16 ∧ c ≠ 0 ∧ v ≤ 2 then
    (if j % 8 = 0 then (octCirc (isX j)).schedErrors threeFlagEight c v
      else {h | ∃ b, emb3 b = c ∧ h ∈ (sqCirc (j % 8) (isX j)).flaggedErrors b v})
  else ∅

/-- The codes of the `X` parts of the flagged errors. -/
def PX (j : ℕ) (c : Fin 3 → F2) (v : ℕ) : List ℕ :=
  if j < 8 then hookTable (j % 8) (ThreeFlag.fcode3 c) v
  else if j < 16 then dataTable (j % 8) (ThreeFlag.fcode3 c) v else []

/-- The codes of the `Z` parts of the flagged errors. -/
def PZ (j : ℕ) (c : Fin 3 → F2) (v : ℕ) : List ℕ :=
  if j < 8 then dataTable (j % 8) (ThreeFlag.fcode3 c) v
  else if j < 16 then hookTable (j % 8) (ThreeFlag.fcode3 c) v else []

/-! ### The gadgets -/

theorem gadget_isTFlag {j : ℕ} (hj : j < 16) :
    (gadget j).IsTFlag (pauliOf j) 2 (flagged j) := by
  unfold gadget pauliOf
  by_cases h : j % 8 = 0
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    refine FlagGadget.IsTFlag.cast (by simp only [Ψ, h, ↓reduceIte])
      (((octCirc (isX j)).schedGadget_isTFlag threeFlagEight threeFlagEight_core).mono
        fun c v hc hv x hx => ?_)
    simp only [flagged, hj, ne_eq, hc, not_false_eq_true, hv, and_self, ↓reduceIte, h]
    exact hx
  · simp only [h, ↓reduceDIte, ↓reduceIte]
    refine FlagGadget.IsTFlag.cast (by simp only [Ψ, h, ↓reduceIte])
      ((((sqCirc (j % 8) (isX j)).flagGadget_isTFlag_two le_rfl).mapFlag emb3_eq_zero).mono
        fun c v hc hv x hx => ?_)
    simp only [flagged, hj, ne_eq, hc, not_false_eq_true, hv, and_self, ↓reduceIte, h]
    exact hx

/-! ### The codes of the parts of the flagged errors -/

/-- **The parts of the flagged errors lie in the tables.** -/
theorem codes_mem {j : ℕ} {c : Fin 3 → F2} {v : ℕ} {h : Symp (Fin 17) F2}
    (hh : h ∈ flagged j c v) : code (Symp.x h) ∈ PX j c v ∧ code (Symp.z h) ∈ PZ j c v := by
  unfold flagged at hh
  split_ifs at hh with hcond hoct
  · obtain ⟨hj, hc, hv⟩ := hcond
    obtain ⟨φ, hcount, rfl, rfl⟩ := hh
    obtain ⟨m, hm1, hmv, hx1, hz1, hx2, hz2⟩ := SchedFaults.patterns φ (by omega) hc
    rw [code_x_push, code_z_push]
    have hmv' : m ≤ v := hcount ▸ hmv
    have hm3 : m < 3 := by omega
    have hv3 : v < 3 := by omega
    have tH := oct_hook_table ⟨_, ThreeFlag.fcode3_lt (FlagCircuit.schedFlag threeFlagEight φ)⟩
      ⟨m, hm3⟩ ⟨v, hv3⟩ hm1 hmv'
    have tD := oct_data_table ⟨_, ThreeFlag.fcode3_lt (FlagCircuit.schedFlag threeFlagEight φ)⟩
      ⟨m, hm3⟩ ⟨v, hv3⟩ hm1 hmv'
    by_cases hjX : j < 8
    · have hX : isX j = true := by simp [isX, hjX]
      simp only [octCirc, hX, Tri19Flag.mask_ctrlOf_true, map_add, Symp.x_mk, Symp.z_mk,
        zero_add, PX, PZ, hjX, ↓reduceIte, hoct]
      exact ⟨tH ⟨_, encW_lt (w := 8) _⟩ hx1, tD ⟨_, encW_lt (w := 8) _⟩ hz2⟩
    · have hX : isX j = false := by simp [isX, hjX]
      simp only [octCirc, hX, Tri19Flag.mask_ctrlOf_false, map_add, Symp.x_mk, Symp.z_mk,
        zero_add, PX, PZ, hjX, hj, ↓reduceIte, hoct]
      exact ⟨tD ⟨_, encW_lt (w := 8) _⟩ hx2, tH ⟨_, encW_lt (w := 8) _⟩ hz1⟩
  · obtain ⟨hj, hc, hv⟩ := hcond
    obtain ⟨b, rfl, φ, hcount, hflag, rfl⟩ := hh
    have hb : b = 1 := by
      rcases F2.eq_zero_or_eq_one b with rfl | h1
      · exact absurd ((emb3_eq_zero 0).2 rfl) hc
      · exact h1
    subst hb
    obtain ⟨m, hm1, hmv, hx1, hz1, hx2, hz2⟩ :=
      FlagFaults.patterns_four φ (by omega) (by rw [hflag]; exact one_ne_zero)
    have hfc : ThreeFlag.fcode3 (emb3 1) = 1 := rfl
    have hf1 : j % 8 - 1 + 1 = j % 8 := by omega
    have hmv' : m ≤ v := hcount ▸ hmv
    have hH := sq_hook_table ⟨j % 8 - 1, by omega⟩ ⟨m, by omega⟩ ⟨v, by omega⟩ hm1 hmv'
    have hD := sq_data_table ⟨j % 8 - 1, by omega⟩ ⟨m, by omega⟩ ⟨v, by omega⟩ hm1 hmv'
    rw [hf1] at hH hD
    rw [code_x_push, code_z_push]
    by_cases hjX : j < 8
    · have hX : isX j = true := by simp [isX, hjX]
      simp only [sqCirc, hX, Tri19Flag.mask_ctrlOf_true, map_add, Symp.x_mk, Symp.z_mk,
        zero_add, PX, PZ, hjX, ↓reduceIte, hfc]
      exact ⟨hH ⟨_, encW_lt (w := 4) _⟩ hx1, hD ⟨_, encW_lt (w := 4) _⟩ hz2⟩
    · have hX : isX j = false := by simp [isX, hjX]
      simp only [sqCirc, hX, Tri19Flag.mask_ctrlOf_false, map_add, Symp.x_mk, Symp.z_mk,
        zero_add, PX, PZ, hjX, hj, ↓reduceIte, hfc]
      exact ⟨hD ⟨_, encW_lt (w := 4) _⟩ hx2, hH ⟨_, encW_lt (w := 4) _⟩ hz1⟩
  · exact absurd hh (Set.notMem_empty _)

/-! ### The finite conditions -/

theorem nil_cond : ∀ a ∈ yTwo, ∀ b ∈ yTwo, a ^^^ b ≠ 256 := by
  have h := List.all_eq_true.1
    (show yTwo.all (fun a => !(bitsOf yTwo).testBit (a ^^^ 256)) = true by decide +kernel)
  intro a ha b hb hab
  refine notMem_of_bitsOf (h a ha) ?_
  rw [← hab, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  exact hb

theorem PX_eq_nil {j : ℕ} (hj : ¬ j < 16) (c : Fin 3 → F2) (v : ℕ) : PX j c v = [] := by
  simp [PX, hj, show ¬ j < 8 by omega]

theorem PZ_eq_nil {j : ℕ} (hj : ¬ j < 16) (c : Fin 3 → F2) (v : ℕ) : PZ j c v = [] := by
  simp [PZ, hj, show ¬ j < 8 by omega]

/-- `PX` with the flag value as a number. -/
private def PXn (j fc v : ℕ) : List ℕ :=
  if j < 8 then hookTable (j % 8) fc v
  else if j < 16 then dataTable (j % 8) fc v else []

/-- `PZ` with the flag value as a number. -/
private def PZn (j fc v : ℕ) : List ℕ :=
  if j < 8 then dataTable (j % 8) fc v
  else if j < 16 then hookTable (j % 8) fc v else []

/-- The conditions on the codes `L1`, `L2` of the flagged errors of one generator and flag value
for at most one and two faults, with membership tested on bits. -/
private def singleCheck (L1 L2 : List ℕ) : Bool :=
  (L1.all fun a => L1.all fun b => !(bitsOf yTwo).testBit (a ^^^ b ^^^ 256)) &&
  (L1.all fun a => L2.all fun b => !(bitsOf yOne).testBit (a ^^^ b ^^^ 256)) &&
  L2.all fun a => !(bitsOf L2).testBit (a ^^^ 256)

private theorem of_singleCheck {L1 L2 : List ℕ} (h : singleCheck L1 L2 = true) :
    (∀ a ∈ L1, ∀ b ∈ L1, a ^^^ b ^^^ 256 ∉ yTwo) ∧
    (∀ a ∈ L1, ∀ b ∈ L2, a ^^^ b ^^^ 256 ∉ yOne) ∧
    (∀ a ∈ L2, ∀ b ∈ L2, a ^^^ b ≠ 256) := by
  simp only [singleCheck, Bool.and_eq_true, List.all_eq_true] at h
  refine ⟨fun a ha b hb => notMem_of_bitsOf (h.1.1 a ha b hb),
    fun a ha b hb => notMem_of_bitsOf (h.1.2 a ha b hb), fun a ha b hb hab => ?_⟩
  refine notMem_of_bitsOf (h.2 a ha) ?_
  rw [← hab, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  exact hb

set_option maxHeartbeats 0 in
-- The kernel checks the conditions for every generator and flag value.
theorem PX_single : ∀ j : Fin 16, ∀ c : Fin 3 → F2,
    (∀ a ∈ PX j c 1, ∀ b ∈ PX j c 1, a ^^^ b ^^^ 256 ∉ yTwo) ∧
    (∀ a ∈ PX j c 1, ∀ b ∈ PX j c 2, a ^^^ b ^^^ 256 ∉ yOne) ∧
    (∀ a ∈ PX j c 2, ∀ b ∈ PX j c 2, a ^^^ b ≠ 256) := by
  have h : ∀ j : Fin 16, ∀ fc : Fin 8, singleCheck (PXn j fc 1) (PXn j fc 2) = true := by
    decide +kernel
  exact fun j c => of_singleCheck (h j ⟨_, ThreeFlag.fcode3_lt c⟩)

set_option maxHeartbeats 0 in
-- The kernel checks the conditions for every generator and flag value.
theorem PZ_single : ∀ j : Fin 16, ∀ c : Fin 3 → F2,
    (∀ a ∈ PZ j c 1, ∀ b ∈ PZ j c 1, a ^^^ b ^^^ 256 ∉ yTwo) ∧
    (∀ a ∈ PZ j c 1, ∀ b ∈ PZ j c 2, a ^^^ b ^^^ 256 ∉ yOne) ∧
    (∀ a ∈ PZ j c 2, ∀ b ∈ PZ j c 2, a ^^^ b ≠ 256) := by
  have h : ∀ j : Fin 16, ∀ fc : Fin 8, singleCheck (PZn j fc 1) (PZn j fc 2) = true := by
    decide +kernel
  exact fun j c => of_singleCheck (h j ⟨_, ThreeFlag.fcode3_lt c⟩)

/-- The sums `a ^^^ b` of two codes in the table `P j fc 1` of one fault, over all generators
`j` and flag values `fc`. -/
private def pairSums (P : ℕ → ℕ → ℕ → List ℕ) : List ℕ :=
  (List.range 16).flatMap fun j => (List.range 8).flatMap fun fc =>
    (P j fc 1).flatMap fun a => (P j fc 1).map fun b => a ^^^ b

private theorem mem_pairSums {P : ℕ → ℕ → ℕ → List ℕ} {j fc a b : ℕ} (hj : j < 16)
    (hfc : fc < 8) (ha : a ∈ P j fc 1) (hb : b ∈ P j fc 1) : a ^^^ b ∈ pairSums P := by
  simp only [pairSums, List.mem_flatMap, List.mem_range, List.mem_map]
  exact ⟨j, hj, fc, hfc, a, ha, b, hb, rfl⟩

/-- If no two sums of `pairSums P` differ by `256`, then the pair condition holds: a sum
`a ^^^ b ^^^ a' ^^^ 256` in `P j' fc' 1` would make `a ^^^ b` and its sum with `a'` such a pair. -/
private theorem pair_of_check {P : ℕ → ℕ → ℕ → List ℕ}
    (h : ((pairSums P).all fun x => !(bitsOf (pairSums P)).testBit (x ^^^ 256)) = true)
    {j fc j' fc' : ℕ} (hj : j < 16) (hfc : fc < 8) (hj' : j' < 16) (hfc' : fc' < 8) :
    ∀ a ∈ P j fc 1, ∀ b ∈ P j fc 1, ∀ a' ∈ P j' fc' 1, a ^^^ b ^^^ a' ^^^ 256 ∉ P j' fc' 1 := by
  intro a ha b hb a' ha' hmem
  refine notMem_of_bitsOf (List.all_eq_true.1 h _ (mem_pairSums hj hfc ha hb)) ?_
  have h2 := mem_pairSums hj' hfc' ha' hmem
  rwa [show a ^^^ b ^^^ a' ^^^ 256 = a' ^^^ (a ^^^ b ^^^ 256) by ac_rfl, ← Nat.xor_assoc,
    Nat.xor_self, Nat.zero_xor] at h2

set_option maxHeartbeats 0 in
-- The kernel checks the conditions for every pair of generators and flag values.
theorem PX_pair : ∀ j : Fin 16, ∀ c : Fin 3 → F2, ∀ j' : Fin 16, ∀ c' : Fin 3 → F2,
    ∀ a ∈ PX j c 1, ∀ b ∈ PX j c 1, ∀ a' ∈ PX j' c' 1, a ^^^ b ^^^ a' ^^^ 256 ∉ PX j' c' 1 :=
  fun j c j' c' => pair_of_check (P := PXn) (by decide +kernel) j.isLt
    (ThreeFlag.fcode3_lt c) j'.isLt (ThreeFlag.fcode3_lt c')

set_option maxHeartbeats 0 in
-- The kernel checks the conditions for every pair of generators and flag values.
theorem PZ_pair : ∀ j : Fin 16, ∀ c : Fin 3 → F2, ∀ j' : Fin 16, ∀ c' : Fin 3 → F2,
    ∀ a ∈ PZ j c 1, ∀ b ∈ PZ j c 1, ∀ a' ∈ PZ j' c' 1, a ^^^ b ^^^ a' ^^^ 256 ∉ PZ j' c' 1 :=
  fun j c j' c' => pair_of_check (P := PZn) (by decide +kernel) j.isLt
    (ThreeFlag.fcode3_lt c) j'.isLt (ThreeFlag.fcode3_lt c')

theorem codeConditions_X : CodeConditions 256 yOne yTwo PX where
  nil := nil_cond
  one_one j c := by
    by_cases hj : j < 16
    · exact (PX_single ⟨j, hj⟩ c).1
    · simp [PX_eq_nil hj]
  one_two j c := by
    by_cases hj : j < 16
    · exact (PX_single ⟨j, hj⟩ c).2.1
    · simp [PX_eq_nil hj]
  two_two j c := by
    by_cases hj : j < 16
    · exact (PX_single ⟨j, hj⟩ c).2.2
    · simp [PX_eq_nil hj]
  pair j c j' c' := by
    by_cases hj : j < 16
    · by_cases hj' : j' < 16
      · exact PX_pair ⟨j, hj⟩ c ⟨j', hj'⟩ c'
      · simp [PX_eq_nil hj']
    · simp [PX_eq_nil hj]

theorem codeConditions_Z : CodeConditions 256 yOne yTwo PZ where
  nil := nil_cond
  one_one j c := by
    by_cases hj : j < 16
    · exact (PZ_single ⟨j, hj⟩ c).1
    · simp [PZ_eq_nil hj]
  one_two j c := by
    by_cases hj : j < 16
    · exact (PZ_single ⟨j, hj⟩ c).2.1
    · simp [PZ_eq_nil hj]
  two_two j c := by
    by_cases hj : j < 16
    · exact (PZ_single ⟨j, hj⟩ c).2.2
    · simp [PZ_eq_nil hj]
  pair j c j' c' := by
    by_cases hj : j < 16
    · by_cases hj' : j' < 16
      · exact PZ_pair ⟨j, hj⟩ c ⟨j', hj'⟩ c'
      · simp [PZ_eq_nil hj']
    · simp [PZ_eq_nil hj]

/-- **The flagged errors of the circuits are distinguishable for two faults** on the
`[[17, 1, 5]]` color code. -/
theorem flagDistinguishable : FlagDistinguishable tri17.toStabCode.hat flagged 2 :=
  flagDistinguishable_two_of_codes tri17.toCSSCode.isCSSSplit code_add code_add
    (fun _ => code_mem_yOne) (fun _ => code_mem_yTwo) (fun _ => code_mem_yOne)
    (fun _ => code_mem_yTwo) (fun _ _ _ _ hh => (codes_mem hh).1)
    (fun _ _ _ _ hh => (codes_mem hh).2) codeConditions_X codeConditions_Z mem_x_of_code_ne
    mem_z_of_code_ne

/-! ### The measured Paulis -/

theorem pauliOf_rows : ∀ f : Fin 8, pauliOf f = Symp.mk (tri17.checkMatrix.row f) 0 ∧
    pauliOf (f + 8) = Symp.mk 0 (tri17.checkMatrix.row f) := by
  decide +kernel

theorem span_pauliOf :
    Submodule.span F2 (Set.range fun j : Fin 16 => pauliOf j) = tri17.toStabCode.hat := by
  refine span_eq_hat_ofCheck tri17.checkMatrix tri17.checkMatrix
    tri17.checkMatrix_mul_transpose_eq_zero _ ?_ (fun k => ⟨⟨k, by omega⟩, (pauliOf_rows k).1⟩)
    (fun k => ⟨⟨k + 8, by omega⟩, (pauliOf_rows k).2⟩)
  rintro _ ⟨j, rfl⟩
  change pauliOf j ∈ (CSSCode.ofCheck _ _ _).toStabCode.hat
  rw [CSSCode.mem_hat_toStabCode]
  by_cases hj : j.val < 8
  · rw [(pauliOf_rows ⟨j, hj⟩).1, Symp.x_mk, Symp.z_mk]
    exact ⟨LinearCode.row_mem_ofGenerator _ _, Submodule.zero_mem _⟩
  · have h := (pauliOf_rows ⟨j - 8, by omega⟩).2
    rw [show ((⟨j - 8, by omega⟩ : Fin 8) : ℕ) + 8 = j by simp; omega] at h
    rw [h, Symp.x_mk, Symp.z_mk]
    exact ⟨Submodule.zero_mem _, LinearCode.row_mem_ofGenerator _ _⟩

/-! ### Fault-tolerant error correction -/

/-- **Flag fault-tolerant error correction of the `[[17, 1, 5]]` color code for two faults.**
The sixteen checks are measured with three flag qubits on the octagon (`X`- and `Z`-type) and
one flag qubit on the squares; the block-restart protocol with blocks of nine rounds and at
most three blocks satisfies ECRP and ECCP for two faults. -/
theorem flagShorEC_isFTEC :
    (flagShorEC gadget 16 pauliOf flagged 2 9 3).IsFTEC tri17.toStabCode.hat 2 :=
  PauliFrame.flagShorEC_isFTEC (tri17.toStabCode.hat_le_dual) span_pauliOf
    (fun _ hj => gadget_isTFlag hj) flagDistinguishable le_rfl le_rfl

end Tri17Flag

end PauliFrame
