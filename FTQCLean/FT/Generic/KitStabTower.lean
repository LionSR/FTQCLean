/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.KitSeqThreshold
import FTQCLean.FT.Generic.KitStabLane

/-!
# Concatenation of a stabilizer code with all its logical qubits (Theorems 13.3, 14.7, 15.5)

A stabilizer code `S` with `k ≥ 1` logical qubits and distance at least `2 t + 1`, `t ≥ 1`, is
concatenated with itself, and all logical qubits of the blocks are used at every level. A block of
the lowest level encodes `k` qubits in the physical qubits. A block of the level `m` takes registers
of `k ^ m` qubits as its physical systems and encodes a register of `k ^ (m + 1)` qubits: it
consists of `k ^ m` copies of `S`, and a fault of a location acts on whole registers. The gadget
tables of the levels are `StabKit.stabRegTable` and `StabKit.laneTable`.

The gadgets of the level `m` have at most a constant times `k ^ (2 m)` locations, so
`Kit.seqThreshold` gives a positive threshold for the concatenation. The gadgets run in time steps,
with a wait location on every idle register (Definition 10.1).

## Main definitions

* `StabKit.Lam`: the qubits of a register; `StabKit.towA`: the alphabet of a level.
* `StabKit.towK`: the gadget table of a level; `StabKit.towThreshold`: the threshold.

## Main statements

* `StabKit.towK_isFT`, `towK_isFTF`: the gadgets of every level are fault tolerant (**Theorem 13.3
  at every level of a concatenation**).
* `StabKit.towK_inTimeSteps`: the gadgets of every level run in time steps with a wait location on
  every idle register.
* `StabKit.recSize_towK_le`: the size of the gadgets; `StabKit.towThreshold_pos`.
* `StabKit.isSpanFamily_tower_regs`: **Lemma 15.7** with all logical qubits at every level.
* `StabKit.statDist_tower_regs_le`: **Theorem 14.7** with all logical qubits at every level.
* `StabKit.exists_level_statDist_tower_regs`: **Theorem 15.5** with all logical qubits at every
  level.

**Scope restriction (noiseless encoding of the input):** the input state is arbitrary and encoded
without noise. In this file Lemma 15.7 and Theorem 15.5 are for circuits without the magic state;
with the magic state at every level they are `StabKit.exists_dec_family_tower_magic` and
`StabKit.threshold_hamiltonian_tower_cliffordT`, and with an input `|0…0⟩` prepared by the gadgets
of the code `StabKit.threshold_hamiltonian_prep_cliffordT`. Theorem 14.7 has it as a fragile
preparation (`StabKit.statDist_tower_regs_le_of_fragTol`), and the distillation programs are in
`FTQCLean.FT.Generic.KitStabUniv`. These restrictions concern only the threshold theorems at the end
of this file, `StabKit.isSpanFamily_tower_regs`, `StabKit.statDist_tower_regs_le`,
`StabKit.statDist_tower_regs_le_of_fragTol` and `StabKit.exists_level_statDist_tower_regs`; the
gadget tables `StabKit.towK`, their alphabets, sizes and fault tolerance, and the threshold
`StabKit.towThreshold` carry none.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.5, Sections 10.1.4, 12.2.3, 12.4, 13.3, 13.4, 14.3, 15.8.3,
Theorems 13.3, 14.7, 15.5, Lemma 15.7.
-/

open Finset Matrix

namespace HilbertMB

namespace StabKit

open HilbertStrip Compile QHam QCoh KitMeas SteaneKit CoherentTower NonMarkovianLevel
  NonMarkovianModel Kit

/-! ### The registers -/

/-- **The qubits of a register encoded in a block of the level `m`**: `k ^ (m + 1)` qubits. -/
def Lam (k : ℕ) : ℕ → Type
  | 0 => Fin k
  | m + 1 => Lam k m × Fin k

instance fintypeLam (k : ℕ) : ∀ m, Fintype (Lam k m)
  | 0 => inferInstanceAs (Fintype (Fin k))
  | m + 1 => @instFintypeProd _ _ (fintypeLam k m) _

instance decidableEqLam (k : ℕ) : ∀ m, DecidableEq (Lam k m)
  | 0 => inferInstanceAs (DecidableEq (Fin k))
  | m + 1 => @instDecidableEqProd _ _ (decidableEqLam k m) _

theorem nonempty_lam {k : ℕ} (hk : 0 < k) : ∀ m, Nonempty (Lam k m)
  | 0 => ⟨(⟨0, hk⟩ : Fin k)⟩
  | m + 1 => (nonempty_lam hk m).map fun l => ((l, ⟨0, hk⟩) : Lam k m × Fin k)

theorem card_lam (k : ℕ) : ∀ m, Fintype.card (Lam k m) = k ^ (m + 1)
  | 0 => by
    rw [zero_add, pow_one]
    exact Fintype.card_fin k
  | m + 1 => by
    rw [pow_succ, ← card_lam k m]
    exact (Fintype.card_prod (Lam k m) (Fin k)).trans (by rw [Fintype.card_fin])

/-- **The systems of the circuit of the level `m`**: the physical qubits, and the registers encoded
in the blocks of the level below. -/
def TowLb (k : ℕ) : ℕ → Type
  | 0 => F2
  | m + 1 => Lam k m → F2

instance fintypeTowLb (k : ℕ) : ∀ m, Fintype (TowLb k m)
  | 0 => inferInstanceAs (Fintype F2)
  | m + 1 => inferInstanceAs (Fintype (Lam k m → F2))

instance decidableEqTowLb (k : ℕ) : ∀ m, DecidableEq (TowLb k m)
  | 0 => inferInstanceAs (DecidableEq F2)
  | m + 1 => inferInstanceAs (DecidableEq (Lam k m → F2))

instance inhabitedTowLb (k : ℕ) : ∀ m, Inhabited (TowLb k m)
  | 0 => inferInstanceAs (Inhabited F2)
  | m + 1 => inferInstanceAs (Inhabited (Lam k m → F2))

/-- **The alphabet of the level `m`**: the locations on qubits, and those on registers. -/
noncomputable def towA (k : ℕ) (u : Prop) : ∀ m, Alphabet (TowLb k m)
  | 0 => alph u fun _ => ()
  | m + 1 => (alph u fun _ => ()).reg (Lam k m)

/-- **The fragile shapes of the level `m`**: the preparations of the magic state. -/
def towInj (k : ℕ) (u : Prop) : ∀ m, (towA k u m).Sh → Bool
  | 0 => isInj
  | _ + 1 => fun σ => isInj σ.1

/-- Without the magic state no shape is fragile. -/
theorem towInj_eq_false {k : ℕ} {u : Prop} (hu : ¬u) : ∀ m (σ : (towA k u m).Sh),
    towInj k u m σ = false
  | 0 => isInj_eq_false hu
  | _ + 1 => fun σ => isInj_eq_false hu σ.1

/-! ### The gadget tables -/

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {t : ℕ}

variable (S t) in
/-- The number of locations of a gadget of the level `m` on one block, at most. -/
noncomputable def towC : ℕ → ℕ
  | 0 => wL S t
  | m + 1 => waitLen (2 * cL (Lam S.numLogical m × ι)
      (Fin (S.blockPower (Lam S.numLogical m)).rank) t) (Fintype.card (LA ι))

variable (S) in
/-- The syndromes of the blocks of the level `m`. -/
def TowR : ℕ → Type
  | 0 => LR (Fin S.rank) ι (Fin S.numLogical)
  | m + 1 => LR (Fin (S.blockPower (Lam S.numLogical m)).rank) (Lam S.numLogical m × ι)
      (Lam S.numLogical m × Fin S.numLogical) (Lam S.numLogical m)

noncomputable instance fintypeTowR : ∀ m, Fintype (TowR S m)
  | 0 => inferInstanceAs (Fintype (LR (Fin S.rank) ι (Fin S.numLogical)))
  | m + 1 => inferInstanceAs (Fintype (LR (Fin (S.blockPower (Lam S.numLogical m)).rank)
      (Lam S.numLogical m × ι) (Lam S.numLogical m × Fin S.numLogical) (Lam S.numLogical m)))

noncomputable instance decidableEqTowR : ∀ m, DecidableEq (TowR S m)
  | 0 => inferInstanceAs (DecidableEq (LR (Fin S.rank) ι (Fin S.numLogical)))
  | m + 1 => inferInstanceAs (DecidableEq (LR (Fin (S.blockPower (Lam S.numLogical m)).rank)
      (Lam S.numLogical m × ι) (Lam S.numLogical m × Fin S.numLogical) (Lam S.numLogical m)))

/-- **The gadget table of the level `m`** (Gottesman, Definition 10.5, Chapters 12 and 13): from the
registers encoded in the blocks of the level `m` to those of the level below, or to the physical
qubits. -/
noncomputable def towK (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) : ∀ m,
    Kit (towA S.numLogical u (m + 1)) (towA S.numLogical u m) (LA ι) (Fin (2 * towC S t m) → F2)
      (TowR S m)
  | 0 => stabRegTable hk t u
  | m + 1 =>
    haveI := nonempty_lam hk m
    laneTable (Lam S.numLogical m) hk t u

/-- **The gadgets of every level are fault tolerant** (Gottesman, Theorem 13.3, Definition 10.5),
those of the magic states being correct without faults. -/
theorem towK_isFTF (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (u : Prop) :
    ∀ m, (towK hk t u m).IsFTF t (towInj S.numLogical u (m + 1))
  | 0 => stabRegTable_isFTF hk hd u
  | m + 1 =>
    have := nonempty_lam hk m
    laneTable_isFTF hk hd u

/-- **Without the magic state the gadgets of every level are fault tolerant** (Gottesman,
Theorem 13.3, Definition 10.5). -/
theorem towK_isFT (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) {u : Prop} (hu : ¬u) (m : ℕ) :
    (towK hk t u m).IsFT t :=
  (towK_isFTF hk hd u m).isFT _ (towInj_eq_false hu (m + 1))

/-- The magic state is prepared at most once in a gadget, and only in the gadgets of the magic
states. -/
theorem towK_fragLocal (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) :
    ∀ m, (towK hk t u m).FragLocal (towInj S.numLogical u (m + 1)) (towInj S.numLogical u m)
  | 0 => stabRegTable_fragLocal hk t u
  | m + 1 =>
    have := nonempty_lam hk m
    laneTable_fragLocal hk t u

/-- **The gadgets of every level run in time steps with every register in a location** (Gottesman,
Definition 10.1). -/
theorem towK_inTimeSteps (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) :
    ∀ m, (towK hk t u m).InTimeSteps id
  | 0 => stabRegTable_inTimeSteps hk t u
  | m + 1 =>
    have := nonempty_lam hk m
    laneTable_inTimeSteps hk t u

/-! ### The size of the gadgets -/

/-- The size of a logical measurement on `x` copies of a code. -/
theorem lmB_mul_le (t d m : ℕ) {x : ℕ} (hx : 1 ≤ x) :
    lmB t (x * d) (x * m + 1) ≤ x ^ 2 * lmB t d (m + 1) := by
  have h1 : x * m + 1 ≤ x * (m + 1) := by nlinarith
  have h2 : 2 * (x * d) + (nR t * (x * d * 4) + x * d) + (2 * (12 * (x * d) + 1) + x * d * 2) ≤
      x * (2 * d + (nR t * (d * 4) + d) + (2 * (12 * d + 1) + d * 2)) := by nlinarith
  calc lmB t (x * d) (x * m + 1) ≤ nR t * (x * (m + 1) *
        (x * (2 * d + (nR t * (d * 4) + d) + (2 * (12 * d + 1) + d * 2)))) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
    _ = _ := by
        rw [lmB]
        ring

omit [DecidableEq ι] in
/-- The size of the gadgets for the copies `Λ` of a code. -/
theorem gB_blockPower_le (S : StabCode ι) (Λ N : Type) [Fintype Λ] [Nonempty Λ] [Fintype N]
    (t : ℕ) : gB (Λ × ι) (Fin (S.blockPower Λ).rank) N t ≤
      Fintype.card Λ ^ 2 * gB ι (Fin S.rank) N t := by
  have hx : 1 ≤ Fintype.card Λ := Fintype.card_pos
  have h1 : Fintype.card ((Fin 2 × N) × Λ × ι) =
      Fintype.card Λ * Fintype.card ((Fin 2 × N) × ι) := by
    simp only [Fintype.card_prod]
    ring
  have h2 : Fintype.card ((Fin 2 × N) × Fin (S.blockPower Λ).rank) =
      Fintype.card Λ * Fintype.card ((Fin 2 × N) × Fin S.rank) := by
    simp only [Fintype.card_prod, Fintype.card_fin, StabCode.rank_blockPower]
    ring
  have h3 := lmB_mul_le t (Fintype.card ((Fin 2 × N) × ι)) (Fintype.card ((Fin 2 × N) × Fin S.rank))
    hx
  have h4 : Fintype.card Λ ≤ Fintype.card Λ ^ 2 := Nat.le_self_pow two_ne_zero _
  have h5 := Nat.mul_le_mul_right (Fintype.card ((Fin 2 × N) × ι)) h4
  rw [gB, gB, h1, h2]
  nlinarith

omit [DecidableEq ι] in
/-- The number of copies of a bit in the gadgets for the copies `Λ` of a code. -/
theorem cL_blockPower_le (S : StabCode ι) (Λ : Type) [Fintype Λ] [Nonempty Λ] (t : ℕ) :
    cL (Λ × ι) (Fin (S.blockPower Λ).rank) t ≤ Fintype.card Λ ^ 2 * cL ι (Fin S.rank) t := by
  have h1 := gB_blockPower_le S Λ Unit t
  have h2 := gB_blockPower_le S Λ (Fin 2) t
  have h3 : 1 ≤ Fintype.card Λ ^ 2 := Nat.one_le_pow _ _ Fintype.card_pos
  rw [cL, cL]
  nlinarith

omit [DecidableEq ι] in
/-- The number of locations of a gadget for the copies `Λ` of a code. -/
theorem waitLen_blockPower_le (S : StabCode ι) (Λ : Type) [Fintype Λ] [Nonempty Λ] (t : ℕ) :
    waitLen (2 * cL (Λ × ι) (Fin (S.blockPower Λ).rank) t) (Fintype.card (LA ι)) ≤
      Fintype.card Λ ^ 2 * wL S t := by
  have h1 := cL_blockPower_le S Λ t
  have h2 : 1 ≤ Fintype.card Λ ^ 2 := Nat.one_le_pow _ _ Fintype.card_pos
  rw [wL, waitLen, waitLen, ← Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ (by nlinarith)

/-- **The size of the gadgets of the level `m`**
(Gottesman, Section 14.3): an extended rectangle has
at most `6 W k ^ (2 m)` locations, `W` the number `StabKit.wL` of locations of a gadget on a block
of the code. -/
theorem recSize_towK_le (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) : ∀ m,
    (towK hk t u m).recSize t ≤ 6 * wL S t * (S.numLogical ^ 2) ^ m
  | 0 => by
    rw [pow_zero, mul_one]
    exact recSize_stabRegTable_le hk t u
  | m + 1 => by
    have := nonempty_lam hk m
    have h1 : (towK hk t u (m + 1)).recSize t ≤
        6 * towC S t (m + 1) := recSize_laneTable_le hk t u
    refine h1.trans ((Nat.mul_le_mul_left 6 (waitLen_blockPower_le S _ t)).trans (le_of_eq ?_))
    rw [card_lam, ← pow_mul, ← pow_mul]
    ring

/-- **The threshold of the concatenation of a stabilizer code** with all its logical qubits. -/
noncomputable def towThreshold (S : StabCode ι) (t : ℕ) : ℝ :=
  seqThreshold (6 * wL S t) (S.numLogical ^ 2) t

omit [DecidableEq ι] in
/-- A block of a code has an ancilla, so a gadget has at least as many locations as time steps. -/
theorem cL_lt_wL (S : StabCode ι) (t : ℕ) : cL ι (Fin S.rank) t < wL S t := by
  have h : 0 < Fintype.card (LA ι) := Fintype.card_pos_iff.2 ⟨.inr (.inr ())⟩
  exact (by omega : cL ι (Fin S.rank) t < 2 * cL ι (Fin S.rank) t + 1).trans_le
    (Nat.le_mul_of_pos_right _ h)

omit [DecidableEq ι] in
theorem one_le_size (S : StabCode ι) (t : ℕ) : (1 : ℝ) ≤ 6 * wL S t := by
  have h1 := cL_lt_wL S t
  have h : 1 ≤ 6 * wL S t := by omega
  exact_mod_cast h

omit [DecidableEq ι] in
theorem one_le_growth (hk : 0 < S.numLogical) : (1 : ℝ) ≤ S.numLogical ^ 2 :=
  one_le_pow₀ (Nat.one_le_cast.2 hk)

omit [DecidableEq ι] in
/-- **The threshold is positive.** -/
theorem towThreshold_pos (hk : 0 < S.numLogical) (t : ℕ) : 0 < towThreshold S t :=
  seqThreshold_pos (one_le_size S t) (one_le_growth hk) t

theorem recSize_towK_le_real (hk : 0 < S.numLogical) (t : ℕ) (u : Prop) (m : ℕ) :
    ((towK hk t u m).recSize t : ℝ) ≤ 6 * wL S t * (S.numLogical ^ 2) ^ m := by
  exact_mod_cast recSize_towK_le hk t u m

/-! ### The threshold theorems -/

variable {Out : Type} [DecidableEq Out]

/-- **Lemma 15.7 with all logical qubits of a stabilizer code at every level** (Gottesman,
Section 15.8.3, eqs. (15.91)-(15.96)). Let `S` have a logical qubit and distance at least
`2 t + 1`, `t ≥ 1`. For the simulation of a circuit on registers of `k ^ L` qubits by `L` levels
there is a decoder such that the decoded family of every family of fault-path operators with the
rate `p ≤ StabKit.towThreshold S t` is a family of fault-path operators of the circuit with the rate
`Kit.seqRate`, which is at most `p / 2 ^ L`. -/
theorem isSpanFamily_tower_regs (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t)
    {u : Prop} (hu : ¬u) (L : ℕ) (s : KSpec (towA S.numLogical u L) Out) {p : ℝ} (hp : 0 ≤ p)
    (hle : p ≤ towThreshold S t) :
    seqRate (towK hk t u) t p L ≤ p / 2 ^ L ∧
    ∃ (J : Type) (_ : Fintype J)
      (Dec : ((levSeq (towK hk t u) L s).circ.Rec ×
        ((levSeq (towK hk t u) L s).B → TowLb S.numLogical 0) → ℂ) →ₗ[ℂ]
          ((s.circ.Rec × (s.B → TowLb S.numLogical L)) × J → ℂ))
      (hDec : IsSpanDecoder (levSeq (towK hk t u) L s).circ.runSpan s.circ.runSpan
        (badSeq (towK hk t u) t L s) (levSeq (towK hk t u) L s).circ.readR s.circ.readR J Dec),
      ∀ {H₀ : Type*} [NormedAddCommGroup H₀] [NormedSpace ℂ H₀] {H : Type*}
        [NormedAddCommGroup H] [InnerProductSpace ℂ H]
        (Wt : Finset (Fin ((levSeq (towK hk t u) L s).n + 2)) → H₀ →L[ℂ]
          StateSp ((levSeq (towK hk t u) L s).circ.Rec ×
            ((levSeq (towK hk t u) L s).B → TowLb S.numLogical 0)) H),
        IsSpanFamily (levSeq (towK hk t u) L s).circ.runSpan Wt p →
          IsSpanFamily s.circ.runSpan (spanFam hDec Wt) (seqRate (towK hk t u) t p L) :=
  ⟨seqRate_le ht (one_le_size S t) (one_le_growth hk) (recSize_towK_le_real hk t u) hp hle L,
    isSpanFamily_levSeq (towK_isFT hk hd hu) L s hp fun m _ => (seqRate_le_and ht (one_le_size S t)
      (one_le_growth hk) (recSize_towK_le_real hk t u) hp hle m).2⟩

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level** (Gottesman,
Section 14.3). Let `S` have a logical qubit and distance at least `2 t + 1`, `t ≥ 1`. A circuit of
Clifford gates, preparations and measurements with `N` locations on registers of `k ^ L` qubits is
simulated by `L` levels of the concatenation of `S` with itself. Noise of a rate
`p ≤ StabKit.towThreshold S t`, which acts on the blocks of the faulty locations and an environment,
gives an outcome distribution within `N p / 2 ^ L` of the ideal one. -/
theorem statDist_tower_regs_le [Fintype Out] (hk : 0 < S.numLogical) (hd : S.DistGE (2 * t + 1))
    (ht : 1 ≤ t) {u : Prop} (hu : ¬u) {L : ℕ} (s : KSpec (towA S.numLogical u L) Out) {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t) {I : Type} [Fintype I]
    (ν : AdvNoise (levSeq (towK hk t u) L s).noisy I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out s.noisy.ideal ≤ ((s.n + 2 : ℕ) : ℝ) * (p / 2 ^ L) :=
  statDist_levSeq_le_of_isFT (towK_isFT hk hd hu) ht (one_le_size S t) (one_le_growth hk)
    (recSize_towK_le_real hk t u) hp0 hp s ν hν

/-- **Theorem 14.7 with all logical qubits of a stabilizer code at every level, with the magic
state** (Gottesman, Theorem 14.7 with Section 13.5): if the circuit on registers of `k ^ L` qubits
tolerates faults of the rate `4 a p`, `a = 6 W`, at the preparations of the magic state up to the
error `η` for `τ`, noise of a rate `p ≤ StabKit.towThreshold S t` on the simulation gives an outcome
distribution within `N p / 2 ^ L + η` of `τ`. -/
theorem statDist_tower_regs_le_of_fragTol [Fintype Out] (hk : 0 < S.numLogical)
    (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {u : Prop} {L : ℕ}
    {s : KSpec (towA S.numLogical u L) Out} {p x η : ℝ} {τ : Out → ℝ}
    (hs : s.FragTol (towInj S.numLogical u L) x η τ) (hp0 : 0 ≤ p) (hp : p ≤ towThreshold S t)
    (hx : 4 * (6 * wL S t) * p ≤ x) {I : Type} [Fintype I]
    (ν : AdvNoise (levSeq (towK hk t u) L s).noisy I) (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out τ ≤ ((s.n + 2 : ℕ) : ℝ) * (p / 2 ^ L) + η :=
  statDist_levSeq_le (towK_isFTF hk hd u) (towK_fragLocal hk t u) ht (one_le_size S t)
    (one_le_growth hk) (recSize_towK_le_real hk t u) hp0 hp hs hx ν hν

/-- **Theorem 15.5 with all logical qubits of a stabilizer code at every level** (Gottesman,
Section 15.8.3). Let `S` have a logical qubit and distance at least `2 t + 1`, `t ≥ 1`, and let
`m η` be at most `StabKit.towThreshold S t`. For every `ε > 0` and every bound `T` there is a number
of levels from which on every circuit of Clifford gates on registers of `k ^ L` qubits with at most
`T` locations and a terminal measurement is simulated within `ε`: for every Hamiltonian model of the
simulation (Definition 15.2) with a bath on any Hilbert space, coupling terms of norm at most `η`
and at most `m` of them at each location, and for every mixed state of the bath, the distribution of
the measured outcomes is within statistical distance `ε` of the ideal one. -/
theorem exists_level_statDist_tower_regs [Fintype Out] (hk : 0 < S.numLogical)
    (hd : S.DistGE (2 * t + 1)) (ht : 1 ≤ t) {u : Prop} (hu : ¬u) {η : ℝ} (hη0 : 0 ≤ η) {m : ℕ}
    (hle : m * η ≤ towThreshold S t) (T : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ L₀, ∀ L ≥ L₀, ∀ s : KSpec (towA S.numLogical u L) Out, s.circ.IsTerminal → s.n + 2 ≤ T →
      ∀ (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {r : ℕ}
        (Mh : (levSeq (towK hk t u) L s).circ.HamModel H r),
        (∀ a, ∀ x ∈ Set.Icc (0 : ℝ) Mh.steps, ‖Mh.hSB a x‖ ≤ η) →
        (∀ i, locCount Mh.cloc Mh.steps (some i) ≤ m) → ∀ {κ : Type} (ρ : BathMixture H κ),
          statDist (ρ.law fun h => outDistQ (levSeq (towK hk t u) L s).circ.readR
            (Mh.evolution (Mh.initI h))) s.circ.cm.ideal ≤ ε :=
  exists_level_statDist_levSeq (towK_isFT hk hd hu) ht (one_le_size S t) (one_le_growth hk)
    (recSize_towK_le_real hk t u) hη0 hle T hε

end StabKit

end HilbertMB
