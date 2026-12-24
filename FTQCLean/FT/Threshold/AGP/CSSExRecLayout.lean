/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CNOTAligned
import FTQCLean.FT.Threshold.AGP.CSSCompileEmbed
import FTQCLean.FT.Threshold.CSSCircuitEnds

/-!
# One layout for the exRecs of `FT(C)`

Every location `j` of a CSS circuit `C` of basis `b` has, in the simulation `FT(C)`
(`AGP.Compile.ft`), the exRec of AGP's certificates with the same locations
(`AGP.Compile.exSpec`): the rest exRec `restSSpec`, the measurement exRec `measSSpec b`, the
preparation exRec `prepSSpec b`, and the aligned `CNOT` exRec `cnotASpec`. All four have one layout
(`AGP.Compile.exSpec_ops`): the leading EC gadgets of the input blocks, the gadget of `j`
(`AGP.Compile.gadOps`), and the trailing EC gadgets of the output blocks, the EC gadget of index
`e` acting on the data block `t` being `ecS (7 t) e true`. A location has no leading EC gadget when
it prepares, and no trailing one when it measures (`AGP.Compile.nIn`, `AGP.Compile.nOut`).

The qubits of the exRec are blocks of seven: the data blocks `0` and `1` and the four ancilla
blocks `2 + 4 e, …, 5 + 4 e` of the EC gadget of index `e`. Placing the blocks along a map
`AGP.Compile.exBlk d ec` (the data blocks along `d`, the ancilla blocks of the EC gadget `e` along
`ec e`), the EC gadget of index `e` on the data block `t` is the EC gadget of `FT(C)` placed on
the blocks of its link (`AGP.Compile.ecBlk`, `AGP.Compile.place_ecS_exBlk`), and the gadget is the
gadget of `FT(C)` placed on its own blocks (`AGP.Compile.place_gadOps_exBlk`).

## Main definitions

* `AGP.Compile.exSpec`: the exRec of a location.
* `AGP.Compile.exBlk`: the blocks of an exRec.

## Main statements

* `AGP.Compile.exSpec_ops`: the layout of the four exRecs.
* `AGP.Compile.at7_exBlk_ecShift`, `AGP.Compile.at7_exBlk_of_lt`: the placement of the EC gadgets
  and of the gadget.
* `AGP.Compile.place_ecS_exBlk`, `AGP.Compile.place_gadOps_exBlk`: the locations of an exRec,
  placed on its blocks, are the locations of `FT(C)`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§5, 7.2.2, 8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Definition 10.6, Section 14.7.4.
-/

namespace AGP

namespace Compile

open OneBlock

variable {Q : Type}

/-- **The exRec of a location** of basis `b`: the rest exRec, the measurement exRec of `b`, the
preparation exRec of `b`, and the aligned `CNOT` exRec. -/
def exSpec (b : Bool) : CSSTower.Op Q → Spec
  | .prep _ => prepSSpec b
  | .cnot _ _ _ => cnotASpec
  | .meas _ => measSSpec b
  | .wait _ => restSSpec

/-- The number of blocks of a location. -/
def arity : CSSTower.Op Q → ℕ
  | .cnot _ _ _ => 2
  | _ => 1

/-- The number of leading EC gadgets of a location: none for a preparation. -/
def nIn (op : CSSTower.Op Q) : ℕ :=
  if op.isPrep then 0 else arity op

/-- The number of trailing EC gadgets of a location: none for a measurement. -/
def nOut : CSSTower.Op Q → ℕ
  | .meas _ => 0
  | op => arity op

/-- The EC gadgets of indices `s, …, s + m - 1` on the data blocks `0, …, m - 1`. -/
def ecRow (s m : ℕ) : List Op :=
  (List.range m).flatMap fun t => ecS (7 * t) (s + t) true

/-- **The layout of the exRecs**: the leading EC gadgets, the gadget of the location, and the
trailing EC gadgets. -/
theorem exSpec_ops (b : Bool) (op : CSSTower.Op Q) :
    (exSpec b op).pre ++ (exSpec b op).post =
      ecRow 0 (nIn op) ++ gadOps b op ++ ecRow (nIn op) (nOut op) := by
  cases op <;> cases b <;>
    simp [exSpec, nIn, nOut, arity, ecRow, gadOps, prepSSpec, prepSpec, measSSpec, measSpec,
      restSSpec, restSpec, cnotASpec, CSSTower.Op.isPrep, List.range_succ]

/-- **The blocks of an exRec**: the data blocks `0, 1` along `d`, and the ancilla block
`2 + 4 e + r` along `ec e (2 + r)` (`r < 4`), as in `AGP.Compile.ecBlk`. -/
def exBlk {X : Type} (d : ℕ → X) (ec : ℕ → ℕ → X) (n : ℕ) : X :=
  if n < 2 then d n else ec ((n - 2) / 4) ((n - 2) % 4 + 2)

/-- The qubits of the EC gadget of index `0` on the block `0` are the data block and the four
ancilla blocks `2, …, 5`. -/
theorem qubits_ecS (z : Bool) :
    ∀ o ∈ ecS 0 0 z, ∀ n ∈ o.qubits, n < 7 ∨ 14 ≤ n ∧ n < 42 := by
  cases z <;> decide +kernel

/-- **The EC gadget of index `e` on the data block `t` in an exRec** is the EC gadget of index
`0` placed on the data block `d t` and the ancilla blocks `ec e`. -/
theorem at7_exBlk_ecShift {X : Type} (d : ℕ → X) (ec : ℕ → ℕ → X) {t : ℕ} (ht : t < 2) (e : ℕ)
    {n : ℕ} (hn : n < 7 ∨ 14 ≤ n ∧ n < 42) :
    at7 (exBlk d ec) (ecShift (7 * t) e n) = at7 (fun c => if c < 2 then d t else ec e c) n := by
  rcases hn with hn | ⟨hn1, hn2⟩
  · have h14 : n < 14 := by omega
    have h1 : (7 * t + n) / 7 = t := by omega
    have h2 : n / 7 = 0 := by omega
    simp only [at7, ecShift, h14, ↓reduceIte, exBlk, h1, ht, h2, Nat.ofNat_pos]
    ext
    · rfl
    · simp only [Fin.ofNat]
      omega
  · have h0 : ¬ n < 14 := by omega
    have h1 : (ancA0 e + (n - 14)) / 7 = 4 * e + n / 7 := by
      simp only [ancA0]
      omega
    have h2 : ¬ 4 * e + n / 7 < 2 := by omega
    have h3 : (4 * e + n / 7 - 2) / 4 = e := by omega
    have h4 : (4 * e + n / 7 - 2) % 4 + 2 = n / 7 := by omega
    have h5 : ¬ n / 7 < 2 := by omega
    simp only [at7, ecShift, h0, ↓reduceIte, exBlk, h1, h2, h3, h4, h5]
    ext
    · rfl
    · simp only [Fin.ofNat, ancA0]
      omega

/-- **The gadget in an exRec**: on the qubits of the data blocks `0` and `1`, the blocks of an
exRec are the data blocks. -/
theorem at7_exBlk_of_lt {X : Type} (d : ℕ → X) (ec : ℕ → ℕ → X) {n : ℕ} (hn : n < 14) :
    at7 (exBlk d ec) n = at7 d n := by
  have h : n / 7 < 2 := by omega
  simp [at7, exBlk, h]

/-- The qubits of the gadget of a location are those of its data blocks `0` and `1`. -/
theorem qubits_gadOps (b : Bool) (op : CSSTower.Op Q) :
    ∀ o ∈ gadOps b op, ∀ n ∈ o.qubits, n < 14 := by
  cases op <;> cases b <;> simp only [gadOps] <;> decide +kernel

/-- A placement reads the map of qubits on the qubits of the location only. -/
theorem Op.place_congr {X : Type} [DecidableEq X] {ι ι' : ℕ → X} (o : Op)
    (h : ∀ n ∈ o.qubits, ι n = ι' n) : o.place ι = o.place ι' := by
  cases o with
  | cnot c t =>
    have hc := h c (by simp [Op.qubits])
    have ht := h t (by simp [Op.qubits])
    simp only [Op.place, hc, ht]
  | _ q =>
    have hq := h q (by simp [Op.qubits])
    simp only [Op.place, hq]

/-- An EC gadget whose data block is the block of its qubit: the blocks of `AGP.Compile.ecBlk`. -/
theorem ecBlk_eq_ite {L Lk : Type} (q : Q) (k : Lk) :
    (fun c => if c < 2 then Sum.inl q else ecBlk (L := L) q k c) = ecBlk q k := by
  funext c
  rcases c with _ | _ | c
  · rfl
  · rfl
  · simp

/-- **An EC gadget of an exRec is an EC gadget of `FT(C)`**: a location of the EC gadget of
index `e` on the data block `t`, placed on the blocks of the exRec, is the location of the EC
gadget of index `0` placed on the blocks `ecBlk q k` of a link `k` on `q`, when the data block
`t` is the block of `q` and the ancilla blocks of index `e` are those of `k`. -/
theorem place_ecS_exBlk {L Lk : Type} [DecidableEq Q] [DecidableEq L] [DecidableEq Lk]
    {d : ℕ → CSSTower.BN Q L Lk} {ec : ℕ → ℕ → CSSTower.BN Q L Lk} {t : ℕ} (ht : t < 2) {e : ℕ}
    {q : Q} {k : Lk} (hd : d t = Sum.inl q) (hec : ec e = ecBlk q k) {z : Bool} {o : Op}
    (ho : o ∈ ecS 0 0 z) :
    (o.relabel (ecShift (7 * t) e)).place (at7 (exBlk d ec)) = o.place (at7 (ecBlk q k)) := by
  rw [Op.place_relabel, ← ecBlk_eq_ite q k, ← hd, ← hec]
  exact Op.place_congr _ fun n hn => at7_exBlk_ecShift d ec ht e (qubits_ecS z o ho n hn)

/-- **The gadget of an exRec is the gadget of `FT(C)`**: placed on the blocks of the exRec, a
location of the gadget is placed on the data blocks. -/
theorem place_gadOps_exBlk {X : Type} [DecidableEq X] (d : ℕ → X) (ec : ℕ → ℕ → X) {b : Bool}
    {op : CSSTower.Op Q} {o : Op} (ho : o ∈ gadOps b op) :
    o.place (at7 (exBlk d ec)) = o.place (at7 d) :=
  Op.place_congr _ fun n hn => at7_exBlk_of_lt d ec (qubits_gadOps b op o ho n hn)

end Compile

end AGP
