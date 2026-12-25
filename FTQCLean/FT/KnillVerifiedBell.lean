/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.KnillRecursiveBell

/-!
# Knill's `C4/C6` scheme: a verified Bell-pair preparation from lower-level gadgets

In Knill's recursive scheme (Knill, Nature 434, 39 (2005); Gottesman, Section 16.1, titled only;
book lines L8921, L13867, L15313) the encoded Bell pair of level `m + 1` is prepared by level-`m`
gadgets acting on its level-`m` sub-blocks. The recursion of `FTQCLean.FT.KnillFlaggedDecoding`
(`KnillConcat.kb`) needs this preparation to be fault tolerant at the level of sub-blocks: **one
failed level-`m` gadget damages at most one sub-block of each Bell block**, so that the Bell block
is damaged as a whole only by two failed gadgets (the term `d X_m ^ 2`). This file proves that
property for a concrete verified preparation, for every code of the concatenation (`C4` at level
`1`, `C6` above), and the quadratic rate of its whole-block damage.

## Model (level reduction)

The analysis is at the level of the sub-blocks: a level-`(m + 1)` block is a frame on
`M × A` (`M` the sub-blocks, `A` the logical qubits of one sub-block, `KnillConcat.TopCode`), each
level-`m` gadget acts as its ideal logical operation unless it **fails**, and a failed gadget
leaves an arbitrary Pauli error on the sub-blocks it acts on (flagged failures are treated as
arbitrary errors as well). The preparation (`KnillConcat.VFaults`):

1. encoders (any circuits, not modelled) of `|+̄+̄⟩` on the blocks `A`, `A'` and of `|0̄0̄⟩` on the
   blocks `B`, `B'`; a failed encoder leaves an arbitrary error on its whole block;
2. a transversal `CNOT` from `A'` to `A` and the readout of `A'` in the `X` basis, which detects the
   `Z` errors of `A` (Steane's verification); a transversal `CNOT` from `B` to `B'` and the readout
   of `B'` in the `Z` basis, which detects the `X` errors of `B`;
3. a transversal `CNOT` from `A` to `B`; the output is the Bell pair `(A, B)`.

The run is accepted (`KnillConcat.VFaults.Accepted`) when both readouts are trivial on the
verified states. The **units** (`KnillConcat.VUnit`) are the four encoders and, for every
sub-block `j`, the five level-`m` gadgets of the transversal steps at `j`; the encoders are
charged to a designated sub-block `j₀` (`KnillConcat.VUnit.home`).

The states are described by their stabilizers in the frame picture: a frame is trivial on
`|0̄0̄⟩` (`KnillConcat.TopCode.Triv0`) when it is in the normalizer with a logical value of `Z`
type, on `|+̄+̄⟩` (`KnillConcat.TopCode.TrivP`) with a logical value of `X` type, and on the Bell
pair (`KnillConcat.TopCode.TrivBell`) when both blocks are in the normalizer with equal logical
values (the encoded `X̄X̄`, `Z̄Z̄` stabilize the pair).

## Main results

* `KnillConcat.TopCode.trivBell_cnotFrame`: the transversal `CNOT` maps `|+̄+̄⟩ ⊗ |0̄0̄⟩` to the
  encoded Bell pair, in the frame picture.
* `KnillConcat.TopCode.exists_trivP_add`, `KnillConcat.TopCode.exists_triv0_add` (**a distance-2
  code with a completion on every sub-block**): an `X` error on `|+̄+̄⟩` (a `Z` error on
  `|0̄0̄⟩`) is equivalent to an error on any chosen sub-block.
* `KnillConcat.c4Top_completes`, `KnillConcat.top_completes`: `C4` and `C6` have this
  completion property.
* `KnillConcat.VFaults.accepted_of_none`, `KnillConcat.VFaults.out_of_none`: without failures the
  run is accepted and delivers the ideal Bell pair.
* `KnillConcat.VFaults.out_of_only` (**the verified preparation is fault tolerant at the level of
  sub-blocks**): if at most one unit failed and the run is accepted, the delivered Bell pair is,
  up to its stabilizer, damaged only on the sub-block `home u` of each block.
* `KnillConcat.vsel`, `KnillConcat.vsel_cases` (**two attempts, no post-selection**): two
  preparations run in parallel and the first accepted one is delivered (none is flagged). Either
  two units failed, or the delivered pair is, up to its stabilizer, damaged on at most one
  sub-block `j` of each block, and only if a unit with home `j` failed.
* `KnillConcat.prob_two_le` (**the whole-block rate is quadratic**): if the failures of the units
  are witnessed in pairwise disjoint regions with weights at most `X`, two units fail with
  probability at most `C(N, 2) X ^ 2`; for the two attempts `N = 2 (4 + 5 |M|)`
  (`KnillConcat.card_vunit2`), the constant `d` of `KnillConcat.kb`.
* `KnillConcat.c6Enc0_correct`, `KnillConcat.c6EncP_correct`, `KnillConcat.c4Enc_correct`
  (**the encoders exist**): `|0̄0̄⟩` of `C6` is prepared from `|++⟩ ⊗ |00⟩ ⊗ |00⟩` on the three
  sub-blocks by two transversal `CNOT`s between sub-blocks and four `CNOT`s inside sub-blocks
  (logical Cliffords of one sub-block), `|+̄+̄⟩` by a transversal Hadamard after it, and `|0̄0̄⟩`
  and `|+̄+̄⟩` of `C4` from `|+000⟩` by three `CNOT`s: the stabilizer of the input is mapped into
  the frames trivial on the encoded state (kernel `decide`).
* `KnillConcat.vsel_instance`: the hypotheses are satisfiable.

## Restrictions

* In the fault analysis the encoders are black boxes: their output is the ideal state plus an
  arbitrary error when one of their gadgets fails, and a failed encoder is one unit however many
  gadgets it contains. The encoders above show the ideal states are reachable by level-`m`
  operations; their correctness is stated on stabilizer generators (the frames of the input
  stabilizer are mapped into the six-dimensional space of frames trivial on the output, whose
  dimension is not formalized here).
* The sub-blocks are treated by level reduction (ideal logical operations unless the gadget
  failed); the lower-level structure of the sub-blocks and the overlap of consecutive gadgets are
  the subject of `FTQCLean.FT.KnillRecursiveLayout`.
-/

open Finset PauliFrame

namespace KnillConcat

/-! ### `X` and `Z` parts on blocks -/

section Parts

variable {M A : Type}

theorem OnBlocks.px {E : Finset M} {v : Symp (M × A) F2} (hv : OnBlocks E v) :
    OnBlocks E (px v) := fun q hq => ⟨(hv q hq).1, rfl⟩

theorem OnBlocks.pz {E : Finset M} {v : Symp (M × A) F2} (hv : OnBlocks E v) :
    OnBlocks E (pz v) := fun q hq => ⟨rfl, (hv q hq).2⟩

theorem px_px {ι : Type*} (v : Symp ι F2) : px (px v) = px v := by
  funext s
  rcases s with i | i <;> rfl

theorem pz_pz {ι : Type*} (v : Symp ι F2) : pz (pz v) = pz v := by
  funext s
  rcases s with i | i <;> rfl

theorem pz_px {ι : Type*} (v : Symp ι F2) : pz (px v) = 0 := by
  funext s
  rcases s with i | i <;> rfl

theorem px_pz {ι : Type*} (v : Symp ι F2) : px (pz v) = 0 := by
  funext s
  rcases s with i | i <;> rfl

theorem OnBlocks.cnotFrame {E : Finset M} {u v : Symp (M × A) F2} (hu : OnBlocks E u)
    (hv : OnBlocks E v) : OnBlocks E (cnotFrame u v).1 ∧ OnBlocks E (cnotFrame u v).2 := by
  rw [cnotFrame_eq]
  exact ⟨hu.add hv.pz, hv.add hu.px⟩

theorem onBlocks_of_blockOf {E : Finset M} {v : Symp (M × A) F2}
    (h : ∀ j, j ∉ E → blockOf v j = 0) : OnBlocks E v := fun q hq =>
  ⟨congrFun (h q.1 hq) (Sum.inl q.2), congrFun (h q.1 hq) (Sum.inr q.2)⟩

end Parts

/-! ### The stabilizers of `|0̄0̄⟩`, `|+̄+̄⟩` and the Bell pair -/

namespace TopCode

variable {M A : Type} (c : TopCode M A)

/-- **A frame trivial on the encoded `|0̄0̄⟩`**: in the normalizer, with a logical value of `Z`
type. -/
def Triv0 (v : Symp (M × A) F2) : Prop := v ∈ c.N ∧ px (c.L v) = 0

/-- **A frame trivial on the encoded `|+̄+̄⟩`**: in the normalizer, with a logical value of `X`
type. -/
def TrivP (v : Symp (M × A) F2) : Prop := v ∈ c.N ∧ pz (c.L v) = 0

/-- **A pair of frames trivial on the encoded Bell pair**: both in the normalizer, with equal
logical values (the encoded `X̄X̄` and `Z̄Z̄` stabilize the pair). -/
def TrivBell (a b : Symp (M × A) F2) : Prop := a ∈ c.N ∧ b ∈ c.N ∧ c.L a = c.L b

/-- **The completion property of a code over sub-blocks**: every frame becomes a normalizer frame
after a correction on any one chosen sub-block (the syndrome map of every sub-block is onto). -/
def Completes : Prop := ∀ (v : Symp (M × A) F2) (j : M), ∃ w, OnBlocks {j} w ∧ v + w ∈ c.N

variable {c}

theorem triv0_zero : c.Triv0 0 := ⟨zero_mem _, by rw [map_zero, map_zero]⟩

theorem trivP_zero : c.TrivP 0 := ⟨zero_mem _, by rw [map_zero, map_zero]⟩

theorem trivBell_zero : c.TrivBell 0 0 := ⟨zero_mem _, zero_mem _, rfl⟩

theorem IsCSS.pz_mem (hc : c.IsCSS) {v : Symp (M × A) F2} (hv : v ∈ c.N) : pz v ∈ c.N := by
  rw [pz_eq]
  exact c.N.add_mem hv (hc.px_mem v hv)

theorem IsCSS.L_pz (hc : c.IsCSS) (v : Symp (M × A) F2) : c.L (pz v) = pz (c.L v) := by
  rw [pz_eq, map_add, hc.L_px, ← pz_eq]

/-- **The transversal `CNOT` prepares the encoded Bell pair** from `|+̄+̄⟩ ⊗ |0̄0̄⟩`, in the frame
picture: it maps a frame trivial on `|+̄+̄⟩` and a frame trivial on `|0̄0̄⟩` to a pair trivial on
the Bell pair. -/
theorem trivBell_cnotFrame (hc : c.IsCSS) {a b : Symp (M × A) F2} (ha : c.TrivP a)
    (hb : c.Triv0 b) : c.TrivBell (cnotFrame a b).1 (cnotFrame a b).2 := by
  rw [cnotFrame_eq]
  refine ⟨c.N.add_mem ha.1 (hc.pz_mem hb.1), c.N.add_mem hb.1 (hc.px_mem a ha.1), ?_⟩
  have hLa : px (c.L a) = c.L a := by
    have h := px_add_pz (c.L a)
    rwa [ha.2, add_zero] at h
  have hLb : pz (c.L b) = c.L b := by
    have h := px_add_pz (c.L b)
    rwa [hb.2, zero_add] at h
  rw [map_add, map_add, hc.L_pz, hc.L_px, hLa, hLb]
  abel

/-- A frame of `Z` type that is trivial on `|+̄+̄⟩` is harmless. -/
theorem L_pz_eq_zero (hc : c.IsCSS) {v : Symp (M × A) F2} (h : c.TrivP (pz v)) :
    c.L (pz v) = 0 := by
  have h2 := h.2
  rwa [hc.L_pz, pz_pz, ← hc.L_pz] at h2

/-- A frame of `X` type that is trivial on `|0̄0̄⟩` is harmless. -/
theorem L_px_eq_zero (hc : c.IsCSS) {v : Symp (M × A) F2} (h : c.Triv0 (px v)) :
    c.L (px v) = 0 := by
  have h2 := h.2
  rwa [hc.L_px, px_px, ← hc.L_px] at h2

/-- **An `X` error on `|+̄+̄⟩` is equivalent to an error on any chosen sub-block** (and so is
every error whose `Z` part is harmless): for a code that detects every error on one sub-block and
has the completion property. -/
theorem exists_trivP_add (hc : c.IsCSS) (hcomp : c.Completes) {e : Symp (M × A) F2}
    (he : pz e ∈ c.N ∧ c.L (pz e) = 0) (j : M) : ∃ w, OnBlocks {j} w ∧ c.TrivP (e + w) := by
  obtain ⟨w, hw, hN⟩ := hcomp e j
  refine ⟨w, hw, hN, ?_⟩
  have hpw : pz w ∈ c.N := by
    have h1 := c.N.add_mem (hc.pz_mem hN) he.1
    rwa [map_add, show pz e + pz w + pz e = pz w by f2_abel] at h1
  have hw0 : pz w = 0 := c.detect _ hpw j hw.pz
  rw [← hc.L_pz, map_add, hw0, add_zero, he.2]

/-- **A `Z` error on `|0̄0̄⟩` is equivalent to an error on any chosen sub-block** (and so is
every error whose `X` part is harmless). -/
theorem exists_triv0_add (hc : c.IsCSS) (hcomp : c.Completes) {e : Symp (M × A) F2}
    (he : px e ∈ c.N ∧ c.L (px e) = 0) (j : M) : ∃ w, OnBlocks {j} w ∧ c.Triv0 (e + w) := by
  obtain ⟨w, hw, hN⟩ := hcomp e j
  refine ⟨w, hw, hN, ?_⟩
  have hpw : px w ∈ c.N := by
    have h1 := c.N.add_mem (hc.px_mem _ hN) he.1
    rwa [map_add, show px e + px w + px e = px w by f2_abel] at h1
  have hw0 : px w = 0 := c.detect _ hpw j hw.px
  rw [← hc.L_px, map_add, hw0, add_zero, he.2]

end TopCode

/-! ### `C4` and `C6` have the completion property -/

/-- **`C4` has the completion property**: every frame is completed to a normalizer frame by an
error on any one qubit (the `X` and `Z` syndromes of `C4` are one bit each). -/
theorem c4Top_completes : c4Top.Completes := by
  have key : ∀ (x : Fin 4 → F2) (j : Fin 4), Matrix.mulVec Code422.checkMatrix
      (x + Pi.single j ((Matrix.mulVec Code422.checkMatrix x) 0)) = 0 := by decide
  intro v j
  set x : Fin 4 → F2 := Symp.x (c4re v)
  set z : Fin 4 → F2 := Symp.z (c4re v)
  refine ⟨fun s => Sum.elim
    (fun q => if q.1 = j then (Matrix.mulVec Code422.checkMatrix x) 0 else 0)
    (fun q => if q.1 = j then (Matrix.mulVec Code422.checkMatrix z) 0 else 0) s,
    fun q hq => ?_, ?_⟩
  · have hq' : q.1 ≠ j := by simpa using hq
    simp [hq']
  · change c4re _ ∈ Symp.dual Code422.code.hat
    refine CSSCode.mem_dual_hat_toStabCode (C := Code422.css).2 ⟨?_, ?_⟩
    · change Symp.x _ ∈ Code422.classicalCode.dual
      rw [Code422.mem_classicalCode_dual_iff]
      convert key x j using 2
      funext i
      change x i + (if i = j then Matrix.mulVec Code422.checkMatrix x 0 else 0) =
        x i + (Pi.single j (Matrix.mulVec Code422.checkMatrix x 0) : Fin 4 → F2) i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]
    · change Symp.z _ ∈ Code422.classicalCode.dual
      rw [Code422.mem_classicalCode_dual_iff]
      convert key z j using 2
      funext i
      change z i + (if i = j then Matrix.mulVec Code422.checkMatrix z 0 else 0) =
        z i + (Pi.single j (Matrix.mulVec Code422.checkMatrix z 0) : Fin 4 → F2) i
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij]

/-- `C6` has the completion property (`KnillConcat.c6_exists_completion`). -/
theorem c6Top_completes : c6Top.Completes := c6_exists_completion

/-- **Every code of Knill's concatenation has the completion property.** -/
theorem top_completes : ∀ n, (top n).Completes
  | 0 => c4Top_completes
  | _ + 1 => c6Top_completes

/-! ### The verified preparation -/

/-- **The faults of the verified Bell-pair preparation**, as the errors left by failed level-`m`
gadgets on the sub-blocks: the outputs of the four encoders, the two check `CNOT`s, the two
readouts and the final `CNOT`. -/
structure VFaults (M A : Type) where
  /-- The error of the encoder of `|+̄+̄⟩` on the block `A`. -/
  encA : Symp (M × A) F2
  /-- The error of the encoder of `|+̄+̄⟩` on the check block `A'`. -/
  encA' : Symp (M × A) F2
  /-- The error of the encoder of `|0̄0̄⟩` on the block `B`. -/
  encB : Symp (M × A) F2
  /-- The error of the encoder of `|0̄0̄⟩` on the check block `B'`. -/
  encB' : Symp (M × A) F2
  /-- The faults of the check `CNOT` from `A'` to `A`, on `A'`. -/
  cnA' : Symp (M × A) F2
  /-- The faults of the check `CNOT` from `A'` to `A`, on `A`. -/
  cnA : Symp (M × A) F2
  /-- The faults of the check `CNOT` from `B` to `B'`, on `B`. -/
  cnB : Symp (M × A) F2
  /-- The faults of the check `CNOT` from `B` to `B'`, on `B'`. -/
  cnB' : Symp (M × A) F2
  /-- The flips of the `X` readout of `A'`. -/
  msA' : Symp (M × A) F2
  /-- The flips of the `Z` readout of `B'`. -/
  msB' : Symp (M × A) F2
  /-- The faults of the final `CNOT` from `A` to `B`, on `A`. -/
  fA : Symp (M × A) F2
  /-- The faults of the final `CNOT` from `A` to `B`, on `B`. -/
  fB : Symp (M × A) F2

namespace VFaults

variable {M A : Type} (c : TopCode M A) (φ : VFaults M A)

/-- The frame of `A` after its check `CNOT`. -/
def outA : Symp (M × A) F2 := (cnotFrame φ.encA' φ.encA).2 + φ.cnA

/-- The frame of `A'` at its readout, with the readout flips. -/
def chkA : Symp (M × A) F2 := (cnotFrame φ.encA' φ.encA).1 + φ.cnA' + φ.msA'

/-- The frame of `B` after its check `CNOT`. -/
def outB : Symp (M × A) F2 := (cnotFrame φ.encB φ.encB').1 + φ.cnB

/-- The frame of `B'` at its readout, with the readout flips. -/
def chkB : Symp (M × A) F2 := (cnotFrame φ.encB φ.encB').2 + φ.cnB' + φ.msB'

/-- **The run is accepted**: the `X` readout of `A'` (its `Z` part) is trivial on `|+̄+̄⟩` and
the `Z` readout of `B'` (its `X` part) is trivial on `|0̄0̄⟩`. -/
def Accepted : Prop := c.TrivP (pz φ.chkA) ∧ c.Triv0 (px φ.chkB)

/-- **The delivered Bell pair**: the transversal `CNOT` from `A` to `B` with its faults. -/
def out : Symp (M × A) F2 × Symp (M × A) F2 :=
  cnotFrame φ.outA φ.outB + (φ.fA, φ.fB)

end VFaults

/-- **The units of the preparation**: the four encoders (`inl 0, 1, 2, 3` for `A`, `A'`, `B`,
`B'`) and, for every sub-block `j`, the five level-`m` gadgets at `j` (`inr (0, j)`: check `CNOT`
of `A`; `inr (1, j)`: check `CNOT` of `B`; `inr (2, j)`, `inr (3, j)`: readouts of `A'`, `B'`;
`inr (4, j)`: final `CNOT`). -/
abbrev VUnit (M : Type) : Type := Fin 4 ⊕ Fin 5 × M

/-- **The sub-block charged with a unit**: its own sub-block for a transversal gadget, the
designated sub-block `j₀` for an encoder. -/
def VUnit.home {M : Type} (j₀ : M) : VUnit M → M
  | .inl _ => j₀
  | .inr (_, j) => j

namespace VFaults

variable {M A : Type} (c : TopCode M A) (φ : VFaults M A)

/-- **The unit `u` failed**: its error is not zero. -/
def Faulty : VUnit M → Prop
  | .inl 0 => φ.encA ≠ 0
  | .inl 1 => φ.encA' ≠ 0
  | .inl 2 => φ.encB ≠ 0
  | .inl 3 => φ.encB' ≠ 0
  | .inr (0, j) => blockOf φ.cnA' j ≠ 0 ∨ blockOf φ.cnA j ≠ 0
  | .inr (1, j) => blockOf φ.cnB j ≠ 0 ∨ blockOf φ.cnB' j ≠ 0
  | .inr (2, j) => blockOf φ.msA' j ≠ 0
  | .inr (3, j) => blockOf φ.msB' j ≠ 0
  | .inr (4, j) => blockOf φ.fA j ≠ 0 ∨ blockOf φ.fB j ≠ 0

/-- At most the unit `u₀` failed. -/
def Only (u₀ : VUnit M) : Prop := ∀ u, φ.Faulty u → u = u₀

variable {φ}

theorem eq_zero_of_not_faulty {v : Symp (M × A) F2} (h : ¬ v ≠ 0) : v = 0 := not_not.1 h

theorem onBlocks_of_only {u₀ : VUnit M} {j : M} {v : Symp (M × A) F2} (k : Fin 5)
    (hu : ∀ j', u₀ = .inr (k, j') → j' = j)
    (hv : ∀ j', blockOf v j' ≠ 0 → (.inr (k, j') : VUnit M) = u₀) : OnBlocks {j} v :=
  onBlocks_of_blockOf fun j' hj' => by
    by_contra h
    exact hj' (mem_singleton.2 (hu j' (hv j' h).symm))

theorem zero_of_only {u₀ : VUnit M} {v : Symp (M × A) F2} (k : Fin 5)
    (hu : ∀ j', u₀ ≠ .inr (k, j'))
    (hv : ∀ j', blockOf v j' ≠ 0 → (.inr (k, j') : VUnit M) = u₀) : v = 0 :=
  eq_zero_of_onBlocks_empty (onBlocks_of_blockOf fun j' _ => not_not.1 fun h =>
    hu j' (hv j' h).symm)

/-- **Without failures the run is accepted.** -/
theorem accepted_of_none (h : ∀ u, ¬ φ.Faulty u) : φ.Accepted c := by
  have e0 : φ.encA' = 0 := not_not.1 (h (.inl 1))
  have e1 : φ.encA = 0 := not_not.1 (h (.inl 0))
  have e2 : φ.encB = 0 := not_not.1 (h (.inl 2))
  have e3 : φ.encB' = 0 := not_not.1 (h (.inl 3))
  have hb : ∀ (v : Symp (M × A) F2), (∀ j, blockOf v j = 0) → v = 0 := fun v hv =>
    eq_zero_of_onBlocks_empty (onBlocks_of_blockOf fun j _ => hv j)
  have m1 : φ.cnA' = 0 := hb _ fun j => not_not.1 fun hj => h (.inr (0, j)) (Or.inl hj)
  have m2 : φ.msA' = 0 := hb _ fun j => not_not.1 fun hj => h (.inr (2, j)) hj
  have m3 : φ.cnB' = 0 := hb _ fun j => not_not.1 fun hj => h (.inr (1, j)) (Or.inr hj)
  have m4 : φ.msB' = 0 := hb _ fun j => not_not.1 fun hj => h (.inr (3, j)) hj
  refine ⟨?_, ?_⟩
  · simp only [chkA, e0, e1, m1, m2, cnotFrame_eq, map_zero, add_zero]
    exact TopCode.trivP_zero
  · simp only [chkB, e2, e3, m3, m4, cnotFrame_eq, map_zero, add_zero]
    exact TopCode.triv0_zero

/-- **Without failures the run delivers the ideal Bell pair.** -/
theorem out_of_none (h : ∀ u, ¬ φ.Faulty u) : φ.out = 0 := by
  have hb : ∀ (v : Symp (M × A) F2), (∀ j, blockOf v j = 0) → v = 0 := fun v hv =>
    eq_zero_of_onBlocks_empty (onBlocks_of_blockOf fun j _ => hv j)
  have e0 : φ.encA' = 0 := not_not.1 (h (.inl 1))
  have e1 : φ.encA = 0 := not_not.1 (h (.inl 0))
  have e2 : φ.encB = 0 := not_not.1 (h (.inl 2))
  have e3 : φ.encB' = 0 := not_not.1 (h (.inl 3))
  have m1 : φ.cnA = 0 := hb _ fun j => not_not.1 fun hj => h (.inr (0, j)) (Or.inr hj)
  have m2 : φ.cnB = 0 := hb _ fun j => not_not.1 fun hj => h (.inr (1, j)) (Or.inl hj)
  have m3 : φ.fA = 0 := hb _ fun j => not_not.1 fun hj => h (.inr (4, j)) (Or.inl hj)
  have m4 : φ.fB = 0 := hb _ fun j => not_not.1 fun hj => h (.inr (4, j)) (Or.inr hj)
  simp only [out, outA, outB, e0, e1, e2, e3, m1, m2, m3, m4, cnotFrame_eq, map_zero, add_zero]
  rfl

/-- **The block `A` after its check, with one failed unit**: up to a frame trivial on `|+̄+̄⟩`, it
carries an error only on the home of the unit. -/
theorem outA_of_only (hc : c.IsCSS) (hcomp : c.Completes) (j₀ : M) {u₀ : VUnit M}
    (hφ : φ.Only u₀) (hacc : c.TrivP (pz φ.chkA)) :
    ∃ w, OnBlocks {u₀.home j₀} w ∧ c.TrivP (φ.outA + w) := by
  set j := u₀.home j₀
  have hu : ∀ k j', u₀ = .inr (k, j') → j' = j := fun k j' h => by
    simp only [j, h, VUnit.home]
  have hcn : OnBlocks {j} φ.cnA :=
    onBlocks_of_only 0 (hu 0) fun j' h => hφ _ (Or.inr h)
  have hcn' : OnBlocks {j} φ.cnA' :=
    onBlocks_of_only 0 (hu 0) fun j' h => hφ _ (Or.inl h)
  have hms : OnBlocks {j} φ.msA' :=
    onBlocks_of_only 2 (hu 2) fun j' h => hφ _ h
  by_cases h0 : u₀ = .inl 0
  · -- the encoder of `A` failed: its `Z` part is caught by the check
    have e1 : φ.encA' = 0 := not_not.1 fun h => absurd (hφ (.inl 1) h) (by
      rw [h0]; exact fun h => absurd (Sum.inl.inj h) (by decide))
    have c1 : φ.cnA = 0 := zero_of_only 0 (fun j' h => Sum.inl_ne_inr (h0.symm.trans h))
      fun j' h => hφ (.inr (0, j')) (Or.inr h)
    have c2 : φ.cnA' = 0 := zero_of_only 0 (fun j' h => Sum.inl_ne_inr (h0.symm.trans h))
      fun j' h => hφ (.inr (0, j')) (Or.inl h)
    have c3 : φ.msA' = 0 := zero_of_only 2 (fun j' h => Sum.inl_ne_inr (h0.symm.trans h))
      fun j' h => hφ (.inr (2, j')) h
    have hchk : pz φ.chkA = pz φ.encA := by
      simp only [chkA, e1, c2, c3, cnotFrame_eq, map_zero, zero_add, add_zero, pz_pz]
    rw [hchk] at hacc
    have hout : φ.outA = φ.encA := by
      simp only [outA, e1, c1, cnotFrame_eq, map_zero, add_zero]
    rw [hout]
    exact TopCode.exists_trivP_add hc hcomp ⟨hacc.1, TopCode.L_pz_eq_zero hc hacc⟩ j
  by_cases h1 : u₀ = .inl 1
  · -- the encoder of `A'` failed: only its `X` part reaches `A`
    have e0 : φ.encA = 0 := not_not.1 fun h => absurd (hφ (.inl 0) h) (by
      rw [h1]; exact fun h => absurd (Sum.inl.inj h) (by decide))
    have c1 : φ.cnA = 0 := zero_of_only 0 (fun j' h => Sum.inl_ne_inr (h1.symm.trans h))
      fun j' h => hφ (.inr (0, j')) (Or.inr h)
    have hout : φ.outA = px φ.encA' := by
      simp only [outA, e0, c1, cnotFrame_eq, zero_add, add_zero]
    rw [hout]
    refine TopCode.exists_trivP_add hc hcomp ?_ j
    rw [pz_px]
    exact ⟨zero_mem _, map_zero _⟩
  · -- another unit: the encoders of `A`, `A'` are fault free
    have e0 : φ.encA = 0 := not_not.1 fun h => h0 (hφ (.inl 0) h).symm
    have e1 : φ.encA' = 0 := not_not.1 fun h => h1 (hφ (.inl 1) h).symm
    have hout : φ.outA = φ.cnA := by
      simp only [outA, e0, e1, cnotFrame_eq, map_zero, add_zero, zero_add]
    refine ⟨φ.cnA, hcn, ?_⟩
    rw [hout, f2_add_self]
    exact TopCode.trivP_zero

/-- **The block `B` after its check, with one failed unit**: up to a frame trivial on `|0̄0̄⟩`, it
carries an error only on the home of the unit. -/
theorem outB_of_only (hc : c.IsCSS) (hcomp : c.Completes) (j₀ : M) {u₀ : VUnit M}
    (hφ : φ.Only u₀) (hacc : c.Triv0 (px φ.chkB)) :
    ∃ w, OnBlocks {u₀.home j₀} w ∧ c.Triv0 (φ.outB + w) := by
  set j := u₀.home j₀
  have hu : ∀ k j', u₀ = .inr (k, j') → j' = j := fun k j' h => by
    simp only [j, h, VUnit.home]
  have hcn : OnBlocks {j} φ.cnB :=
    onBlocks_of_only 1 (hu 1) fun j' h => hφ _ (Or.inl h)
  by_cases h0 : u₀ = .inl 2
  · have e1 : φ.encB' = 0 := not_not.1 fun h => absurd (hφ (.inl 3) h) (by
      rw [h0]; exact fun h => absurd (Sum.inl.inj h) (by decide))
    have c1 : φ.cnB = 0 := zero_of_only 1 (fun j' h => Sum.inl_ne_inr (h0.symm.trans h))
      fun j' h => hφ (.inr (1, j')) (Or.inl h)
    have c2 : φ.cnB' = 0 := zero_of_only 1 (fun j' h => Sum.inl_ne_inr (h0.symm.trans h))
      fun j' h => hφ (.inr (1, j')) (Or.inr h)
    have c3 : φ.msB' = 0 := zero_of_only 3 (fun j' h => Sum.inl_ne_inr (h0.symm.trans h))
      fun j' h => hφ (.inr (3, j')) h
    have hchk : px φ.chkB = px φ.encB := by
      simp only [chkB, e1, c2, c3, cnotFrame_eq, map_zero, zero_add, add_zero, px_px]
    rw [hchk] at hacc
    have hout : φ.outB = φ.encB := by
      simp only [outB, e1, c1, cnotFrame_eq, map_zero, add_zero]
    rw [hout]
    exact TopCode.exists_triv0_add hc hcomp ⟨hacc.1, TopCode.L_px_eq_zero hc hacc⟩ j
  by_cases h1 : u₀ = .inl 3
  · have e0 : φ.encB = 0 := not_not.1 fun h => absurd (hφ (.inl 2) h) (by
      rw [h1]; exact fun h => absurd (Sum.inl.inj h) (by decide))
    have c1 : φ.cnB = 0 := zero_of_only 1 (fun j' h => Sum.inl_ne_inr (h1.symm.trans h))
      fun j' h => hφ (.inr (1, j')) (Or.inl h)
    have hout : φ.outB = pz φ.encB' := by
      simp only [outB, e0, c1, cnotFrame_eq, zero_add, add_zero]
    rw [hout]
    refine TopCode.exists_triv0_add hc hcomp ?_ j
    rw [px_pz]
    exact ⟨zero_mem _, map_zero _⟩
  · have e0 : φ.encB = 0 := not_not.1 fun h => h0 (hφ (.inl 2) h).symm
    have e1 : φ.encB' = 0 := not_not.1 fun h => h1 (hφ (.inl 3) h).symm
    have hout : φ.outB = φ.cnB := by
      simp only [outB, e0, e1, cnotFrame_eq, map_zero, add_zero, zero_add]
    refine ⟨φ.cnB, hcn, ?_⟩
    rw [hout, f2_add_self]
    exact TopCode.triv0_zero

/-- **The verified preparation is fault tolerant at the level of sub-blocks.** If at most the
unit `u₀` failed and the run is accepted, the delivered Bell pair is, up to its stabilizer,
damaged only on the sub-block `home u₀` of each of its two blocks. -/
theorem out_of_only (hc : c.IsCSS) (hcomp : c.Completes) (j₀ : M) {u₀ : VUnit M}
    (hφ : φ.Only u₀) (hacc : φ.Accepted c) :
    ∃ vA vB, OnBlocks {u₀.home j₀} vA ∧ OnBlocks {u₀.home j₀} vB ∧
      c.TrivBell (φ.out.1 + vA) (φ.out.2 + vB) := by
  set j := u₀.home j₀
  obtain ⟨wA, hwA, hA⟩ := outA_of_only c hc hcomp j₀ hφ hacc.1
  obtain ⟨wB, hwB, hB⟩ := outB_of_only c hc hcomp j₀ hφ hacc.2
  have hu : ∀ k j', u₀ = .inr (k, j') → j' = j := fun k j' h => by
    simp only [j, h, VUnit.home]
  have hfA : OnBlocks {j} φ.fA := onBlocks_of_only 4 (hu 4) fun j' h => hφ _ (Or.inl h)
  have hfB : OnBlocks {j} φ.fB := onBlocks_of_only 4 (hu 4) fun j' h => hφ _ (Or.inr h)
  have hw := OnBlocks.cnotFrame hwA hwB
  refine ⟨(cnotFrame wA wB).1 + φ.fA, (cnotFrame wA wB).2 + φ.fB, hw.1.add hfA, hw.2.add hfB, ?_⟩
  have h := TopCode.trivBell_cnotFrame hc hA hB
  rw [cnotFrame_add] at h
  convert h using 1
  · change (cnotFrame φ.outA φ.outB).1 + φ.fA + ((cnotFrame wA wB).1 + φ.fA) = _
    simp only [Prod.fst_add]
    f2_abel
  · change (cnotFrame φ.outA φ.outB).2 + φ.fB + ((cnotFrame wA wB).2 + φ.fB) = _
    simp only [Prod.snd_add]
    f2_abel

end VFaults

/-! ### Two attempts without post-selection -/

section Select

variable {M A : Type} (c : TopCode M A)

open scoped Classical in
/-- **Two attempts in parallel**: the first accepted Bell pair is delivered; if both are
rejected, the Bell pair is flagged (`none`). -/
noncomputable def vsel (φ : Fin 2 → VFaults M A) :
    Option (Symp (M × A) F2 × Symp (M × A) F2) :=
  if (φ 0).Accepted c then some (φ 0).out else if (φ 1).Accepted c then some (φ 1).out else none

/-- **The delivered Bell pair of two attempts.** Either two units (of the same attempt or not)
failed, or a Bell pair is delivered which, up to its stabilizer, is damaged on at most one
sub-block `j` of each block, and only if a unit with home `j` failed. In particular the Bell pair
is flagged, or damaged on more than one sub-block of a block, only when two units failed. -/
theorem vsel_cases (hc : c.IsCSS) (hcomp : c.Completes) (j₀ : M) (φ : Fin 2 → VFaults M A) :
    (∃ x y : Fin 2 × VUnit M, x ≠ y ∧ (φ x.1).Faulty x.2 ∧ (φ y.1).Faulty y.2) ∨
    ∃ o, vsel c φ = some o ∧ ∃ j vA vB, OnBlocks {j} vA ∧ OnBlocks {j} vB ∧
      c.TrivBell (o.1 + vA) (o.2 + vB) ∧
      ((vA = 0 ∧ vB = 0) ∨ ∃ x : Fin 2 × VUnit M, (φ x.1).Faulty x.2 ∧ x.2.home j₀ = j) := by
  by_cases h2 : ∃ x y : Fin 2 × VUnit M, x ≠ y ∧ (φ x.1).Faulty x.2 ∧ (φ y.1).Faulty y.2
  · exact Or.inl h2
  right
  push Not at h2
  have huniq : ∀ x y : Fin 2 × VUnit M, (φ x.1).Faulty x.2 → (φ y.1).Faulty y.2 → x = y :=
    fun x y hx hy => by
      by_contra hne
      exact h2 x y hne hx hy
  have hzero : ∀ i, (∀ u, ¬ (φ i).Faulty u) →
      ∃ j vA vB, OnBlocks {j} vA ∧ OnBlocks {j} vB ∧
        c.TrivBell ((φ i).out.1 + vA) ((φ i).out.2 + vB) ∧
        ((vA = 0 ∧ vB = 0) ∨ ∃ x : Fin 2 × VUnit M, (φ x.1).Faulty x.2 ∧ x.2.home j₀ = j) :=
    fun i hi => ⟨j₀, 0, 0, onBlocks_zero _, onBlocks_zero _, by
      rw [VFaults.out_of_none hi]
      simpa using TopCode.trivBell_zero, Or.inl ⟨rfl, rfl⟩⟩
  have hone : ∀ i, (φ i).Accepted c →
      ∃ j vA vB, OnBlocks {j} vA ∧ OnBlocks {j} vB ∧
        c.TrivBell ((φ i).out.1 + vA) ((φ i).out.2 + vB) ∧
        ((vA = 0 ∧ vB = 0) ∨ ∃ x : Fin 2 × VUnit M, (φ x.1).Faulty x.2 ∧ x.2.home j₀ = j) := by
    intro i hi
    by_cases hf : ∃ u, (φ i).Faulty u
    · obtain ⟨u, hu⟩ := hf
      have hO : (φ i).Only u := fun u' hu' =>
        congrArg Prod.snd (huniq (i, u') (i, u) hu' hu)
      obtain ⟨vA, vB, hvA, hvB, hB⟩ := VFaults.out_of_only c hc hcomp j₀ hO hi
      exact ⟨u.home j₀, vA, vB, hvA, hvB, hB, Or.inr ⟨(i, u), hu, rfl⟩⟩
    · push Not at hf
      exact hzero i hf
  classical
  by_cases h0 : (φ 0).Accepted c
  · exact ⟨(φ 0).out, by simp [vsel, h0], hone 0 h0⟩
  · -- the first attempt is rejected, so it has a failed unit, and the second has none
    have hf0 : ∃ u, (φ 0).Faulty u := by
      by_contra hn
      push Not at hn
      exact h0 (VFaults.accepted_of_none c hn)
    obtain ⟨u, hu⟩ := hf0
    have hn1 : ∀ u', ¬ (φ 1).Faulty u' := fun u' hu' =>
      by
      have h := congrArg Prod.fst (huniq (1, u') (0, u) hu' hu)
      simp at h
    have h1 := VFaults.accepted_of_none c hn1
    exact ⟨(φ 1).out, by simp [vsel, h0, h1], hzero 1 hn1⟩

/-- The number of units of the two attempts. -/
theorem card_vunit2 [Fintype M] : Fintype.card (Fin 2 × VUnit M) = 2 * (4 + 5 * Fintype.card M) :=
  by simp

end Select

/-! ### The whole-block rate is quadratic -/

section Prob

variable {Loc : Type*} [Fintype Loc] [DecidableEq Loc] {w : Finset Loc → ℝ} {p : Loc → ℝ}

open scoped Classical in
/-- **Two failed units have a quadratic rate.** Let the failure of every unit `x` on the fault
path `Ψ` be witnessed by a member of a family `𝒱 x` inside a region `R x`, the regions of distinct
units being disjoint, and let every family weigh at most `X`. Then two units fail with
probability at most `C(N, 2) X ^ 2`, `N` the number of units. -/
theorem prob_two_le {ι : Type*} [Fintype ι] [DecidableEq ι] (hw : IsLocalStochastic w p)
    (F : ι → Finset Loc → Prop) (𝒱 : ι → Finset (Finset Loc)) (R : ι → Finset Loc)
    (hF : ∀ x Ψ, F x Ψ → ∃ V ∈ 𝒱 x, V ⊆ Ψ) (hR : ∀ x, ∀ V ∈ 𝒱 x, V ⊆ R x)
    (hdisj : ∀ x y, x ≠ y → Disjoint (R x) (R y)) {X : ℝ}
    (hX : ∀ x, ∑ V ∈ 𝒱 x, ∏ l ∈ V, p l ≤ X) :
    ∑ Ψ with ∃ x y, x ≠ y ∧ F x Ψ ∧ F y Ψ, w Ψ ≤ (Fintype.card ι).choose 2 * X ^ 2 := by
  have hT : ∀ T ∈ (univ : Finset ι).powersetCard 2,
      ∑ Ψ with ∀ x ∈ T, F x Ψ, w Ψ ≤ X ^ 2 := by
    intro T hT
    rw [mem_powersetCard] at hT
    refine (hw.sum_le_prod_of_disjoint_witness T 𝒱 _ fun Ψ hΨ => ?_).trans ?_
    · choose g hg hgs using fun x (hx : x ∈ T) => hF x Ψ (hΨ x hx)
      refine ⟨fun x => if hx : x ∈ T then g x hx else ∅, fun x hx => ?_, fun x hx y hy hxy => ?_⟩
      · simp only [hx, ↓reduceDIte]
        exact ⟨hg x hx, hgs x hx⟩
      · simp only [hx, hy, ↓reduceDIte]
        exact (hdisj x y hxy).mono (hR x _ (hg x hx)) (hR y _ (hg y hy))
    · calc ∏ x ∈ T, ∑ V ∈ 𝒱 x, ∏ l ∈ V, p l ≤ ∏ _x ∈ T, X :=
            prod_le_prod₀ (fun x _ => sum_nonneg fun V _ => prod_nonneg fun l _ =>
              hw.rate_nonneg l) fun x _ => hX x
        _ = X ^ 2 := by rw [prod_const, hT.2]
  calc ∑ Ψ with ∃ x y, x ≠ y ∧ F x Ψ ∧ F y Ψ, w Ψ
      ≤ ∑ T ∈ (univ : Finset ι).powersetCard 2, ∑ Ψ with ∀ x ∈ T, F x Ψ, w Ψ := by
        calc ∑ Ψ with ∃ x y, x ≠ y ∧ F x Ψ ∧ F y Ψ, w Ψ
            ≤ ∑ Ψ ∈ ((univ : Finset ι).powersetCard 2).biUnion
                (fun T => univ.filter fun Ψ => ∀ x ∈ T, F x Ψ), w Ψ := by
              refine sum_le_sum_of_subset_of_nonneg (fun Ψ hΨ => ?_) fun Ψ _ _ => hw.nonneg Ψ
              obtain ⟨x, y, hxy, hx, hy⟩ := (mem_filter.1 hΨ).2
              refine mem_biUnion.2 ⟨{x, y}, ?_, mem_filter.2 ⟨mem_univ _, fun z hz => ?_⟩⟩
              · rw [mem_powersetCard]
                exact ⟨subset_univ _, card_pair hxy⟩
              · rcases mem_insert.1 hz with rfl | hz
                · exact hx
                · rw [mem_singleton.1 hz]; exact hy
          _ ≤ _ := sum_biUnion_le_sum_of_nonneg _ _ _ hw.nonneg
    _ ≤ ∑ _T ∈ (univ : Finset ι).powersetCard 2, X ^ 2 := sum_le_sum hT
    _ = (Fintype.card ι).choose 2 * X ^ 2 := by
        rw [sum_const, card_powersetCard, card_univ, nsmul_eq_mul]

end Prob

/-! ### The encoders from lower-level operations -/

section Encoders

variable {ι : Type*} [DecidableEq ι]

/-- **A `CNOT` from the qubit `q` to the qubit `q'`** on Pauli frames: the `X` part of `q` is
copied to `q'`, the `Z` part of `q'` to `q`. -/
def qcnot (q q' : ι) (v : Symp ι F2) : Symp ι F2 :=
  Sum.elim (fun i => if i = q' then v (Sum.inl i) + v (Sum.inl q) else v (Sum.inl i))
    (fun i => if i = q then v (Sum.inr i) + v (Sum.inr q') else v (Sum.inr i))

/-- **The transversal `CNOT` from the pair `j` to the pair `j'`** (a level-`m` transversal
`CNOT` between two sub-blocks). -/
def pcnot (j j' : Fin 3) (v : Symp (Fin 3 × Fin 2) F2) : Symp (Fin 3 × Fin 2) F2 :=
  qcnot (j, 1) (j', 1) (qcnot (j, 0) (j', 0) v)

/-- **The transversal Hadamard** on Pauli frames: `X` and `Z` parts exchanged. -/
def hAll (v : Symp ι F2) : Symp ι F2 := Symp.mk (Symp.z v) (Symp.x v)

/-- **An encoder of `|0̄0̄⟩` of `C6` from level-`m` operations**: the pair `0` in `|++⟩`, the
pairs `1`, `2` in `|00⟩`; transversal `CNOT`s from the pair `0` to the pairs `1` and `2`; then
the logical linear maps `x ↦ (x₁, x₀ + x₁)` on the pair `1` and `x ↦ (x₀ + x₁, x₀)` on the pair
`2`, each two intra-pair `CNOT`s (logical Cliffords of one sub-block, by gate teleportation). It
acts on frames by conjugation. -/
def c6Enc0 (v : Symp (Fin 3 × Fin 2) F2) : Symp (Fin 3 × Fin 2) F2 :=
  qcnot (2, 0) (2, 1) (qcnot (2, 1) (2, 0) (qcnot (1, 1) (1, 0) (qcnot (1, 0) (1, 1)
    (pcnot 0 2 (pcnot 0 1 v)))))

/-- The stabilizer of the input `|++⟩ ⊗ |00⟩ ⊗ |00⟩` of the encoder: `X` on the pair `0`, `Z`
on the pairs `1`, `2`. -/
def c6In (x₀ z₁ z₂ : Fin 2 → F2) : Symp (Fin 3 × Fin 2) F2 :=
  Symp.mk (fun q => if q.1 = 0 then x₀ q.2 else 0)
    (fun q => if q.1 = 1 then z₁ q.2 else if q.1 = 2 then z₂ q.2 else 0)

theorem c6Top_mem_N_iff (v : Symp (Fin 3 × Fin 2) F2) :
    v ∈ c6Top.N ↔ Matrix.mulVec KnillC6.checkMatrix (Symp.x v) = 0 ∧
      Matrix.mulVec KnillC6.checkMatrix (Symp.z v) = 0 := by
  change v ∈ Symp.dual KnillC6.code.hat ↔ _
  rw [KnillC6.code, CSSCode.mem_dual_hat_toStabCode]
  exact and_congr KnillC6.mem_dual_iff KnillC6.mem_dual_iff

theorem px_eq_zero_iff {κ : Type*} (w : Symp κ F2) : px w = 0 ↔ ∀ a, w (Sum.inl a) = 0 :=
  ⟨fun h a => congrFun h (Sum.inl a), fun h => funext fun s => by
    rcases s with a | a
    · exact h a
    · rfl⟩

theorem pz_eq_zero_iff {κ : Type*} (w : Symp κ F2) : pz w = 0 ↔ ∀ a, w (Sum.inr a) = 0 :=
  ⟨fun h a => congrFun h (Sum.inr a), fun h => funext fun s => by
    rcases s with a | a
    · rfl
    · exact h a⟩

/-- **The frames trivial on `|0̄0̄⟩` of `C6`**: the syndromes vanish and the `X` part commutes
with the encoded `Z̄`. -/
theorem c6Top_triv0_iff (v : Symp (Fin 3 × Fin 2) F2) :
    c6Top.Triv0 v ↔ (Matrix.mulVec KnillC6.checkMatrix (Symp.x v) = 0 ∧
      Matrix.mulVec KnillC6.checkMatrix (Symp.z v) = 0) ∧
      ∀ a, Symp.x v ⬝ᵥ KnillC6.logicalZVec a = 0 :=
  and_congr (c6Top_mem_N_iff v) (px_eq_zero_iff _)

/-- **The frames trivial on `|+̄+̄⟩` of `C6`**: the syndromes vanish and the `Z` part commutes
with the encoded `X̄`. -/
theorem c6Top_trivP_iff (v : Symp (Fin 3 × Fin 2) F2) :
    c6Top.TrivP v ↔ (Matrix.mulVec KnillC6.checkMatrix (Symp.x v) = 0 ∧
      Matrix.mulVec KnillC6.checkMatrix (Symp.z v) = 0) ∧
      ∀ a, Symp.z v ⬝ᵥ KnillC6.logicalXVec a = 0 :=
  and_congr (c6Top_mem_N_iff v) (pz_eq_zero_iff _)

/-- **The encoder of `|0̄0̄⟩` of `C6` is correct**: it maps the stabilizer of its input into the
frames trivial on `|0̄0̄⟩` (both are six-dimensional, so it prepares `|0̄0̄⟩`). -/
theorem c6Enc0_correct (x₀ z₁ z₂ : Fin 2 → F2) : c6Top.Triv0 (c6Enc0 (c6In x₀ z₁ z₂)) := by
  rw [c6Top_triv0_iff]
  revert x₀ z₁ z₂
  decide

/-- **The encoder of `|+̄+̄⟩` of `C6`**: the encoder of `|0̄0̄⟩` followed by the transversal
Hadamard maps the stabilizer of its input into the frames trivial on `|+̄+̄⟩`. -/
theorem c6EncP_correct (x₀ z₁ z₂ : Fin 2 → F2) :
    c6Top.TrivP (hAll (c6Enc0 (c6In x₀ z₁ z₂))) := by
  rw [c6Top_trivP_iff]
  revert x₀ z₁ z₂
  decide

/-- **An encoder of `|0̄0̄⟩` of `C4` from physical `CNOT`s**: the qubit `0` in `|+⟩`, the others
in `|0⟩`, and `CNOT`s from the qubit `0` to the three others (`(|0000⟩ + |1111⟩)/√2`). -/
def c4Enc0 (v : Symp (Fin 4 × PUnit) F2) : Symp (Fin 4 × PUnit) F2 :=
  qcnot (0, .unit) (3, .unit) (qcnot (0, .unit) (2, .unit) (qcnot (0, .unit) (1, .unit) v))

/-- The stabilizer of the input `|+000⟩` of the `C4` encoder. -/
def c4In (x₀ : F2) (z : Fin 4 → F2) : Symp (Fin 4 × PUnit) F2 :=
  Symp.mk (fun q => if q.1 = 0 then x₀ else 0) (fun q => if q.1 = 0 then 0 else z q.1)

theorem c4Top_mem_N_iff (v : Symp (Fin 4 × PUnit) F2) :
    v ∈ c4Top.N ↔ Matrix.mulVec Code422.checkMatrix (Symp.x (c4re v)) = 0 ∧
      Matrix.mulVec Code422.checkMatrix (Symp.z (c4re v)) = 0 := by
  change c4re v ∈ Symp.dual Code422.code.hat ↔ _
  exact (CSSCode.mem_dual_hat_toStabCode (C := Code422.css)).trans
    (and_congr Code422.mem_classicalCode_dual_iff Code422.mem_classicalCode_dual_iff)

/-- **The encoders of `C4` are correct**: the `CNOT`s map the stabilizer of `|+000⟩` into the
frames trivial on `|0̄0̄⟩`, and with the transversal Hadamard into the frames trivial on
`|+̄+̄⟩`. -/
theorem c4Enc_correct (x₀ : F2) (z : Fin 4 → F2) :
    c4Top.Triv0 (c4Enc0 (c4In x₀ z)) ∧ c4Top.TrivP (hAll (c4Enc0 (c4In x₀ z))) := by
  refine ⟨⟨(c4Top_mem_N_iff _).2 ?_, (px_eq_zero_iff _).2 ?_⟩,
    ⟨(c4Top_mem_N_iff _).2 ?_, (pz_eq_zero_iff _).2 ?_⟩⟩ <;>
  · revert x₀ z
    decide

end Encoders

/-! ### The hypotheses are satisfiable -/

/-- **A satisfiable instance**: for every code of the concatenation, two fault-free attempts
deliver the ideal Bell pair; and one failed encoder of the first attempt (an arbitrary error on
`A`) is either rejected or delivered as an error on one sub-block, by `vsel_cases`. -/
theorem vsel_instance (n : ℕ) :
    vsel (top n) (fun _ => ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩) =
      some ⟨0, 0⟩ := by
  classical
  have hnone : ∀ u, ¬ (⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ : VFaults (Lev n) (KA n)).Faulty u := by
    intro u hu
    rcases u with u | ⟨k, j⟩
    · fin_cases u <;> exact hu rfl
    · fin_cases k
      all_goals
        first
        | exact hu rfl
        | exact hu.elim (fun h => h rfl) (fun h => h rfl)
  have hacc := VFaults.accepted_of_none (top n) hnone
  have hout := VFaults.out_of_none hnone
  simp only [vsel, hacc, ↓reduceIte, hout]
  rfl

end KnillConcat
