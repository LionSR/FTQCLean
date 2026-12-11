/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryReaderColumns
import FTQCLean.FT.ExRec.HilbertMemoryVPrepOutput

/-!
# The good preparation rectangles of the compiler are correct

Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Theorem 14.1 for the preparation exRec (Definition 14.5, eq. (14.3); Definition 14.8,
eq. (14.22)), in the memory model of `QSpec.compile`: the rectangle of a good preparation location
of `|0⟩` on the qubit `q` (the verified preparation of the block `q`, whose first seven locations
reset the data qubits, followed by the kept EC gadget) acts, on the inputs passing the filter of
the leading EC gadget, as the reset branch `|0⟩⟨x|` of the logical qubit of `q` times an operator
on the syndrome registers.

The proof composes three facts in decoded coordinates: the output of the verified preparation is
the logical `|0⟩` (`QSpec.vprep_decoded`), the seven reset columns read a logical value `x` fixed
by the path (`QSpec.readCols_prep`), and a block-local operator with projected logical output and
input is a logical matrix unit (`eq_single_kronecker_of_proj`). The trailing EC gadgets are
handled by `QSpec.rect_of_gad`. The bit `x` depends on the path only; the outcome of the
rectangle is relabelled by it (`QSpec.rectsOKAt_of`).

## Main results

* `HilbertMB.MemTower.QSpec.rect_prep`: every Kraus operator of the decoded rectangle of a good
  preparation location is `|0⟩⟨x| ⊗ A'` on the inputs passing the leading-EC filter.
* `HilbertMB.MemTower.QSpec.rectsOKAt_prep` (**Theorem 14.1 for the preparation locations of the
  compiler**): the good preparation rectangles are correct.

**Scope restriction (Theorem 14.1, preparation exRec):** the Steane code with `t = 1`, the
verified preparation of `QSpec.compile` followed by the EC gadget, block-local CP faults seeing
the selected gate, goodness counting the leading EC gadget of the block (`QSpec.badSet`); the
theorem of the book is stated for general codes and gadgets.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh

/-- The first seven locations of the verified preparation of the block `q` reset its data
qubits. -/
theorem vK_of_lt_seven {Q : Type} (q : Q) (i : Fin 7) : vK q i.val = .prep (q, dq i) := by
  fin_cases i <;> rfl

/-- **The relabelling of a preparation by the bit it finds**: a location equal to the reset of
`q` has, for every bit `x`, an outcome whose gate is `|0⟩⟨x|` on `q` and whose memory update is
that of any other outcome. -/
theorem exists_prep_label {Q : Type} [Fintype Q] [DecidableEq Q] {q : Q} :
    ∀ b : QK Q, b = .prep q → ∃ e : F2 → b.op.O, ∀ (m : Q → F2) (x : F2),
      b.op.gate m (e x) = place1 q (ket0bra x) ∧ ∀ o, b.op.upd m (e x) = b.op.upd m o
  | _, rfl => ⟨id, fun _ _ => ⟨rfl, fun _ => rfl⟩⟩

set_option synthInstance.maxSize 256 in
/-- **The rank-one step of a preparation rectangle**: a block-local decoded operator `G` on the
block `q` whose output is the logical `|0⟩` on `q` and passes the `f`-filter, and which, on the
inputs passing the `s`-filter, reads the logical value `x`, is `|0⟩⟨x| ⊗ A₀` on those inputs,
and its output there passes every filter `t ≥ f`. -/
theorem rank_one_prep {Q Eb : Type} [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb]
    (e₀ : EM Eb) {q : Q} {x : F2} {s f : ℕ}
    {G : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ} (hG : IsBlockLocal G {q})
    (hout : (place1 q (hZ 0) ⊗ₖ place1 q ((cB Eb e₀).filt f)) * G = G)
    (hin : G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) *
        (place1 q (hZ x) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) =
      G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s))) :
    (∃ A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) =
        place1 q (ket0bra x) ⊗ₖ A0) ∧
    ∀ t, f ≤ t → ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt t)) *
      (G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s))) =
      G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) := by
  have hloc : IsBlockLocal (G * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ
      place1 q ((cB Eb e₀).filt s))) {q} :=
    hG.mul (isBlockLocal_kronecker (Matrix.isSupportedOn_one _) (isSupportedOn_place1 q _))
  have hZG : (place1 q (hZ 0) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) * G = G := by
    conv_lhs => rw [← hout]
    rw [← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, place1_mul, hZ_eq_single,
      single_mul_single_same, mul_one, ← hZ_eq_single]
    exact hout
  refine ⟨?_, fun t ht => ?_⟩
  · obtain ⟨A0, hA0⟩ := eq_single_kronecker_of_proj hloc
      (by rw [← Matrix.mul_assoc, hZG]) hin
    exact ⟨A0, by rw [hA0, ket0bra_eq_single]⟩
  · conv_lhs => rw [← hout]
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← mul_kronecker_mul, Matrix.one_mul, place1_mul,
      (cB Eb e₀).filt_mono _ _ ht, hout]

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F' : Finset (Fin (A.nc + 2))}
  (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')

/-- The locations of the segment of a preparation of `q` at the offsets `0, …, 6` reset the data
qubits of `q`. -/
theorem kind_segLoc_prep_col {j : Fin (n + 2)} {q : Q} (hk : A.kind j = .prep q) (i : Fin 7) :
    A.compile.kind (A.segLoc j i.val) = .prep (q, dq i) := by
  have hlen : i.val < (A.kind j).len := by rw [hk]; simp only [QK.len]; omega
  rw [kind_segLoc A hlen, hk, ← Nat.zero_add i.val, segOp_prep_v q (by omega),
    vK_of_lt_seven]

/-- The faults of the first `N` locations of a stretch are among those of the first `N'`. -/
theorem stretchFaults_mono (j : Fin (n + 2)) (s0 : ℕ) {N N' : ℕ} (h : N ≤ N') :
    A.stretchFaults F' j s0 N ⊆ A.stretchFaults F' j s0 N' :=
  Finset.filter_subset_filter _ (Finset.range_subset_range.2 h)

set_option synthInstance.maxSize 256 in
/-- **The reset columns at the head of a longer path** (`readCols_prep` composed with the rest of
the path): a path through the seven reset columns of the block `q` followed by any further
locations, in decoded coordinates, is supported on the right, on the inputs passing the
`s`-filter of `q`, on a logical value `x` of `q` fixed by the path, whatever the memory. -/
theorem readCols_prep_append (e₀ : EM Eb) {j : Fin (n + 2)} {q : Q} (hlen : 7 ≤ (A.kind j).len)
    (hkind : ∀ i : Fin 7, A.compile.kind (A.segLoc j i.val) = .prep (q, dq i)) {s : ℕ}
    (hs : s + (A.stretchFaults F' j 0 7).card ≤ 1) {L rest : List (Fin (A.nc + 2))}
    (hL : L = finRng (A.nc + 2) (A.off j) 7 ++ rest) (p : A.compile.PathIdx r.toViewRealization L) :
    ∃ x : F2, ∀ m : Q × MQ → F2,
      Wd Q e₀ * A.compile.pathOp r.toViewRealization L m p * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) *
          (place1 q (hZ x) ⊗ₖ (1 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ)) =
        Wd Q e₀ * A.compile.pathOp r.toViewRealization L m p * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt s)) := by
  subst hL
  obtain ⟨pa, pb, hab⟩ := A.compile.pathOp_append r.toViewRealization _ _ p
  obtain ⟨x, hx⟩ := A.readCols_prep r e₀ hlen hkind hs pa
  refine ⟨x, fun m => ?_⟩
  rw [(hab m).1, Wd_conj_mul, Matrix.mul_assoc (Wd Q e₀ * _ * _),
    Matrix.mul_assoc (Wd Q e₀ * _ * _), ← hx m]

set_option synthInstance.maxSize 256 in
/-- **The good preparation rectangles, Kraus operator by Kraus operator** (Theorem 14.1 for the
preparation exRec, eqs. (14.3), (14.22)): every Kraus operator of the decoded rectangle of a good
preparation location of `q`, run from the decoded memory `0`, acts on the inputs passing the
leading-EC filter as the reset branch `|0⟩⟨x|` of the logical qubit of `q`, for a bit `x` fixed
by the path, times an operator on the syndrome registers. -/
theorem rect_prep (e₀ : EM Eb) {j : Fin (n + 2)} (hj : j ∉ A.badSet F') {q : Q}
    (hk : A.kind j = .prep q) (p : (A.decRect e₀ r (A.procCut F')).P j) :
    ∃ (x : F2) (A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ),
      (A.decRect e₀ r (A.procCut F')).op j 0 p *
        ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
        place1 q (ket0bra x) ⊗ₖ A' := by
  have hblk : A.blk j = {q} := by rw [blk, hk]; rfl
  have hg : gLen (A.kind j) = 92 := by rw [hk]; rfl
  have hlen : (A.kind j).len = 318 := by rw [hk]; rfl
  have hcard : (A.stretchFaults F' j 0 (gLen (A.kind j))).card =
      (A.stretchFaults F' j 0 92).card := by rw [hg]
  have hbud := A.budget_gad F' hj
  rw [hblk, Finset.sum_singleton, hcard] at hbud
  have hPin : (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j) =
      (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 q ((cB Eb e₀).filt (A.sLead F' j q)) := by
    rw [hblk, gFilt_singleton]
  obtain ⟨p1, -, hcomp⟩ := A.rect_of_gad e₀ r hj 0 p
  rw [hPin] at hcomp
  rw [hPin]
  -- the output of the verified preparation is the logical `|0⟩`, filtered by its faults
  have hout := A.vprep_decoded r e₀ j q 0 (by omega)
    (fun l hl => by rw [hk]; exact segOp_prep_v q hl) (by omega)
    (L := finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (by rw [hg]; rfl) (canon 0) p1
  -- the decoded gadget is block-local on `q`
  have hGloc : IsBlockLocal (Wd Q e₀ * A.compile.pathOp r.toViewRealization
      (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon 0) p1 * (Wd Q e₀)ᴴ) {q} := by
    refine isBlockLocal_Wd_conj e₀ (A.compile.isBlockLocal_pathOp r _ _ (fun y hy => ?_) _ p1)
    rw [hg] at hy
    obtain ⟨l, hl, rfl⟩ := A.segLoc_of_mem (s := 0) (by simpa using hy) (by omega)
    intro z hz
    rw [blk, kind_segLoc A (by omega), hk, segOp_prep_v q hl] at hz
    simp [vK_supp q l z hz]
  -- the seven reset columns read a logical value `x` fixed by the path
  have hs7 : A.sLead F' j q + (A.stretchFaults F' j 0 7).card ≤ 1 :=
    le_trans (Nat.add_le_add_left (Finset.card_le_card
      (A.stretchFaults_mono j 0 (by omega : 7 ≤ 92))) _) hbud
  obtain ⟨x, hx⟩ := A.readCols_prep_append r e₀ (by omega : 7 ≤ (A.kind j).len)
    (A.kind_segLoc_prep_col hk) hs7 (by rw [hg]; exact finRng_add 7 85) p1
  have hin := hx (canon 0)
  obtain ⟨⟨A0, hA0⟩, hP⟩ := rank_one_prep e₀ hGloc hout hin
  refine ⟨x, hcomp _ A0 hA0 fun b hb => ?_⟩
  rw [hblk, Finset.mem_singleton] at hb
  subst hb
  rw [hblk, Finset.sum_singleton]
  exact hP _ (by rw [hcard]; omega)

/-- **Theorem 14.1 for the preparation locations of the compiler** (Gottesman, Theorem 14.1,
preparation exRec, Definition 14.5 eq. (14.3), Definition 14.8 eq. (14.22)): the good rectangles
of every preparation location are correct, for every realization of the compiled circuit with
block-local faults seeing the selected gate. The outcome of each Kraus operator of the rectangle
is relabelled by the bit `x` its reset columns find, the rectangle acting as the reset branch
`|0⟩⟨x|` of the ideal preparation.

**Scope restriction (Theorem 14.1, preparation exRec):** the Steane code with `t = 1`, the
verified preparation of `QSpec.compile` followed by the EC gadget, block-local CP faults seeing
the selected gate, goodness counting the leading EC gadget of the block (`QSpec.badSet`). -/
theorem rectsOKAt_prep (j : Fin (n + 2)) (hk : ∃ q, A.kind j = .prep q) : A.RectsOKAt j := by
  obtain ⟨q, hq⟩ := hk
  obtain ⟨e, he⟩ := exists_prep_label (A.kind j) hq
  refine A.rectsOKAt_of j fun Eb _ _ e₀ F' r hj => ?_
  choose x A' hA' using fun p => A.rect_prep r e₀ hj hq p
  refine ⟨fun p => e (x p), fun d p => (he d (x p)).2 _, fun d p => ⟨A' p, ?_⟩⟩
  change _ = (A.kind j).op.gate d (e (x p)) ⊗ₖ A' p
  rw [(he d (x p)).1, congrFun ((A.decRect e₀ r (A.procCut F')).congr j d 0
    (gate_prep_const _ hq d 0)) p]
  exact hA' p

end QSpec

end MemTower

end HilbertMB
