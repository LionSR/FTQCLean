/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryLevelEC

/-!
# The good rectangles of the compiler: the gadget followed by its kept EC gadgets

`FTQCLean.FT.ExRec.HilbertMemoryLevelEC` reduces the multi-level threshold of the tower
`towerSpec A` (Steane compilation with verified preparations and EC gadgets on every link,
noiseless classical memory, block-local CP faults seeing the selected gate) to `QSpec.RectsOK`,
the correctness of the good rectangles in decoded coordinates. This file proves the part of
Gottesman's chain (14.9)–(14.14) that does not depend on the kind of the location: the
rectangle of a good location is its gadget followed by its trailing EC gadgets that Procedure
14.1 keeps, the faults of the leading EC gadgets, the gadget and each kept EC gadget number at
most one in all, and the kept EC gadgets act as the logical identity on the outputs of a gadget
satisfying the GPP and GCP (`QSpec.eccp_decoded`).

## Main definitions

* `finRng K a N`: the locations `a, …, a + N - 1`; `QSpec.ecL`: the EC gadget of a block at the
  end of a segment unless Procedure 14.1 cuts it; `gLen`: the length of the gadget of a segment
  (before its first EC gadget).
* `QSpec.stretchSet`, `QSpec.leadSet`: the locations of a stretch of a segment and of the
  leading EC gadget of a block.
* `QSpec.RectsOKAt j`: `QSpec.RectsOK` at the location `j`.
* `CMCircuitRelabel.relab`: decoded rectangles with the outcomes of one location relabelled.

## Main results

* `QSpec.pathOp_append`, `QSpec.pathOp_transport`, `QSpec.pathOp_finRng`: paths through a
  concatenation, through equal lists, and through consecutive locations (the chains of
  `CKFam.chain` of `QSpec.ec_isECb`).
* `QSpec.rectL_good` (**the rectangle of a good location**): its locations are the gadget of its
  segment followed by the EC gadgets of `ecStarts` not cut by Procedure 14.1 (no cut EC gadget of
  an earlier location enters it, `QSpec.rkey_ne_of_lt`).
* `QSpec.budget`, `QSpec.budget_ec`, `QSpec.budget_gad` (**the fault budget**): the leading EC
  gadgets of the blocks of a good location, its gadget and any one of its kept EC gadgets contain
  at most one faulty location in all (their sites lie in the truncated exRec, `siteE` injective).
* `QSpec.ecPart_correct`, `QSpec.rect_of_gad` (**the composition, eqs. (14.9)–(14.14)**): if
  the gadget acts on the inputs passing the leading-EC filters as `U ⊗ A₀`, with outputs passing
  on every block of the location the filter of the faults so far (GPP), the whole rectangle acts
  on them as `U ⊗ A'`; the data slots written by the rectangle are those written by the gadget.
* `CMCircuitRelabel.goodLoc_of_relab`, `QSpec.rectsOKAt_of`, `QSpec.rectsOK_of_forall`: a
  correct good rectangle from Kraus-level correctness, with any outcome labels having the
  memory updates of the rectangle's (a preparation reports the bit it found, not `0`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.10, 10.11, 10.17, 10.18, 14.2–14.6, Procedure 14.1,
Theorem 14.1 (eqs. (14.9)–(14.14)), Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection

/-! ### Consecutive locations -/

/-- The locations `a, a + 1, …, a + N - 1` (those below `K`), in this order. -/
def finRng (K a : ℕ) : ℕ → List (Fin K)
  | 0 => []
  | N + 1 => finRng K a N ++ (if h : a + N < K then [⟨a + N, h⟩] else [])

theorem finRng_succ_of_lt {K a N : ℕ} (h : a + N < K) :
    finRng K a (N + 1) = finRng K a N ++ [⟨a + N, h⟩] := by
  rw [finRng, dite_eq_left h]

theorem mem_finRng {K a : ℕ} : ∀ {N : ℕ} {y : Fin K}, y ∈ finRng K a N ↔ a ≤ y.val ∧ y.val < a + N
  | 0, y => by simp [finRng]
  | N + 1, y => by
    rw [finRng, List.mem_append, mem_finRng]
    split_ifs with h
    · rw [List.mem_singleton, Fin.ext_iff]
      simp only
      omega
    · simp only [List.not_mem_nil, or_false]
      have := y.isLt
      omega

theorem finRng_add {K a : ℕ} (N : ℕ) : ∀ M, finRng K a (N + M) = finRng K a N ++ finRng K (a + N) M
  | 0 => by simp [finRng]
  | M + 1 => by
    rw [← Nat.add_assoc, finRng, finRng_add N M, finRng, List.append_assoc, Nat.add_assoc]

theorem length_finRng {K a : ℕ} : ∀ N, a + N ≤ K → (finRng K a N).length = N
  | 0, _ => rfl
  | N + 1, h => by
    rw [finRng_succ_of_lt (by omega), List.length_append, length_finRng N (by omega)]
    rfl

theorem getElem_finRng {K a : ℕ} : ∀ N, a + N ≤ K → ∀ i (hi : i < (finRng K a N).length),
    ((finRng K a N)[i]).val = a + i
  | 0, _, i, hi => by simp [finRng] at hi
  | N + 1, hN, i, hi => by
    have e := finRng_succ_of_lt (K := K) (a := a) (N := N) (by omega)
    have hl := length_finRng (K := K) (a := a) N (by omega)
    simp only [e] at hi ⊢
    rw [List.getElem_append]
    split_ifs with hlt
    · exact getElem_finRng N (by omega) i hlt
    · simp only [List.length_append, List.length_singleton] at hi
      simp only [List.getElem_singleton]
      omega

theorem finRange_eq_finRng (K : ℕ) : List.finRange K = finRng K 0 K := by
  apply List.ext_getElem
  · rw [List.length_finRange, length_finRng K (by omega)]
  · intro i h1 h2
    apply Fin.ext
    rw [getElem_finRng K (by omega) i h2, List.getElem_finRange]
    simp

/-! ### Correct good rectangles with relabelled outcomes -/

namespace CMCircuitRelabel

open CMCircuit

variable {n : ℕ} {B Lb M Out : Type} [Fintype B] [DecidableEq B] [Fintype Lb] [DecidableEq Lb]
  {C : CMCircuit n (B → Lb) M Out} {blk : Fin (n + 2) → Finset B}
  {S : Type} [Fintype S] [DecidableEq S]

/-- The decoded rectangles with the outcomes of the location `j` relabelled by `lab'`. -/
def relab (R : C.DecRect blk S) (j : Fin (n + 2)) (lab' : R.P j → C.O j) : C.DecRect blk S where
  P := R.P
  op := R.op
  lab j' := if h : j' = j then fun p => h ▸ lab' (h ▸ p) else R.lab j'
  tp := R.tp
  congr := R.congr
  loc_local := R.loc_local

theorem relab_lab (R : C.DecRect blk S) (j : Fin (n + 2)) (lab' : R.P j → C.O j) (p : R.P j) :
    (relab R j lab').lab j p = lab' p := by
  simp [relab]

/-- **A correct good rectangle survives relabelling outcomes with the same memory update.** -/
def goodLoc_of_relab [Fintype M] [DecidableEq M] (R : C.DecRect blk S) (j : Fin (n + 2))
    (lab' : R.P j → C.O j)
    (hlab : ∀ m p, C.upd j m (lab' p) = C.upd j m (R.lab j p)) (G : GoodLoc (relab R j lab') j) :
    GoodLoc R j where
  Pf := G.Pf
  I := G.I
  K := G.K
  outc := G.outc
  ideal := G.ideal
  loc_local := G.loc_local
  agree m m' σ h1 h2 := by
    rw [G.agree m m' σ h1 h2]
    refine Finset.sum_congr (Finset.filter_congr fun p _ => ?_) fun _ _ => rfl
    erw [relab_lab, hlab]

end CMCircuitRelabel

/-! ### Paths through concatenated lists and through consecutive locations -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}
  (r : A.circuit.ViewRealization R F)

/-- **A path through a concatenation is a path through each part.** -/
theorem pathOp_append : ∀ (l1 l2 : List (Fin (n + 2))) (p : A.PathIdx r (l1 ++ l2)),
    ∃ (p1 : A.PathIdx r l1) (p2 : A.PathIdx r l2), ∀ m : Q → F2,
      A.pathOp r (l1 ++ l2) m p = A.pathOp r l2 (A.pathNxt r l1 m p1) p2 * A.pathOp r l1 m p1 ∧
      A.pathNxt r (l1 ++ l2) m p = A.pathNxt r l2 (A.pathNxt r l1 m p1) p2
  | [], _, p => ⟨(), p, fun _ => ⟨by
      change _ = _ * (1 : Matrix ((Q → F2) × R) ((Q → F2) × R) ℂ)
      rw [Matrix.mul_one]
      rfl, rfl⟩⟩
  | y :: l1, l2, p => by
    obtain ⟨p1, p2, h⟩ := pathOp_append l1 l2 p.2
    refine ⟨(p.1, p1), p2, fun m => ⟨?_, (h (A.vnxt r y m p.1)).2⟩⟩
    change A.pathOp r (l1 ++ l2) (A.vnxt r y m p.1) p.2 * r.op y ((A.kind y).op.gate m) p.1 =
      A.pathOp r l2 (A.pathNxt r l1 (A.vnxt r y m p.1) p1) p2 *
        (A.pathOp r l1 (A.vnxt r y m p.1) p1 * r.op y ((A.kind y).op.gate m) p.1)
    rw [(h (A.vnxt r y m p.1)).1, Matrix.mul_assoc]

/-- A path through a list is a path through an equal list. -/
theorem pathOp_transport {l1 l2 : List (Fin (n + 2))} (h : l1 = l2) (p : A.PathIdx r l1) :
    ∃ p' : A.PathIdx r l2, ∀ m : Q → F2,
      A.pathOp r l1 m p = A.pathOp r l2 m p' ∧ A.pathNxt r l1 m p = A.pathNxt r l2 m p' := by
  subst h
  exact ⟨p, fun _ => ⟨rfl, rfl⟩⟩

end QSpec

/-! ### The rectangle of a good location -/

section Gadget

variable {Q : Type}

/-- **The length of the gadget of a segment**: the positions before its first EC gadget. -/
def gLen : QK Q → ℕ
  | .prep _ => 92
  | .had _ => 7
  | .cx _ _ => 7
  | .measZ _ => 106
  | .measX _ => 106
  | .pauli _ _ => 7

theorem ecPos_of_lt_gLen : ∀ (a : QK Q) {t : ℕ}, t < gLen a → ecPos a t = none
  | .prep _, t, h => by simp only [gLen] at h; simp only [ecPos]; exact dite_eq_right (by omega)
  | .had _, t, h => by simp only [gLen] at h; simp only [ecPos]; exact dite_eq_right (by omega)
  | .cx _ _, t, h => by
    simp only [gLen] at h
    simp only [ecPos]
    rw [dite_eq_right (by omega), dite_eq_right (by omega)]
  | .measZ _, t, h => by simp only [gLen] at h; simp only [ecPos]; exact dite_eq_right (by omega)
  | .measX _, t, h => by simp only [gLen] at h; simp only [ecPos]; exact dite_eq_right (by omega)
  | .pauli _ _, t, h => by simp only [gLen] at h; simp only [ecPos]; exact dite_eq_right (by omega)

end Gadget

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  (F' : Finset (Fin (A.nc + 2)))

theorem seg_lt_of_lt_off {y : Fin (A.nc + 2)} {j : Fin (n + 2)} (h : y.val < A.off j) :
    (A.locEq.symm y).1 < j := by
  obtain ⟨p, rfl⟩ := A.locEq.surjective y
  rw [Equiv.symm_apply_apply]
  rw [locEq_val] at h
  by_contra hc
  push Not at hc
  rcases lt_or_eq_of_le hc with hlt | heq
  · have := A.off_add_len_le hlt
    omega
  · subst heq
    omega

theorem lt_seg_of_le {y : Fin (A.nc + 2)} {j : Fin (n + 2)}
    (h : A.off j + (A.kind j).len ≤ y.val) : j < (A.locEq.symm y).1 := by
  obtain ⟨p, rfl⟩ := A.locEq.surjective y
  rw [Equiv.symm_apply_apply]
  rw [locEq_val] at h
  by_contra hc
  push Not at hc
  rcases lt_or_eq_of_le hc with hlt | heq
  · have := A.off_add_len_le hlt
    have := p.2.isLt
    omega
  · obtain ⟨j', t⟩ := p
    simp only at heq
    subst heq
    have := t.isLt
    simp only at h
    omega

theorem segLoc_of_mem {y : Fin (A.nc + 2)} {j : Fin (n + 2)} {s N : ℕ}
    (hy : y ∈ finRng (A.nc + 2) (A.off j + s) N) (hN : s + N ≤ (A.kind j).len) :
    ∃ l < N, y = A.segLoc j (s + l) := by
  rw [mem_finRng] at hy
  refine ⟨y.val - (A.off j + s), by omega, Fin.ext ?_⟩
  rw [segLoc_val A (by omega)]
  omega

/-- **Before a good location `j`, no rectangle of an earlier location reaches into `j`.** -/
theorem rkey_ne_of_lt {j : Fin (n + 2)} (hj : j ∉ A.badSet F') {y : Fin (A.nc + 2)}
    (h : (A.locEq.symm y).1 < j) : A.rkey (A.procCut F') y / 2 ≠ j.val := by
  unfold rkey
  rcases A.tgt_cases (A.procCut F') (A.locEq.symm y).1 (A.locEq.symm y).2 with e | ⟨x, -, hn, hc, e⟩
  · rw [e]
    have : (A.locEq.symm y).1.val < j.val := h
    omega
  · rw [e]
    intro he
    obtain ⟨hn', hbad⟩ := hc
    apply hj
    have hfin : (⟨Layout.nextUse A.blk _ x.1 hn', Layout.nextUse_lt A.blk _ _ hn'⟩ :
        Fin (n + 2)) = j := Fin.ext (by
      have := A.nextUse_congr rfl hn hn'
      simp only
      omega)
    rw [← hfin]
    exact hbad

theorem rkey_ne_of_gt {y : Fin (A.nc + 2)} {j : Fin (n + 2)} (h : j < (A.locEq.symm y).1) :
    A.rkey (A.procCut F') y / 2 ≠ j.val := by
  unfold rkey
  have := A.tgt_ge (A.procCut F') (A.locEq.symm y).1 (A.locEq.symm y).2
  have h' : j.val < (A.locEq.symm y).1.val := h
  omega

/-- **The positions of the segment of `j` in its rectangle**: those outside the EC gadgets cut
by Procedure 14.1. -/
theorem rkey_segLoc_iff {j : Fin (n + 2)} {t : ℕ} (ht : t < (A.kind j).len) :
    A.rkey (A.procCut F') (A.segLoc j t) / 2 = j.val ↔
      ¬ ∃ x, ecPos (A.kind j) t = some x ∧ A.procCut F' j x.1 := by
  have hs : A.segLoc j t = A.locEq ⟨j, ⟨t, ht⟩⟩ := Fin.ext (by rw [segLoc_val A ht, locEq_val])
  rw [hs, rkey_locEq]
  simp only
  constructor
  · rintro h ⟨x, hx, hc⟩
    have hn : Layout.HasNext A.blk j.val x.1 := hc.1
    rw [A.tgt_of_ecPos (A.procCut F') hx ⟨hn, hc⟩] at h
    have := (Layout.nextUse_spec A.blk j.val x.1 hn).1
    omega
  · intro h
    rcases A.tgt_cases (A.procCut F') j t with e | ⟨x, hx, -, hc, -⟩
    · rw [e]
      omega
    · exact absurd ⟨x, hx, hc⟩ h

theorem off_add_len_le' (j : Fin (n + 2)) : A.off j + (A.kind j).len ≤ A.nc + 2 := by
  have h := (A.locEq ⟨j, ⟨(A.kind j).len - 1, by have := QK.len_pos (A.kind j); omega⟩⟩).isLt
  rw [locEq_val] at h
  simp only at h
  have := QK.len_pos (A.kind j)
  omega

/-- **The rectangle of a good location is its segment without the cut EC gadgets.** -/
theorem rectL_eq_filter {j : Fin (n + 2)} (hj : j ∉ A.badSet F') :
    A.rectL (A.procCut F') j = (finRng (A.nc + 2) (A.off j) (A.kind j).len).filter
      fun y => decide (A.rkey (A.procCut F') y / 2 = j.val) := by
  have hle := A.off_add_len_le' j
  have hsplit : List.finRange (A.nc + 2) = finRng (A.nc + 2) 0 (A.off j) ++
      (finRng (A.nc + 2) (A.off j) (A.kind j).len ++
        finRng (A.nc + 2) (A.off j + (A.kind j).len) (A.nc + 2 - (A.off j + (A.kind j).len))) := by
    have e1 := finRng_add (K := A.nc + 2) (a := 0) (A.off j)
      ((A.kind j).len + (A.nc + 2 - (A.off j + (A.kind j).len)))
    have e2 := finRng_add (K := A.nc + 2) (a := A.off j) ((A.kind j).len)
      (A.nc + 2 - (A.off j + (A.kind j).len))
    rw [zero_add] at e1
    rw [finRange_eq_finRng, ← e2, ← e1]
    congr 1
    omega
  rw [rectL, hsplit, List.filter_append, List.filter_append]
  have h1 : (finRng (A.nc + 2) 0 (A.off j)).filter
      (fun y => decide (A.rkey (A.procCut F') y / 2 = j.val)) = [] := by
    refine List.filter_eq_nil_iff.2 fun y hy => ?_
    rw [mem_finRng] at hy
    simpa using A.rkey_ne_of_lt F' hj (A.seg_lt_of_lt_off (by omega))
  have h3 : (finRng (A.nc + 2) (A.off j + (A.kind j).len)
      (A.nc + 2 - (A.off j + (A.kind j).len))).filter
      (fun y => decide (A.rkey (A.procCut F') y / 2 = j.val)) = [] := by
    refine List.filter_eq_nil_iff.2 fun y hy => ?_
    rw [mem_finRng] at hy
    simpa using A.rkey_ne_of_gt F' (A.lt_seg_of_le (by omega))
  rw [h1, h3, List.nil_append, List.append_nil]

/-- The EC gadget of `b` starting at the position `s` of the segment of `j`, unless Procedure
14.1 cuts it. -/
noncomputable def ecL (j : Fin (n + 2)) (b : Q) (s : ℕ) : List (Fin (A.nc + 2)) :=
  if A.procCut F' j b then [] else finRng (A.nc + 2) (A.off j + s) 226

theorem filter_gad {j : Fin (n + 2)} {s N : ℕ} (hN : s + N ≤ (A.kind j).len)
    (hnone : ∀ l < N, ecPos (A.kind j) (s + l) = none) :
    (finRng (A.nc + 2) (A.off j + s) N).filter
      (fun y => decide (A.rkey (A.procCut F') y / 2 = j.val)) =
      finRng (A.nc + 2) (A.off j + s) N := by
  refine List.filter_eq_self.2 fun y hy => ?_
  obtain ⟨l, hl, rfl⟩ := A.segLoc_of_mem hy hN
  rw [decide_eq_true_iff, A.rkey_segLoc_iff F' (by omega), hnone l hl]
  simp

theorem filter_ec {j : Fin (n + 2)} {b : Q} (hb : b ∈ A.blk j) :
    (finRng (A.nc + 2) (A.off j + ecOff (A.kind j) b) 226).filter
      (fun y => decide (A.rkey (A.procCut F') y / 2 = j.val)) =
      A.ecL F' j b (ecOff (A.kind j) b) := by
  have hst := ecStarts_spec (A.kind j) _ (mem_ecStarts_ecOff (A.kind j) hb)
  simp only at hst
  unfold ecL
  split_ifs with hc
  · refine List.filter_eq_nil_iff.2 fun y hy => ?_
    obtain ⟨l, hl, rfl⟩ := A.segLoc_of_mem hy hst.1
    rw [decide_eq_true_iff, A.rkey_segLoc_iff F' (by omega)]
    exact fun h => h ⟨_, ecPos_ecOff (A.kind j) (A.valid j) hb l hl, hc⟩
  · refine List.filter_eq_self.2 fun y hy => ?_
    obtain ⟨l, hl, rfl⟩ := A.segLoc_of_mem hy hst.1
    rw [decide_eq_true_iff, A.rkey_segLoc_iff F' (by omega),
      ecPos_ecOff (A.kind j) (A.valid j) hb l hl]
    rintro ⟨x, hx, hc'⟩
    cases hx
    exact hc hc'

omit [Fintype Q] [DecidableEq Q] in
theorem gLen_le : ∀ a : QK Q, gLen a ≤ a.len := by
  intro a
  cases a <;> simp [gLen, QK.len]

/-- **The rectangle of a good location, stretch by stretch**: its gadget, then its EC gadgets
not cut by Procedure 14.1. -/
theorem rectL_good {j : Fin (n + 2)} (hj : j ∉ A.badSet F') :
    A.rectL (A.procCut F') j = finRng (A.nc + 2) (A.off j) (gLen (A.kind j)) ++
      (ecStarts (A.kind j)).flatMap fun x => A.ecL F' j x.1 x.2 := by
  rw [A.rectL_eq_filter F' hj]
  have hgad := A.filter_gad F' (j := j) (s := 0) (N := gLen (A.kind j)) (by
    have := gLen_le (A.kind j); omega) fun l hl => ecPos_of_lt_gLen _ (by omega)
  rw [add_zero] at hgad
  have hv := A.valid j
  have hsupp : A.blk j = (A.kind j).supp := rfl
  have hec := fun b (hb : b ∈ A.blk j) => A.filter_ec F' (j := j) hb
  generalize A.kind j = a at hgad hec hv hsupp ⊢
  cases a with
  | prep q =>
    have h := hec q (by simp [hsupp, QK.supp, QK.op, QOp.supp])
    simp only [ecOff] at h
    simp only [gLen] at hgad ⊢
    rw [show QK.len (QK.prep q) = 92 + 226 from rfl, finRng_add, List.filter_append, hgad, h]
    simp [ecStarts]
  | had q =>
    have h := hec q (by simp [hsupp, QK.supp, QK.op, QOp.supp])
    simp only [ecOff] at h
    simp only [gLen] at hgad ⊢
    rw [show QK.len (QK.had q) = 7 + 226 from rfl, finRng_add, List.filter_append, hgad, h]
    simp [ecStarts]
  | cx q q' =>
    have hne := hv.ne
    have h := hec q (by simp [hsupp, QK.supp, QK.op, QOp.supp])
    have h' := hec q' (by simp [hsupp, QK.supp, QK.op, QOp.supp])
    simp only [ecOff, ite_true] at h
    simp only [ecOff, Ne.symm hne, ite_false] at h'
    simp only [gLen] at hgad ⊢
    rw [show QK.len (QK.cx q q') = 7 + (226 + 226) from rfl, finRng_add, finRng_add,
      List.filter_append, List.filter_append, hgad, h, Nat.add_assoc, h']
    simp [ecStarts]
  | measZ q =>
    have h := hec q (by simp [hsupp, QK.supp, QK.op, QOp.supp])
    simp only [ecOff] at h
    simp only [gLen] at hgad ⊢
    rw [show QK.len (QK.measZ q) = 106 + 226 from rfl, finRng_add, List.filter_append, hgad, h]
    simp [ecStarts]
  | measX q =>
    have h := hec q (by simp [hsupp, QK.supp, QK.op, QOp.supp])
    simp only [ecOff] at h
    simp only [gLen] at hgad ⊢
    rw [show QK.len (QK.measX q) = 106 + 226 from rfl, finRng_add, List.filter_append, hgad, h]
    simp [ecStarts]
  | pauli q f =>
    have h := hec q (by simp [hsupp, QK.supp, QK.op, QOp.supp])
    simp only [ecOff] at h
    simp only [gLen] at hgad ⊢
    rw [show QK.len (QK.pauli q f) = 7 + 226 from rfl, finRng_add, List.filter_append, hgad, h]
    simp [ecStarts]

/-! ### The fault budget of a good location -/

/-- The locations `s0, …, s0 + N - 1` of the segment of `u`. -/
noncomputable def stretchSet (u : Fin (n + 2)) (s0 N : ℕ) : Finset (Fin (A.nc + 2)) :=
  (range N).image fun l => A.segLoc u (s0 + l)

theorem segLoc_inj {u u' : Fin (n + 2)} {t t' : ℕ} (ht : t < (A.kind u).len)
    (ht' : t' < (A.kind u').len) (h : A.segLoc u t = A.segLoc u' t') : u = u' ∧ t = t' := by
  have hv := congrArg Fin.val h
  rw [segLoc_val A ht, segLoc_val A ht'] at hv
  rcases lt_trichotomy u u' with hlt | heq | hgt
  · have := A.off_add_len_le hlt
    omega
  · subst heq
    exact ⟨rfl, by omega⟩
  · have := A.off_add_len_le hgt
    omega

theorem card_stretchFaults_eq {u : Fin (n + 2)} {s0 N : ℕ} (h : s0 + N ≤ (A.kind u).len) :
    (A.stretchFaults F' u s0 N).card = ((A.stretchSet u s0 N).filter (· ∈ F')).card := by
  rw [stretchSet, Finset.filter_image, stretchFaults, filtF]
  refine (Finset.card_image_of_injOn fun l hl l' hl' e => ?_).symm
  have h1 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hl)).1
  have h2 := Finset.mem_range.1 (Finset.mem_filter.1 (Finset.mem_coe.1 hl')).1
  have := (A.segLoc_inj (by omega) (by omega) e).2
  omega

/-- The locations of the leading EC gadget of `b` at `j` (none if `b` enters `j` fresh). -/
noncomputable def leadSet (j : Fin (n + 2)) (b : Q) : Finset (Fin (A.nc + 2)) :=
  if h : (A.before j b).Nonempty then
    A.stretchSet ((A.before j b).max' h) (ecOff (A.kind ((A.before j b).max' h)) b) 226
  else ∅

theorem sLead_eq_card (j : Fin (n + 2)) (b : Q) :
    A.sLead F' j b = ((A.leadSet j b).filter (· ∈ F')).card := by
  unfold sLead leadSet
  split_ifs with hne
  · obtain ⟨-, hbu⟩ := A.before_max_lt hne
    have hst := ecStarts_spec (A.kind _) _ (mem_ecStarts_ecOff (A.kind _) hbu)
    exact A.card_stretchFaults_eq F' hst.1
  · rfl

/-- **The sites of the segment of a location kept in its rectangle are in its exRec.** -/
theorem inExRec_segLoc_self {j : Fin (n + 2)} {t : ℕ} (ht : t < (A.kind j).len)
    (hk : ¬ ∃ x, ecPos (A.kind j) t = some x ∧ A.procCut F' j x.1) :
    A.layout.W.inExRec (Le := Fin 226) (Lg := fun _ => Fin 459) j
      (A.layout.W.cutBy (DagExRec.Wiring.countBad (Le := Fin 226) (Lg := fun _ => Fin 459) 1)
        (F'.map A.siteE) j) (A.siteE (A.segLoc j t)) = true := by
  have hloc : A.locEq.symm (A.segLoc j t) = ⟨j, ⟨t, ht⟩⟩ := by
    rw [segLoc, Equiv.symm_apply_apply]
    congr 2
    omega
  change A.layout.W.inExRec j _ (A.siteOf (A.locEq.symm (A.segLoc j t)).1
    (A.locEq.symm (A.segLoc j t)).2) = true
  rw [hloc]
  simp only [siteOf]
  split_ifs with hex
  · rw [DagExRec.Wiring.inExRec_ec]
    right
    refine ⟨rfl, ?_⟩
    rw [Bool.eq_false_iff]
    intro hc
    rw [DagExRec.Wiring.cutBy_eq_true_iff] at hc
    exact hk ⟨_, hex.choose_spec.1, hex.choose_spec.2, hc.2⟩
  · rw [DagExRec.Wiring.inExRec_gad]

/-- **The fault budget of a good location**: at most one fault in the leading EC gadgets of its
blocks, its gadget and one of its kept EC gadgets, together. -/
theorem budget {j : Fin (n + 2)} (hj : j ∉ A.badSet F') (E : Finset (Fin (A.nc + 2)))
    (hE : ∀ y ∈ E, ∃ t, ∃ _ : t < (A.kind j).len, y = A.segLoc j t ∧ gLen (A.kind j) ≤ t ∧
      ¬ ∃ x, ecPos (A.kind j) t = some x ∧ A.procCut F' j x.1) :
    ∑ b ∈ A.blk j, A.sLead F' j b + (A.stretchFaults F' j 0 (gLen (A.kind j))).card +
      (E.filter (· ∈ F')).card ≤ 1 := by
  set Y := ((A.blk j).biUnion fun b => A.leadSet j b) ∪ A.stretchSet j 0 (gLen (A.kind j)) ∪ E
  have hgl := gLen_le (A.kind j)
  -- the locations of the leading EC gadgets lie in earlier segments
  have hlead : ∀ b ∈ A.blk j, ∀ y ∈ A.leadSet j b, ∃ u < j, ∃ t, ∃ ht : t < (A.kind u).len,
      y = A.segLoc u t ∧ ∀ c ∈ A.blk j, ∀ y' ∈ A.leadSet j c, y = y' → b = c := by
    intro b hb y hy
    unfold leadSet at hy
    split_ifs at hy with hne
    · obtain ⟨hu, hbu⟩ := A.before_max_lt hne
      have hst := ecStarts_spec (A.kind _) _ (mem_ecStarts_ecOff (A.kind _) hbu)
      simp only at hst
      obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
      rw [Finset.mem_range] at hl
      refine ⟨_, hu, _, by omega, rfl, fun c hc y' hy' e => ?_⟩
      unfold leadSet at hy'
      split_ifs at hy' with hne'
      · obtain ⟨-, hcu⟩ := A.before_max_lt hne'
        have hst' := ecStarts_spec (A.kind _) _ (mem_ecStarts_ecOff (A.kind _) hcu)
        simp only at hst'
        obtain ⟨l', hl', rfl⟩ := Finset.mem_image.1 hy'
        rw [Finset.mem_range] at hl'
        obtain ⟨hu', ht'⟩ := A.segLoc_inj (by omega) (by omega) e
        have h1 := ecPos_ecOff (A.kind ((A.before j b).max' hne)) (A.valid _) hbu l hl
        have h2 := ecPos_ecOff (A.kind ((A.before j c).max' hne')) (A.valid _) hcu l' hl'
        rw [← ht', ← hu', h1] at h2
        exact congrArg Prod.fst (Option.some.inj h2)
      · exact absurd hy' (Finset.notMem_empty _)
    · exact absurd hy (Finset.notMem_empty _)
  -- every location of `Y` is a site of the exRec of `j`
  have hin : ∀ y ∈ Y, A.layout.W.inExRec (Le := Fin 226) (Lg := fun _ => Fin 459) j
      (A.layout.W.cutBy (DagExRec.Wiring.countBad (Le := Fin 226) (Lg := fun _ => Fin 459) 1)
        (F'.map A.siteE) j) (A.siteE y) = true := by
    intro y hy
    rcases Finset.mem_union.1 hy with hy | hy
    · rcases Finset.mem_union.1 hy with hy | hy
      · obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.1 hy
        unfold leadSet at hyb
        split_ifs at hyb with hne
        · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hyb
          exact A.siteE_segLoc_mem_exRec hb hne _ (Finset.mem_range.1 hl)
        · exact absurd hyb (Finset.notMem_empty _)
      · obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
        rw [Finset.mem_range] at hl
        refine A.inExRec_segLoc_self F' (by omega) ?_
        rw [ecPos_of_lt_gLen _ (by omega)]
        simp
    · obtain ⟨t, ht, rfl, -, hk⟩ := hE y hy
      exact A.inExRec_segLoc_self F' ht hk
  have hbad : ¬ (1 + 1 ≤ (A.layout.W.faultsIn (F'.map A.siteE) j
      (A.layout.W.cutBy (DagExRec.Wiring.countBad (Le := Fin 226) (Lg := fun _ => Fin 459) 1)
        (F'.map A.siteE) j)).card) := fun h => hj (A.layout.W.mem_badBy_iff.2 h)
  have hY : (Y.filter (· ∈ F')).card ≤ 1 := by
    refine le_trans (Finset.card_le_card_of_injOn (t := A.layout.W.faultsIn (F'.map A.siteE) j
      (A.layout.W.cutBy (DagExRec.Wiring.countBad (Le := Fin 226) (Lg := fun _ => Fin 459) 1)
        (F'.map A.siteE) j)) (fun y => A.siteE y) (fun y hy => ?_)
      (fun y _ y' _ h => A.siteE.injective h)) (by omega)
    have hy' := Finset.mem_filter.1 (Finset.mem_coe.1 hy)
    exact Finset.mem_filter.2 ⟨Finset.mem_map_of_mem _ hy'.2, hin y hy'.1⟩
  -- the pieces are disjoint
  have hd1 : Set.PairwiseDisjoint (↑(A.blk j)) fun b => (A.leadSet j b).filter (· ∈ F') := by
    intro b hb c hc hbc
    refine Finset.disjoint_left.2 fun y hy hy' => hbc ?_
    obtain ⟨-, -, -, -, -, h⟩ := hlead b hb y (Finset.mem_filter.1 hy).1
    exact h c hc y (Finset.mem_filter.1 hy').1 rfl
  have hd2 : Disjoint ((A.blk j).biUnion fun b => A.leadSet j b)
      (A.stretchSet j 0 (gLen (A.kind j)) ∪ E) := by
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨b, hb, hyb⟩ := Finset.mem_biUnion.1 hy
    obtain ⟨u, hu, t, ht, rfl, -⟩ := hlead b hb y hyb
    rcases Finset.mem_union.1 hy' with hy' | hy'
    · obtain ⟨l, hl, e⟩ := Finset.mem_image.1 hy'
      rw [Finset.mem_range] at hl
      exact absurd (A.segLoc_inj (by omega) ht e).1 (ne_of_lt hu).symm
    · obtain ⟨t', ht', e, -⟩ := hE _ hy'
      exact absurd (A.segLoc_inj ht ht' e).1 (ne_of_lt hu)
  have hd3 : Disjoint (A.stretchSet j 0 (gLen (A.kind j))) E := by
    refine Finset.disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
    rw [Finset.mem_range] at hl
    obtain ⟨t', ht', e, hle, -⟩ := hE _ hy'
    have := (A.segLoc_inj (by omega) ht' e).2
    omega
  have hsum : ∑ b ∈ A.blk j, A.sLead F' j b =
      (((A.blk j).biUnion fun b => A.leadSet j b).filter (· ∈ F')).card := by
    rw [Finset.filter_biUnion, Finset.card_biUnion hd1]
    exact Finset.sum_congr rfl fun b _ => A.sLead_eq_card F' j b
  rw [hsum, A.card_stretchFaults_eq F' (by omega), Nat.add_assoc, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hd3), ← Finset.filter_union, ← Finset.card_union_of_disjoint
    (Finset.disjoint_filter_filter hd2), ← Finset.filter_union]
  convert hY using 3
  simp only [Y, Finset.union_assoc]

omit [Fintype Q] in
theorem ecStarts_ecOff : ∀ (a : QK Q), a.Valid → ∀ x ∈ ecStarts a,
    x.1 ∈ a.supp ∧ ecOff a x.1 = x.2 ∧ gLen a ≤ x.2
  | .prep q, _, x, hx => by
    simp only [ecStarts, List.mem_singleton] at hx
    subst hx
    simp [QK.supp, QK.op, QOp.supp, ecOff, gLen]
  | .had q, _, x, hx => by
    simp only [ecStarts, List.mem_singleton] at hx
    subst hx
    simp [QK.supp, QK.op, QOp.supp, ecOff, gLen]
  | .cx q q', hv, x, hx => by
    simp only [ecStarts, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · simp [QK.supp, QK.op, QOp.supp, ecOff, gLen]
    · simp [QK.supp, QK.op, QOp.supp, ecOff, gLen, Ne.symm hv.ne]
  | .measZ q, _, x, hx => by
    simp only [ecStarts, List.mem_singleton] at hx
    subst hx
    simp [QK.supp, QK.op, QOp.supp, ecOff, gLen]
  | .measX q, _, x, hx => by
    simp only [ecStarts, List.mem_singleton] at hx
    subst hx
    simp [QK.supp, QK.op, QOp.supp, ecOff, gLen]
  | .pauli q f, _, x, hx => by
    simp only [ecStarts, List.mem_singleton] at hx
    subst hx
    simp [QK.supp, QK.op, QOp.supp, ecOff, gLen]

omit [Fintype Q] [DecidableEq Q] in
theorem ecStarts_nodup : ∀ (a : QK Q), a.Valid → ((ecStarts a).map Prod.fst).Nodup
  | .prep _, _ => by simp [ecStarts]
  | .had _, _ => by simp [ecStarts]
  | .cx _ _, hv => by simp [ecStarts, hv.ne]
  | .measZ _, _ => by simp [ecStarts]
  | .measX _, _ => by simp [ecStarts]
  | .pauli _ _, _ => by simp [ecStarts]

/-- **The fault budget of a kept EC gadget**: the leading EC gadgets, the gadget and the EC gadget
of `x` have at most one fault in all. -/
theorem budget_ec {j : Fin (n + 2)} (hj : j ∉ A.badSet F') {x : Q × ℕ}
    (hx : x ∈ ecStarts (A.kind j)) (hc : ¬ A.procCut F' j x.1) :
    ∑ b ∈ A.blk j, A.sLead F' j b + (A.stretchFaults F' j 0 (gLen (A.kind j))).card +
      (A.stretchFaults F' j x.2 226).card ≤ 1 := by
  obtain ⟨hb, he, hg⟩ := ecStarts_ecOff (A.kind j) (A.valid j) x hx
  have hst := ecStarts_spec (A.kind j) x hx
  rw [A.card_stretchFaults_eq F' hst.1]
  refine A.budget F' hj _ fun y hy => ?_
  obtain ⟨l, hl, rfl⟩ := Finset.mem_image.1 hy
  rw [Finset.mem_range] at hl
  refine ⟨x.2 + l, by omega, rfl, by omega, ?_⟩
  rw [← he, ecPos_ecOff (A.kind j) (A.valid j) hb l hl]
  rintro ⟨x', hx', hc'⟩
  cases hx'
  exact hc hc'

theorem budget_gad {j : Fin (n + 2)} (hj : j ∉ A.badSet F') :
    ∑ b ∈ A.blk j, A.sLead F' j b + (A.stretchFaults F' j 0 (gLen (A.kind j))).card ≤ 1 := by
  have h := A.budget F' hj ∅ (fun y hy => absurd hy (Finset.notMem_empty y))
  simpa using h

/-! ### Composing the gadget with the trailing EC gadgets -/

section Compose

set_option synthInstance.maxSize 256

variable {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb) {F'}
  (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')

/-- **A path through consecutive locations of the compiled circuit is a Kraus operator of their
chain** (`CKFam.chain`, the form of `QSpec.ec_isECb`). -/
theorem pathOp_finRng (a : ℕ) : ∀ N, a + N ≤ A.nc + 2 →
    ∀ (l : List (Fin (A.nc + 2))), l = finRng (A.nc + 2) a N → ∀ (m : Q × MQ → F2)
    (p : A.compile.PathIdx r.toViewRealization l),
    ∃ p' : ((CKFam.chain r.toLocal.toRealization.locN a N).fam m).idx,
      A.compile.pathOp r.toViewRealization l m p =
        ((CKFam.chain r.toLocal.toRealization.locN a N).fam m).op p' ∧
      A.compile.pathNxt r.toViewRealization l m p =
        (CKFam.chain r.toLocal.toRealization.locN a N).nxt m p'
  | 0, _, l, hl, m, p => by
    subst hl
    exact ⟨(), rfl, rfl⟩
  | N + 1, hN, l, hl, m, p => by
    have h : a + N < A.nc + 2 := by omega
    rw [finRng_succ_of_lt h] at hl
    subst hl
    obtain ⟨p1, p2, h12⟩ := A.compile.pathOp_append r.toViewRealization _ _ p
    obtain ⟨h1, h2⟩ := h12 m
    obtain ⟨p1', e1, e2⟩ := pathOp_finRng a N (by omega) _ rfl m p1
    have hloc : r.toLocal.toRealization.locN (a + N) = r.toLocal.toRealization.loc ⟨a + N, h⟩ :=
      dite_eq_left h
    change ∃ p' : (((r.toLocal.toRealization.locN (a + N)).comp
        (CKFam.chain r.toLocal.toRealization.locN a N)).fam m).idx,
      _ = (((r.toLocal.toRealization.locN (a + N)).comp
        (CKFam.chain r.toLocal.toRealization.locN a N)).fam m).op p' ∧
      _ = ((r.toLocal.toRealization.locN (a + N)).comp
        (CKFam.chain r.toLocal.toRealization.locN a N)).nxt m p'
    generalize hG : r.toLocal.toRealization.locN (a + N) = G
    rw [hloc] at hG
    subst hG
    refine ⟨⟨p1', p2.1⟩, ?_, ?_⟩
    · rw [h1, e1, e2]
      change (1 : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) *
        _ * _ = _
      rw [Matrix.one_mul]
      rfl
    · rw [h2, e2]
      rfl

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The ECCP step**: an operator acting as the logical identity on the inputs passing the
filter `m` of `b` keeps a product `U ⊗ A₀` passing it a product `U ⊗ A'`. -/
theorem ec_step [Fintype Eb] [DecidableEq Eb]
    {X : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ}
    {U : Matrix (Q → F2) (Q → F2) ℂ} {A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ}
    (hX : X = U ⊗ₖ A0) {b : Q} {m : ℕ}
    (hPX : ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt m)) * X = X)
    {E : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ}
    (hE : ∃ Aop : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
      E * ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt m)) =
        (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ Aop) :
    ∃ A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ, E * X = U ⊗ₖ A' := by
  obtain ⟨Aop, h⟩ := hE
  refine ⟨Aop * A0, ?_⟩
  rw [← hPX, ← Matrix.mul_assoc, h, hX, ← mul_kronecker_mul, Matrix.one_mul]

set_option maxRecDepth 8000 in
/-- **The trailing EC gadgets of a good location keep `U ⊗ A₀`**: on an operator `U ⊗ A₀` whose
output passes the filter `mo` on the blocks of the EC gadgets, with at most one fault in all,
the kept EC gadgets act as the logical identity. -/
theorem ecPart_correct {j : Fin (n + 2)} (mo : ℕ)
    (hmo : ∀ x ∈ ecStarts (A.kind j), ¬ A.procCut F' j x.1 →
      mo + (A.stretchFaults F' j x.2 226).card ≤ 1) {U : Matrix (Q → F2) (Q → F2) ℂ} :
    ∀ (xs : List (Q × ℕ)), (∀ x ∈ xs, x ∈ ecStarts (A.kind j)) → (xs.map Prod.fst).Nodup →
    ∀ (m : Q × MQ → F2)
      (p : A.compile.PathIdx r.toViewRealization (xs.flatMap fun x => A.ecL F' j x.1 x.2))
      (X : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ)
      (A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ), X = U ⊗ₖ A0 →
      (∀ x ∈ xs, ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 x.1 ((cB Eb e₀).filt mo)) * X =
        X) →
      ∃ A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ, Wd Q e₀ * A.compile.pathOp r.toViewRealization
        (xs.flatMap fun x => A.ecL F' j x.1 x.2) m p * (Wd Q e₀)ᴴ * X = U ⊗ₖ A'
  | [], _, _, m, p, X, A0, hX, _ => by
    refine ⟨A0, ?_⟩
    change Wd Q e₀ * (1 : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
      ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) * (Wd Q e₀)ᴴ * X = _
    rw [Matrix.mul_one, Wd_unitary, Matrix.one_mul, hX]
  | x :: xs, hxs, hnd, m, p, X, A0, hX, hPX => by
    obtain ⟨p0, hp0⟩ := A.compile.pathOp_transport r.toViewRealization
      (show ((x :: xs).flatMap fun x : Q × ℕ => A.ecL F' j x.1 x.2) =
        A.ecL F' j x.1 x.2 ++ xs.flatMap fun x : Q × ℕ => A.ecL F' j x.1 x.2 from rfl) p
    obtain ⟨p1, p2, hp⟩ := A.compile.pathOp_append r.toViewRealization
      (A.ecL F' j x.1 x.2) (xs.flatMap fun x => A.ecL F' j x.1 x.2) p0
    have hx := hxs x List.mem_cons_self
    obtain ⟨hb, he, -⟩ := ecStarts_ecOff (A.kind j) (A.valid j) x hx
    have hst := ecStarts_spec (A.kind j) x hx
    rw [List.map_cons, List.nodup_cons] at hnd
    -- the EC gadget of `x` keeps the product form and the filters of the other blocks
    have key : IsBlockLocal (Wd Q e₀ * A.compile.pathOp r.toViewRealization (A.ecL F' j x.1 x.2)
        m p1 * (Wd Q e₀)ᴴ) {x.1} ∧ ∃ Aop : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
        Wd Q e₀ * A.compile.pathOp r.toViewRealization (A.ecL F' j x.1 x.2) m p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 x.1 ((cB Eb e₀).filt mo)) =
          (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ Aop := by
      by_cases hc : A.procCut F' j x.1
      · have hL : A.ecL F' j x.1 x.2 = [] := by simp [ecL, hc]
        obtain ⟨p1', hp1'⟩ := A.compile.pathOp_transport r.toViewRealization hL p1
        rw [(hp1' m).1]
        change IsBlockLocal (Wd Q e₀ * (1 : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
          ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) * (Wd Q e₀)ᴴ) {x.1} ∧
          ∃ Aop : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ, Wd Q e₀ * (1 : Matrix
            ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) * (Wd Q e₀)ᴴ *
            ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 x.1 ((cB Eb e₀).filt mo)) =
            (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ Aop
        rw [Matrix.mul_one, Wd_unitary, Matrix.one_mul]
        exact ⟨isBlockLocal_one' _, _, rfl⟩
      · have hL : A.ecL F' j x.1 x.2 = finRng (A.nc + 2) (A.off j + ecOff (A.kind j) x.1) 226 := by
          rw [ecL, ite_eq_right_iff.2 (fun h => absurd h hc), he]
        have hbd : A.off j + ecOff (A.kind j) x.1 + 226 ≤ A.nc + 2 := by
          rw [he]
          have h1 := A.off_add_len_le' j
          have h2 := hst.1
          omega
        obtain ⟨p', e1, -⟩ := A.pathOp_finRng r (A.off j + ecOff (A.kind j) x.1) 226 hbd _ hL m p1
        rw [e1]
        have hr := hmo x hx hc
        rw [← he] at hr
        exact ⟨isBlockLocal_Wd_conj e₀ (A.isBlockLocal_chain_ec r.toLocal j hb m p'),
          A.eccp_decoded e₀ r.toLocal j hb mo hr m p'⟩
    obtain ⟨A', hA'⟩ := ec_step e₀ hX (hPX x List.mem_cons_self) key.2
    have hPE : ∀ x' ∈ xs, ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ
        place1 x'.1 ((cB Eb e₀).filt mo)) * (Wd Q e₀ * A.compile.pathOp r.toViewRealization
          (A.ecL F' j x.1 x.2) m p1 * (Wd Q e₀)ᴴ * X) =
        Wd Q e₀ * A.compile.pathOp r.toViewRealization (A.ecL F' j x.1 x.2) m p1 *
          (Wd Q e₀)ᴴ * X := by
      intro x' hx'
      have hne : x'.1 ≠ x.1 := fun h => hnd.1 (h ▸ List.mem_map_of_mem hx')
      have hc := commute_of_isBlockLocal (isBlockLocal_kronecker (Matrix.isSupportedOn_one _)
        (isSupportedOn_place1 x'.1 ((cB Eb e₀).filt mo))) key.1
        (Finset.disjoint_singleton.2 hne)
      rw [← Matrix.mul_assoc, hc, Matrix.mul_assoc, hPX x' (List.mem_cons_of_mem _ hx')]
    obtain ⟨A'', hA''⟩ := ecPart_correct mo hmo xs
      (fun x' hx' => hxs x' (List.mem_cons_of_mem _ hx')) hnd.2 _ p2 _ A' hA' hPE
    refine ⟨A'', ?_⟩
    rw [(hp0 m).1, (hp m).1, Wd_conj_mul, Matrix.mul_assoc _ _ X]
    exact hA''

/-- **The trailing EC gadgets write no data slot.** -/
theorem ecPart_wr {j : Fin (n + 2)} {y : Fin (A.nc + 2)}
    (hy : y ∈ (ecStarts (A.kind j)).flatMap fun x => A.ecL F' j x.1 x.2) {z : Q × MQ}
    (hz : z ∈ (A.compile.kind y).wr) (i : Fin 7) : z.2 ≠ dq i := by
  obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.1 hy
  have hst := ecStarts_spec (A.kind j) x hx
  unfold ecL at hyx
  split_ifs at hyx
  · exact absurd hyx List.not_mem_nil
  · obtain ⟨l, hl, rfl⟩ := A.segLoc_of_mem hyx hst.1
    rw [kind_segLoc A (by omega), hst.2 l hl] at hz
    exact (ecK_wr x.1 l z hz).2 i

set_option maxRecDepth 8000 in
/-- **A good rectangle is its gadget followed by its kept EC gadgets** (Gottesman,
eqs. (14.9)–(14.14)): for every Kraus operator of the rectangle of a good location `j`, a Kraus
operator of the gadget, writing the same data slots, such that whenever the gadget acts on the
inputs passing the leading-EC filters as `U ⊗ A₀`, its outputs passing on the blocks of `j` the
filter of the faults so far, the rectangle acts on them as `U ⊗ A'`. The Kraus operator of the
gadget does not depend on the decoded memory. -/
theorem rect_of_gad' {j : Fin (n + 2)} (hj : j ∉ A.badSet F')
    (p : A.compile.PathIdx r.toViewRealization (A.rectL (A.procCut F') j)) :
    ∃ p1 : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))),
      (∀ (M : Q × MQ → F2) (q : Q) (i : Fin 7),
        A.compile.pathNxt r.toViewRealization (A.rectL (A.procCut F') j) M p (q, dq i) =
          A.compile.pathNxt r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) M p1 (q, dq i)) ∧
      ∀ (d : Q → F2) (U : Matrix (Q → F2) (Q → F2) ℂ) (A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ),
        Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
          U ⊗ₖ A0 →
        (∀ b ∈ A.blk j, ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt
          (∑ c ∈ A.blk j, A.sLead F' j c + (A.stretchFaults F' j 0 (gLen (A.kind j))).card))) *
          (Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j))) =
          Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j))) →
        ∃ A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
          Wd Q e₀ * A.rectOp (A.procCut F') r.toViewRealization j d p * (Wd Q e₀)ᴴ *
            ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
            U ⊗ₖ A' := by
  obtain ⟨p', hp'⟩ := A.compile.pathOp_transport r.toViewRealization (A.rectL_good F' hj) p
  obtain ⟨p1, p2, hp⟩ := A.compile.pathOp_append r.toViewRealization _ _ p'
  refine ⟨p1, fun M q i => ?_, fun d U A0 hG hP => ?_⟩
  · rw [(hp' M).2, (hp M).2]
    refine A.compile.pathNxt_apply_of_notMem _ ∅ _ p2 fun hz => ?_
    rcases (A.compile.mem_wrAll _ _).1 hz with h | ⟨y, hy, hz⟩
    · exact Finset.notMem_empty _ h
    · exact A.ecPart_wr hy hz i rfl
  · obtain ⟨A', hA'⟩ := A.ecPart_correct e₀ r _ (fun x hx hc => A.budget_ec F' hj hx hc)
      (ecStarts (A.kind j)) (fun _ h => h) (ecStarts_nodup (A.kind j) (A.valid j)) _ p2 _ A0 hG
      (fun x hx => hP x.1 (ecStarts_ecOff (A.kind j) (A.valid j) x hx).1)
    refine ⟨A', ?_⟩
    unfold QSpec.rectOp
    rw [(hp' (canon d)).1, (hp (canon d)).1, Wd_conj_mul]
    simp only [Matrix.mul_assoc] at hA' ⊢
    exact hA'

/-- `QSpec.rect_of_gad'` for one value `d` of the decoded memory. -/
theorem rect_of_gad {j : Fin (n + 2)} (hj : j ∉ A.badSet F') (d : Q → F2)
    (p : A.compile.PathIdx r.toViewRealization (A.rectL (A.procCut F') j)) :
    ∃ p1 : A.compile.PathIdx r.toViewRealization (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))),
      (∀ (M : Q × MQ → F2) (q : Q) (i : Fin 7),
        A.compile.pathNxt r.toViewRealization (A.rectL (A.procCut F') j) M p (q, dq i) =
          A.compile.pathNxt r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) M p1 (q, dq i)) ∧
      ∀ (U : Matrix (Q → F2) (Q → F2) ℂ) (A0 : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ),
        Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
          U ⊗ₖ A0 →
        (∀ b ∈ A.blk j, ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ place1 b ((cB Eb e₀).filt
          (∑ c ∈ A.blk j, A.sLead F' j c + (A.stretchFaults F' j 0 (gLen (A.kind j))).card))) *
          (Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j))) =
          Wd Q e₀ * A.compile.pathOp r.toViewRealization
            (finRng (A.nc + 2) (A.off j) (gLen (A.kind j))) (canon d) p1 * (Wd Q e₀)ᴴ *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j))) →
        ∃ A' : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
          Wd Q e₀ * A.rectOp (A.procCut F') r.toViewRealization j d p * (Wd Q e₀)ᴴ *
            ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
            U ⊗ₖ A' :=
  let ⟨p1, hw, h⟩ := A.rect_of_gad' e₀ r hj p
  ⟨p1, hw, h d⟩

/-! ### The correctness of the good rectangles from Kraus-level correctness -/

/-- **The correctness of the good rectangles at the location `j`** (`QSpec.RectsOK` at one
location). -/
def RectsOKAt (j : Fin (n + 2)) : Prop :=
  ∀ (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb) (F' : Finset (Fin (A.nc + 2)))
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F'),
    j ∉ A.badSet F' → ∃ G : CMCircuit.GoodLoc (A.decRect e₀ r (A.procCut F')) j,
      G.Pf = (1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)

theorem rectsOK_of_forall (h : ∀ j, A.RectsOKAt j) : A.RectsOK :=
  fun Eb _ _ e₀ F' r j hj => h j Eb e₀ F' r hj

open CMCircuitRelabel in
/-- **`RectsOKAt` from Kraus-level correctness with relabelled outcomes**: if every Kraus operator
of the decoded rectangle of a good location `j` acts on the inputs passing the leading-EC filters
as the ideal Kraus operator of some outcome (with the memory update of the rectangle's outcome)
times a syndrome operator, the good rectangles of `j` are correct. -/
theorem rectsOKAt_of (j : Fin (n + 2)) (h : ∀ (Eb : Type) [Fintype Eb] [DecidableEq Eb]
    (e₀ : EM Eb) (F' : Finset (Fin (A.nc + 2)))
    (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F'),
    j ∉ A.badSet F' → ∃ lab' : (A.decRect e₀ r (A.procCut F')).P j → A.circuit.O j,
      (∀ d p, A.circuit.upd j d (lab' p) =
        A.circuit.upd j d ((A.decRect e₀ r (A.procCut F')).lab j p)) ∧
      ∀ d p, ∃ Aop : Matrix (Q → Sb Eb) (Q → Sb Eb) ℂ,
        (A.decRect e₀ r (A.procCut F')).op j d p *
          ((1 : Matrix (Q → F2) (Q → F2) ℂ) ⊗ₖ (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) =
          A.circuit.gate j d (lab' p) ⊗ₖ Aop) : A.RectsOKAt j := by
  intro Eb _ _ e₀ F' r hj
  obtain ⟨lab', hlab, hK⟩ := h Eb e₀ F' r hj
  choose Aop hAop using hK
  refine ⟨goodLoc_of_relab (A.decRect e₀ r (A.procCut F')) j lab' hlab
    (CMCircuit.goodLoc_ofKraus (R := relab (A.decRect e₀ r (A.procCut F')) j lab') (j := j)
    (P := (cB Eb e₀).gFilt (A.blk j) (A.sLead F' j)) (A := Aop) A.gateLocal
    ((cB Eb e₀).gFilt_isHermitian _ _) ((cB Eb e₀).gFilt_mul_self _ _)
    (Matrix.isSupportedOn_piKron_ite _ _) fun m p => ?_), rfl⟩
  erw [hAop m p, relab_lab]

end Compose

end QSpec

end MemTower

end HilbertMB
