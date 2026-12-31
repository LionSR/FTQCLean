/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BornBridge
import FTQCLean.FT.Tower.CSSBellPrep

/-!
# Noiseless fragments of CSS circuits on blocks

Gottesman (`arXiv:1310.2984v3`, Sections 4–5) prepares the encoded blocks of a computation and
the ancillas of its teleported gates by noiseless encoding circuits. This file writes the pieces
of such circuits as program fragments of the CSS circuits of `FTQCLean.FT.Tower.PauliCircuit` and
computes their action on the two pictures of the noiseless run (`CSSTower.run` with zero faults):
the `X` picture (the bits seen by `Z` measurements) with the bases `β` and the `Z` picture with
the bases `!β`.

* `CSSTower.BlockProg.prepProg`: preparations on distinct qubits; in the `X` picture a qubit
  prepared in `|+⟩` takes its fresh bit and one prepared in `|0⟩` the bit `0`
  (`run_prepProg_v`).
* `CSSTower.BlockProg.cnotProg`: a list of `CNOT`s in which no qubit is both written and read;
  each picture adds the read bits onto the written ones (`toF_run_cnotProg`).
* `CSSTower.BlockProg.measProg`: measurements of distinct qubits; a `Z` measurement records the
  `X` bit (`run_measProg_r_of_false`).
* `CSSTower.BlockProg.encProg`: the encoding network of a pivot basis `D` of a binary code `V` on
  an embedded block (`|+⟩` on the pivots, `|0⟩` elsewhere, then the `CNOT`s of `D.pairs`). In the
  `X` picture it writes `D.encX` of the pivot bits of the tape (`toF_run_encProg_x`), a word of
  `V` (`PivotBasis.encX_mem`); in the `Z` picture `D.encZ` of the off-pivot bits
  (`toF_run_encProg_z`), a word of `V^⊥` (`PivotBasis.encZ_mem`). Every word of `V` and of `V^⊥`
  arises (`PivotBasis.encX_pivIn_of_mem`, `PivotBasis.encZ_offIn_of_mem_dual`): the run prepares
  the CSS state with `X` stabilizers `V` and `Z` stabilizers `V^⊥`, with uniformly distributed
  phase-space point.

For each fragment the property needed by `CSSTower.Circuit.bornLaw_eq_lawOf` is `PrepFirst`:
preparations satisfy it from any set of qubits, and `CNOT`s and measurements on prepared qubits
(`prepFirst_prepProg`, `prepFirst_encProg`, `prepFirst_cnotProg`, `prepFirst_measProg`, glued by
`prepFirst_append`).

## Main statements

* `CSSTower.BlockProg.run_prepProg_v`, `CSSTower.BlockProg.toF_run_cnotProg`,
  `CSSTower.BlockProg.run_measProg_r_of_false`.
* `CSSTower.BlockProg.toF_run_encProg_x`, `CSSTower.BlockProg.toF_run_encProg_z`.
* `CSSTower.BlockProg.prepFirst_append`, `CSSTower.BlockProg.prepFirst_encProg`.
-/

open Finset

namespace CSSTower

namespace BlockProg

open FTQCLean.Tower

/-! ### Untouched qubits and records -/

section Support

variable {R L : Type} [DecidableEq R] [DecidableEq L]

theorem step_r_of_ne (b : Bool) (l : L) (op : Op R) (f : PF) (w : Bool) (s : PSt R L) {l' : L}
    (h : l' ≠ l) : (step b l op f w s).r l' = s.r l' := by
  cases op <;> cases b <;> simp [step, Function.update_of_ne h]

theorem step_v_of_notMem (b : Bool) (l : L) (op : Op R) (f : PF) (w : Bool) (s : PSt R L)
    {r : R} (h : r ∉ op.supp) : (step b l op f w s).v r = s.v r := by
  cases op <;> cases b <;> simp_all [step, Op.supp]

/-- A run leaves the record of a label not in the program. -/
theorem run_r_of_notMem (β : L → Bool) (P : List (L × Op R)) (F : L → PF) (ω : L → Bool)
    (s : PSt R L) {l : L} (h : l ∉ P.map Prod.fst) : (run β P F ω s).r l = s.r l := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [run_cons, ih _ h.2, step_r_of_ne _ _ _ _ _ _ h.1]

/-- A run leaves the bit of a qubit outside the supports of the program. -/
theorem run_v_of_notMem (β : L → Bool) (P : List (L × Op R)) (F : L → PF) (ω : L → Bool)
    (s : PSt R L) {r : R} (h : ∀ x ∈ P, r ∉ x.2.supp) : (run β P F ω s).v r = s.v r := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, ih _ fun y hy => h y (List.mem_cons_of_mem _ hy),
      step_v_of_notMem _ _ _ _ _ _ (h x List.mem_cons_self)]

end Support

/-! ### Preparations, `CNOT`s and measurements -/

section Frag

variable {R L α : Type}

/-- **Preparations** of the qubits `e a`, `a ∈ l`, with the labels `lab a`; the basis of each
(`|0⟩` or `|+⟩`) is that of its label. -/
def prepProg (lab : α → L) (e : α → R) (l : List α) : List (L × Op R) :=
  l.map fun a => (lab a, Op.prep (e a))

/-- **`CNOT`s** with controls `ctl a` and targets `tgt a`, `a ∈ l`, with the labels `lab a`. -/
def cnotProg (lab : α → L) (ctl tgt : α → R) (h : ∀ a, ctl a ≠ tgt a) (l : List α) :
    List (L × Op R) :=
  l.map fun a => (lab a, Op.cnot (ctl a) (tgt a) (h a))

/-- **Measurements** of the qubits `e a`, `a ∈ l`, with the labels `lab a`; the basis of each
(`Z` or `X`) is that of its label. -/
def measProg (lab : α → L) (e : α → R) (l : List α) : List (L × Op R) :=
  l.map fun a => (lab a, Op.meas (e a))

theorem prepProg_cons (lab : α → L) (e : α → R) (a : α) (l : List α) :
    prepProg lab e (a :: l) = (lab a, Op.prep (e a)) :: prepProg lab e l := rfl

theorem cnotProg_cons (lab : α → L) (ctl tgt : α → R) (h : ∀ a, ctl a ≠ tgt a) (a : α)
    (l : List α) :
    cnotProg lab ctl tgt h (a :: l) = (lab a, Op.cnot (ctl a) (tgt a) (h a)) ::
      cnotProg lab ctl tgt h l := rfl

theorem measProg_cons (lab : α → L) (e : α → R) (a : α) (l : List α) :
    measProg lab e (a :: l) = (lab a, Op.meas (e a)) :: measProg lab e l := rfl

theorem map_fst_prepProg (lab : α → L) (e : α → R) (l : List α) :
    (prepProg lab e l).map Prod.fst = l.map lab := by
  simp [prepProg, Function.comp_def]

theorem map_fst_cnotProg (lab : α → L) (ctl tgt : α → R) (h : ∀ a, ctl a ≠ tgt a)
    (l : List α) : (cnotProg lab ctl tgt h l).map Prod.fst = l.map lab := by
  simp [cnotProg, Function.comp_def]

theorem map_fst_measProg (lab : α → L) (e : α → R) (l : List α) :
    (measProg lab e l).map Prod.fst = l.map lab := by
  simp [measProg, Function.comp_def]

variable [DecidableEq R] [DecidableEq L] (β : L → Bool) (ω : L → Bool)

theorem run_prepProg_v_of_notMem (lab : α → L) (e : α → R) (l : List α) (s : PSt R L) {r : R}
    (h : ∀ a ∈ l, e a ≠ r) : (run β (prepProg lab e l) 0 ω s).v r = s.v r :=
  run_v_of_notMem _ _ _ _ _ fun x hx hr => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hx
    exact h a ha (List.mem_singleton.1 hr).symm

/-- **Preparations in the `X` picture**: a qubit prepared in `|+⟩` takes its fresh bit, one
prepared in `|0⟩` the bit `0`. -/
theorem run_prepProg_v (lab : α → L) {e : α → R} (he : Function.Injective e) {l : List α}
    (hl : l.Nodup) (s : PSt R L) {a : α} (ha : a ∈ l) :
    (run β (prepProg lab e l) 0 ω s).v (e a) = if β (lab a) then ω (lab a) else 0 := by
  induction l generalizing s with
  | nil => simp at ha
  | cons a' l ih =>
    rw [List.nodup_cons] at hl
    rw [prepProg_cons, run_cons]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [run_prepProg_v_of_notMem _ _ _ _ _ _ fun b hb heq => hl.1 ((he heq : b = a) ▸ hb)]
      simp [step]
    · exact ih hl.2 _ ha

/-- The qubit written by a `CNOT` with basis `b` on `(a, c)`: the target `c` for basis `false`,
the control `a` for basis `true` (where the picture sees the reversed `CNOT`). -/
def cnotDst (b : Bool) (a c : R) : R := if b then a else c

/-- The qubit read by a `CNOT` with basis `b` on `(a, c)`. -/
def cnotSrc (b : Bool) (a c : R) : R := if b then c else a

theorem step_cnot_zero (b : Bool) (l : L) {a c : R} (h : a ≠ c) (w : Bool) (s : PSt R L) :
    step b l (.cnot a c h) 0 w s =
      ⟨Function.update s.v (cnotDst b a c) (s.v (cnotDst b a c) + s.v (cnotSrc b a c)), s.r⟩ := by
  cases b
  · refine PSt.ext (funext fun r => ?_) rfl
    simp only [step, Bool.false_eq_true, ↓reduceIte, cnotDst, cnotSrc, Function.update_apply]
    split_ifs with h1 h2 <;> simp_all
  · refine PSt.ext (funext fun r => ?_) rfl
    simp only [step, ↓reduceIte, cnotDst, cnotSrc, Function.update_apply]
    split_ifs with h1 h2 <;> simp_all

/-- **`CNOT`s in one picture**: when the basis of every `CNOT` is `b` and no qubit is both read
and written, each written qubit receives the sum of the bits read into it. -/
theorem toF_run_cnotProg (lab : α → L) (ctl tgt : α → R) (h : ∀ a, ctl a ≠ tgt a) (b : Bool)
    {l : List α} (hβ : ∀ a ∈ l, β (lab a) = b)
    (hl : ∀ a ∈ l, ∀ a' ∈ l, cnotSrc b (ctl a) (tgt a) ≠ cnotDst b (ctl a') (tgt a'))
    (s : PSt R L) (r : R) :
    toF (run β (cnotProg lab ctl tgt h l) 0 ω s).v r = toF s.v r +
      (l.map fun a => if cnotDst b (ctl a) (tgt a) = r then
        toF s.v (cnotSrc b (ctl a) (tgt a)) else 0).sum := by
  induction l generalizing s with
  | nil => simp [cnotProg]
  | cons a l ih =>
    rw [cnotProg_cons, run_cons, Pi.zero_apply, hβ a List.mem_cons_self, step_cnot_zero,
      ih (fun a' ha' => hβ a' (List.mem_cons_of_mem _ ha'))
        (fun x hx y hy => hl x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy))]
    have hmap : (l.map fun a' => if cnotDst b (ctl a') (tgt a') = r then
        toF (Function.update s.v (cnotDst b (ctl a) (tgt a))
          (s.v (cnotDst b (ctl a) (tgt a)) + s.v (cnotSrc b (ctl a) (tgt a))))
          (cnotSrc b (ctl a') (tgt a')) else 0) =
        l.map fun a' => if cnotDst b (ctl a') (tgt a') = r then
          toF s.v (cnotSrc b (ctl a') (tgt a')) else 0 := by
      refine List.map_congr_left fun a' ha' => ?_
      rw [toF_apply, toF_apply, Function.update_of_ne
        (hl a' (List.mem_cons_of_mem _ ha') a List.mem_cons_self)]
    rw [hmap, List.map_cons, List.sum_cons]
    simp only [toF_apply]
    by_cases h1 : cnotDst b (ctl a) (tgt a) = r
    · subst h1
      simp only [Function.update_self, ↓reduceIte, bf_add]
      ring
    · simp only [Function.update_of_ne (Ne.symm h1), h1, ↓reduceIte]
      ring

/-- **`Z` measurements in the `X` picture** record the `X` bit of the measured qubit. -/
theorem run_measProg_r_of_false (lab : α → L) (e : α → R) {l : List α}
    (hβ : ∀ a ∈ l, β (lab a) = false) (hl : (l.map lab).Nodup) (s : PSt R L) {a : α}
    (ha : a ∈ l) : (run β (measProg lab e l) 0 ω s).r (lab a) = s.v (e a) := by
  induction l generalizing s with
  | nil => simp at ha
  | cons a' l ih =>
    rw [List.map_cons, List.nodup_cons] at hl
    rw [measProg_cons, run_cons]
    have hs : (step (β (lab a')) (lab a') (Op.meas (e a')) ((0 : L → PF) (lab a'))
        (ω (lab a')) s).v = s.v := by
      rw [hβ a' List.mem_cons_self]
      simp [step]
    rcases List.mem_cons.1 ha with rfl | ha
    · rw [run_r_of_notMem _ _ _ _ _ (by rw [map_fst_measProg]; exact hl.1), hβ a List.mem_cons_self]
      simp [step]
    · rw [ih (fun a'' ha'' => hβ a'' (List.mem_cons_of_mem _ ha'')) hl.2 _ ha, hs]

end Frag

end BlockProg

end CSSTower

namespace FTQCLean.Tower.PivotBasis

variable {Q : Type} [Fintype Q] [DecidableEq Q] {V : LinearCode F2 Q} (D : PivotBasis V)

theorem fst_mem_piv {pr : Q × Q} (h : pr ∈ D.pairs) : pr.1 ∈ D.piv :=
  (mem_filter.1 h).2.1

theorem snd_notMem_piv {pr : Q × Q} (h : pr ∈ D.pairs) : pr.2 ∉ D.piv :=
  (mem_filter.1 h).2.2.1

theorem fst_ne_snd {pr : Q × Q} (h : pr ∈ D.pairs) : pr.1 ≠ pr.2 :=
  fun he => snd_notMem_piv D h (he ▸ fst_mem_piv D h)

/-- The input of the encoding network on the `X` part: the bits `t` on the pivots, `0` off them
(the pivots are prepared in `|+⟩`). -/
def pivIn (t : Q → F2) : Q → F2 := fun q => if q ∈ D.piv then t q else 0

/-- The input of the encoding network on the `Z` part: the bits `t` off the pivots, `0` on them
(the other qubits are prepared in `|0⟩`). -/
def offIn (t : Q → F2) : Q → F2 := fun q => if q ∈ D.piv then 0 else t q

/-- **Every word of the code is the output of the network on its pivot bits.** -/
theorem encX_pivIn_of_mem {y : Q → F2} (hy : y ∈ V) : D.encX (D.pivIn y) = y := by
  funext j
  by_cases hj : j ∈ D.piv
  · simp [encX, pivIn, hj]
  · rw [encX, D.sum_cond _ hj]
    simp only [pivIn, hj, ↓reduceIte, zero_add]
    have h := congrFun (D.eq_sum y hy) j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h
    rw [h]
    exact sum_congr rfl fun p hp => by simp [hp]

/-- **Every word of the dual code is the output of the network on its off-pivot bits.** On a
pivot `p` the output is `∑_{j ∉ P} (g_p)_j z_j`, which is `z_p` since `g_p ∈ V` is orthogonal to
`z` and equals `δ_p` on the pivots. -/
theorem encZ_offIn_of_mem_dual {z : Q → F2} (hz : z ∈ V.dual) :
    D.encZ (D.offIn z) = z := by
  funext p
  by_cases hp : p ∈ D.piv
  · have horth := LinearCode.mem_dual.1 hz _ (D.vec_mem p hp)
    simp only [encZ, offIn, hp, ↓reduceIte, zero_add, true_and]
    rw [dotProduct, ← sum_filter_add_sum_filter_not univ (· ∈ D.piv)] at horth
    have hpiv : ∑ j ∈ univ.filter (· ∈ D.piv), D.vec p j * z j = z p := by
      rw [sum_eq_single p]
      · simp [D.vec_piv p hp p hp]
      · intro j hj hjp
        simp [D.vec_piv p hp j (mem_filter.1 hj).2, hjp]
      · intro h
        exact absurd (mem_filter.2 ⟨mem_univ _, hp⟩) h
    rw [hpiv] at horth
    have hoff : ∑ j, (if j ∉ D.piv ∧ D.vec p j = 1 then (if j ∈ D.piv then 0 else z j) else 0) =
        ∑ j ∈ univ.filter (· ∉ D.piv), D.vec p j * z j := by
      rw [sum_filter]
      refine sum_congr rfl fun j _ => ?_
      by_cases hj : j ∈ D.piv
      · simp [hj]
      · rcases F2.eq_zero_or_eq_one (D.vec p j) with h | h <;> simp [hj, h]
    rw [hoff]
    have h2 : z p + z p = 0 := CharTwo.add_self_eq_zero _
    linear_combination horth - h2
  · simp only [encZ, offIn, hp, ↓reduceIte, false_and, sum_const_zero,
      add_zero]

theorem encX_pivIn_mem (t : Q → F2) : D.encX (D.pivIn t) ∈ V :=
  D.encX_mem fun j hj => by simp [pivIn, hj]

theorem encZ_offIn_mem (t : Q → F2) : D.encZ (D.offIn t) ∈ V.dual :=
  D.encZ_mem fun p hp => by simp [offIn, hp]

end FTQCLean.Tower.PivotBasis

namespace CSSTower

namespace BlockProg

open FTQCLean.Tower

/-! ### The encoding network of a pivot basis -/

section Enc

variable {R L Q : Type} [DecidableEq R] [DecidableEq L] [Fintype Q] [DecidableEq Q]
  {V : LinearCode F2 Q} (D : PivotBasis V)

/-- **The encoding network of the pivot basis `D` on the block `e`** (Gottesman
`arXiv:1310.2984v3`, Section 6, lines 441–449, the noiseless preparation of a CSS state): the
qubits of the block are prepared (with the labels `lp`; `|+⟩` on the pivots and `|0⟩` elsewhere
is the choice of bases `encBasis`), then the `CNOT`s from each pivot `p` to each non-pivot `j`
with `(g_p)_j = 1` act (with the labels `lc`). -/
noncomputable def encProg (e : Q ↪ R) (lp : Q → L) (lc : D.pairs → L) : List (L × Op R) :=
  prepProg lp e (univ : Finset Q).toList ++
    cnotProg lc (fun pr => e pr.val.1) (fun pr => e pr.val.2)
      (fun pr => e.injective.ne (PivotBasis.fst_ne_snd D pr.property))
      (univ : Finset D.pairs).toList

omit [DecidableEq R] [DecidableEq L] in
theorem map_fst_encProg (e : Q ↪ R) (lp : Q → L) (lc : D.pairs → L) :
    (encProg D e lp lc).map Prod.fst =
      (univ : Finset Q).toList.map lp ++ (univ : Finset D.pairs).toList.map lc := by
  rw [encProg, List.map_append, map_fst_prepProg, map_fst_cnotProg]

/-- The bases of the encoding network: `|+⟩` on the pivots, `|0⟩` elsewhere, and the `CNOT`s from
the pivots to the other qubits. -/
def EncBasis (β : L → Bool) (lp : Q → L) (lc : D.pairs → L) : Prop :=
  (∀ q, β (lp q) = decide (q ∈ D.piv)) ∧ ∀ pr, β (lc pr) = false

variable (β ω : L → Bool)

theorem sum_pairs_snd (e : Q ↪ R) (f : R → F2) (j : Q) :
    ((univ : Finset D.pairs).toList.map fun pr : D.pairs =>
        if e pr.val.2 = e j then f (e pr.val.1) else 0).sum =
      ∑ p, if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then f (e p) else 0 := by
  rw [sum_map_toList, ← CSSBell.sum_blockPairs_snd D e f j, CSSBell.blockPairs, sum_map,
    ← sum_coe_sort D.pairs]
  rfl

theorem sum_pairs_fst (e : Q ↪ R) (f : R → F2) (p : Q) :
    ((univ : Finset D.pairs).toList.map fun pr : D.pairs =>
        if e pr.val.1 = e p then f (e pr.val.2) else 0).sum =
      ∑ j, if p ∈ D.piv ∧ j ∉ D.piv ∧ D.vec p j = 1 then f (e j) else 0 := by
  rw [sum_map_toList, ← CSSBell.sum_blockPairs_fst D e f p, CSSBell.blockPairs, sum_map,
    ← sum_coe_sort D.pairs]
  rfl

/-- **The encoding network in the `X` picture**: on the block it writes `D.encX` of the pivot
bits of the tape, a word of `V`. -/
theorem toF_run_encProg_x {e : Q ↪ R} {lp : Q → L} {lc : D.pairs → L}
    (hb : EncBasis D β lp lc) (s : PSt R L) (j : Q) :
    toF (run β (encProg D e lp lc) 0 ω s).v (e j) =
      D.encX (D.pivIn fun q => F2.ofBool (ω (lp q))) j := by
  set s₁ := run β (prepProg lp e (univ : Finset Q).toList) 0 ω s with hs₁
  have hs : ∀ q, toF s₁.v (e q) = D.pivIn (fun q => F2.ofBool (ω (lp q))) q := by
    intro q
    rw [toF_apply, hs₁, run_prepProg_v _ _ _ e.injective (nodup_toList _) _
      (mem_toList.2 (mem_univ q)), hb.1 q, PivotBasis.pivIn]
    by_cases hq : q ∈ D.piv <;> simp [hq]
  rw [encProg, run_append, ← hs₁, toF_run_cnotProg β ω lc (fun pr : D.pairs => e pr.val.1)
    (fun pr => e pr.val.2) _ false
    (fun pr _ => hb.2 pr) (fun pr _ pr' _ he => PivotBasis.snd_notMem_piv D pr'.property
      ((e.injective (by simpa [cnotSrc, cnotDst] using he) : pr.val.1 = pr'.val.2) ▸
        PivotBasis.fst_mem_piv D pr.property))]
  simp only [cnotDst, cnotSrc, Bool.false_eq_true, ↓reduceIte]
  rw [sum_pairs_snd D e (toF s₁.v) j, hs, PivotBasis.encX]
  simp only [hs]

/-- **The encoding network in the `Z` picture** (bases `!β`): on the block it writes `D.encZ` of
the off-pivot bits of the tape, a word of `V^⊥`. -/
theorem toF_run_encProg_z {e : Q ↪ R} {lp : Q → L} {lc : D.pairs → L}
    (hb : EncBasis D β lp lc) (s : PSt R L) (p : Q) :
    toF (run (fun l => !β l) (encProg D e lp lc) 0 ω s).v (e p) =
      D.encZ (D.offIn fun q => F2.ofBool (ω (lp q))) p := by
  set s₁ := run (fun l => !β l) (prepProg lp e (univ : Finset Q).toList) 0 ω s with hs₁
  have hs : ∀ q, toF s₁.v (e q) = D.offIn (fun q => F2.ofBool (ω (lp q))) q := by
    intro q
    rw [toF_apply, hs₁, run_prepProg_v _ _ _ e.injective (nodup_toList _) _
      (mem_toList.2 (mem_univ q)), hb.1 q, PivotBasis.offIn]
    by_cases hq : q ∈ D.piv <;> simp [hq]
  rw [encProg, run_append, ← hs₁, toF_run_cnotProg (fun l => !β l) ω lc
    (fun pr : D.pairs => e pr.val.1) (fun pr => e pr.val.2) _ true
    (fun pr _ => by rw [hb.2 pr]; rfl) (fun pr _ pr' _ he => PivotBasis.snd_notMem_piv D pr.property
      ((e.injective (by simpa [cnotSrc, cnotDst] using he) : pr.val.2 = pr'.val.1) ▸
        PivotBasis.fst_mem_piv D pr'.property))]
  simp only [cnotDst, cnotSrc, ↓reduceIte]
  rw [sum_pairs_fst D e (toF s₁.v) p, hs, PivotBasis.encZ]
  simp only [hs]

end Enc

/-! ### Preparation before use -/

section PrepFirst

variable {R L α : Type}

/-- The qubits prepared by a program. -/
def prepped (P : List (L × Op R)) : Set R :=
  {q | ∃ l, (l, Op.prep q) ∈ P}

theorem prepFirst_mono {S S' : Set R} (h : S ⊆ S') {P : List (L × Op R)} (hP : PrepFirst S P) :
    PrepFirst S' P := by
  induction P generalizing S S' with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => exact ih (Set.insert_subset_insert h) hP
    | cnot a b _ => exact ⟨h hP.1, h hP.2.1, ih h hP.2.2⟩
    | meas q => exact ⟨h hP.1, ih h hP.2⟩
    | wait q => exact ih h hP

theorem mem_prepped_cons {P : List (L × Op R)} {x : L × Op R} {q : R}
    (h : q ∈ prepped (x :: P)) : x.2 = Op.prep q ∨ q ∈ prepped P := by
  obtain ⟨l', hl'⟩ := h
  rcases List.mem_cons.1 hl' with he | he
  · exact Or.inl (by rw [← he])
  · exact Or.inr ⟨l', he⟩

/-- **`PrepFirst` of a concatenation**: the second part may use the qubits prepared by the
first. -/
theorem prepFirst_append {S : Set R} {P P' : List (L × Op R)} (hP : PrepFirst S P)
    (hP' : PrepFirst (S ∪ prepped P) P') : PrepFirst S (P ++ P') := by
  induction P generalizing S with
  | nil => exact prepFirst_mono (by simp [prepped]) hP'
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    have hsub : ∀ T : Set R, S ⊆ T → (∀ q, op = Op.prep q → q ∈ T) →
        S ∪ prepped ((l, op) :: P) ⊆ T ∪ prepped P := by
      intro T hST hT r hr
      rcases hr with hr | hr
      · exact Or.inl (hST hr)
      · rcases mem_prepped_cons hr with he | he
        · exact Or.inl (hT r he)
        · exact Or.inr he
    cases op with
    | prep q =>
      exact ih hP (prepFirst_mono (hsub _ (Set.subset_insert _ _) fun r he => by
        cases he; exact Set.mem_insert _ _) hP')
    | cnot a b _ =>
      exact ⟨hP.1, hP.2.1, ih hP.2.2 (prepFirst_mono (hsub _ le_rfl fun r he => by cases he) hP')⟩
    | meas q => exact ⟨hP.1, ih hP.2 (prepFirst_mono (hsub _ le_rfl fun r he => by cases he) hP')⟩
    | wait q => exact ih hP (prepFirst_mono (hsub _ le_rfl fun r he => by cases he) hP')

theorem prepFirst_prepProg (S : Set R) (lab : α → L) (e : α → R) (l : List α) :
    PrepFirst S (prepProg lab e l) := by
  induction l generalizing S with
  | nil => trivial
  | cons a l ih => exact ih _

theorem mem_prepped_prepProg (lab : α → L) (e : α → R) {l : List α} {a : α} (ha : a ∈ l) :
    e a ∈ prepped (prepProg lab e l) :=
  ⟨lab a, List.mem_map.2 ⟨a, ha, rfl⟩⟩

theorem prepFirst_cnotProg {S : Set R} (lab : α → L) (ctl tgt : α → R)
    (h : ∀ a, ctl a ≠ tgt a) {l : List α} (hS : ∀ a ∈ l, ctl a ∈ S ∧ tgt a ∈ S) :
    PrepFirst S (cnotProg lab ctl tgt h l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact ⟨(hS a List.mem_cons_self).1, (hS a List.mem_cons_self).2,
      ih fun a' ha' => hS a' (List.mem_cons_of_mem _ ha')⟩

theorem prepFirst_measProg {S : Set R} (lab : α → L) (e : α → R) {l : List α}
    (hS : ∀ a ∈ l, e a ∈ S) : PrepFirst S (measProg lab e l) := by
  induction l with
  | nil => trivial
  | cons a l ih =>
    exact ⟨hS a List.mem_cons_self, ih fun a' ha' => hS a' (List.mem_cons_of_mem _ ha')⟩

/-- **The encoding network prepares before it acts**, from any set of prepared qubits. -/
theorem prepFirst_encProg {Q : Type} [Fintype Q] [DecidableEq Q] {V : LinearCode F2 Q}
    (D : PivotBasis V) (S : Set R) (e : Q ↪ R) (lp : Q → L) (lc : D.pairs → L) :
    PrepFirst S (encProg D e lp lc) :=
  prepFirst_append (prepFirst_prepProg S lp e _) (prepFirst_cnotProg _ _ _ _ fun _ _ =>
    ⟨Or.inr (mem_prepped_prepProg _ _ (mem_toList.2 (mem_univ _))),
      Or.inr (mem_prepped_prepProg _ _ (mem_toList.2 (mem_univ _)))⟩)

end PrepFirst

end BlockProg

end CSSTower
