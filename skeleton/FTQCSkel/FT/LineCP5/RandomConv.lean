/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CSSLine
import FTQCLean.FT.Tower.CoherentCliffordLiftKit

/-!
# Binary symplectic paths through the SWAP conversion of a CSS circuit

Gottesman, Section 15.2.2 (p. 284): on a single line the `CNOT`s of a circuit `D` are routed by
SWAP gates (`CSSLine.conv`), and a fault of a SWAP location is charged to its parents
(`CSSLine.parents`): the location of `D` whose block it belongs to and a location of `D` next
to its occupant. For Lemma 15.7 in Gram form (Section 15.8.3) a spacetime stabilizer of `D`
avoiding the parents of a fault path must be lifted to a spacetime stabilizer of the converted
circuit avoiding the fault path. In binary symplectic form (`QCoh.SPath`) the lift is the path
itself, carried along by the SWAP gates: on the two sites of a faulty SWAP location the path of
`D` is trivial, on the moved qubit because the `CNOT` is avoided, on the occupant because the
location charged with it is avoided, or else (an occupant that is next prepared, without a
charged location) by hypothesis.

## Main definitions

* `QCoh.SPathZ`: a binary symplectic path that, in addition, is trivial before every location
  `y` on a set `Z y` of further qubits.
* `CSSLine.noAtt`: the occupants of the walk of a `CNOT` with no charged location.
* `QCoh.swapBits`: the bits of two qubits exchanged, the action of a SWAP gate on a frame.

## Main statements

* `QCoh.SPathZ.spath`, `QCoh.spathZ_of_frame`, `QCoh.spathZ_append`, `QCoh.SPathZ.mono`: the
  calculus of these paths.
* `QCoh.cxz_cxz_cxz`, `QCoh.swapBits_cxz_swapBits`: three `CNOT`s make a SWAP, and a SWAP
  moves the target of a `CNOT`, on binary frames.
* `CSSLine.spath_routed`: a routed `CNOT` acts on the frame as the `CNOT`.
* `CSSLine.spathZ_adj`: a path is trivial on a qubit next to an avoided location acting on it.
* `CSSLine.spath_conv` (**the lift through the SWAP conversion**).

## Proof

The lift is built block by block on the raw labels of the converted program
(`CSSLine.spath_rawProg`) and then read on its subtype of labels (`CSSLine.spath_pmap`). Inside a
routed block the frame of the converted circuit is the frame of `D` with the content of the target
moved along the walk. A block whose location of `D` is not avoided has no avoided location. In the
block of an avoided `CNOT` the bits are trivial on the control and the target; on an occupant of
an avoided SWAP location they are trivial by hypothesis, or because the location charged with it
is avoided and nothing acts on the occupant in between (`CSSLine.spathZ_adj`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.1, Section 15.2.2 (p. 284), Section 16.3, Section 15.8.3 (Lemma 15.7).
-/

open Finset

namespace QCoh

open CSSTower HTower STower

section PathZ

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **A binary symplectic path with further trivial qubits**: a path along a program avoiding
the locations of `A` (`QCoh.SPath`) whose bits vanish, before every location `y`, on the qubits
of `Z y`. -/
def SPathZ (β h p : L → Bool) (A : Finset L) (Z : L × Op Q → Finset Q) :
    List (L × Op Q) → (Q → F2) × (Q → F2) → (Q → F2) × (Q → F2) → (L → Bool) → Prop
  | [], w, w', _ => w' = w
  | y :: P, w, w', F => (∀ q ∈ Z y, w.1 q = 0 ∧ w.2 q = 0) ∧
    if y.1 ∈ A then F y.1 = false ∧ (∀ q ∈ opSupp y.2, w.1 q = 0 ∧ w.2 q = 0) ∧
      SPathZ β h p A Z P w w' F
    else ∃ w₁, SStep (β y.1) (h y.1) (p y.1) y.2 w w₁ (F y.1) ∧ SPathZ β h p A Z P w₁ w' F

/-- A path with further trivial qubits is a path. -/
theorem SPathZ.spath {β h p : L → Bool} {A : Finset L} {Z : L × Op Q → Finset Q} :
    ∀ {P : List (L × Op Q)} {w w' : (Q → F2) × (Q → F2)} {F : L → Bool},
      SPathZ β h p A Z P w w' F → SPath β h p A P w w' F
  | [], _, _, _, h1 => h1
  | y :: P, w, w', F, h1 => by
    unfold SPathZ at h1
    unfold SPath
    by_cases hy : y.1 ∈ A
    · simp only [hy, ↓reduceIte] at h1 ⊢
      exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.spath⟩
    · simp only [hy, ↓reduceIte] at h1 ⊢
      obtain ⟨-, w₁, hs, hP⟩ := h1
      exact ⟨w₁, hs, hP.spath⟩

/-- The further trivial qubits can be reduced. -/
theorem SPathZ.mono {β h p : L → Bool} {A : Finset L} {Z Z' : L × Op Q → Finset Q}
    (hZ : ∀ y, Z' y ⊆ Z y) :
    ∀ {P : List (L × Op Q)} {w w' : (Q → F2) × (Q → F2)} {F : L → Bool},
      SPathZ β h p A Z P w w' F → SPathZ β h p A Z' P w w' F
  | [], _, _, _, h1 => h1
  | y :: P, w, w', F, h1 => by
    unfold SPathZ at h1 ⊢
    refine ⟨fun q hq => h1.1 q (hZ y hq), ?_⟩
    by_cases hy : y.1 ∈ A
    · simp only [hy, ↓reduceIte] at h1 ⊢
      exact ⟨h1.2.1, h1.2.2.1, h1.2.2.2.mono hZ⟩
    · simp only [hy, ↓reduceIte] at h1 ⊢
      obtain ⟨-, w₁, hs, hP⟩ := h1
      exact ⟨w₁, hs, hP.mono hZ⟩

/-- **Paths with further trivial qubits compose** along concatenated programs. -/
theorem spathZ_append (β h p : L → Bool) (A : Finset L) (Z : L × Op Q → Finset Q)
    (F : L → Bool) :
    ∀ (P P' : List (L × Op Q)) (w w' w'' : (Q → F2) × (Q → F2)),
      SPathZ β h p A Z P w w' F → SPathZ β h p A Z P' w' w'' F →
        SPathZ β h p A Z (P ++ P') w w'' F
  | [], P', w, w', w'', h1, h2 => by
    change w' = w at h1
    subst h1
    exact h2
  | y :: P, P', w, w', w'', h1, h2 => by
    rw [List.cons_append]
    unfold SPathZ at h1 ⊢
    refine ⟨h1.1, ?_⟩
    by_cases hy : y.1 ∈ A
    · simp only [hy, ↓reduceIte] at h1 ⊢
      exact ⟨h1.2.1, h1.2.2.1, spathZ_append β h p A Z F P P' w w' w'' h1.2.2.2 h2⟩
    · simp only [hy, ↓reduceIte] at h1 ⊢
      obtain ⟨-, w₁, hs, hP⟩ := h1
      exact ⟨w₁, hs, spathZ_append β h p A Z F P P' w₁ w' w'' hP h2⟩

/-- **A path is trivial on the qubits it does not touch, if it starts so**: a path along a
program whose further qubits are trivial at the start and are not acted on by the program is a
path with these further trivial qubits. -/
theorem spathZ_of_frame (β h p : L → Bool) (A : Finset L) (Z : L × Op Q → Finset Q)
    (F : L → Bool) (P : List (L × Op Q)) (w w' : (Q → F2) × (Q → F2))
    (hP : SPath β h p A P w w' F)
    (hZ : ∀ y ∈ P, ∀ q ∈ Z y, (w.1 q = 0 ∧ w.2 q = 0) ∧ ∀ z ∈ P, q ∉ opSupp z.2) :
    SPathZ β h p A Z P w w' F := by
  induction P generalizing w with
  | nil => exact hP
  | cons y P ih =>
    have hZ' : ∀ z ∈ P, ∀ q ∈ Z z, (w.1 q = 0 ∧ w.2 q = 0) ∧ ∀ z' ∈ P, q ∉ opSupp z'.2 :=
      fun z hz q hq => ⟨(hZ z (List.mem_cons_of_mem _ hz) q hq).1,
        fun z' hz' => (hZ z (List.mem_cons_of_mem _ hz) q hq).2 z' (List.mem_cons_of_mem _ hz')⟩
    unfold SPath at hP
    unfold SPathZ
    refine ⟨fun q hq => (hZ y List.mem_cons_self q hq).1, ?_⟩
    by_cases hy : y.1 ∈ A
    · simp only [hy, ↓reduceIte] at hP ⊢
      exact ⟨hP.1, hP.2.1, ih w hP.2.2 hZ'⟩
    · simp only [hy, ↓reduceIte] at hP ⊢
      obtain ⟨w₁, hs, hP⟩ := hP
      refine ⟨w₁, hs, ih w₁ hP fun z hz q hq => ?_⟩
      obtain ⟨h0, hn⟩ := hZ z (List.mem_cons_of_mem _ hz) q hq
      obtain ⟨e1, e2⟩ := sstep_frame hs q (hn y List.mem_cons_self)
      exact ⟨⟨e1.trans h0.1, e2.trans h0.2⟩, (hZ' z hz q hq).2⟩

end PathZ

/-! ### SWAP gates on binary frames -/

section Swap

variable {Q : Type} [DecidableEq Q]

/-- **The bits of two qubits exchanged**: the frame `w` read through the transposition of `p`
and `q`. -/
def swapBits (p q : Q) (w : (Q → F2) × (Q → F2)) : (Q → F2) × (Q → F2) :=
  (fun z => w.1 (Equiv.swap p q z), fun z => w.2 (Equiv.swap p q z))

/-- **Three `CNOT`s make a SWAP** on binary frames. -/
theorem cxz_cxz_cxz {p q : Q} (h : p ≠ q) (w : (Q → F2) × (Q → F2)) :
    cxz p q (cxz q p (cxz p q w)) = swapBits p q w := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [cxz, swapBits, Function.update_apply, Equiv.swap_apply_def] <;>
    split_ifs <;> subst_vars <;> grind

/-- **Conjugating a `CNOT` by a SWAP moves its target** on binary frames. -/
theorem swapBits_cxz_swapBits {a p q : Q} (hap : a ≠ p) (haq : a ≠ q) (hpq : p ≠ q)
    (w : (Q → F2) × (Q → F2)) : swapBits p q (cxz a q (swapBits p q w)) = cxz a p w := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [cxz, swapBits, Function.update_apply, Equiv.swap_apply_def] <;>
    split_ifs <;> subst_vars <;> grind

/-- **Conjugating a `CNOT` by a SWAP moves its control** on binary frames. -/
theorem swapBits_cxz_swapBits' {a p q : Q} (hap : a ≠ p) (haq : a ≠ q) (hpq : p ≠ q)
    (w : (Q → F2) × (Q → F2)) : swapBits p q (cxz q a (swapBits p q w)) = cxz p a w := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [cxz, swapBits, Function.update_apply, Equiv.swap_apply_def] <;>
    split_ifs <;> subst_vars <;> grind

/-- A SWAP of two qubits with trivial bits changes nothing. -/
theorem swapBits_of_zero {p q : Q} {w : (Q → F2) × (Q → F2)} (hp : w.1 p = 0 ∧ w.2 p = 0)
    (hq : w.1 q = 0 ∧ w.2 q = 0) : swapBits p q w = w := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [swapBits, Equiv.swap_apply_def] <;> split_ifs <;> subst_vars <;> grind

/-- A `CNOT` on two qubits with trivial bits changes nothing. -/
theorem cxz_of_zero {c t : Q} {w : (Q → F2) × (Q → F2)} (hc : w.1 c = 0 ∧ w.2 c = 0)
    (ht : w.1 t = 0 ∧ w.2 t = 0) : cxz c t w = w := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp only [cxz, Function.update_apply] <;> split_ifs <;> subst_vars <;> grind

end Swap

end QCoh

namespace CSSLine

open QCoh
open CSSTower hiding Input Inv Site TrRel ValidBlock ValidEC ValidGad bell_tower blockProg

section Conv

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The occupants without a charged location**: for a `CNOT` at `y`, the qubits of its walk
with no location of the program charged with their error (`CSSLine.att` is empty); they are
erased (next prepared, or never used again) when the attribution condition holds. -/
noncomputable def noAtt (path : Q → Q → List Q) (P : List (L × Op Q)) (ok : L → L → Prop)
    (y : L × Op Q) : Finset Q :=
  match y.2 with
  | .cnot a b _ => (path a b).toFinset.filter fun w => att P ok y.1 w = ∅
  | _ => ∅

/-- **The charged occupants inside `A`**: for a `CNOT` at `y`, the qubits of its walk all of
whose charged locations lie in `A`. -/
noncomputable def attZ (path : Q → Q → List Q) (P : List (L × Op Q)) (ok : L → L → Prop)
    (A : Finset L) (y : L × Op Q) : Finset Q :=
  match y.2 with
  | .cnot a b _ => (path a b).toFinset.filter fun w => att P ok y.1 w ⊆ A
  | _ => ∅

/-- **The flips of the converted circuit**: those of `F` at the main locations, none at the
locations of the SWAP gates. -/
def convFlips (F : L → Bool) (y : RL L Q) : Bool :=
  if y.2.isSome then false else F y.1

omit [DecidableEq Q] [DecidableEq L] in
/-- The flips of the converted circuit vanish on a block whose location of `D` has no flip. -/
theorem convFlips_eq_false {F : L → Bool} {l : L} (hF : F l = false)
    {B : List (Op Q × Option Q)} {n : ℕ} {y : RL L Q × Op Q} (hy : y ∈ labB l B n) :
    convFlips F y.1 = false := by
  unfold convFlips
  split_ifs
  · rfl
  · rw [(mem_labB hy).1, hF]

omit [DecidableEq L] in
/-- The qubits of a location, as a finite set and as a list. -/
private theorem mem_opSupp_iff_mem_supp (op : Op Q) (q : Q) : q ∈ opSupp op ↔ q ∈ op.supp := by
  cases op <;> simp [opSupp, Op.supp]

/-- **Paths split** along concatenated programs. -/
private theorem spath_split (β h p : L → Bool) (A : Finset L) (F : L → Bool) :
    ∀ (P P' : List (L × Op Q)) (w w'' : (Q → F2) × (Q → F2)), SPath β h p A (P ++ P') w w'' F →
      ∃ w', SPath β h p A P w w' F ∧ SPath β h p A P' w' w'' F
  | [], _, w, _, hP => ⟨w, rfl, hP⟩
  | y :: P, P', w, w'', hP => by
    rw [List.cons_append] at hP
    unfold SPath at hP
    by_cases hy : y.1 ∈ A
    · simp only [hy, ↓reduceIte] at hP
      obtain ⟨w', h1, h2⟩ := spath_split β h p A F P P' w w'' hP.2.2
      refine ⟨w', ?_, h2⟩
      unfold SPath
      simp only [hy, ↓reduceIte]
      exact ⟨hP.1, hP.2.1, h1⟩
    · simp only [hy, ↓reduceIte] at hP
      obtain ⟨w₁, hs, hP⟩ := hP
      obtain ⟨w', h1, h2⟩ := spath_split β h p A F P P' w₁ w'' hP
      refine ⟨w', ?_, h2⟩
      unfold SPath
      simp only [hy, ↓reduceIte]
      exact ⟨w₁, hs, h1⟩

/-! ### A routed block carries the frame by SWAP gates -/

omit [DecidableEq L] in
/-- Every location of a SWAP gate moving `q` has the occupant `q`. -/
theorem occ_of_mem_labB_swap {l : L} {p q : Q} (h : p ≠ q) {n : ℕ} {y : RL L Q × Op Q}
    (hy : y ∈ labB l ((swapOps p q).map fun o => (o, some q)) n) :
    ∃ m, y.1.2 = some (m, q) := by
  rw [labB_swap l h n] at hy
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
  rcases hy with rfl | rfl | rfl <;> exact ⟨_, rfl⟩

/-- **A SWAP gate exchanges the bits of its two qubits**, if those of its locations that are
avoided find trivial bits on both qubits. -/
theorem spath_swap (β : L → Bool) (S : Finset (RL L Q)) (G : RL L Q → Bool) (l : L) {p q : Q}
    (hpq : p ≠ q) (n : ℕ) (w : (Q → F2) × (Q → F2))
    (hG : ∀ y ∈ labB l ((swapOps p q).map fun o => (o, some q)) n, G y.1 = false)
    (hS : ∀ y ∈ labB l ((swapOps p q).map fun o => (o, some q)) n, y.1 ∈ S →
      (w.1 p = 0 ∧ w.2 p = 0) ∧ (w.1 q = 0 ∧ w.2 q = 0)) :
    SPath (bas β false) (fun _ => false) (fun _ => false) S
      (labB l ((swapOps p q).map fun o => (o, some q)) n) w (swapBits p q w) G := by
  by_cases hz : (w.1 p = 0 ∧ w.2 p = 0) ∧ (w.1 q = 0 ∧ w.2 q = 0)
  · rw [swapBits_of_zero hz.1 hz.2]
    refine spath_of_zero _ _ _ _ _ _ w (fun y hy => ?_) hG
    rw [labB_swap l hpq n] at hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl | rfl <;> intro x hx <;>
      simp only [opSupp, mem_insert, mem_singleton] at hx <;> rcases hx with rfl | rfl <;> tauto
  · have hS' : ∀ y ∈ labB l ((swapOps p q).map fun o => (o, some q)) n, y.1 ∉ S :=
      fun y hy hyS => hz (hS y hy hyS)
    rw [labB_swap l hpq n] at hG hS' ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hG hS'
    simp only [SPath, hS'.1, hS'.2.1, hS'.2.2, ↓reduceIte, bas_some]
    exact ⟨_, ⟨hG.1, rfl⟩, _, ⟨hG.2.1, rfl⟩, _, ⟨hG.2.2, rfl⟩, (cxz_cxz_cxz hpq w).symm⟩

/-- **A routed `CNOT` acts on the frame as the `CNOT`**, if its avoided locations find trivial
bits on the control, on the target and on their occupant. -/
theorem spath_routed (β : L → Bool) (S : Finset (RL L Q)) (G : RL L Q → Bool) (l : L) {a : Q} :
    ∀ (qs : List Q) (p : Q) (n : ℕ) (w : (Q → F2) × (Q → F2)), (a :: p :: qs).Nodup →
      (∀ y ∈ labB l (routed a p qs) n, G y.1 = false) →
      (∀ y ∈ labB l (routed a p qs) n, y.1 ∈ S → (w.1 a = 0 ∧ w.2 a = 0) ∧
        (w.1 p = 0 ∧ w.2 p = 0) ∧ ∀ m r, y.1.2 = some (m, r) → w.1 r = 0 ∧ w.2 r = 0) →
      SPath (bas β false) (fun _ => false) (fun _ => false) S (labB l (routed a p qs) n) w
        (if β l then cxz p a w else cxz a p w) G
  | [], p, n, w, hnd, hG, hS => by
    have hap : a ≠ p := fun h => by simp [h] at hnd
    simp only [routed, mainOp_of_ne hap, labB_cons, labB_nil, Option.map_none,
      List.mem_singleton, forall_eq] at hG hS ⊢
    unfold SPath
    by_cases hy : ((l, none) : RL L Q) ∈ S
    · obtain ⟨ha, hp, -⟩ := hS hy
      simp only [hy, ↓reduceIte]
      refine ⟨hG, fun x hx => ?_, ?_⟩
      · simp only [opSupp, mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      · change _ = w
        rw [cxz_of_zero hp ha, cxz_of_zero ha hp, ite_self]
    · simp only [hy, ↓reduceIte]
      exact ⟨_, ⟨hG, rfl⟩, rfl⟩
  | q :: qs, p, n, w, hnd, hG, hS => by
    have hnd' : (a :: q :: qs).Nodup := hnd.sublist (.cons_cons a (.cons p (.refl _)))
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    obtain ⟨⟨hap, haq, -⟩, ⟨hpq, hpqs⟩, hqqs, -⟩ := hnd
    rw [routed, labB_append, labB_append] at hG hS ⊢
    set w₁ := swapBits p q w with hw₁
    have e1a : w₁.1 a = w.1 a ∧ w₁.2 a = w.2 a := by
      simp [hw₁, swapBits, Equiv.swap_apply_of_ne_of_ne hap haq]
    have e1p : w₁.1 p = w.1 q ∧ w₁.2 p = w.2 q := by simp [hw₁, swapBits]
    have e1q : w₁.1 q = w.1 p ∧ w₁.2 q = w.2 p := by simp [hw₁, swapBits]
    have h1 := spath_swap β S G l hpq n w
      (fun y hy => hG y (List.mem_append_left _ (List.mem_append_left _ hy)))
      fun y hy hyS => by
        obtain ⟨-, hp, hr⟩ := hS y (List.mem_append_left _ (List.mem_append_left _ hy)) hyS
        obtain ⟨m, hm⟩ := occ_of_mem_labB_swap hpq hy
        exact ⟨hp, hr m q hm⟩
    have h2 := spath_routed β S G l qs q _ w₁ hnd'
      (fun y hy => hG y (List.mem_append_left _ (List.mem_append_right _ hy)))
      fun y hy hyS => by
        obtain ⟨ha, hp, hr⟩ := hS y (List.mem_append_left _ (List.mem_append_right _ hy)) hyS
        refine ⟨e1a.1 ▸ e1a.2 ▸ ha, e1q.1 ▸ e1q.2 ▸ hp, fun m r hm => ?_⟩
        have hrq : r ∈ qs := by
          have := (mem_labB hy).2.1
          rw [hm] at this
          exact occ_mem_routed this
        have hrp : r ≠ p := fun h => hpqs (h ▸ hrq)
        have hrq' : r ≠ q := fun h => hqqs (h ▸ hrq)
        simp only [hw₁, swapBits, Equiv.swap_apply_of_ne_of_ne hrp hrq']
        exact hr m r hm
    set w₂ := if β l then cxz q a w₁ else cxz a q w₁ with hw₂
    have h3 := spath_swap β S G l hpq _ w₂ (fun y hy => hG y (List.mem_append_right _ hy))
      fun y hy hyS => by
        obtain ⟨ha, hp, hr⟩ := hS y (List.mem_append_right _ hy) hyS
        obtain ⟨m, hm⟩ := occ_of_mem_labB_swap hpq hy
        have ha₁ : w₁.1 a = 0 ∧ w₁.2 a = 0 := e1a.1 ▸ e1a.2 ▸ ha
        have hq₁ : w₁.1 q = 0 ∧ w₁.2 q = 0 := e1q.1 ▸ e1q.2 ▸ hp
        rw [hw₂, cxz_of_zero hq₁ ha₁, cxz_of_zero ha₁ hq₁, ite_self]
        exact ⟨e1p.1 ▸ e1p.2 ▸ hr m q hm, hq₁⟩
    have e : swapBits p q w₂ = if β l then cxz p a w else cxz a p w := by
      rw [hw₂, hw₁]
      cases β l
      · exact swapBits_cxz_swapBits hap haq hpq w
      · exact swapBits_cxz_swapBits' hap haq hpq w
    rw [← e]
    exact spath_append _ _ _ _ _ _ _ _ _ _ (spath_append _ _ _ _ _ _ _ _ _ _ h1 h2) h3

/-! ### The converted program -/

/-- **The block of an avoided location of `D` passes trivial bits unchanged**, when they are
also trivial on the occupants of its avoided SWAP locations. -/
theorem spath_block_mem (β : L → Bool) (path : Q → Q → List Q) (S : Finset (RL L Q))
    (F : L → Bool) {x : L × Op Q} (hnd : ∀ a b h, x.2 = .cnot a b h → (a :: b :: path a b).Nodup)
    {w : (Q → F2) × (Q → F2)} (hF : F x.1 = false) (hz : ZeroOn w x.2)
    (hS : ∀ y ∈ labB x.1 (blockOf path x.2) 0, y.1 ∈ S → ∀ m r, y.1.2 = some (m, r) →
      w.1 r = 0 ∧ w.2 r = 0) :
    SPath (bas β false) (fun _ => false) (fun _ => false) S (labB x.1 (blockOf path x.2) 0) w w
      (convFlips F) := by
  obtain ⟨l, op⟩ := x
  have hG : ∀ y ∈ labB l (blockOf path op) 0, convFlips F y.1 = false :=
    fun y hy => convFlips_eq_false hF hy
  cases op with
  | cnot a b hab =>
    have ha := hz a (by simp [opSupp])
    have hb := hz b (by simp [opSupp])
    have h := spath_routed β S (convFlips F) l (path a b) b 0 w (hnd a b hab rfl) hG
      fun y hy hyS => ⟨ha, hb, hS y hy hyS⟩
    rwa [cxz_of_zero hb ha, cxz_of_zero ha hb, ite_self] at h
  | prep _ | meas _ | wait _ =>
    exact spath_of_zero _ _ _ _ _ _ w (fun y hy => by simp_all [blockOf]) hG

/-- **The block of a location of `D` that is not avoided acts as the location**, when none of
its locations is avoided. -/
theorem spath_block_notMem (β : L → Bool) (path : Q → Q → List Q) (S : Finset (RL L Q))
    (F : L → Bool) {x : L × Op Q} (hnd : ∀ a b h, x.2 = .cnot a b h → (a :: b :: path a b).Nodup)
    {w w₁ : (Q → F2) × (Q → F2)} (hs : SStep (β x.1) false false x.2 w w₁ (F x.1))
    (hS : ∀ y ∈ labB x.1 (blockOf path x.2) 0, y.1 ∉ S) :
    SPath (bas β false) (fun _ => false) (fun _ => false) S (labB x.1 (blockOf path x.2) 0) w w₁
      (convFlips F) := by
  obtain ⟨l, op⟩ := x
  cases op with
  | cnot a b hab =>
    obtain ⟨hF, rfl⟩ := hs
    exact spath_routed β S (convFlips F) l (path a b) b 0 w (hnd a b hab rfl)
      (fun y hy => convFlips_eq_false hF hy) fun y hy hyS => absurd hyS (hS y hy)
  | prep _ | meas _ | wait _ =>
    have h := hS _ List.mem_cons_self
    simp only [blockOf, labB_cons, labB_nil, Option.map_none] at h ⊢
    simp only [SPath, h, ↓reduceIte]
    exact ⟨w₁, hs, rfl⟩

/-- **The lift through the raw converted program**: a path of a program avoiding `A`, trivial
before every location on the occupants of its avoided SWAP locations, is a path of the converted
program avoiding `S`, when every avoided location of the converted program belongs to the block
of a location of `A`. -/
theorem spath_rawProg (β : L → Bool) (path : Q → Q → List Q) (A : Finset L)
    (Z : L × Op Q → Finset Q) (S : Finset (RL L Q)) (F : L → Bool) :
    ∀ (P : List (L × Op Q)) (w w' : (Q → F2) × (Q → F2)), PathOK path P →
      (∀ x ∈ P, ∀ y ∈ labB x.1 (blockOf path x.2) 0, y.1 ∈ S → x.1 ∈ A) →
      (∀ x ∈ P, ∀ y ∈ labB x.1 (blockOf path x.2) 0, y.1 ∈ S → ∀ m r, y.1.2 = some (m, r) →
        r ∈ Z x) →
      SPathZ β (fun _ => false) (fun _ => false) A Z P w w' F →
      SPath (bas β false) (fun _ => false) (fun _ => false) S (rawProg path P) w w' (convFlips F)
  | [], _, _, _, _, _, hP => hP
  | x :: P, w, w', hpath, hS1, hS2, hP => by
    rw [rawProg_cons]
    unfold SPathZ at hP
    obtain ⟨hZx, hP⟩ := hP
    have hnd := hpath x List.mem_cons_self
    have hpath' : PathOK path P := fun z hz => hpath z (List.mem_cons_of_mem _ hz)
    have hS1' := fun z hz => hS1 z (List.mem_cons_of_mem _ hz)
    have hS2' := fun z hz => hS2 z (List.mem_cons_of_mem _ hz)
    by_cases hx : x.1 ∈ A
    · simp only [hx, ↓reduceIte] at hP
      obtain ⟨hF, hz, hP⟩ := hP
      exact spath_append _ _ _ _ _ _ _ _ _ _ (spath_block_mem β path S F hnd hF hz
        fun y hy hyS m r hr => hZx r (hS2 x List.mem_cons_self y hy hyS m r hr))
        (spath_rawProg β path A Z S F P w w' hpath' hS1' hS2' hP)
    · simp only [hx, ↓reduceIte] at hP
      obtain ⟨w₁, hs, hP⟩ := hP
      exact spath_append _ _ _ _ _ _ _ _ _ _ (spath_block_notMem β path S F hnd hs
        fun y hy hyS => hx (hS1 x List.mem_cons_self y hy hyS))
        (spath_rawProg β path A Z S F P w₁ w' hpath' hS1' hS2' hP)

/-- **A path of the raw labels is a path of the labels of a subtype**, avoiding the image of
the avoided set. -/
theorem spath_pmap {α : Type} [DecidableEq α] {T : Finset α} (β h p : α → Bool) (Φ : Finset T)
    (G : α → Bool) :
    ∀ (P : List (α × Op Q)) (H : ∀ y ∈ P, y.1 ∈ T) (w w' : (Q → F2) × (Q → F2)),
      SPath β h p (Φ.map (Function.Embedding.subtype _)) P w w' G →
      SPath (fun y : T => β y.val) (fun y => h y.val) (fun y => p y.val) Φ
        (P.pmap (fun y (hy : y.1 ∈ T) => ((⟨y.1, hy⟩ : T), y.2)) H) w w' (fun y => G y.val)
  | [], _, _, _, hP => hP
  | y :: P, H, w, w', hP => by
    rw [List.pmap_cons]
    have hy := H y List.mem_cons_self
    have hmem : (⟨y.1, hy⟩ : T) ∈ Φ ↔ y.1 ∈ Φ.map (Function.Embedding.subtype _) := by
      refine ⟨fun h => mem_map.mpr ⟨_, h, rfl⟩, fun h => ?_⟩
      obtain ⟨z, hz, hzy⟩ := mem_map.mp h
      rwa [show (⟨y.1, hy⟩ : T) = z from Subtype.ext hzy.symm]
    unfold SPath at hP ⊢
    by_cases hΦ : (⟨y.1, hy⟩ : T) ∈ Φ
    · simp only [hΦ, hmem.mp hΦ, ↓reduceIte] at hP ⊢
      exact ⟨hP.1, hP.2.1, spath_pmap β h p Φ G P _ w w' hP.2.2⟩
    · simp only [hΦ, (not_congr hmem).mp hΦ, ↓reduceIte] at hP ⊢
      obtain ⟨w₁, hs, hP⟩ := hP
      exact ⟨w₁, hs, spath_pmap β h p Φ G P _ w₁ w' hP⟩

/-! ### The occupants with a charged location are trivial -/

/-- **Trivial after the last avoided location**: after the program `pre`, the bits `w` vanish
on every qubit whose last location in `pre` is in `A`. -/
def PastZero (A : Finset L) (pre : List (L × Op Q)) (w : (Q → F2) × (Q → F2)) : Prop :=
  ∀ pre₁ y mid q, pre = pre₁ ++ y :: mid → y.1 ∈ A → q ∈ y.2.supp →
    (∀ z ∈ mid, q ∉ z.2.supp) → w.1 q = 0 ∧ w.2 q = 0

omit [DecidableEq Q] [DecidableEq L] in
/-- The condition `PastZero` holds before any location. -/
theorem pastZero_nil (A : Finset L) (w : (Q → F2) × (Q → F2)) : PastZero A [] w :=
  fun _ _ _ _ h => absurd h (by simp)

omit [DecidableEq L] in
/-- **The condition `PastZero` passes a location**: one that changes no bit outside its qubits
and, if it is avoided, leaves its qubits trivial. -/
theorem pastZero_snoc {A : Finset L} {pre : List (L × Op Q)} {w w₁ : (Q → F2) × (Q → F2)}
    {x : L × Op Q} (hw : PastZero A pre w)
    (h1 : ∀ q ∉ opSupp x.2, w₁.1 q = w.1 q ∧ w₁.2 q = w.2 q)
    (h2 : x.1 ∈ A → ∀ q ∈ opSupp x.2, w₁.1 q = 0 ∧ w₁.2 q = 0) :
    PastZero A (pre ++ [x]) w₁ := by
  intro pre₁ y mid q hdec hyA hq hmid
  rcases List.eq_nil_or_concat mid with rfl | ⟨mid', z, rfl⟩
  · obtain ⟨-, rfl⟩ := List.append_singleton_inj.mp hdec
    exact h2 hyA q ((mem_opSupp_iff_mem_supp _ _).mpr hq)
  · rw [List.concat_eq_append, ← List.cons_append, ← List.append_assoc] at hdec
    obtain ⟨hpre, rfl⟩ := List.append_singleton_inj.mp hdec
    obtain ⟨e1, e2⟩ := h1 q fun h => hmid x (by simp) ((mem_opSupp_iff_mem_supp _ _).mp h)
    obtain ⟨f1, f2⟩ := hw pre₁ y mid' q hpre hyA hq fun z' hz' => hmid z' (by simp [hz'])
    exact ⟨e1.trans f1, e2.trans f2⟩

/-- **A path is trivial next to an avoided location**: a path of a program with distinct labels
is trivial before every location `x` on the further qubits of `Z' x`, if each is in `Z x` or is
a qubit outside `x` whose next or previous location is avoided. -/
theorem spathZ_adj (β h p : L → Bool) (A : Finset L) (Z Z' : L × Op Q → Finset Q)
    (F : L → Bool) {P : List (L × Op Q)} (hP : (P.map Prod.fst).Nodup)
    (hZ : ∀ x ∈ P, ∀ q ∈ Z' x, q ∈ Z x ∨
      (q ∉ x.2.supp ∧ ∃ y : L × Op Q, y.1 ∈ A ∧ (AdjA P x.1 y q ∨ AdjB P x.1 y q))) :
    ∀ (P' pre : List (L × Op Q)) (w w' : (Q → F2) × (Q → F2)), P = pre ++ P' →
      PastZero A pre w → SPathZ β h p A Z P' w w' F → SPathZ β h p A Z' P' w w' F
  | [], _, _, _, _, _, hP' => hP'
  | x :: P', pre, w, w', hdec, hpast, hP' => by
    unfold SPathZ at hP' ⊢
    obtain ⟨hZx, hrest⟩ := hP'
    have key : ∃ w₁, (∀ q ∉ opSupp x.2, w₁.1 q = w.1 q ∧ w₁.2 q = w.2 q) ∧
        (x.1 ∈ A → w₁ = w ∧ ∀ q ∈ opSupp x.2, w.1 q = 0 ∧ w.2 q = 0) ∧
        (x.1 ∉ A → SStep (β x.1) (h x.1) (p x.1) x.2 w w₁ (F x.1)) ∧
        SPathZ β h p A Z P' w₁ w' F := by
      by_cases hx : x.1 ∈ A
      · simp only [hx, ↓reduceIte] at hrest
        exact ⟨w, fun _ _ => ⟨rfl, rfl⟩, fun _ => ⟨rfl, hrest.2.1⟩, fun h' => absurd hx h',
          hrest.2.2⟩
      · simp only [hx, ↓reduceIte] at hrest
        obtain ⟨w₁, hs, ht⟩ := hrest
        exact ⟨w₁, fun q hq => sstep_frame hs q hq, fun h' => absurd h' hx, fun _ => hs, ht⟩
    obtain ⟨w₁, hfr, hav, hst, htail⟩ := key
    have hpast' : PastZero A (pre ++ [x]) w₁ := pastZero_snoc hpast hfr fun hx q hq => by
      obtain ⟨rfl, h0⟩ := hav hx
      exact h0 q hq
    have ih := spathZ_adj β h p A Z Z' F hP hZ P' (pre ++ [x]) w₁ w' (by rw [hdec]; simp)
      hpast' htail
    refine ⟨fun q hq => ?_, ?_⟩
    · rcases hZ x (by rw [hdec]; simp) q hq with hq | ⟨hqx, y, hyA,
          ⟨pre₂, x₂, mid, post, hx₂, hdec₂, hqy, hmid⟩ |
          ⟨pre₂, x₂, mid, post, hx₂, hdec₂, hqy, hmid⟩⟩
      · exact hZx q hq
      · obtain ⟨-, -, rfl⟩ := eq_of_decomp hP hx₂ hdec₂ hdec
        obtain ⟨w₂, hm, hy⟩ := spath_split β h p A F mid (y :: post) w₁ w' htail.spath
        unfold SPath at hy
        simp only [hyA, ↓reduceIte] at hy
        obtain ⟨g1, g2⟩ := hy.2.1 q ((mem_opSupp_iff_mem_supp _ _).mpr hqy)
        obtain ⟨e1, e2⟩ := spath_frame β h p A F q mid w₁ w₂ hm
          fun z hz h' => hmid z hz ((mem_opSupp_iff_mem_supp _ _).mp h')
        obtain ⟨f1, f2⟩ := hfr q fun h' => hqx ((mem_opSupp_iff_mem_supp _ _).mp h')
        exact ⟨f1.symm.trans (e1.symm.trans g1), f2.symm.trans (e2.symm.trans g2)⟩
      · have hdec₃ : P = (pre₂ ++ y :: mid) ++ x₂ :: post := by rw [hdec₂]; simp
        obtain ⟨hpre, -, -⟩ := eq_of_decomp hP hx₂ hdec₃ hdec
        exact hpast pre₂ y mid q hpre.symm hyA hqy hmid
    · by_cases hx : x.1 ∈ A
      · simp only [hx, ↓reduceIte] at hrest ⊢
        obtain ⟨rfl, -⟩ := hav hx
        exact ⟨hrest.1, hrest.2.1, ih⟩
      · simp only [hx, ↓reduceIte]
        exact ⟨w₁, hst hx, ih⟩

/-- **An occupant whose charged locations lie in `A`** has no charged location, or is a qubit
outside the `CNOT` whose next or previous location acting on it is in `A`. -/
theorem attZ_spec {path : Q → Q → List Q} {P : List (L × Op Q)} (hpath : PathOK path P)
    (ok : L → L → Prop) (A : Finset L) :
    ∀ x ∈ P, ∀ q ∈ attZ path P ok A x, q ∈ noAtt path P ok x ∨
      (q ∉ x.2.supp ∧ ∃ y : L × Op Q, y.1 ∈ A ∧ (AdjA P x.1 y q ∨ AdjB P x.1 y q)) := by
  intro x hx q hq
  obtain ⟨l, op⟩ := x
  cases op with
  | cnot a b hab =>
    simp only [attZ, mem_filter, List.mem_toFinset] at hq
    by_cases hex : ∃ y ∈ P, ok l y.1 ∧ (AdjA P l y q ∨ AdjB P l y q)
    · have hnd := hpath _ hx a b hab rfl
      refine Or.inr ⟨fun h => ?_, Classical.choose hex, hq.2 ?_,
        (Classical.choose_spec hex).2.2⟩
      · simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl <;> simp_all
      · unfold att
        rw [dite_eq_left_of_eq_true (eq_true hex)]
        exact mem_singleton_self _
    · refine Or.inl ?_
      simp only [noAtt, mem_filter, List.mem_toFinset]
      refine ⟨hq.1, ?_⟩
      unfold att
      rw [dite_eq_right_of_eq_false (eq_false hex)]
  | prep _ | meas _ | wait _ => simp [attZ] at hq

end Conv

variable {Out : Type}

/-- **The lift of a binary symplectic path through the SWAP conversion** (Gottesman,
Sections 15.2.2 and 15.8.3). Let `D` be a CSS circuit converted along walks avoiding their
control, `Φ` a set of locations of the converted circuit, and `A` a set of locations of `D`
containing the parents of `Φ`. A binary symplectic path of `D` avoiding `A`, trivial at every
`CNOT` on the occupants of its walk that have no charged location, is a binary symplectic path
of the converted circuit avoiding `Φ` between the same bits; its flips are those of the path of
`D` at the main locations and none at the locations of the SWAP gates. -/
theorem spath_conv (D : Circuit Out) {path : D.Q → D.Q → List D.Q} (ok : D.L → D.L → Prop)
    (hpath : PathOK path D.prog) (Φ : Finset (conv D path).L) (A : Finset D.L)
    (hA : ∀ y ∈ Φ, parents D.prog ok y.val ⊆ A) {w w' : (D.Q → F2) × (D.Q → F2)}
    {F : D.L → Bool}
    (hD : SPathZ D.basis (fun _ => false) (fun _ => false) A (noAtt path D.prog ok) D.prog
      w w' F) :
    ∃ F' : (conv D path).L → Bool,
      SPath (conv D path).basis (fun _ => false) (fun _ => false) Φ (conv D path).prog w w' F' ∧
        (∀ l, F' (main D path l) = F l) ∧ ∀ y : (conv D path).L, y.val.2.isSome → F' y = false := by
  have hS1 : ∀ x ∈ D.prog, ∀ y ∈ labB x.1 (blockOf path x.2) 0,
      y.1 ∈ Φ.map (Function.Embedding.subtype _) → x.1 ∈ A := by
    intro x _ y hy hyS
    obtain ⟨z, hz, hzy⟩ := mem_map.mp hyS
    rw [← (mem_labB hy).1]
    refine hA z hz ?_
    rw [show z.val = y.1 from hzy]
    exact self_mem_parents _ _ _
  have hS2 : ∀ x ∈ D.prog, ∀ y ∈ labB x.1 (blockOf path x.2) 0,
      y.1 ∈ Φ.map (Function.Embedding.subtype _) → ∀ m r, y.1.2 = some (m, r) →
        r ∈ attZ path D.prog ok A x := by
    intro x _ y hy hyS m r hr
    obtain ⟨z, hz, hzy⟩ := mem_map.mp hyS
    have hpar := hA z hz
    rw [show z.val = y.1 from hzy] at hpar
    obtain ⟨h1, h2, -⟩ := mem_labB hy
    have hatt : att D.prog ok x.1 r ⊆ A := fun l hl => hpar (by
      simp only [parents, hr, h1]
      exact mem_insert_of_mem hl)
    simp only [hr, Option.map_some] at h2
    obtain ⟨l, op⟩ := x
    cases op with
    | cnot a b hab =>
      simp only [attZ, mem_filter, List.mem_toFinset]
      exact ⟨occ_mem_routed h2, hatt⟩
    | prep _ | meas _ | wait _ => simp [blockOf] at h2
  have hraw := spath_rawProg D.basis path A (attZ path D.prog ok A) _ F D.prog w w' hpath hS1 hS2
    (spathZ_adj D.basis _ _ A _ _ F D.nodup (attZ_spec hpath ok A) D.prog [] w w' rfl
      (pastZero_nil A w) hD)
  exact ⟨fun y => convFlips F y.val, spath_pmap _ _ _ Φ _ _ _ w w' hraw, fun l => rfl,
    fun y hy => by simp [convFlips, hy]⟩

end CSSLine
