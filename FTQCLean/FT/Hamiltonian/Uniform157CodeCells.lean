/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Code

/-!
# Lemma 15.7: the flips of the cells of a live location fix the ideal run

For a live location of `E` (a measurement or a preparation) whose cell a spacetime stabilizer
flips, the frame of the flip of its seven cells by a word of the simplex code
(`QHam.flFrame`) fixes the ideal run of the simulation with waits:

* at a measurement, the frame is the stabilizer of the code on the block before the coupling
  of the measurement gadget, pushed through the coupling and the seven measurements;
* at a preparation of a prepared qubit, it is the stabilizer of the code on the block that the
  gadget replaces, pushed through the seven preparations of the encoder;
* at a first preparation in the basis `X`, the seven cells are the record of `|0⟩` in the
  basis `X`.

The operators pushed through these locations are of one type (`QHam.pz`: `X` or `Z` bits only),
and their runs (`QHam.PRun`) are exact frames (`QHam.xRun_of_pRun`): they flip the cells of the
measurements and of the preparations in their basis, and give a sign to the cells of the
preparations in the other basis. The rest of the program does not touch them.

## Main statements

* `QHam.act_flFrame_meas`: the flip of the cells of a measurement fixes the run.
* `QHam.act_flFrame_prep`: the flip of the cells of the encoder of a preparation fixes the run.
* `QHam.act_flFrame_cells`: the frame of the flip of a live location fixes the run.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eqs. (15.63) and (15.67); Section 14.4.2; Lemma 14.5.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

section Pure

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The Pauli operator of type `t` with the bits `v`: `Z` for `t = true`, `X` for `t = false`. -/
def pz (t : Bool) (v : Q → F2) : Pauli Q := if t then ⟨0, v, 0⟩ else ⟨v, 0, 0⟩

/-- The bits of a Pauli operator of type `t` after a location of a pure run. -/
def vStep (t β g : Bool) : Op Q → (Q → F2) → Q → F2
  | .prep q, v => Function.update v q (if β = t then 0 else F2.ofBool g)
  | .meas _, v => v
  | .cnot c t' _, v => Function.update v t' (v t' + v c)
  | .wait _, v => v

/-- **A step of a pure run** of type `t`, with the flip `f` and the sign bit `α` of the cell:
a preparation with a source only in the other basis, a measurement and a `CNOT` in the basis
`t`, no wait. -/
def PStep (t β g : Bool) : Op Q → (Q → F2) → Bool → Bool → Prop
  | .prep q, v, f, α => (β = t → g = false) ∧ f = (if β = t then boolOf (v q) else false) ∧
      α = (if β = t then false else boolOf (v q))
  | .meas q, v, f, α => β = t ∧ g = false ∧ f = boolOf (v q) ∧ α = false
  | .cnot _ _ _, _, f, α => β = t ∧ f = false ∧ α = false
  | .wait _, _, _, _ => False

omit [Fintype Q] [DecidableEq Q] in
/-- The `X` bits of an operator of type `t`. -/
theorem pz_x (t : Bool) (v : Q → F2) : (pz t v).x = if t then 0 else v := by
  cases t <;> rfl

omit [Fintype Q] [DecidableEq Q] in
/-- The `Z` bits of an operator of type `t`. -/
theorem pz_z (t : Bool) (v : Q → F2) : (pz t v).z = if t then v else 0 := by
  cases t <;> rfl

omit [Fintype Q] [DecidableEq Q] in
/-- An operator of type `t` has no phase. -/
theorem pz_phase (t : Bool) (v : Q → F2) : (pz t v).phase = 0 := by
  cases t <;> rfl

/-- Removing a qubit from an operator of type `t` erases its bit. -/
theorem offQ_pz (t : Bool) (v : Q → F2) (q : Q) :
    offQ (pz t v) q = pz t (Function.update v q 0) := by
  have hdot : ∀ a b : Q → F2, (if t then a else 0) ⬝ᵥ (if t then 0 else b) = 0 := fun a b => by
    cases t <;> simp
  ext j
  · rw [offQ_x, pz_x, pz_x]
    by_cases hj : j = q
    · subst hj; cases t <;> simp
    · cases t <;> simp [hj]
  · rw [offQ_z, pz_z, pz_z]
    by_cases hj : j = q
    · subst hj; cases t <;> simp
    · cases t <;> simp [hj]
  · simp only [offQ, GenPauli.mul_phase, GenPauli.inv_phase, pz_phase, pz_x, pz_z]
    cases t <;> simp

/-- The source of a preparation in the basis `t` adds one bit to an operator of type `t`. -/
theorem pz_mul_sq (t : Bool) (v : Q → F2) (q : Q) :
    pz t v * QCoh.sq t q = pz t (v + Pi.single q 1) := by
  ext j
  · simp only [GenPauli.mul_x, pz_x, sq_x]
    cases t <;> simp
  · simp only [GenPauli.mul_z, pz_z, sq_z]
    cases t <;> simp
  · cases t <;> simp [QCoh.sq, pz]

omit [Fintype Q] in
/-- Erasing a bit and adding one sets it. -/
theorem update_zero_add_single (v : Q → F2) (q : Q) :
    Function.update v q 0 + Pi.single q 1 = Function.update v q 1 := by
  funext j
  by_cases hj : j = q
  · subst hj; simp
  · simp [hj]

/-- **A step of a pure run is an exact step**: the operator stays of type `t`, and a sign bit
comes with no constant. -/
theorem xStep_pz {t β h p d g : Bool} {op : Op Q} {v : Q → F2} {f α : Bool}
    (hs : PStep t β g op v f α) :
    (xStep β h p d g op (pz t v)).1 = pz t (vStep t β g op v) ∧
      (xStep β h p d g op (pz t v)).2.1 = f ∧ (xStep β h p d g op (pz t v)).2.2.1 = α ∧
      (α = true → (xStep β h p d g op (pz t v)).2.2.2 = false) := by
  cases op with
  | prep q =>
    obtain ⟨hg, rfl, rfl⟩ := hs
    by_cases hβ : β = t
    · subst hβ
      rw [hg rfl]
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [xStep, vStep, offQ_pz]
      · cases β <;> simp [xStep, pz_x, pz_z, boolOf_zero]
      · cases β <;> simp [xStep, pz_x, pz_z, boolOf_zero]
      · simp
    · have hb : β = !t := by cases β <;> cases t <;> simp_all
      subst hb
      refine ⟨?_, ?_, ?_, ?_⟩
      · cases g
        · simp [xStep, vStep, offQ_pz]
        · simp [xStep, vStep, offQ_pz, pz_mul_sq, update_zero_add_single]
      · cases t <;> simp [xStep, pz_x, pz_z, boolOf_zero]
      · cases t <;> simp [xStep, pz_x, pz_z, boolOf_zero]
      · intro _
        cases t <;> simp [xStep, pz_x, boolOf_zero]
  | meas q =>
    obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
    refine ⟨rfl, ?_, rfl, fun h => absurd h (by simp)⟩
    cases β <;> simp [xStep, abit, pz_x, pz_z]
  | cnot c t' hct =>
    obtain ⟨rfl, rfl, rfl⟩ := hs
    refine ⟨?_, rfl, rfl, fun h => absurd h (by simp)⟩
    cases β
    · ext j <;> simp [xStep, vStep, pz, Pauli.cnotFun]
    · ext j <;> simp [xStep, vStep, pz, Pauli.cnotFun]
  | wait q => exact absurd hs id

end Pure

section PRun

variable {L Q : Type} [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **A pure run** of type `t` along a program, from the bits `v` to the bits `v'`, with the
flips `F` and the sign bits `A` of the cells. -/
def PRun (t : Bool) (β g F A : L → Bool) : List (L × Op Q) → (Q → F2) → (Q → F2) → Prop
  | [], v, v' => v' = v
  | y :: P, v, v' => PStep t (β y.1) (g y.1) y.2 v (F y.1) (A y.1) ∧
      PRun t β g F A P (vStep t (β y.1) (g y.1) y.2 v) v'

omit [DecidableEq L] [Fintype Q] in
/-- Pure runs along two programs compose along their concatenation. -/
theorem pRun_append (t : Bool) (β g F A : L → Bool) :
    ∀ (P₁ P₂ : List (L × Op Q)) (v v₁ v' : Q → F2), PRun t β g F A P₁ v v₁ →
      PRun t β g F A P₂ v₁ v' → PRun t β g F A (P₁ ++ P₂) v v'
  | [], _, _, _, _, h₁, h₂ => by
    change _ = _ at h₁
    subst h₁
    exact h₂
  | y :: P, P₂, v, v₁, v', h₁, h₂ => ⟨h₁.1, pRun_append t β g F A P P₂ _ v₁ v' h₁.2 h₂⟩

/-- The exact frame along a program keeps the constant of a cell off the program. -/
theorem xRun_k_of_notMem (β h p d g : L → Bool) :
    ∀ (P : List (L × Op Q)) (W : XFr L Q) (l : L), l ∉ P.map Prod.fst →
      (xRun β h p d g P W).k l = W.k l
  | [], _, _, _ => rfl
  | y :: P, W, l, hl => by
    rw [List.map_cons, List.mem_cons, not_or] at hl
    exact (xRun_k_of_notMem β h p d g P _ l hl.2).trans (Function.update_of_ne hl.1 _ _)

/-- **The exact frame along a pure run**: the operator of type `t` with the bits at the end, the
flips and the sign bits of the run on its cells, and no constant where there is a sign bit. -/
theorem xRun_of_pRun (t : Bool) (β h p d g F A : L → Bool) :
    ∀ (P : List (L × Op Q)) (v v' : Q → F2) (W : XFr L Q), PRun t β g F A P v v' →
      (P.map Prod.fst).Nodup → W.π = pz t v →
      (xRun β h p d g P W).π = pz t v' ∧
      (∀ l, (xRun β h p d g P W).c l = if l ∈ P.map Prod.fst then F l else W.c l) ∧
      (∀ l, (xRun β h p d g P W).a l = if l ∈ P.map Prod.fst then A l else W.a l) ∧
      (∀ l ∈ P.map Prod.fst, A l = true → (xRun β h p d g P W).k l = false)
  | [], v, v', W, hr, _, hW => by
    change _ = _ at hr
    subst hr
    exact ⟨hW, fun l => by simp [xRun], fun l => by simp [xRun], fun l hl => by simp at hl⟩
  | y :: P, v, v', W, hr, hnd, hW => by
    rw [List.map_cons, List.nodup_cons] at hnd
    obtain ⟨e1, e2, e3, e4⟩ := xStep_pz (h := h y.1) (p := p y.1) (d := d y.1) hr.1
    rw [← hW] at e1 e2 e3 e4
    obtain ⟨i1, i2, i3, i4⟩ := xRun_of_pRun t β h p d g F A P _ v'
      ⟨Function.update W.c y.1 (xStep (β y.1) (h y.1) (p y.1) (d y.1) (g y.1) y.2 W.π).2.1,
        Function.update W.a y.1 (xStep (β y.1) (h y.1) (p y.1) (d y.1) (g y.1) y.2 W.π).2.2.1,
        Function.update W.k y.1 (xStep (β y.1) (h y.1) (p y.1) (d y.1) (g y.1) y.2 W.π).2.2.2,
        (xStep (β y.1) (h y.1) (p y.1) (d y.1) (g y.1) y.2 W.π).1⟩ hr.2 hnd.2 e1
    refine ⟨i1, fun l => (i2 l).trans ?_, fun l => (i3 l).trans ?_, fun l hl hA => ?_⟩
    · by_cases hl : l ∈ P.map Prod.fst
      · simp [hl]
      · by_cases hly : l = y.1
        · subst hly
          simp [hl, e2]
        · simp [hl, hly]
    · by_cases hl : l ∈ P.map Prod.fst
      · simp [hl]
      · by_cases hly : l = y.1
        · subst hly
          simp [hl, e3]
        · simp [hl, hly]
    · by_cases hlP : l ∈ P.map Prod.fst
      · exact i4 l hlP hA
      · have hly : l = y.1 := by
          rcases List.mem_cons.mp hl with h' | h'
          · exact h'
          · exact absurd h' hlP
        subst hly
        refine (xRun_k_of_notMem β h p d g P _ y.1 hnd.1).trans ?_
        simp only [Function.update_self]
        exact e4 hA


/-- **The Pauli frame at the end of a pure run** from the operator of type `t` with no flip, no
sign bit and no constant: the flips and the signs of the run on its cells. -/
theorem toP_xRun_of_pRun (t : Bool) (β h p d g F A : L → Bool) (P : List (L × Op Q))
    (v v' : Q → F2) (hr : PRun t β g F A P v v') (hnd : (P.map Prod.fst).Nodup) :
    (xRun β h p d g P ⟨0, 0, 0, pz t v⟩).toP =
      ⟨fun l => if l ∈ P.map Prod.fst then F l else false,
        fun l b => if l ∈ P.map Prod.fst ∧ A l = true ∧ b = true then -1 else 1, pz t v'⟩ := by
  obtain ⟨i1, i2, i3, i4⟩ := xRun_of_pRun t β h p d g F A P v v' ⟨0, 0, 0, pz t v⟩ hr hnd rfl
  simp only [XFr.toP, PFrame.mk.injEq]
  refine ⟨funext fun l => (i2 l).trans (by split_ifs <;> rfl), funext fun l => funext fun b => ?_,
    i1⟩
  rw [i3 l]
  by_cases hl : l ∈ P.map Prod.fst
  · cases hA : A l
    · simp [hl]
    · rw [i4 l hl hA]
      cases b <;> simp [hl]
  · simp only [hl, false_and, ↓reduceIte]
    change F2.sign ℂ (F2.ofBool (false && _)) = 1
    simp

end PRun


section Pass

variable {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]

/-- **A frame clean at the cells of a program and trivial on its qubits passes through the
program** unchanged, for Kraus operators acting on the qubits of their locations. -/
theorem foldl_slotC_act_of_ptriv (U : PFrame L Q) (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    ∀ (P : List (L × Op Q)), (∀ x ∈ P, ∀ b, IsLocalMat (opSupp x.2) (M x.1 b)) →
      (∀ x ∈ P, U.Clean x.1 ∧ PTriv U.pauli (opSupp x.2)) → ∀ ξ : Cfg L Q → ℂ,
      P.foldl (fun ξ x => slotC x.1 (M x.1) ξ) (U.act ξ) =
        U.act (P.foldl (fun ξ x => slotC x.1 (M x.1) ξ) ξ)
  | [], _, _, _ => rfl
  | x :: P, hM, hU, ξ => by
    obtain ⟨hcl, htr⟩ := hU x List.mem_cons_self
    have hn : U.next x.1 false (fun _ => 1) U.pauli = U := by
      obtain ⟨hf, hc⟩ := hcl
      cases U
      simp only [PFrame.next, PFrame.mk.injEq]
      exact ⟨Function.update_eq_self_iff.mpr hf.symm, Function.update_eq_self_iff.mpr hc.symm,
        trivial⟩
    simp only [List.foldl_cons]
    rw [slotC_act hcl (M x.1) false (fun _ => 1) U.pauli (fun b => by
      rw [one_smul, QCoh.bool_add_false]
      exact isLocalMat_mul_toMatrix (hM x List.mem_cons_self b) htr), hn]
    exact foldl_slotC_act_of_ptriv U M P (fun y hy => hM y (List.mem_cons_of_mem _ hy))
      (fun y hy => hU y (List.mem_cons_of_mem _ hy)) _

end Pass

section Stages

variable {L B : Type} [DecidableEq L] [DecidableEq B]

omit [DecidableEq L] in
/-- **Seven preparations of a block**: the sources in the other basis than `t` set the bits of
the block, the preparations in the basis `t` flip their cells by the bits before and erase
them, those in the other basis give the sign of the bits before. -/
theorem pRun_tprep (t : Bool) (β g F A : L → Bool) (b : B) (lab : Fin 7 → L)
    (hg : ∀ i, β (lab i) = t → g (lab i) = false) (v : B × Fin 7 → F2)
    (hF : ∀ i, F (lab i) = if β (lab i) = t then boolOf (v (b, i)) else false)
    (hA : ∀ i, A (lab i) = if β (lab i) = t then false else boolOf (v (b, i))) :
    PRun t β g F A ((List.finRange 7).map fun i => (lab i, Op.prep (b, i))) v
      (fun x => if x.1 = b then (if β (lab x.2) = t then 0 else F2.ofBool (g (lab x.2))) else v x)
        := by
  have key : ∀ (is : List (Fin 7)), is.Nodup → ∀ v : B × Fin 7 → F2,
      (∀ j ∈ is, F (lab j) = if β (lab j) = t then boolOf (v (b, j)) else false) →
      (∀ j ∈ is, A (lab j) = if β (lab j) = t then false else boolOf (v (b, j))) →
      PRun t β g F A (is.map fun i => (lab i, Op.prep (b, i))) v
        (fun x => if x.1 = b ∧ x.2 ∈ is then (if β (lab x.2) =
          t then 0 else F2.ofBool (g (lab x.2)))
          else v x) := by
    intro is
    induction is with
    | nil =>
      intro _ v _ _
      funext x
      simp
    | cons i is ih =>
      intro hnd v hF hA
      rw [List.nodup_cons] at hnd
      refine ⟨⟨hg i, hF i List.mem_cons_self, hA i List.mem_cons_self⟩, ?_⟩
      have hv : ∀ j ∈ is, vStep t (β (lab i)) (g (lab i)) (Op.prep (b, i)) v (b, j) = v (b, j) :=
        fun j hj => Function.update_of_ne (fun e => hnd.1 (by
          rw [show i = j from (congrArg Prod.snd e).symm]
          exact hj)) _ _
      have h := ih hnd.2 (vStep t (β (lab i)) (g (lab i)) (Op.prep (b, i)) v)
        (fun j hj => by rw [hv j hj]; exact hF j (List.mem_cons_of_mem _ hj))
        (fun j hj => by rw [hv j hj]; exact hA j (List.mem_cons_of_mem _ hj))
      convert h using 1
      funext x
      obtain ⟨b', j⟩ := x
      by_cases hb : b' = b
      · subst hb
        by_cases hj : j ∈ is
        · simp [hj]
        · by_cases hji : j = i
          · subst hji
            simp [hj, vStep]
          · simp [hj, hji, vStep]
      · simp [hb, vStep]
  simpa using key (List.finRange 7) (List.nodup_finRange 7) v (fun j _ => hF j) fun j _ => hA j

end Stages

section Supp

variable {Q L Lk : Type}

/-- The qubits of a location of the verified preparation on the copies `blk` lie in the
copies. -/
theorem mem_supp_pOp {B : Type} {blk : Fin 3 → B} {hblk : Function.Injective blk} (p : PLoc)
    {z : B × Fin 7} (hz : z ∈ (pOp blk hblk p).supp) : ∃ c i, z = (blk c, i) := by
  rcases p with ⟨c, i | j⟩ | ⟨j, _ | _, i⟩ <;>
    simp only [pOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
  · exact ⟨c, i, hz⟩
  · rcases hz with rfl | rfl
    exacts [⟨c, _, rfl⟩, ⟨c, _, rfl⟩]
  · rcases hz with rfl | rfl
    exacts [⟨0, i, rfl⟩, ⟨j.succ, i, rfl⟩]
  · exact ⟨j.succ, i, hz⟩

/-- The qubits of a location of a coupling gadget lie in the data block or in the copies. -/
theorem mem_supp_hOp {B : Type} {d : B} {blk : Fin 3 → B} {hblk : Function.Injective blk}
    {hd : ∀ c, d ≠ blk c} (g : HLoc) {z : B × Fin 7} (hz : z ∈ (hOp d blk hblk hd g).supp) :
    (∃ i, z = (d, i)) ∨ ∃ c i, z = (blk c, i) := by
  rcases g with p | ⟨_ | _, i⟩
  · exact Or.inr (mem_supp_pOp (hblk := hblk) p hz)
  · simp only [hOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl
    exacts [Or.inl ⟨i, rfl⟩, Or.inr ⟨0, i, rfl⟩]
  · simp only [hOp, Op.supp, List.mem_singleton] at hz
    exact Or.inr ⟨0, i, hz⟩

/-- The qubits of a location of the gadget of `l` lie in the data blocks of the qubits of `l` or
in the ancilla copies of `l`. -/
theorem mem_supp_gadOp (l : L) (op : Op Q) (g : HLoc) {z : BN Q L Lk × Fin 7}
    (hz : z ∈ (gadOp l op g).supp) :
    (∃ q ∈ op.supp, ∃ i, z = (Sum.inl q, i)) ∨ ∃ c i, z = (gb l c, i) := by
  have hidle : z ∈ (Op.wait (idle (Q := Q) (Lk := Lk) l)).supp →
      (∃ q ∈ op.supp, ∃ i, z = (Sum.inl q, i)) ∨ ∃ c i, z = (gb l c, i) := fun h => by
    simp only [Op.supp, List.mem_singleton] at h
    exact Or.inr ⟨0, 0, h⟩
  cases op with
  | prep q =>
    rcases g with p | _
    · obtain ⟨c, i, rfl⟩ := mem_supp_pOp (hblk := prepBlk_injective q l) p hz
      fin_cases c
      · exact Or.inl ⟨q, by simp [Op.supp], i, rfl⟩
      · exact Or.inr ⟨1, i, rfl⟩
      · exact Or.inr ⟨2, i, rfl⟩
    · exact hidle hz
  | cnot a b h =>
    rcases g with p | ⟨_ | _, i⟩
    · exact hidle hz
    · simp only [gadOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl
      · exact Or.inl ⟨a, by simp [Op.supp], i, rfl⟩
      · exact Or.inl ⟨b, by simp [Op.supp], i, rfl⟩
    · exact hidle hz
  | meas q =>
    rcases mem_supp_hOp (hblk := gb_injective l) (hd := fun c h => by simp [gb] at h) g hz with
      ⟨i, rfl⟩ | ⟨c, i, rfl⟩
    · exact Or.inl ⟨q, by simp [Op.supp], i, rfl⟩
    · exact Or.inr ⟨c, i, rfl⟩
  | wait q =>
    rcases g with p | ⟨_ | _, i⟩
    · exact hidle hz
    · simp only [gadOp, Op.supp, List.mem_singleton] at hz
      exact Or.inl ⟨q, by simp [Op.supp], i, hz⟩
    · exact hidle hz

/-- The qubits of a location of an EC gadget lie in its data block or in its ancilla copies. -/
theorem mem_supp_ecOp (q : Q) (k : Lk) (h : Bool) (g : HLoc) {z : BN Q L Lk × Fin 7}
    (hz : z ∈ (ecOp q k h g).supp) : (∃ i, z = (Sum.inl q, i)) ∨ ∃ c i, z = (eb k h c, i) :=
  mem_supp_hOp (hblk := eb_injective k h) (hd := fun c he => by simp [eb] at he) g hz

/-- The qubits of the EC gadgets of a location lie in the data blocks of its qubits or in the
ancilla copies of EC gadgets. -/
theorem mem_supp_ecsOf [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q)) (l : L)
    (qs : List Q) {y : Site P × Op (FQ P)} (hy : y ∈ ecsOf P l qs) {z : FQ P}
    (hz : z ∈ y.2.supp) :
    (∃ q ∈ qs, ∃ i, z = (Sum.inl q, i)) ∨ ∃ k h c i, z = (eb k h c, i) := by
  obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hy
  by_cases hl : BitTower.IsLink (skel P) (l, q)
  · rw [dite_eq_left hl] at hy
    rcases List.mem_append.mp hy with hy | hy <;>
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
      rcases mem_supp_ecOp _ _ _ g hz with ⟨i, h⟩ | ⟨c, i, h⟩
      · exact Or.inl ⟨q, hq, i, h⟩
      · exact Or.inr ⟨_, _, c, i, h⟩
  · rw [dite_eq_right hl] at hy
    exact absurd hy List.not_mem_nil

/-- **The qubits of the block of a location**: the data blocks of its qubits, the ancilla
copies of its gadget, and the ancilla copies of EC gadgets. -/
theorem mem_supp_blockProg [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))
    (x : L × Op Q) {y : Site P × Op (FQ P)} (hy : y ∈ blockProg P x) {z : FQ P}
    (hz : z ∈ y.2.supp) :
    (∃ q ∈ x.2.supp, ∃ i, z = (Sum.inl q, i)) ∨ (∃ c i, z = (gb x.1 c, i)) ∨
      ∃ k h c i, z = (eb k h c, i) := by
  rcases List.mem_append.mp hy with hy | hy
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
    rcases mem_supp_gadOp x.1 x.2 g hz with h | h
    exacts [Or.inl h, Or.inr (Or.inl h)]
  · rcases mem_supp_ecsOf P x.1 x.2.supp hy hz with h | h
    exacts [Or.inl h, Or.inr (Or.inr h)]

end Supp

section FirstPrep

variable {L Q : Type} [DecidableEq Q]

/-- A step of a binary symplectic path keeps the `X` bit of a qubit outside the location. -/
theorem sstep_x_of_notMem {β h p : Bool} {op : Op Q} {w w₁ : (Q → F2) × (Q → F2)} {a : Bool}
    (hs : SStep β h p op w w₁ a) {q : Q} (hq : q ∉ op.supp) : w₁.1 q = w.1 q := by
  cases op with
  | prep q' => exact (hs.2.1 q fun e => hq (by simp [Op.supp, e])).1
  | meas q' => exact (hs.2.1 q fun e => hq (by simp [Op.supp, e])).1
  | cnot a b _ =>
    simp only [Op.supp, List.mem_cons, List.not_mem_nil, or_false, not_or] at hq
    rw [hs.2]
    split_ifs <;> simp [cxz, Function.update_of_ne hq.1, Function.update_of_ne hq.2]
  | wait q' =>
    simp only [Op.supp, List.mem_singleton] at hq
    rw [hs.2]
    split_ifs <;> simp [sxz, hxz, Function.update_of_ne hq]

variable [DecidableEq L]

/-- A step of a binary symplectic path, or its absence at a location of `A`, keeps the `X` bit
of a qubit outside the location. -/
theorem spath_cons_x {β h p : L → Bool} {A : Finset L} {y : L × Op Q} {R : List (L × Op Q)}
    {w w' : (Q → F2) × (Q → F2)} {F : L → Bool} (hs : SPath β h p A (y :: R) w w' F) {q : Q}
    (hq : q ∉ y.2.supp) : ∃ w₁ : (Q → F2) × (Q → F2), w₁.1 q = w.1 q ∧ SPath β h p A R w₁ w' F := by
  unfold SPath at hs
  split_ifs at hs with hA
  · exact ⟨w, rfl, hs.2.2⟩
  · obtain ⟨w₁, hst, hs⟩ := hs
    exact ⟨w₁, sstep_x_of_notMem hst hq, hs⟩

/-- **A first preparation in the basis `Z` is not flipped** by a binary symplectic path whose
`X` bit at its qubit starts at `0`: the flip of a preparation in the basis `Z` reads the `X`
bit of its qubit, which no earlier location changes. -/
theorem flip_fixP_prep_eq_false {had β h p : L → Bool} {A : Finset L} (q : Q) :
    ∀ (R : List (L × Op Q)) (S : Set Q) (T : Finset Q) (w w' : (Q → F2) × (Q → F2))
      (F : L → Bool), PrepFirstH had S R → S ⊆ ↑T → q ∉ T → w.1 q = 0 →
      SPath β h p A R w w' F → ∀ (R₁ R₂ : List (L × Op Q)) (l : L),
      fixP T R = R₁ ++ (l, .prep q) :: R₂ → (∀ y ∈ R₁, y.2 ≠ .prep q) → β l = false →
      F l = false
  | [], _, _, _, _, _, _, _, _, _, _, R₁, R₂, l, hfix, _, _ => by
    simp [fixP] at hfix
  | (l₀, op) :: R, S, T, w, w', F, hP, hST, hqT, hw, hs, R₁, R₂, l, hfix, hne, hβ => by
    have htail : ∀ (S' : Set Q) (T' : Finset Q) (y : L × Op Q) (R₁' : List (L × Op Q)),
        PrepFirstH had S' R → S' ⊆ ↑T' → q ∉ T' → q ∉ op.supp → R₁ = y :: R₁' →
        fixP T' R = R₁' ++ (l, .prep q) :: R₂ → F l = false := by
      intro S' T' y R₁' hP' hST' hqT' hq e hfix'
      obtain ⟨w₁, hw₁, hs⟩ := spath_cons_x hs hq
      exact flip_fixP_prep_eq_false q R S' T' w₁ w' F hP' hST' hqT' (hw₁.trans hw) hs R₁' R₂ l
        hfix' (fun z hz => hne z (e ▸ List.mem_cons_of_mem _ hz)) hβ
    have hfirst : l₀ = l → (op = .prep q ∨ ∃ q', op = .wait q') → F l = false := by
      rintro rfl hop
      unfold SPath at hs
      split_ifs at hs with hA
      · exact hs.1
      · obtain ⟨w₁, hst, -⟩ := hs
        rcases hop with rfl | ⟨q', rfl⟩
        · rw [hst.1, hβ]
          simp [hw, boolOf_zero]
        · exact hst.1
    cases op with
    | prep q' =>
      rcases R₁ with _ | ⟨y, R₁'⟩
      · simp only [fixP, List.nil_append, List.cons.injEq, Prod.mk.injEq, Op.prep.injEq] at hfix
        exact hfirst hfix.1.1 (Or.inl (by rw [hfix.1.2]))
      · simp only [fixP, List.cons_append, List.cons.injEq] at hfix
        have hq' : q' ≠ q := fun e => hne y (by simp) (by rw [← hfix.1, e])
        refine htail (insert q' S) (insert q' T) y R₁' hP ?_ ?_ ?_ rfl hfix.2
        · rw [Finset.coe_insert]
          exact Set.insert_subset_insert hST
        · simp [hqT, hq'.symm]
        · simp [Op.supp, hq'.symm]
    | cnot a c hac =>
      rcases R₁ with _ | ⟨y, R₁'⟩
      · simp [fixP] at hfix
      · simp only [fixP, List.cons_append, List.cons.injEq] at hfix
        have hqa : q ≠ a := fun e => hqT (e ▸ hST hP.1)
        have hqc : q ≠ c := fun e => hqT (e ▸ hST hP.2.1)
        exact htail S T y R₁' hP.2.2 hST hqT (by simp [Op.supp, hqa, hqc]) rfl hfix.2
    | meas q' =>
      rcases R₁ with _ | ⟨y, R₁'⟩
      · simp [fixP] at hfix
      · simp only [fixP, List.cons_append, List.cons.injEq] at hfix
        have hq' : q ≠ q' := fun e => hqT (e ▸ hST hP.1)
        exact htail S T y R₁' hP.2 hST hqT (by simp [Op.supp, hq']) rfl hfix.2
    | wait q' =>
      by_cases hq'T : q' ∈ T
      · rcases R₁ with _ | ⟨y, R₁'⟩
        · simp [fixP, hq'T] at hfix
        · simp only [fixP, hq'T, ↓reduceIte, List.cons_append, List.cons.injEq] at hfix
          have hq' : q ≠ q' := fun e => hqT (e ▸ hq'T)
          exact htail S T y R₁' hP.2 hST hqT (by simp [Op.supp, hq']) rfl hfix.2
      · rcases R₁ with _ | ⟨y, R₁'⟩
        · simp only [fixP, hq'T, ↓reduceIte, List.nil_append, List.cons.injEq,
            Prod.mk.injEq] at hfix
          exact hfirst hfix.1.1 (Or.inr ⟨q', rfl⟩)
        · simp only [fixP, hq'T, ↓reduceIte, List.cons_append, List.cons.injEq] at hfix
          have hq' : q' ≠ q := fun e => hne y (by simp) (by rw [← hfix.1, e])
          refine htail S (insert q' T) y R₁' hP.2 ?_ ?_ ?_ rfl hfix.2
          · rw [Finset.coe_insert]
            exact hST.trans (Set.subset_insert _ _)
          · simp [hqT, hq'.symm]
          · simp [Op.supp, hq'.symm]

end FirstPrep

section Assembly

variable {Out : Type}

/-- The ideal run along a concatenation of programs. -/
theorem runC_append {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (P₁ P₂ : List (L × Op Q)) (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    runC (P₁ ++ P₂) M = P₂.foldl (fun ξ x => slotC x.1 (M x.1) ξ) (runC P₁ M) :=
  List.foldl_append ..

/-- Two frames with equal flips, phases and Pauli operators are equal. -/
theorem PFrame.mk_eq {L Q : Type} {f f' : L → Bool} {c c' : L → Bool → ℂ} {p p' : Pauli Q}
    (h₁ : f = f') (h₂ : c = c') (h₃ : p = p') : PFrame.mk f c p = PFrame.mk f' c' p' := by
  subst h₁ h₂ h₃
  rfl

/-- Running a program split into three consecutive parts. -/
theorem runC_append3 {L Q : Type} [Fintype L] [DecidableEq L] [Fintype Q] [DecidableEq Q]
    (P₀ P₁ P₂ P₃ : List (L × Op Q)) (h : P₀ = P₁ ++ (P₂ ++ P₃))
    (M : L → Bool → Matrix (Q → F2) (Q → F2) ℂ) :
    runC P₀ M = P₃.foldl (fun ξ x => slotC x.1 (M x.1) ξ)
      (P₂.foldl (fun ξ x => slotC x.1 (M x.1) ξ) (runC P₁ M)) := by
  subst h
  simp only [runC, runF, List.foldl_append]

/-- The cells of the preparations of a block of `|0⟩`s in the gadget of a preparation. -/
theorem blockProg_prep {L Q : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))
    (l : L) (q : Q) :
    ∃ Gr, blockProg P (l, Op.prep q) =
      (List.finRange 7).map (fun i => (gs P l (Sum.inl (Sum.inl (0, Sum.inl i))),
        Op.prep ((Sum.inl q : BN Q L (Lnk P)), i))) ++ Gr :=
  ⟨_, by
    simp only [blockProg, gProg, hLabels, pLabels, encLabels, List.map_append, List.map_map,
      List.append_assoc]
    rfl⟩

/-- The operator of type `t` of the word `d` on the data block of `q` fixes the run before the
block of the preparation `l` of `q`. -/
theorem act_pz_prefix (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) (l : E.L) (hl : V.flip l = true) (q : E.Q)
    (P₁ P₂ : List (E.fixC.L × Op E.fixC.Q))
    (hP : E.fixC.prog = P₁ ++ ((l, Op.prep q) : E.fixC.L × Op E.fixC.Q) :: P₂)
    (d : W7) (hd : Exact d false) :
    (⟨0, 0, 0, pz (E.basis l) (qubWord (dataQub E σ q) d)⟩ :
        XFr (sft E.fixC).L (sft E.fixC).Q).toP.act
        (runC (P₁.flatMap (blockProg E.fixC.prog)) (idealM (sft E.fixC))) =
      runC (P₁.flatMap (blockProg E.fixC.prog)) (idealM (sft E.fixC)) := by
  have hPS : PrepFirstS ∅ E.fixC.prog := by
    have h' := prepFirstS_fixP (T := (∅ : Finset E.Q)) (S := ∅) (by simp) hE.prepFirst
    rwa [Finset.coe_empty] at h'
  by_cases hq : ∃ x ∈ P₁, x.2 = Op.prep q
  · have h := act_code_prefix E σ hE P₁ _ hP q hq d hd (E.basis l)
    have hY : (⟨0, 0, 0, pz (E.basis l) (qubWord (dataQub E σ q) d)⟩ :
        XFr (sft E.fixC).L (sft E.fixC).Q).toP = ⟨0, fun _ _ => 1, if E.basis l then
          ⟨0, qubWord (dataQub E σ q) d, 0⟩ else ⟨qubWord (dataQub E σ q) d, 0, 0⟩⟩ :=
      PFrame.mk_eq rfl (funext fun _ => funext fun _ => by
        change F2.sign ℂ (F2.ofBool (false && _)) = 1
        simp) rfl
    rw [hY]
    exact h
  push Not at hq
  cases hb : E.basis l
  · exfalso
    obtain ⟨U, h0, hu, hch⟩ := hV
    have hx0 := pauli_x_eq_zero_of_act hu h0
    have key := flip_fixP_prep_eq_false (had := E.gates) q E.prog ∅ ∅ _ _ V.flip hE
      (by simp) (by simp) (by rw [hx0]; rfl) (spath_of_achain E E.nodup hch) P₁ P₂ l hP hq hb
    rw [hl] at key
    exact Bool.noConfusion key
  have hnot : ∀ x ∈ P₁, q ∉ x.2.supp := fun x hx hqx => by
    by_cases hp : ∃ q', x.2 = .prep q'
    · obtain ⟨q', e⟩ := hp
      rw [e] at hqx
      exact hq x hx (List.mem_singleton.mp hqx ▸ e)
    · push Not at hp
      obtain ⟨A₁, A₂, rfl⟩ := List.append_of_mem hx
      rw [hP, List.append_assoc, List.cons_append] at hPS
      rcases prepared_of_prepFirstS x hp q hqx A₁ _ ∅ hPS with h | ⟨y, hy, e⟩
      · exact h
      · exact hq y (List.mem_append_left _ hy) e
  have hmem : ∀ x ∈ P₁.flatMap (blockProg E.fixC.prog), x ∈ (sft E.fixC).prog := fun x hx => by
    obtain ⟨x', hx', hxb⟩ := List.mem_flatMap.mp hx
    exact List.mem_flatMap.mpr ⟨x', by rw [hP]; exact List.mem_append_left _ hx', hxb⟩
  change (⟨0, 0, 0, ⟨0, qubWord (dataQub E σ q) d, 0⟩⟩ :
      XFr (sft E.fixC).L (sft E.fixC).Q).toP.act _ = _
  have htr : ∀ x ∈ P₁.flatMap (blockProg E.fixC.prog),
      (⟨0, 0, 0, ⟨0, qubWord (dataQub E σ q) d, 0⟩⟩ :
        XFr (sft E.fixC).L (sft E.fixC).Q).toP.Clean x.1 ∧
      PTriv (⟨0, 0, 0, ⟨0, qubWord (dataQub E σ q) d, 0⟩⟩ :
        XFr (sft E.fixC).L (sft E.fixC).Q).toP.pauli (opSupp x.2) := by
    intro x hx
    obtain ⟨x', hx', hxb⟩ := List.mem_flatMap.mp hx
    refine ⟨⟨rfl, funext fun b => ?_⟩, fun z hz => ⟨rfl, ?_⟩⟩
    · change F2.sign ℂ (F2.ofBool (false && _)) = 1
      simp
    · refine qubWord_apply_of_ne d fun i he => ?_
      rcases mem_supp_blockProg _ x' hxb ((mem_opSupp_iff _ _).mp hz) with
        ⟨q', hq', j, rfl⟩ | ⟨c, j, rfl⟩ | ⟨k, h, c, j, rfl⟩
      · have e : q = q' := Sum.inl_injective (congrArg Prod.fst he)
        exact hnot x' hx' (e ▸ hq')
      · exact Sum.inl_ne_inr (congrArg Prod.fst he)
      · exact Sum.inl_ne_inr (congrArg Prod.fst he)
  have key := foldl_slotC_act_of_ptriv _ (idealM (sft E.fixC)) _ (fun x hx b => by
      rw [idealM_eq (sft E.fixC) (hmem x hx)]
      exact isLocalMat_skraus _ _ _ _ _ _) htr cfg0
  have h0 : (⟨0, 0, 0, ⟨0, qubWord (dataQub E σ q) d, 0⟩⟩ :
      XFr (sft E.fixC).L (sft E.fixC).Q).toP.act cfg0 = cfg0 := act_cfg0_z _
  rw [h0] at key
  exact key.symm

/-- The cells of the block of a preparation are those of its block of `|0⟩`s. -/
theorem liveCell_of_prep (E : STower.Circuit Out) (σ : E.L → ℕ) {l : E.L} {q : E.Q}
    (hm : ((l, Op.prep q) : E.fixC.L × Op E.fixC.Q) ∈ E.fixC.prog) :
    liveCell E σ l = prepCell E σ l := by
  have h := opOf_eq' E.fixC hm
  unfold liveCell
  rw [h]

/-- A cell of the preparations of the gadget of a preparation is a cell of `QHam.prepCells`
exactly at the positions `0`, `1`, `3`. -/
theorem prepCell_mem_prepCells (E : STower.Circuit Out) (σ : E.L → ℕ) {l : E.L} {q : E.Q}
    (hm : ((l, Op.prep q) : E.fixC.L × Op E.fixC.Q) ∈ E.fixC.prog) (i : Fin 7) :
    prepCell E σ l i ∈ prepCells E σ ↔ srcs i = true := by
  simp only [prepCells, mem_filter, mem_univ, true_and, srcs, decide_eq_true_eq]
  constructor
  · rintro ⟨x, -, -, i', hi', he⟩
    obtain ⟨-, hg⟩ := gs_inj (Sum.inl.inj he)
    simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at hg
    rw [hg]
    exact hi'
  · intro hi
    exact ⟨_, hm, ⟨q, rfl⟩, i, hi, rfl⟩

/-- The cells of the measurements of the gadgets are no cells of the preparations. -/
theorem prepCell_ne_measCell (E : STower.Circuit Out) (σ : E.L → ℕ) (l l' : E.L) (i j : Fin 7) :
    prepCell E σ l i ≠ measCell E σ l' j := fun h => by
  have := (gs_inj (Sum.inl.inj h)).2
  simp at this

/-- The flip of a cell of a preparation, read through the sources of the encoder. -/
theorem prep_flip_bits (c : Prop) {_ : Decidable c} (a t e : Bool) (h : c ↔ a = true) :
    (if c then false else e) = (if (t + a) = t then boolOf (F2.ofBool e) else false) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, h.mp hc]
    cases t <;> rfl
  · simp only [hc, ↓reduceIte, (Bool.not_eq_true _).mp (mt h.mpr hc)]
    cases t <;> cases e <;> rfl

/-- The phase of a cell, read through the sign bit that a preparation cell carries. -/
theorem cell_sign_bits (c : Prop) {_ : Decidable c} (e b : Bool)
    {_ : Decidable (c ∧ e = true ∧ b = true)}
    {_ : Decidable ((if c then e else false) = true ∧ b = true)} :
    (if c ∧ e = true ∧ b = true then (-1 : ℂ) else 1) =
      if (if c then e else false) = true ∧ b = true then -1 else 1 := by
  by_cases hc : c
  · simp only [hc, true_and, ↓reduceIte]
  · simp only [hc, false_and, ↓reduceIte, Bool.false_eq_true]

/-- The sign bit of a cell of a preparation, read through the sources of the encoder. -/
theorem prep_sign_bits (c : Prop) {_ : Decidable c} (a t e : Bool) (h : c ↔ a = true) :
    (if c then e else false) = (if (t + a) = t then false else boolOf (F2.ofBool e)) := by
  by_cases hc : c
  · simp only [hc, ↓reduceIte, h.mp hc]
    cases t <;> cases e <;> rfl
  · simp only [hc, ↓reduceIte, (Bool.not_eq_true _).mp (mt h.mpr hc)]
    cases t <;> rfl

/-- The flip of the cells of the encoder of a preparation that a stabilizer flips fixes the
ideal run. -/
theorem act_flFrame_prep (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) (l : {l : E.L // IsLive E l})
    (hl : Sum.inl l ∈ flipped E (V.flip, V.pauli.x)) (q : E.Q)
    (hm : ((l.val, Op.prep q) : E.fixC.L × Op E.fixC.Q) ∈ E.fixC.prog) (d : W7)
    (hd : Exact d false) :
    (flFrame E σ (blkT E σ (Sum.inl l) d) (blkX E σ (Sum.inl l) d)).act
        (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)) := by
  have hlf : V.flip l.val = true := by
    exact (Finset.mem_filter.mp (Finset.mem_toList.mp hl)).2
  obtain ⟨P₁, P₂, hP⟩ := List.append_of_mem hm
  set P := E.fixC.prog with hPdef
  set t := E.basis l.val with ht
  set D := sft E.fixC with hD
  set v : D.Q → F2 := qubWord (dataQub E σ q) d with hv
  set T := blkT E σ (Sum.inl l) d with hT
  set lab : Fin 7 → D.L := fun i => gs P l.val (Sum.inl (Sum.inl (0, Sum.inl i))) with hlab
  set G7 : List (D.L × Op D.Q) :=
    (List.finRange 7).map fun i => (lab i, Op.prep (Sum.inl q, i)) with hG7
  obtain ⟨Gr, hG⟩ := blockProg_prep P l.val q
  set Rest : List (D.L × Op D.Q) := Gr ++ P₂.flatMap (blockProg P) with hRest
  set R₁ : List (D.L × Op D.Q) := P₁.flatMap (blockProg P) with hR₁
  have hprog : D.prog = R₁ ++ (G7 ++ Rest) := by
    change P.flatMap (blockProg P) = _
    rw [show P.flatMap (blockProg P) =
        (P₁ ++ ((l.val, Op.prep q) : E.fixC.L × Op E.fixC.Q) :: P₂).flatMap (blockProg P)
      from congrArg (fun R => R.flatMap (blockProg P)) hP, List.flatMap_append, List.flatMap_cons,
      hG, List.append_assoc]
    rfl
  have hnd : ((R₁ ++ (G7 ++ Rest)).map Prod.fst).Nodup := hprog ▸ D.nodup
  rw [List.map_append, List.map_append] at hnd
  have hnd7 : (G7.map Prod.fst).Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
  have hdisj : ∀ s ∈ G7.map Prod.fst, s ∉ Rest.map Prod.fst := fun s hs hs' =>
    (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2 s hs s hs' rfl
  have hM : ∀ y ∈ D.prog, idealM D y.1 =
      fun b => skraus (D.basis y.1) (D.had y.1) (D.ph y.1) (D.dg y.1) y.2 0 b :=
    fun y hy => idealM_eq D hy
  have hmem7 : ∀ y ∈ G7, y ∈ D.prog := fun y hy => by
    rw [hprog]; exact List.mem_append_right _ (List.mem_append_left _ hy)
  have hmemR : ∀ y ∈ Rest, y ∈ D.prog := fun y hy => by
    rw [hprog]; exact List.mem_append_right _ (List.mem_append_right _ hy)
  -- the word on the cells
  have hlive := liveCell_of_prep E σ hm
  have hTl : ∀ i, T (Sum.inl (lab i)) = d i := fun i => by
    change cellWord (liveCell E σ l.val) d (prepCell E σ l.val i) = d i
    rw [hlive]
    exact cellWord_apply (prepCell_injective E σ l.val) d i
  have hT0 : ∀ s, s ∉ G7.map Prod.fst → T (Sum.inl s) = false := fun s hs => by
    change cellWord (liveCell E σ l.val) d (Sum.inl s) = false
    rw [hlive]
    refine cellWord_apply_of_ne d fun i he => hs ?_
    rw [← Sum.inl.inj he]
    exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩
  have hTr : ∀ w, T (Sum.inr w) = false := fun w => by
    change cellWord (liveCell E σ l.val) d (Sum.inr w) = false
    rw [hlive]
    exact cellWord_apply_of_ne d fun i he => Sum.inl_ne_inr he
  have hTm : ∀ l' i, T (measCell E σ l' i) = false := fun l' i => by
    change cellWord (liveCell E σ l.val) d (measCell E σ l' i) = false
    rw [hlive]
    exact cellWord_apply_of_ne d fun j => prepCell_ne_measCell E σ l.val l' j i
  have hpc : ∀ i, (Sum.inl (lab i) : (ftW E σ).L) ∈ prepCells E σ ↔ srcs i = true :=
    prepCell_mem_prepCells E σ hm
  have hv : ∀ i, v (Sum.inl q, i) = F2.ofBool (d i) := fun i =>
    qubWord_apply (c := dataQub E σ q) (fun i j h => congrArg Prod.snd h) d i
  have hv0 : ∀ x : BN E.Q E.L (Lnk P) × Fin 7, x.1 ≠ Sum.inl q → v x = 0 := fun x hx =>
    qubWord_apply_of_ne d fun i he => hx (congrArg Prod.fst he).symm
  -- the frame after the seven preparations
  set F : D.L → Bool := fun s =>
    (fun c : (ftW E σ).L => if c ∈ prepCells E σ then false else T c) (Sum.inl s) with hF
  set A : D.L → Bool := fun s =>
    (fun c : (ftW E σ).L => if c ∈ prepCells E σ then T c else false) (Sum.inl s) with hA
  have hpr := pRun_tprep t D.basis 0 F A (Sum.inl q : BN E.Q E.L (Lnk P)) lab
    (fun _ _ => rfl) v (fun i => by
      change F (lab i) = if t + srcs i = t then boolOf (v (Sum.inl q, i)) else false
      simp only [hF]
      rw [hv, hTl]
      exact prep_flip_bits _ _ _ _ (hpc i)) (fun i => by
      change A (lab i) = if t + srcs i = t then false else boolOf (v (Sum.inl q, i))
      simp only [hA]
      rw [hv, hTl]
      exact prep_sign_bits _ _ _ _ (hpc i))
  have hv' : (fun x : BN E.Q E.L (Lnk P) × Fin 7 => if x.1 = Sum.inl q then
      (if D.basis (lab x.2) = t then 0 else F2.ofBool ((0 : D.L → Bool) (lab x.2))) else v x) = 0 :=
        by
    funext x
    by_cases hx : x.1 = Sum.inl q
    · simp only [hx, ↓reduceIte]
      split_ifs <;> rfl
    · simp only [hx, ↓reduceIte]
      exact hv0 x hx
  have hU := toP_xRun_of_pRun t D.basis D.had D.ph D.dg 0 F A G7 v _ hpr hnd7
  rw [hv'] at hU
  set U : PFrame D.L D.Q := (xRun D.basis D.had D.ph D.dg 0 G7 ⟨0, 0, 0, pz t v⟩).toP with hUdef
  have hx := foldl_slotC_xRun D.basis D.had D.ph D.dg 0 (idealM D) G7 hnd7
    (fun y hy => hM y (hmem7 y hy)) ⟨0, 0, 0, pz t v⟩
    (runC R₁ (idealM D)) (fun _ _ => ⟨rfl, rfl⟩)
  have h1 : (⟨0, 0, 0, pz t v⟩ : XFr D.L D.Q).toP.act (runC R₁ (idealM D)) = runC R₁ (idealM D) :=
    act_pz_prefix E σ hE hV l.val hlf q P₁ P₂ hP d hd
  rw [h1] at hx
  have hpass := foldl_slotC_act_of_ptriv U (idealM D) Rest
    (fun y hy b => by rw [hM y (hmemR y hy)]; exact isLocalMat_skraus _ _ _ _ _ _)
    (fun y hy => by
      have hy7 : y.1 ∉ G7.map Prod.fst := fun h => hdisj y.1 h (List.mem_map_of_mem hy)
      refine ⟨⟨by simp only [hU, hy7, ↓reduceIte],
        funext fun b => by simp only [hU, hy7, false_and, ↓reduceIte]⟩, fun x _ => ?_⟩
      simp only [hU]
      unfold pz
      split_ifs <;> exact ⟨rfl, rfl⟩)
    (List.foldl (fun ξ x => slotC x.1 (idealM D x.1) ξ) (runC R₁ (idealM D)) G7)
  have hfix : U.act (runC D.prog (idealM D)) = runC D.prog (idealM D) := by
    have hrun : runC D.prog (idealM D) = List.foldl (fun ξ x => slotC x.1 (idealM D x.1) ξ)
        (List.foldl (fun ξ x => slotC x.1 (idealM D x.1) ξ)
          (runC R₁ (idealM D)) G7) Rest :=
      runC_append3 _ _ _ _ hprog _
    rw [← hUdef] at hx
    rw [hrun, ← hpass, ← hx]
  have hmc : mCopy E σ T = 0 := funext fun x => Finset.sum_eq_zero fun l' _ =>
    Finset.sum_eq_zero fun i _ => by rw [hTm]; split_ifs <;> rfl
  have hmz : mZ E σ T = 0 := funext fun x => Finset.sum_eq_zero fun l' _ =>
    Finset.sum_eq_zero fun i _ => by rw [hTm]; split_ifs <;> rfl
  have hUf : ∀ s, U.flip s = if s ∈ G7.map Prod.fst then F s else false := fun s => by
    rw [hU]
  have hUc : ∀ s b, U.cph s b =
      if s ∈ G7.map Prod.fst ∧ A s = true ∧ b = true then -1 else 1 := fun s b => by
    rw [hU]
  have hUp : U.pauli = pz t 0 := by rw [hU]; rfl
  have hfr : flFrame E σ T (blkX E σ (Sum.inl l) d) =
      ⟨Sum.elim U.flip fun _ => false, Sum.elim U.cph fun _ _ => 1, U.pauli⟩ := by
    unfold flFrame
    rw [hmc, hmz]
    refine PFrame.mk_eq (funext fun c => ?_) (funext fun c => funext fun b => ?_) ?_
    · rcases c with s | w
      · rw [Sum.elim_inl, hUf]
        by_cases hs : s ∈ G7.map Prod.fst
        · simp only [hs, ↓reduceIte, hF]
        · simp only [hs, ↓reduceIte, hT0 s hs]
          split_ifs <;> rfl
      · simp only [Sum.elim_inr, hTr]
        split_ifs <;> rfl
    · rcases c with s | w
      · rw [Sum.elim_inl, hUc]
        by_cases hs : s ∈ G7.map Prod.fst
        · simp only [hs, true_and, hA]
          exact cell_sign_bits _ _ _
        · simp only [hs, false_and, ↓reduceIte, hT0 s hs, Bool.false_eq_true, and_false]
      · simp only [Sum.elim_inr, hTr, Bool.false_eq_true, false_and, and_false, ↓reduceIte]
    · rw [hUp]
      unfold pz
      split_ifs <;> rfl
  rw [hfr]
  exact act_runC_ftW E σ hE hσ U hfix

end Assembly

section MeasParts

/-- **Seven measurements of a block in the basis `t`**: the operator of type `t` stays, and the
cells are flipped by its bits. -/
theorem pRun_tmeas {L B : Type} [DecidableEq B] (t : Bool) (β g F A : L → Bool) (b : B)
    (lab : Fin 7 → L) (hβ : ∀ i, β (lab i) = t) (hg : ∀ i, g (lab i) = false)
    (v : B × Fin 7 → F2) (hF : ∀ i, F (lab i) = boolOf (v (b, i))) (hA : ∀ i, A (lab i) = false) :
    ∀ is : List (Fin 7), PRun t β g F A (is.map fun i => (lab i, Op.meas (b, i))) v v
  | [] => rfl
  | i :: is => ⟨⟨hβ i, hg i, hF i, hA i⟩, pRun_tmeas t β g F A b lab hβ hg v hF hA is⟩

/-- The word `d` on the seven qubits of a block, as words of the blocks. -/
theorem qubWord_blk {B : Type} [DecidableEq B] (b : B) (d : W7) :
    qubWord (fun i => (b, i)) d = fun r => F2.ofBool (Function.update (0 : B → W7) b d r.1 r.2) :=
      by
  funext ⟨b', j⟩
  simp only [qubWord]
  by_cases hb : b' = b
  · subst hb
    refine (Finset.sum_eq_single j
      (fun i _ hij => ite_eq_right fun e => hij (congrArg Prod.snd e))
      (fun h => absurd (Finset.mem_univ j) h)).trans ?_
    rw [ite_eq_left rfl, Function.update_self]
    rfl
  · refine (Finset.sum_eq_zero fun i _ =>
      ite_eq_right fun e => hb (congrArg Prod.fst e).symm).trans ?_
    rw [Function.update_of_ne hb]
    rfl

/-- The operator of type `t` of the word `d` on a block, as an operator of words of the
blocks. -/
theorem pz_qubWord_blk {B : Type} [DecidableEq B] (t : Bool) (b : B) (d : W7) :
    pz t (qubWord (fun i => (b, i)) d) =
      bw (Function.update 0 b (if t then 0 else d)) (Function.update 0 b (if t then d else 0))
        0 := by
  rw [qubWord_blk]
  have h0 : Function.update (0 : B → W7) b 0 = 0 := Function.update_eq_self b (0 : B → W7)
  cases t
  · simp only [Bool.false_eq_true, ↓reduceIte, h0]
    rfl
  · simp only [↓reduceIte, h0]
    rfl

/-- **The coupling `CNOT`s of a measurement gadget** leave the operator of type `t` of a word on
the ancilla `v` unchanged: the control (`t = false`) or the target (`t = true`) is the data block
`u`, which carries nothing. -/
theorem couple_update {B : Type} [DecidableEq B] (t : Bool) (u v : B) (huv : u ≠ v) (d : W7)
    (is : List (Fin 7)) :
    Function.update (Function.update (0 : B → W7) v (if t then 0 else d)) (if t then u else v)
        (fun j => if j ∈ is then
          Function.update (0 : B → W7) v (if t then 0 else d) (if t then u else v) j +
            Function.update (0 : B → W7) v (if t then 0 else d) (if t then v else u) j
          else Function.update (0 : B → W7) v (if t then 0 else d) (if t then u else v) j) =
        Function.update (0 : B → W7) v (if t then 0 else d) ∧
      Function.update (Function.update (0 : B → W7) v (if t then d else 0)) (if t then v else u)
        (fun j => if j ∈ is then
          Function.update (0 : B → W7) v (if t then d else 0) (if t then v else u) j +
            Function.update (0 : B → W7) v (if t then d else 0) (if t then u else v) j
          else Function.update (0 : B → W7) v (if t then d else 0) (if t then v else u) j) =
        Function.update (0 : B → W7) v (if t then d else 0) := by
  have h0 : Function.update (0 : B → W7) v 0 = 0 := Function.update_eq_self v (0 : B → W7)
  cases t
  · simp only [Bool.false_eq_true, ↓reduceIte, h0, Function.update_self,
      Function.update_of_ne huv, Pi.zero_apply, add_zero, ite_self, Function.update_idem, true_and]
    exact Function.update_eq_self u (0 : B → W7)
  · simp only [↓reduceIte, h0, Function.update_self, Function.update_of_ne huv, Pi.zero_apply,
      add_zero, ite_self, Function.update_idem, and_true]
    exact Function.update_eq_self u (0 : B → W7)

/-- The block of a measurement: `P0` and the coupling `CNOT`s, the measurements of the ancilla,
and the EC gadgets of its qubit. -/
theorem blockProg_meas {Q L : Type} [DecidableEq Q] [DecidableEq L] (P : List (L × Op Q))
    (l : L) (q : Q) :
    blockProg P (l, Op.meas q) =
      (pLabels.map (fun p => (gs P l (Sum.inl p), gadOp l (Op.meas q) (Sum.inl p))) ++
        (List.finRange 7).map fun i =>
          (gs P l (Sum.inr (false, i)), gadOp l (Op.meas q) (Sum.inr (false, i)))) ++
      ((List.finRange 7).map (fun i => (gs P l (Sum.inr (true, i)),
          Op.meas ((gb l 0 : BN Q L (Lnk P)), i))) ++ ecsOf P l [q]) := by
  rw [blockProg, gProg_eq, List.append_assoc]
  rfl

variable {Out : Type}

/-- The cells of the block of a measurement are those of its measurement. -/
theorem liveCell_of_meas (E : STower.Circuit Out) (σ : E.L → ℕ) {l : E.L} {q : E.Q}
    (hm : ((l, Op.meas q) : E.fixC.L × Op E.fixC.Q) ∈ E.fixC.prog) :
    liveCell E σ l = measCell E σ l := by
  have h := opOf_eq' E.fixC hm
  unfold liveCell
  rw [h]

/-- The basis of a measurement. -/
theorem measKind_of_meas (E : STower.Circuit Out) {l : E.L} {q : E.Q}
    (hm : ((l, Op.meas q) : E.fixC.L × Op E.fixC.Q) ∈ E.fixC.prog) :
    measKind E l = some (E.fixC.basis l) := by
  have h := opOf_eq' E.fixC hm
  unfold measKind
  rw [h]

/-- The cells of the measurements of two different locations are different. -/
theorem measCell_ne (E : STower.Circuit Out) (σ : E.L → ℕ) {l l' : E.L} (h : l ≠ l')
    (i j : Fin 7) : measCell E σ l i ≠ measCell E σ l' j := fun he =>
  h (gs_inj (Sum.inl.inj he)).1

/-- The register of a word on the cells of a measurement copies the word onto its measured
ancilla in the basis `Z`. -/
theorem mCopy_cellWord_measCell (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) (d : W7) :
    mCopy E σ (cellWord (measCell E σ l) d) =
      if measKind E l = some false then qubWord (ancQub E σ l) d else 0 := by
  funext x
  refine (Finset.sum_eq_single l (fun l' _ hl' => Finset.sum_eq_zero fun i _ => ?_)
    (fun h => absurd (Finset.mem_univ l) h)).trans ?_
  · rw [cellWord_apply_of_ne d fun j => measCell_ne E σ (Ne.symm hl') j i, bf_false, ite_self]
  · by_cases hk : measKind E l = some false
    · simp only [hk, true_and, ↓reduceIte, cellWord_apply (measCell_injective E σ l)]
      rfl
    · simp only [hk, false_and, ↓reduceIte, Finset.sum_const_zero, Pi.zero_apply]

/-- The register of a word on the cells of a measurement puts the word as `Z` bits on its
measured ancilla in the basis `X`. -/
theorem mZ_cellWord_measCell (E : STower.Circuit Out) (σ : E.L → ℕ) (l : E.L) (d : W7) :
    mZ E σ (cellWord (measCell E σ l) d) =
      if measKind E l = some true then qubWord (ancQub E σ l) d else 0 := by
  funext x
  refine (Finset.sum_eq_single l (fun l' _ hl' => Finset.sum_eq_zero fun i _ => ?_)
    (fun h => absurd (Finset.mem_univ l) h)).trans ?_
  · rw [cellWord_apply_of_ne d fun j => measCell_ne E σ (Ne.symm hl') j i, bf_false, ite_self]
  · by_cases hk : measKind E l = some true
    · simp only [hk, true_and, ↓reduceIte, cellWord_apply (measCell_injective E σ l)]
      rfl
    · simp only [hk, false_and, ↓reduceIte, Finset.sum_const_zero, Pi.zero_apply]

/-- The operator of the frame of the cells of a measurement in the basis `t`. -/
theorem meas_pauli_eq {Q : Type} (t : Bool) (v : Q → F2) :
    (⟨0 + (if some t = some false then v else 0), if some t = some true then v else 0, 0⟩ :
      Pauli Q) = pz t v := by
  cases t <;> simp [pz]

end MeasParts

section MeasMain

variable {Out : Type}

-- The flip of the cells of a measurement does not depend on the stabilizer.
set_option linter.unusedVariables false in
/-- The flip of the cells of a measurement that a stabilizer flips fixes the ideal run. -/
theorem act_flFrame_meas (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) (l : {l : E.L // IsLive E l})
    (hl : Sum.inl l ∈ flipped E (V.flip, V.pauli.x)) (q : E.Q)
    (hm : ((l.val, Op.meas q) : E.fixC.L × Op E.fixC.Q) ∈ E.fixC.prog) (d : W7)
    (hd : Exact d false) :
    (flFrame E σ (blkT E σ (Sum.inl l) d) (blkX E σ (Sum.inl l) d)).act
        (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)) := by
  have hPS : PrepFirstS ∅ E.fixC.prog := by
    have h' := prepFirstS_fixP (T := (∅ : Finset E.Q)) (S := ∅) (by simp) hE.prepFirst
    rwa [Finset.coe_empty] at h'
  have hlive := liveCell_of_meas E σ hm
  have hTe : blkT E σ (Sum.inl l) d = cellWord (measCell E σ l.val) d := by
    change cellWord (liveCell E σ l.val) d = _
    rw [hlive]
  have hbx : blkX E σ (Sum.inl l) d = 0 := rfl
  rw [hTe, hbx]
  obtain ⟨P₁, P₂, hP⟩ := List.append_of_mem hm
  set P := E.fixC.prog with hPdef
  set t := E.fixC.basis l.val with ht
  set D := sft E.fixC with hD
  set b : BN E.Q E.L (Lnk P) := gb l.val 0 with hb
  set G₁ : List (D.L × Op D.Q) :=
    pLabels.map (fun p => (gs P l.val (Sum.inl p), gadOp l.val (Op.meas q) (Sum.inl p))) ++
      (List.finRange 7).map fun i =>
        (gs P l.val (Sum.inr (false, i)), gadOp l.val (Op.meas q) (Sum.inr (false, i)))
    with hG₁
  set lab : Fin 7 → D.L := fun i => gs P l.val (Sum.inr (true, i)) with hlab
  set G₂ : List (D.L × Op D.Q) := (List.finRange 7).map fun i => (lab i, Op.meas (b, i))
    with hG₂
  set Rest : List (D.L × Op D.Q) := ecsOf P l.val [q] ++ P₂.flatMap (blockProg P) with hRest
  set R₁ : List (D.L × Op D.Q) := P₁.flatMap (blockProg P) with hR₁
  have hprog : D.prog = (R₁ ++ G₁) ++ (G₂ ++ Rest) := by
    change P.flatMap (blockProg P) = _
    rw [show P.flatMap (blockProg P) =
        (P₁ ++ ((l.val, Op.meas q) : E.fixC.L × Op E.fixC.Q) :: P₂).flatMap (blockProg P)
      from congrArg (fun R => R.flatMap (blockProg P)) hP, List.flatMap_append, List.flatMap_cons,
      blockProg_meas P l.val q]
    simp only [List.append_assoc]
    rfl
  have hnd : (((R₁ ++ G₁) ++ (G₂ ++ Rest)).map Prod.fst).Nodup := hprog ▸ D.nodup
  simp only [List.map_append] at hnd
  have hnd₂ : (G₂.map Prod.fst).Nodup := (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).1
  have hdisj : ∀ s ∈ G₂.map Prod.fst, s ∉ Rest.map Prod.fst := fun s hs hs' =>
    (List.nodup_append.mp (List.nodup_append.mp hnd).2.1).2.2 s hs s hs' rfl
  have hM : ∀ y ∈ D.prog, idealM D y.1 =
      fun b => skraus (D.basis y.1) (D.had y.1) (D.ph y.1) (D.dg y.1) y.2 0 b :=
    fun y hy => idealM_eq D hy
  have hmem₂ : ∀ y ∈ G₂, y ∈ D.prog := fun y hy => by
    rw [hprog]; exact List.mem_append_right _ (List.mem_append_left _ hy)
  have hmemR : ∀ y ∈ Rest, y ∈ D.prog := fun y hy => by
    rw [hprog]; exact List.mem_append_right _ (List.mem_append_right _ hy)
  have hlP₂ : ∀ x ∈ P₂, x.1 ≠ l.val := by
    have h : (P.map Prod.fst).Nodup := E.fixC.nodup
    rw [hP, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at h
    have hnot : l.val ∉ P₂.map Prod.fst := h.2.1.1
    exact fun x hx e => hnot (List.mem_map.mpr ⟨x, hx, e⟩)
  -- the clean pass up to the measurements
  have hg0 : Good (0 : BN E.Q E.L (Lnk P) → W7) := ⟨fun _ => exact_zero, fun _ => rfl⟩
  have hpre := pas_prefix E hPS P₁ (((l.val, Op.meas q) : E.fixC.L × Op E.fixC.Q) :: P₂) hP 0 0
    hg0 hg0 fun q' h => by simp at h
  have hex : ∀ c : Bool, Exact (if c then 0 else d) false ∧ Exact (if c then d else 0) false := by
    intro c
    cases c
    exacts [⟨hd, exact_zero⟩, ⟨exact_zero, hd⟩]
  have h0 := pas_pOp (β := D.basis) (h := D.had) (p := D.ph) (d := D.dg)
    (fun p => gs P l.val (Sum.inl p)) (gb (Q := E.Q) (Lk := Lnk P) l.val) (gb_injective l.val) t
    (fun _ => rfl) 0 0 0
    (fun _ => ⟨rfl, rfl⟩) _ _ (hex t).1 (hex t).2
  have hqb : (Sum.inl q : BN E.Q E.L (Lnk P)) ≠ b := fun h => Sum.inl_ne_inr h
  have hc := pas_tcnot (β := D.basis) (h := D.had) (p := D.ph) (d := D.dg)
    (fun i => gs P l.val (Sum.inr (false, i))) (Sum.inl q : BN E.Q E.L (Lnk P)) b
    (fun i h => hqb (congrArg Prod.fst h)) t (fun _ => rfl) (if t then b else Sum.inl q)
    (if t then Sum.inl q else b) (by split_ifs <;> rfl) (List.finRange 7)
    (List.nodup_finRange 7) (Function.update 0 b (if t then 0 else d))
    (Function.update 0 b (if t then d else 0)) 0
  obtain ⟨ex, ez⟩ := couple_update t (Sum.inl q : BN E.Q E.L (Lnk P)) b hqb d (List.finRange 7)
  rw [ex, ez] at hc
  have hpas : Pas D.basis D.had D.ph D.dg (R₁ ++ G₁) 1
      (bw (Function.update 0 b (if t then 0 else d)) (Function.update 0 b (if t then d else 0))
        0) :=
    hpre.append (h0.append hc)
  have h1 := act_of_pas D (R₁ ++ G₁) (G₂ ++ Rest) hprog _ hpas
  set v : D.Q → F2 := qubWord (ancQub E σ l.val) d with hv
  have hW : (⟨0, 0, 0, pz t v⟩ : XFr D.L D.Q).toP = ⟨0, fun _ _ => 1,
      bw (Function.update 0 b (if t then 0 else d)) (Function.update 0 b (if t then d else 0))
        0⟩ :=
    PFrame.mk_eq rfl (funext fun _ => funext fun _ => by
      change F2.sign ℂ (F2.ofBool (false && _)) = 1
      simp) (pz_qubWord_blk t b d)
  have h1' : (⟨0, 0, 0, pz t v⟩ : XFr D.L D.Q).toP.act (runC (R₁ ++ G₁) (idealM D)) =
      runC (R₁ ++ G₁) (idealM D) := by
    rw [hW]
    exact h1
  -- the measurements
  have hx := foldl_slotC_xRun D.basis D.had D.ph D.dg 0 (idealM D) G₂ hnd₂
    (fun y hy => hM y (hmem₂ y hy)) ⟨0, 0, 0, pz t v⟩
    (runC (R₁ ++ G₁) (idealM D)) (fun _ _ => ⟨rfl, rfl⟩)
  rw [h1'] at hx
  set F : D.L → Bool := fun s => cellWord (measCell E σ l.val) d (Sum.inl s) with hF
  have hpr := pRun_tmeas t D.basis 0 F (fun _ => false) b lab (fun _ => rfl) (fun _ => rfl) v
    (fun i => by
      change cellWord (measCell E σ l.val) d (measCell E σ l.val i) =
        boolOf (qubWord (ancQub E σ l.val) d (ancQub E σ l.val i))
      rw [cellWord_apply (measCell_injective E σ l.val),
        qubWord_apply (fun i j h => (ancQub_inj h).2)]
      cases d i <;> rfl) (fun _ => rfl) (List.finRange 7)
  have hU := toP_xRun_of_pRun t D.basis D.had D.ph D.dg 0 F (fun _ => false) G₂ v v hpr hnd₂
  set U : PFrame D.L D.Q := (xRun D.basis D.had D.ph D.dg 0 G₂ ⟨0, 0, 0, pz t v⟩).toP
    with hUdef
  -- the rest of the program
  have hpass := foldl_slotC_act_of_ptriv U (idealM D) Rest
    (fun y hy b => by rw [hM y (hmemR y hy)]; exact isLocalMat_skraus _ _ _ _ _ _)
    (fun y hy => by
      have hy2 : y.1 ∉ G₂.map Prod.fst := fun h => hdisj y.1 h (List.mem_map_of_mem hy)
      refine ⟨⟨by simp only [hU, hy2, ↓reduceIte],
        funext fun b => by simp only [hU, hy2, false_and, ↓reduceIte]⟩, fun z hz => ?_⟩
      have hvz : v z = 0 := by
        refine qubWord_apply_of_ne d fun i he => ?_
        have hz' := (mem_opSupp_iff _ _).mp hz
        rcases List.mem_append.mp hy with hy | hy
        · rcases mem_supp_ecsOf P l.val [q] hy hz' with ⟨q', -, j, rfl⟩ | ⟨k, h, c, j, rfl⟩
          · exact Sum.inr_ne_inl (congrArg Prod.fst he)
          · exact Sum.inl_ne_inr (Sum.inr.inj (congrArg Prod.fst he))
        · obtain ⟨x', hx', hxb⟩ := List.mem_flatMap.mp hy
          rcases mem_supp_blockProg _ x' hxb hz' with
            ⟨q', -, j, rfl⟩ | ⟨c, j, rfl⟩ | ⟨k, h, c, j, rfl⟩
          · exact Sum.inr_ne_inl (congrArg Prod.fst he)
          · exact hlP₂ x' hx'
              (congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj (congrArg Prod.fst he)))).symm
          · exact Sum.inl_ne_inr (Sum.inr.inj (congrArg Prod.fst he))
      simp only [hU]
      unfold pz
      split_ifs
      · exact ⟨rfl, hvz⟩
      · exact ⟨hvz, rfl⟩)
    (List.foldl (fun ξ x => slotC x.1 (idealM D x.1) ξ) (runC (R₁ ++ G₁) (idealM D)) G₂)
  have hfix : U.act (runC D.prog (idealM D)) = runC D.prog (idealM D) := by
    have hrun : runC D.prog (idealM D) = List.foldl (fun ξ x => slotC x.1 (idealM D x.1) ξ)
        (List.foldl (fun ξ x => slotC x.1 (idealM D x.1) ξ)
          (runC (R₁ ++ G₁) (idealM D)) G₂) Rest :=
      runC_append3 _ _ _ _ hprog _
    rw [hrun, ← hpass, ← hx]
  -- the frame
  have hUf : ∀ s, U.flip s = if s ∈ G₂.map Prod.fst then F s else false := fun s => by
    rw [hU]
  have hUc : ∀ s e, U.cph s e = 1 := fun s e => by
    rw [hU]
    simp
  have hUp : U.pauli = pz t v := by rw [hU]
  have hmk : measKind E l.val = some t := measKind_of_meas E hm
  have hT0 : ∀ c, (∀ i, measCell E σ l.val i ≠ c) →
      cellWord (measCell E σ l.val) d c = false := fun c h => cellWord_apply_of_ne d h
  have hTp : ∀ c ∈ prepCells E σ, cellWord (measCell E σ l.val) d c = false := fun c hc =>
    hT0 c fun i he => measCell_notMem_prepCells E σ l.val i (he ▸ hc)
  have hfr : flFrame E σ (cellWord (measCell E σ l.val) d) 0 =
      ⟨Sum.elim U.flip fun _ => false, Sum.elim U.cph fun _ _ => 1, U.pauli⟩ := by
    unfold flFrame
    refine PFrame.mk_eq (funext fun c => ?_) (funext fun c => funext fun e => ?_) ?_
    · rcases c with s | w
      · rw [Sum.elim_inl, hUf]
        by_cases hs : s ∈ G₂.map Prod.fst
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hs
          obtain ⟨i, -, rfl⟩ := List.mem_map.mp hy
          rw [ite_eq_left hs]
          exact ite_eq_right (measCell_notMem_prepCells E σ l.val i)
        · have h0 : cellWord (measCell E σ l.val) d (Sum.inl s) = false :=
            hT0 (Sum.inl s) fun i he => hs (by
              rw [← Sum.inl.inj he]
              exact List.mem_map.mpr ⟨_, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, rfl⟩)
          rw [ite_eq_right hs, h0]
          exact ite_self false
      · rw [Sum.elim_inr, hT0 _ fun i he => Sum.inl_ne_inr he]
        exact ite_self false
    · have hl1 : (if c ∈ prepCells E σ ∧ cellWord (measCell E σ l.val) d c = true ∧ e = true
          then (-1 : ℂ) else 1) = 1 := ite_eq_right fun ⟨hc, hT, _⟩ => by
        rw [hTp c hc] at hT
        exact Bool.false_ne_true hT
      rw [hl1]
      rcases c with s | w
      · exact (hUc s e).symm
      · rfl
    · rw [hUp, mCopy_cellWord_measCell, mZ_cellWord_measCell, hmk]
      exact meas_pauli_eq t v
  rw [hfr]
  exact act_runC_ftW E σ hE hσ U hfix

/-- **The flip of the cells of a live location that a stabilizer flips fixes the ideal
run.** -/
theorem act_flFrame_cells (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hE : PrepFirstH E.gates ∅ E.prog) (hσ : IsSched E.prog σ) {Ω : Finset E.L}
    {V : PFrame E.L E.Q} (hV : Stab E Ω V) (l : {l : E.L // IsLive E l})
    (hl : Sum.inl l ∈ flipped E (V.flip, V.pauli.x)) (d : W7) (hd : Exact d false) :
    (flFrame E σ (blkT E σ (Sum.inl l) d) (blkX E σ (Sum.inl l) d)).act
        (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)) := by
  obtain ⟨x, hx, hxl, ⟨q, hq⟩ | ⟨q, hq⟩⟩ := l.property
  · exact act_flFrame_prep E σ hE hσ hV l hl q (by
      obtain ⟨x1, x2⟩ := x
      cases hxl; cases hq; exact hx) d hd
  · exact act_flFrame_meas E σ hE hσ hV l hl q (by
      obtain ⟨x1, x2⟩ := x
      cases hxl; cases hq; exact hx) d hd

end MeasMain

end QHam
