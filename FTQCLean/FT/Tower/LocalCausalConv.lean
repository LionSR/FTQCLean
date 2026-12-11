/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CausalTower
import FTQCLean.FT.Tower.MagicLocal

/-!
# The conversion to two lines with explicit, causal faults

Gottesman, Section 15.2.1: a circuit is made local by moving qubits with SWAP gates before each
two-qubit gate and back after it (`QLocal.conv`), and a Pauli fault anywhere in the block that
replaces a location acts as a Pauli fault of that location (`QLocal.frame_blockD`). The existing
statement chooses that fault by `obtain`, block by block, and the faults of a whole converted
level of the tower with feed-forward by `choose`, record by record (`MLocal.exists_convI_law`);
nothing says that they are *causal* (`DistillTower.CausalG`), which the distillation of magic
states inside the tower needs (`FTQCLean.FT.Tower.DistillTower`). This file makes the fault of
every block explicit and proves it causal.

## The linearity of the frame

The Pauli frame of a Clifford program is additive in its faults and in its initial frame
(`fstepS_add`, `frun_add`; in particular the zero frame without faults stays zero,
`frun_zero_zero`). So the frame of a `CNOT` block run on the frame `s'` with the faults `F'` is
the fault-free frame of the block on `s'` (the `CNOT` on the sites, `QLocal.fFl_cnotBlock`) plus
the frame of the faults `F'` alone, run from the zero frame (`bfr`), which reads `F'` only inside
the block and does not read the Hadamard or phase flags (a block has no wait,
`notWait_cnotBlock`, `frun_flags_irrel`).

## Main statements

* `blkG`, `convG`: the fault of a location produced by the faults of the converted circuit: for a
  `CNOT` from `a` to `b`, the frame `bfr` of the faults of its block read on the sites of `a` and
  `b`; for any other location, the fault of its single converted location.
  `convG_congr` (**locality**): the fault of `l` depends only on the faults of the converted
  locations with parent `l`; `convG_eq_zero`: none if its block has none;
  `convG_reflag`: it does not depend on the flags.
* `frame_blockC`, `frame_progOfC`, `frec_convC`: `QLocal.frame_blockD`, `QLocal.frame_progOf`
  and `QLocal.exists_frec_conv` with the explicit faults `convG`.
* `bornLawI_convC`: the Born rule of the converted circuit on the transported input with the
  faults `F'` is that of the circuit with the faults `convG F'` (`MLocal.bornLawI_conv` made
  explicit).
* `transport_embed`: a register input `σ` on the qubits `ι`, moved to the sites, is the input
  `σ` on the sites of the register, if the register qubits occupy their sites.
* `convJ`, `jgood_convJ`: a level of the tower with injection (`MInj.JLevel`) converted to the
  sites is again a good level (`MInj.JGood`: causal flags, sorted program, causal decoder,
  first waits `FirstOn` on the register sites, `PrepFirstH`, owner ranks), if the walks are
  safe, the locations act on occupants and the register qubits have sites of their own
  (`firstOn_progOf`).
* `convRefJ` (**the causal conversion**): the conversion of a level with causal faults
  (`DistillTower.cnoisy`) is a `LocationRefinement` of the level with causal faults: on every
  logical record the faults `convG (G κ)` reproduce the outcome distribution, are confined to
  the parents of the faulty converted locations, and are causal because a block is owned by the
  owner of its location.

## Restrictions

Pauli faults, the Clifford circuits of `STower` with the Steane code; the conversion of
`QLocal.conv` (walks on sites holding no qubit).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.2, 14.4 and 15.2.1–15.2.3.
-/

open Finset Matrix STower CSSTower HTower ATower QLocal MTower

namespace DLocal

section Lin

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

theorem step_add' (b : Bool) (l : L) (op : Op Q) (g g' : PF) (t t' : PSt Q L) :
    step b l op (g + g') false (t + t') = step b l op g false t + step b l op g' false t' :=
  step_add b l op g g' false false t t'

/-- **A location acts on the Pauli frame additively** in its fault and its input frame. -/
theorem fstepS_add (β h p : Bool) (l : L) (op : Op Q) (f f' : Fault)
    (s s' : PSt Q L × PSt Q L) :
    fstepS β h p l op (f + f') (s + s') = fstepS β h p l op f s + fstepS β h p l op f' s' := by
  cases op with
  | wait q =>
    cases p
    · cases h
      · simp only [fstepS, fstep, pstep, Bool.false_eq_true, ↓reduceIte, Prod.fst_add,
          Prod.snd_add, step_add', Prod.mk_add_mk]
      · simp only [fstepS, fstep, Bool.false_eq_true, ↓reduceIte, Prod.fst_add, Prod.snd_add,
          Prod.mk_add_mk]
        congr 1 <;> ext x <;> simp only [PSt.add_v, PSt.add_r, Pi.add_apply,
          Function.update_apply] <;> split_ifs <;> grind
    · simp only [fstepS, ↓reduceIte, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk]
      congr 1 <;> ext x <;> simp only [PSt.add_v, PSt.add_r, Pi.add_apply,
          Function.update_apply] <;> split_ifs <;> grind
  | prep q => simp only [fstepS, fstep, pstep, Prod.fst_add, Prod.snd_add, step_add',
      Prod.mk_add_mk]
  | cnot a b hab => simp only [fstepS, fstep, pstep, Prod.fst_add, Prod.snd_add, step_add',
      Prod.mk_add_mk]
  | meas q => simp only [fstepS, fstep, pstep, Prod.fst_add, Prod.snd_add, step_add',
      Prod.mk_add_mk]

/-- **The Pauli frame is additive** in the faults and the initial frame (Pauli faults propagate
linearly through Clifford locations). -/
theorem frun_add (β had ph : L → Bool) (F F' : L → Fault) (P : List (L × Op Q)) :
    ∀ s s' : PSt Q L × PSt Q L,
      STower.frun β had ph (F + F') P (s + s') =
        STower.frun β had ph F P s + STower.frun β had ph F' P s' := by
  induction P with
  | nil => intro s s'; rfl
  | cons x P ih =>
    intro s s'
    simp only [STower.frun, List.foldl_cons] at ih ⊢
    rw [Pi.add_apply, fstepS_add, ih]

omit [DecidableEq Q] [DecidableEq L] in
theorem pst_add_zero (s : PSt Q L × PSt Q L) : s + 0 = s := by
  obtain ⟨⟨v, r⟩, ⟨v', r'⟩⟩ := s
  refine Prod.ext (PSt.ext ?_ ?_) (PSt.ext ?_ ?_) <;> simp

omit [DecidableEq Q] [DecidableEq L] in
theorem pst_zero_add (s : PSt Q L × PSt Q L) : 0 + s = s := by
  obtain ⟨⟨v, r⟩, ⟨v', r'⟩⟩ := s
  refine Prod.ext (PSt.ext ?_ ?_) (PSt.ext ?_ ?_) <;> simp

/-- Without faults the zero frame stays zero. -/
theorem frun_zero_zero (β had ph : L → Bool) (P : List (L × Op Q)) :
    STower.frun β had ph 0 P (0 : PSt Q L × PSt Q L) = 0 := by
  have h := frun_add β had ph 0 0 P 0 0
  rw [add_zero, pst_add_zero] at h
  set t := STower.frun β had ph 0 P (0 : PSt Q L × PSt Q L)
  have e1 : t.1.v = t.1.v + t.1.v := congrArg (fun s => s.1.v) h
  have e2 : t.1.r = t.1.r + t.1.r := congrArg (fun s => s.1.r) h
  have e3 : t.2.v = t.2.v + t.2.v := congrArg (fun s => s.2.v) h
  have e4 : t.2.r = t.2.r + t.2.r := congrArg (fun s => s.2.r) h
  rw [left_eq_add] at e1 e2 e3 e4
  exact Prod.ext (PSt.ext e1 e2) (PSt.ext e3 e4)

end Lin

section NoWait

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The Hadamard and phase flags of locations that are not waits are not read** by the Pauli
frame. -/
theorem frun_flags_irrel (β had ph had' ph' : L → Bool) (F : L → Fault) :
    ∀ (Z : List (L × Op Q)), (∀ y ∈ Z, ∀ q, y.2 ≠ .wait q) → ∀ s : PSt Q L × PSt Q L,
      STower.frun β had ph F Z s = STower.frun β had' ph' F Z s
  | [], _, _ => rfl
  | ⟨l, op⟩ :: Z, hZ, s => by
    simp only [STower.frun, List.foldl_cons] at *
    have e : fstepS (β l) (had l) (ph l) l op (F l) s =
        fstepS (β l) (had' l) (ph' l) l op (F l) s := by
      cases op with
      | wait q => exact absurd rfl (hZ _ List.mem_cons_self q)
      | _ => rfl
    rw [e]
    exact frun_flags_irrel β had ph had' ph' F Z (fun y hy => hZ y (List.mem_cons_of_mem _ hy)) _

end NoWait

theorem notWait_cnotBlock {P Q : Type} [DecidableEq P] {σ : Q → P} {path : Q → Q → List P}
    (hs : SafeWalks σ path) {a b : Q} {hab : a ≠ b} (hσ : σ a ≠ σ b) {y : Bool × Op P}
    (hy : y ∈ blockOps σ path (.cnot a b hab)) (q : P) : y.2 ≠ .wait q := by
  simp only [blockOps, List.append_assoc, List.mem_append, List.mem_map, List.mem_singleton]
    at hy
  rcases hy with ⟨p, -, rfl⟩ | ⟨op, hop, rfl⟩ | rfl | ⟨op, hop, rfl⟩
  · simp
  · obtain ⟨e, -, h⟩ := List.mem_flatMap.mp hop
    unfold swapOps at h
    split_ifs at h
    · simp at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp
  · simp [cnotTo, (safe_facts hs hσ).2.2.1]
  · obtain ⟨e, -, h⟩ := List.mem_flatMap.mp hop
    unfold swapOps at h
    split_ifs at h
    · simp at h
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl | rfl | rfl <;> simp

/-! ### The fault of a block, explicitly -/

section Block

variable {P : Type} [Fintype P] [DecidableEq P] {Out : Type} (D : STower.Circuit Out)
  (σ : D.Q → P) (path : D.Q → D.Q → List P)

/-- **The Pauli frame of the faults of a block**, run from the zero frame. -/
noncomputable def bfr (F' : (conv D σ path).L → Fault) (x : D.L × Op D.Q) (hx : x ∈ D.prog) :
    PSt P (conv D σ path).L × PSt P (conv D σ path).L :=
  STower.frun (conv D σ path).basis (fun _ => false) (fun _ => false) F'
    (blockD D σ path x hx) 0

/-- **The fault of a location produced by the faults of its block**: for a `CNOT` from `a` to
`b`, the Pauli frame of the faults of its block (from the zero frame) read on the sites of `a`
and `b`; for any other location, the fault of its single converted location. It depends only on
the faults inside the block (`blkG_congr`). -/
noncomputable def blkG (F' : (conv D σ path).L → Fault) :
    (x : D.L × Op D.Q) → x ∈ D.prog → Fault
  | (l, .cnot a b h), hx =>
    ((((bfr D σ path F' (l, .cnot a b h) hx).1.v (σ a),
        (bfr D σ path F' (l, .cnot a b h) hx).1.v (σ b)), false),
     (((bfr D σ path F' (l, .cnot a b h) hx).2.v (σ a),
        (bfr D σ path F' (l, .cnot a b h) hx).2.v (σ b)), false))
  | (l, .prep _), _ => F' (mainLab D σ path l)
  | (l, .meas _), _ => F' (mainLab D σ path l)
  | (l, .wait _), _ => F' (mainLab D σ path l)

/-- **The fault of a location depends only on the faults of its block.** -/
theorem blkG_congr {F₁ F₂ : (conv D σ path).L → Fault} {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    (h : ∀ z ∈ blockD D σ path x hx, F₁ z.1 = F₂ z.1) :
    blkG D σ path F₁ x hx = blkG D σ path F₂ x hx := by
  obtain ⟨l, op⟩ := x
  have hm : (∀ a b hab, op ≠ .cnot a b hab) → F₁ (mainLab D σ path l) = F₂ (mainLab D σ path l) :=
    fun hop => by
      have := h _ (by rw [blockD_single D σ path hop hx]; exact List.mem_singleton_self _)
      exact this
  cases op with
  | prep q => exact hm fun _ _ _ e => by cases e
  | meas q => exact hm fun _ _ _ e => by cases e
  | wait q => exact hm fun _ _ _ e => by cases e
  | cnot a b hab =>
    have e : bfr D σ path F₁ (l, .cnot a b hab) hx = bfr D σ path F₂ (l, .cnot a b hab) hx :=
      QLocal.frunS_congr _ _ _ (fun y hy => h y hy) _
    simp only [blkG, e]

/-- Without faults in its block, a location has no fault. -/
theorem blkG_zero {x : D.L × Op D.Q} (hx : x ∈ D.prog) : blkG D σ path 0 x hx = 0 := by
  obtain ⟨l, op⟩ := x
  cases op with
  | prep q => rfl
  | meas q => rfl
  | wait q => rfl
  | cnot a b hab =>
    have e : bfr D σ path 0 (l, .cnot a b hab) hx = 0 := frun_zero_zero _ _ _ _
    simp only [blkG, e]
    rfl

theorem bfr_v_notMem (F' : (conv D σ path).L → Fault) {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    {z : P} (hz : ∀ y ∈ blockD D σ path x hx, z ∉ y.2.supp) :
    (bfr D σ path F' x hx).1.v z = false ∧ (bfr D σ path F' x hx).2.v z = false := by
  have := frun_v_notMem (conv D σ path).basis (fun _ => false) (fun _ => false) F'
    (blockD D σ path x hx) 0 hz
  exact this

/-- **A block on the Pauli frame, moved to the sites, with its explicit fault**: the faults of
the converted circuit in the block of `x` act as the fault `blkG` of `x` (`frame_blockD` with
the fault made explicit, by the additivity of the frame, `frun_add`). -/
theorem frame_blockC (F' : (conv D σ path).L → Fault) (hs : SafeWalks σ path)
    {x : D.L × Op D.Q} (hx : x ∈ D.prog) {o : P → Option D.Q}
    (hok : OpOK σ o x.2) (s' : PSt P (conv D σ path).L × PSt P (conv D σ path).L)
    (s : PSt D.Q D.L × PSt D.Q D.L) (h1 : RelV σ o s'.1.v s.1.v) (h2 : RelV σ o s'.2.v s.2.v)
    (hr : RecRel D s' (mainLab D σ path) s) :
      RelV σ (nextOcc σ o x.2) (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (blockD D σ path x hx) s').1.v
        (fstepS (D.basis x.1) (D.had x.1) (D.ph x.1) x.1 x.2 (blkG D σ path F' x hx) s).1.v ∧
      RelV σ (nextOcc σ o x.2) (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (blockD D σ path x hx) s').2.v
        (fstepS (D.basis x.1) (D.had x.1) (D.ph x.1) x.1 x.2 (blkG D σ path F' x hx) s).2.v ∧
      RecRel D (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (blockD D σ path x hx) s') (mainLab D σ path)
        (fstepS (D.basis x.1) (D.had x.1) (D.ph x.1) x.1 x.2 (blkG D σ path F' x hx) s) := by
  obtain ⟨l, op⟩ := x
  have single : (∀ a b hab, op ≠ .cnot a b hab) →
      RelV σ (nextOcc σ o op) (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (blockD D σ path (l, op) hx) s').1.v
        (fstepS (D.basis l) (D.had l) (D.ph l) l op (F' (mainLab D σ path l)) s).1.v ∧
      RelV σ (nextOcc σ o op) (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (blockD D σ path (l, op) hx) s').2.v
        (fstepS (D.basis l) (D.had l) (D.ph l) l op (F' (mainLab D σ path l)) s).2.v ∧
      RecRel D (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (blockD D σ path (l, op) hx) s') (mainLab D σ path)
        (fstepS (D.basis l) (D.had l) (D.ph l) l op (F' (mainLab D σ path l)) s) := by
    intro hop
    rw [blockD_single D σ path hop hx]
    have hb : (conv D σ path).basis (mainLab D σ path l) = D.basis l := by simp [mainLab]
    have hh : (conv D σ path).had (mainLab D σ path l) = D.had l := by simp [mainLab]
    have hp : (conv D σ path).ph (mainLab D σ path l) = D.ph l := by simp [mainLab]
    change RelV σ _ (fstepS ((conv D σ path).basis (mainLab D σ path l)) _ _ _ _ _ s').1.v _ ∧
      RelV σ _ (fstepS ((conv D σ path).basis (mainLab D σ path l)) _ _ _ _ _ s').2.v _ ∧
      RecRel D (fstepS ((conv D σ path).basis (mainLab D σ path l)) _ _ _ _ _ s') _ _
    rw [hb, hh, hp]
    obtain ⟨e1, e2, e3, e4⟩ := fstepS_mapOp hok (D.basis l) (D.had l) (D.ph l) l
      (mainLab D σ path l) (F' (mainLab D σ path l)) h1 h2 (hr l).1 (hr l).2
    refine ⟨e1, e2, fun l' => ?_⟩
    by_cases hl : l' = l
    · subst hl; exact ⟨e3, e4⟩
    · have hm : mainLab D σ path l' ≠ mainLab D σ path l :=
        fun h => hl (mainLab_injective D σ path h)
      obtain ⟨f1, f2⟩ := fstepS_r_of_ne (D.basis l) (D.had l) (D.ph l) hm (mapOp σ op)
        (F' (mainLab D σ path l)) s'
      obtain ⟨g1, g2⟩ := fstepS_r_of_ne (D.basis l) (D.had l) (D.ph l) hl op
        (F' (mainLab D σ path l)) s
      exact ⟨f1.trans ((hr l').1.trans g1.symm), f2.trans ((hr l').2.trans g2.symm)⟩
  cases op with
  | prep q => exact single fun _ _ _ h => by cases h
  | meas q => exact single fun _ _ _ h => by cases h
  | wait q => exact single fun _ _ _ h => by cases h
  | cnot a b hab =>
    obtain ⟨ha, hb⟩ := hok
    have hσ : σ a ≠ σ b := fun h => hab (Option.some_injective _ (ha.symm.trans (h ▸ hb)))
    obtain ⟨-, -, -, hav, -⟩ := safe_facts hs hσ
    set Z := blockD D σ path (l, .cnot a b hab) hx
    have hmZ : ∀ y ∈ Z, (y.1.val.2.1, y.2) ∈ blockOps σ path (.cnot a b hab) := fun y hy => by
      rw [← map_flag_blockD D σ path (l, .cnot a b hab) hx]
      exact List.mem_map_of_mem (f := fun z : Lab D σ path × Op P => (z.1.val.2.1, z.2)) hy
    set t' := STower.frun (conv D σ path).basis (conv D σ path).had (conv D σ path).ph F' Z s'
    set t0 := bfr D σ path F' (l, .cnot a b hab) hx
    have hrec := frun_r_noMeas (conv D σ path).basis (conv D σ path).had (conv D σ path).ph F'
      Z s' fun y hy => noMeas_cnotBlock (hmZ y hy)
    have hD : ∀ g : Fault, fstepS (D.basis l) (D.had l) (D.ph l) l (.cnot a b hab) g s =
        pstep (D.basis l) l (.cnot a b hab) g false s := fun _ => rfl
    have hrecD : ∀ g : Fault, RecRel D t' (mainLab D σ path)
        (fstepS (D.basis l) (D.had l) (D.ph l) l (.cnot a b hab) g s) := by
      intro g l'
      rw [hD, pstep]
      cases hβ : D.basis l <;>
        simp only [step, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte] <;>
        exact ⟨hrec.1 ▸ (hr l').1, hrec.2 ▸ (hr l').2⟩
    -- the fault-free block acts as the `CNOT` on the sites
    have hfl := frun_flags (Λ := Lab D σ path) (conv D σ path).basis (conv D σ path).had
      (conv D σ path).ph
      (fun y : Lab D σ path => y.val.2.1) (D.basis l) 0 Z (fun y hy => by
        have hl := label_of_mem_blockD D σ path hy
        refine ⟨rfl, noMeas_cnotBlock (hmZ y hy), fun h => ⟨?_, ?_⟩, fun h => ?_⟩
        · simp [h, hl]
        · have hy' := hmZ y hy
          rw [show y.1.val.2.1 = true from h] at hy'
          refine ⟨_, _, (safe_facts hs hσ).2.2.1, (flagged_cnotBlock hy').trans ?_⟩
          simp [cnotTo, (safe_facts hs hσ).2.2.1]
        · simp [show y.1.val.2.1 = false from h]) s'
    have hZm : Z.map (fun z => (z.1.val.2.1, z.2)) = blockOps σ path (.cnot a b hab) :=
      map_flag_blockD D σ path (l, .cnot a b hab) hx
    rw [hZm] at hfl
    set t1 := STower.frun (conv D σ path).basis (conv D σ path).had (conv D σ path).ph 0 Z s'
    have hv1 : t1.1.v = fFl (D.basis l) false (blockOps σ path (.cnot a b hab)) s'.1.v :=
      congrArg (fun s => s.1.v) hfl
    have hv2 : t1.2.v = fFl (!D.basis l) true (blockOps σ path (.cnot a b hab)) s'.2.v :=
      congrArg (fun s => s.2.v) hfl
    -- additivity: the frame of the block is the fault-free frame plus the frame of the faults
    have hlin : t' = t1 + t0 := by
      have := frun_add (conv D σ path).basis (conv D σ path).had (conv D σ path).ph 0 F' Z s' 0
      rw [zero_add, pst_add_zero] at this
      refine this.trans (congrArg (t1 + ·) ?_)
      exact frun_flags_irrel _ _ _ _ _ _ _ (fun y hy q => notWait_cnotBlock hs hσ (hmZ y hy) q) _
    -- the frame of the faults vanishes off the sites of `a` and `b`
    have hoff : ∀ q, o (σ q) = some q → q ≠ a → q ≠ b →
        t0.1.v (σ q) = false ∧ t0.2.v (σ q) = false := by
      intro q hq hqa hqb
      refine bfr_v_notMem D σ path F' hx fun y hy hmem => ?_
      rcases supp_cnotBlock (hmZ y hy) hmem with h | h | h
      · exact hqa ((occ_eq_iff hq ha).mp h)
      · exact hqb ((occ_eq_iff hq hb).mp h)
      · exact hav q h
    have hgen : ∀ (β ba : Bool) (u' : P → Bool) (u : D.Q → Bool) (c0 : P → Bool),
        RelV σ o u' u →
        (∀ q, o (σ q) = some q → q ≠ a → q ≠ b → c0 (σ q) = false) →
        RelV σ o (fFl β ba (blockOps σ path (.cnot a b hab)) u' + c0)
          (fun z => fv β (.cnot a b hab) u z + (if z = a then c0 (σ a) else false) +
            (if z = b then c0 (σ b) else false)) := by
      intro β ba u' u c0 hu hc0 q hq
      rw [Pi.add_apply, fFl_cnotBlock hs hab hσ _ _ _ (hav q)]
      have e := (hu.fv_cnot ha hb hab hσ β) q hq
      rw [e]
      by_cases hqa : q = a
      · subst hqa
        simp [hab]
      · by_cases hqb : q = b
        · subst hqb
          simp [hqa]
        · simp [hqa, hqb, hc0 q hq hqa hqb]
    have hg : blkG D σ path F' (l, .cnot a b hab) hx =
        (((t0.1.v (σ a), t0.1.v (σ b)), false), ((t0.2.v (σ a), t0.2.v (σ b)), false)) := rfl
    refine ⟨?_, ?_, hrecD _⟩
    · rw [hlin, hD, pstep, hg]
      simp only [step_cnot_fault]
      rw [show (t1 + t0).1.v = t1.1.v + t0.1.v from rfl, hv1]
      exact hgen (D.basis l) false s'.1.v s.1.v t0.1.v h1 fun q hq hqa hqb =>
        (hoff q hq hqa hqb).1
    · rw [hlin, hD, pstep, hg]
      simp only [step_cnot_fault]
      rw [show (t1 + t0).2.v = t1.2.v + t0.2.v from rfl, hv2]
      exact hgen (!D.basis l) true s'.2.v s.2.v t0.2.v h2 fun q hq hqa hqb =>
        (hoff q hq hqa hqb).2

end Block

/-! ### The faults of the converted program, explicitly -/

section Prog

variable {P : Type} [Fintype P] [DecidableEq P] {Out : Type} (D : STower.Circuit Out)
  (σ : D.Q → P) (path : D.Q → D.Q → List P)

theorem exists_entry (l : D.L) : ∃ x ∈ D.prog, x.1 = l := List.mem_map.mp (D.complete l)

/-- The location of the program with the label `l`. -/
noncomputable def entry (l : D.L) : D.L × Op D.Q := Classical.choose (exists_entry D l)

theorem entry_mem (l : D.L) : entry D l ∈ D.prog := (Classical.choose_spec (exists_entry D l)).1

theorem entry_fst (l : D.L) : (entry D l).1 = l := (Classical.choose_spec (exists_entry D l)).2

theorem entry_eq {x : D.L × Op D.Q} (hx : x ∈ D.prog) : entry D x.1 = x :=
  List.inj_on_of_nodup_map D.nodup (entry_mem D x.1) hx (entry_fst D x.1)

/-- **The faults of `D` produced by the faults `F'` of the converted circuit**: the fault of a
location is the explicit fault `blkG` of its block. -/
noncomputable def convG (F' : (conv D σ path).L → Fault) (l : D.L) : Fault :=
  blkG D σ path F' (entry D l) (entry_mem D l)

theorem blkG_eq (F' : (conv D σ path).L → Fault) :
    ∀ {x y : D.L × Op D.Q} (_ : x = y) (hx : x ∈ D.prog) (hy : y ∈ D.prog),
      blkG D σ path F' x hx = blkG D σ path F' y hy
  | _, _, rfl, _, _ => rfl

theorem convG_of_mem (F' : (conv D σ path).L → Fault) {x : D.L × Op D.Q} (hx : x ∈ D.prog) :
    convG D σ path F' x.1 = blkG D σ path F' x hx :=
  blkG_eq D σ path F' (entry_eq D hx) _ _

omit [Fintype P] in
theorem entry_block {l : D.L} {z : Lab D σ path × Op P}
    (hz : z ∈ blockD D σ path (entry D l) (entry_mem D l)) : z.1.val.1 = l :=
  (label_of_mem_blockD D σ path hz).trans (entry_fst D l)

/-- **The fault of a location reads only the faults of its block**: of the converted locations
with parent `l`. -/
theorem convG_congr {F₁ F₂ : (conv D σ path).L → Fault} {l : D.L}
    (h : ∀ y : (conv D σ path).L, y.val.1 = l → F₁ y = F₂ y) :
    convG D σ path F₁ l = convG D σ path F₂ l :=
  blkG_congr D σ path _ fun z hz => h z.1 (entry_block D σ path hz)

/-- **A location without faults in its block has no fault.** -/
theorem convG_eq_zero {F' : (conv D σ path).L → Fault} {l : D.L}
    (h : ∀ y : (conv D σ path).L, y.val.1 = l → F' y = 0) : convG D σ path F' l = 0 :=
  (convG_congr D σ path (F₂ := 0) h).trans (blkG_zero D σ path _)

/-- **The Pauli frame of the converted circuit, moved to the sites, with explicit faults**: the
faults of the converted program of `R` act as the faults `convG` of `R`. -/
theorem frame_progOfC (F' : (conv D σ path).L → Fault) (hs : SafeWalks σ path) :
    ∀ (R : List (D.L × Op D.Q)) (hR : ∀ x ∈ R, x ∈ D.prog) (o : P → Option D.Q),
      OccOK σ o R →
      ∀ (s' : PSt P (conv D σ path).L × PSt P (conv D σ path).L)
        (s : PSt D.Q D.L × PSt D.Q D.L), RelV σ o s'.1.v s.1.v → RelV σ o s'.2.v s.2.v →
      RecRel D s' (mainLab D σ path) s →
        RelV σ (finalOcc σ o R) (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (progOf D σ path R hR) s').1.v
          (STower.frun D.basis D.had D.ph (convG D σ path F') R s).1.v ∧
        RelV σ (finalOcc σ o R) (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (progOf D σ path R hR) s').2.v
          (STower.frun D.basis D.had D.ph (convG D σ path F') R s).2.v ∧
        RecRel D (STower.frun (conv D σ path).basis (conv D σ path).had
          (conv D σ path).ph F' (progOf D σ path R hR) s') (mainLab D σ path)
          (STower.frun D.basis D.had D.ph (convG D σ path F') R s)
  | [], _, _, _, s', s, h1, h2, hr => ⟨h1, h2, hr⟩
  | x :: R, hR, o, hok, s', s, h1, h2, hr => by
    obtain ⟨hok1, hok2⟩ := hok
    have hx := hR x List.mem_cons_self
    obtain ⟨e1, e2, e3⟩ := frame_blockC D σ path F' hs hx hok1 s' s h1 h2 hr
    rw [← convG_of_mem D σ path F' hx] at e1 e2 e3
    obtain ⟨f1, f2, f3⟩ := frame_progOfC F' hs R
      (fun y hy => hR y (List.mem_cons_of_mem _ hy)) (nextOcc σ o x.2) hok2 _ _ e1 e2 e3
    rw [progOf_cons]
    erw [STower.frun_append]
    exact ⟨f1, f2, f3⟩

/-- **The frame records of the converted circuit** are those of `D` with the explicit faults
`convG`. -/
theorem frec_convC (F' : (conv D σ path).L → Fault) (hs : SafeWalks σ path)
    (o₀ : P → Option D.Q) (hocc : OccOK σ o₀ D.prog) (l : D.L) :
    STower.Circuit.frec (conv D σ path) F' (mainLab D σ path l) =
      STower.Circuit.frec D (convG D σ path F') l := by
  obtain ⟨-, -, h3⟩ := frame_progOfC D σ path F' hs D.prog (fun _ h => h) o₀ hocc
    0 0 (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => ⟨rfl, rfl⟩)
  have hb : (conv D σ path).basis (mainLab D σ path l) = D.basis l := by simp [mainLab]
  obtain ⟨r1, r2⟩ := h3 l
  change (if (conv D σ path).basis (mainLab D σ path l) then _ else _) =
    (if D.basis l then _ else _)
  rw [hb]
  split_ifs
  · exact r2
  · exact r1

/-- **The Born rule of the converted circuit on the transported input, with explicit faults**:
with the faults `F'` it is the Born rule of `D` on its input with the faults `convG F'`
(`MLocal.bornLawI_conv` with the faults made explicit). -/
theorem bornLawI_convC [DecidableEq Out] (hs : SafeWalks σ path) (o₀ : P → Option D.Q)
    (hWF : WF σ o₀) (hocc : OccOK σ o₀ D.prog) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (F' : (conv D σ path).L → Fault) :
    bornLawI (conv D σ path) (MLocal.transport σ o₀ ρ) F' =
      bornLawI D ρ (convG D σ path F') := by
  classical
  set G := convG D σ path F'
  set g : (Lab D σ path → Bool) → D.L → Bool := fun r' l => r' (mainLab D σ path l)
  set f : (Lab D σ path → Bool) → ℝ := recDistI (conv D σ path) (MLocal.transport σ o₀ ρ) F'
  let μ : (D.L → Bool) → ℝ := fun r => ∑ r' with g r' = r, f r'
  have hμ : μ = recDistI D ρ G := by
    refine eq_of_fhat_eq fun a => ?_
    have hfr' : g (STower.Circuit.frec (conv D σ path) F') = STower.Circuit.frec D G :=
      funext (frec_convC D σ path F' hs o₀ hocc)
    calc fhat μ a = ∑ r', f r' * chiR a (g r') := by
          unfold fhat
          simp only [μ, Finset.sum_mul]
          rw [← Finset.sum_fiberwise Finset.univ g fun r' => f r' * chiR a (g r')]
          refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' hr' => ?_
          rw [(Finset.mem_filter.mp hr').2]
      _ = fhat f (extA D σ path a) := by
          unfold fhat
          simp only [chiR_extA, g]
      _ = chiR a (STower.Circuit.frec D G) * fhat (recDistI D ρ 0) a := by
          simp only [f]
          rw [recDistI_shift (conv D σ path) _ F', fhat_shift, chiR_extA,
            MLocal.fhat_recDistI_conv D σ path hs o₀ hWF hocc ρ]
          exact congrArg (fun r => chiR a r * _) hfr'
      _ = fhat (recDistI D ρ G) a := by
          rw [recDistI_shift D ρ G, fhat_shift]
  funext x
  rw [bornLawI_eq, bornLawI_eq, ← hμ]
  rw [← Finset.sum_fiberwise Finset.univ g]
  refine Finset.sum_congr rfl fun r _ => ?_
  simp only [μ]
  split_ifs with hx
  · refine Finset.sum_congr rfl fun r' hr' => ?_
    have : (conv D σ path).readout r' = x := by
      change D.readout (g r') = x
      rw [(Finset.mem_filter.mp hr').2, hx]
    exact ite_eq_left this
  · refine Finset.sum_eq_zero fun r' hr' => ?_
    have : (conv D σ path).readout r' ≠ x := by
      change D.readout (g r') ≠ x
      rw [(Finset.mem_filter.mp hr').2]
      exact hx
    simp [this]

omit [Fintype P] in
theorem blockD_reflag {Out' : Type} (had ph : D.L → Bool) (ro : (D.L → Bool) → Out')
    (x : D.L × Op D.Q) (hx : x ∈ D.prog) :
    blockD (reflag D had ph ro) σ path x hx = blockD D σ path x hx := rfl

theorem blkG_reflag {Out' : Type} (had ph : D.L → Bool) (ro : (D.L → Bool) → Out')
    (F' : (conv D σ path).L → Fault) :
    ∀ (x : D.L × Op D.Q) (hx : x ∈ (reflag D had ph ro).prog) (hx' : x ∈ D.prog),
      blkG (reflag D had ph ro) σ path F' x hx = blkG D σ path F' x hx'
  | (_, .prep _), _, _ => rfl
  | (_, .meas _), _, _ => rfl
  | (_, .wait _), _, _ => rfl
  | (_, .cnot _ _ _), _, _ => rfl

theorem convG_reflag {Out' : Type} (had ph : D.L → Bool) (ro : (D.L → Bool) → Out')
    (F' : (conv D σ path).L → Fault) :
    convG (reflag D had ph ro) σ path F' = convG D σ path F' :=
  funext fun l => blkG_reflag D σ path had ph ro F' (entry D l) (entry_mem D l) (entry_mem D l)

end Prog

/-! ### The register on its sites -/

section Embed

variable {R Q P : Type} [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] [Fintype P]
  [DecidableEq P] {st : Q → P} {o : P → Option Q} {ι : R → Q}

omit [Fintype R] [DecidableEq R] [Fintype Q] [DecidableEq Q] [Fintype P] [DecidableEq P] in
theorem pushF_ext (hWF : WF st o) (hι : Function.Injective (st ∘ ι))
    (hocc : ∀ r, o (st (ι r)) = some (ι r)) (t : R → F2) :
    MLocal.pushF o (MInj.ext ι t) = MInj.ext (st ∘ ι) t := by
  have hι' : Function.Injective ι := hι.of_comp
  funext p
  unfold MLocal.pushF
  rcases h : o p with _ | q
  · refine (MInj.ext_off t fun ⟨r, hr⟩ => ?_).symm
    have := hocc r
    rw [Function.comp_apply] at hr
    rw [hr, h] at this
    cases this
  · have hp : st q = p := hWF p q h
    simp only [Option.elim_some]
    by_cases hq : q ∈ Set.range ι
    · obtain ⟨r, rfl⟩ := hq
      rw [← hp]
      have e1 := congrFun (MInj.ext_comp hι' t) r
      have e2 := congrFun (MInj.ext_comp hι t) r
      simp only [Function.comp_apply] at e1 e2
      rw [e1, e2]
    · rw [MInj.ext_off t hq]
      refine (MInj.ext_off t fun ⟨r, hr⟩ => hq ⟨r, ?_⟩).symm
      have := hocc r
      rw [Function.comp_apply] at hr
      rw [hr, h] at this
      exact (Option.some_injective _ this).symm

omit [Fintype R] [DecidableEq R] [DecidableEq P] in
theorem tKraus_mul_isoM (hWF : WF st o) (hι : Function.Injective (st ∘ ι))
    (hocc : ∀ r, o (st (ι r)) = some (ι r)) (y : {q // ¬ MLocal.Occ st o q} → F2) :
    MLocal.tKraus st o y * MInj.isoM ι = if y = 0 then MInj.isoM (st ∘ ι) else 0 := by
  have hoff : ∀ (t : R → F2) (q : {q // ¬ MLocal.Occ st o q}), MInj.ext ι t q = 0 := by
    intro t q
    refine MInj.ext_off t fun ⟨r, hr⟩ => q.property ?_
    rw [← hr]
    exact hocc r
  ext s t
  rw [Matrix.mul_apply, Finset.sum_eq_single (MInj.ext ι t)]
  · simp only [MLocal.tKraus, MInj.isoM, Matrix.of_apply, ite_true, mul_one]
    rw [pushF_ext hWF hι hocc]
    by_cases hy : y = 0
    · subst hy
      simp [hoff]
      rfl
    · have hc : ¬ ∀ q : {q // ¬ MLocal.Occ st o q}, MInj.ext ι t q = y q := fun h =>
        hy (funext fun q => (h q).symm.trans (hoff t q))
      have h1 : (if y = 0 then MInj.isoM (st ∘ ι) else (0 : Matrix (P → F2) (R → F2) ℂ)) = 0 := by
        simp [hy]
      rw [h1, Matrix.zero_apply]
      exact ite_eq_right_iff.mpr fun h => absurd h hc
  · intro u _ hu
    simp [MInj.isoM, hu]
  · simp

omit [DecidableEq P] in
/-- **The register moved to its sites**: the transport of the input `σ` of the register on the
qubits `ι` (the other qubits in `|0⟩`) is the input `σ` on the sites of the register, if the
register qubits occupy their (distinct) sites. -/
theorem transport_embed (hWF : WF st o) (hι : Function.Injective (st ∘ ι))
    (hocc : ∀ r, o (st (ι r)) = some (ι r)) (σR : Matrix (R → F2) (R → F2) ℂ) :
    MLocal.transport st o (MInj.embed ι σR) = MInj.embed (st ∘ ι) σR := by
  have key : ∀ y, MLocal.tKraus st o y * MInj.embed ι σR * (MLocal.tKraus st o y)ᴴ =
      if y = 0 then MInj.embed (st ∘ ι) σR else 0 := by
    intro y
    have e : MLocal.tKraus st o y * MInj.embed ι σR * (MLocal.tKraus st o y)ᴴ =
        (MLocal.tKraus st o y * MInj.isoM ι) * σR * (MLocal.tKraus st o y * MInj.isoM ι)ᴴ := by
      rw [MInj.embed, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [e, tKraus_mul_isoM hWF hι hocc]
    split_ifs
    · rfl
    · simp
  unfold MLocal.transport
  simp only [key]
  rw [Finset.sum_ite_eq' Finset.univ (0 : {q // ¬ MLocal.Occ st o q} → F2)]
  simp

end Embed

/-! ### First locations on converted programs -/

section FirstConv

variable {P : Type} [DecidableEq P] {Out : Type} (D : STower.Circuit Out)
  (σ : D.Q → P) (path : D.Q → D.Q → List P)

/-- **The sites of the block of a location acting on occupants**: those of its qubits and of
its walk, which holds no qubit. -/
theorem supp_blockD (hs : SafeWalks σ path) {x : D.L × Op D.Q} (hx : x ∈ D.prog)
    {o : P → Option D.Q} (hok : OpOK σ o x.2) {z : Lab D σ path × Op P}
    (hz : z ∈ blockD D σ path x hx) {p : P} (hp : p ∈ z.2.supp) :
    (∃ q ∈ x.2.supp, p = σ q) ∨ ∀ d, σ d ≠ p := by
  obtain ⟨l, op⟩ := x
  have hmZ : (z.1.val.2.1, z.2) ∈ blockOps σ path op := by
    rw [← map_flag_blockD D σ path (l, op) hx]
    exact List.mem_map_of_mem (f := fun z : Lab D σ path × Op P => (z.1.val.2.1, z.2)) hz
  cases op with
  | cnot a b hab =>
    obtain ⟨ha, hb⟩ := hok
    have hσ : σ a ≠ σ b := fun h => hab (Option.some_injective _ (ha.symm.trans (h ▸ hb)))
    rcases supp_cnotBlock hmZ hp with h | h | h
    · exact Or.inl ⟨a, by simp [Op.supp], h⟩
    · exact Or.inl ⟨b, by simp [Op.supp], h⟩
    · exact Or.inr fun d hd => (hs a b hσ).2 d (hd ▸ h)
  | prep q =>
    simp only [blockOps, List.mem_singleton, Prod.mk.injEq] at hmZ
    rw [hmZ.2] at hp
    simp only [Op.supp, List.mem_singleton] at hp
    exact Or.inl ⟨q, by simp [Op.supp], hp⟩
  | meas q =>
    simp only [blockOps, List.mem_singleton, Prod.mk.injEq] at hmZ
    rw [hmZ.2] at hp
    simp only [Op.supp, List.mem_singleton] at hp
    exact Or.inl ⟨q, by simp [Op.supp], hp⟩
  | wait q =>
    simp only [blockOps, List.mem_singleton, Prod.mk.injEq] at hmZ
    rw [hmZ.2] at hp
    simp only [Op.supp, List.mem_singleton] at hp
    exact Or.inl ⟨q, by simp [Op.supp], hp⟩

/-- **The first location on a qubit with a site of its own stays first on its site** after the
conversion. -/
theorem firstOn_progOf (hs : SafeWalks σ path) {q : D.Q} {s : D.L}
    (hq : ∀ q', σ q' = σ q → q' = q) :
    ∀ (R : List (D.L × Op D.Q)) (hR : ∀ x ∈ R, x ∈ D.prog) (o : P → Option D.Q),
      OccOK σ o R → MInj.FirstOn q s R →
        MInj.FirstOn (σ q) (mainLab D σ path s) (progOf D σ path R hR)
  | [], _, _, _, h => by
    obtain ⟨P1, P2, he, -⟩ := h
    simp at he
  | x :: R, hR, o, hok, h => by
    rw [progOf_cons]
    rcases h.cases with rfl | ⟨hx, h⟩
    · rw [blockD_single D σ path (fun _ _ _ e => by cases e)]
      exact MInj.FirstOn.head _ _ _
    · refine MInj.FirstOn.prepend (fun z hz hzq => ?_) (firstOn_progOf hs hq R _ _ hok.2 h)
      rcases supp_blockD D σ path hs _ hok.1 hz hzq with ⟨q', hq', he⟩ | h'
      · exact hx (hq q' he.symm ▸ hq')
      · exact h' q rfl

end FirstConv

/-! ### Converted levels of the tower with injection -/

section ConvJ

open MInj DistillTower

variable {Out : Type} {A : FCircuit Out} {R : Type} {P : Type} [Fintype P] [DecidableEq P]

/-- **A level of the tower with injection converted to the sites `P`** (the conversion
`QLocal.conv`, flags on the flagged locations, the register on the sites of its qubits, its
first locations the flagged locations of their blocks). -/
noncomputable def convJ (lv : JLevel A R) (st : lv.B.Q → P) (path : lv.B.Q → lv.B.Q → List P) :
    JLevel A R where
  B := conv lv.B st path
  hadK κ y := if y.val.2.1 then lv.hadK κ y.val.1 else false
  phK κ y := if y.val.2.1 then lv.phK κ y.val.1 else false
  roK κ r := lv.roK κ fun l => r (mainLab lv.B st path l)
  own y := lv.own y.val.1
  ι r := st (lv.ι r)
  wl r := mainLab lv.B st path (lv.wl r)

variable {lv : JLevel A R} {st : lv.B.Q → P} {path : lv.B.Q → lv.B.Q → List P}

/-- **A converted good level is good**, if the walks are safe, the locations act on occupants
and the register qubits have sites of their own. -/
theorem jgood_convJ (hg : JGood A lv) (hs : SafeWalks st path) {o : P → Option lv.B.Q}
    (hocc : OccOK st o lv.B.prog) (hreg : ∀ r q, st q = st (lv.ι r) → q = lv.ι r) :
    JGood A (convJ lv st path) where
  flags κ κ' s h := by
    obtain ⟨h1, h2⟩ := hg.flags κ κ' s.val.1 h
    refine ⟨?_, ?_⟩
    · change (if s.val.2.1 then lv.hadK κ s.val.1 else false) =
        (if s.val.2.1 then lv.hadK κ' s.val.1 else false)
      rw [h1]
    · change (if s.val.2.1 then lv.phK κ s.val.1 else false) =
        (if s.val.2.1 then lv.phK κ' s.val.1 else false)
      rw [h2]
  sorted := MLocal.pairwise_conv lv.B st path (fun l => A.rk (lv.own l)) hg.sorted
  ro κ κ' ρ ρ' i hκ hρ := hg.ro κ κ' _ _ i hκ fun t ht => hρ (mainLab lv.B st path t) ht
  inj r r' h := hg.inj (hreg r' (lv.ι r) h)
  pf κ := by
    have h := prepFirstH_progOf (reflag lv.B (lv.hadK κ) (lv.phK κ) (lv.roK κ)) st path hs
        lv.B.prog (fun _ h => h) (Set.range lv.ι) (Set.range fun r => st (lv.ι r))
        (fun q ⟨r, hr⟩ => ⟨r, by rw [← hr]⟩) (hg.pf κ)
    rw [ULocal.progOf_reflag] at h
    exact h
  first r := firstOn_progOf lv.B st path hs (fun q' h => hreg r q' h) lv.B.prog (fun _ h => h)
    o hocc (hg.first r)
  wlf κ r := hg.wlf κ r
  wlinj r r' h := hg.wlinj (mainLab_injective lv.B st path h)
  minr r t := hg.minr r t.val.1

variable [Fintype R] [DecidableEq R]

/-- **The Born rule of a converted level on a slice**: with the faults `F'` of the converted
level, that of the level with the explicit faults `convG F'` (`bornLawI_convC` with the register
moved to its sites, `transport_embed`). -/
theorem bornLawI_convJ (hg : JGood A lv) (hs : SafeWalks st path)
    {o : P → Option lv.B.Q} (hWF : WF st o) (hocc : OccOK st o lv.B.prog)
    (hreg : ∀ r q, st q = st (lv.ι r) → q = lv.ι r)
    (hoccR : ∀ r, o (st (lv.ι r)) = some (lv.ι r)) (σ : Matrix (R → F2) (R → F2) ℂ)
    (κ : A.C.L → Bool) (F' : (convJ lv st path).B.L → Fault) :
    bornLawI (((convJ lv st path).toI σ).slice κ) ((convJ lv st path).toI σ).inp F' =
      bornLawI ((lv.toI σ).slice κ) (lv.toI σ).inp (convG lv.B st path F') := by
  have e1 : ((convJ lv st path).toI σ).inp = MLocal.transport st o (lv.toI σ).inp :=
    (transport_embed hWF (jgood_convJ hg hs hocc hreg).inj hoccR σ).symm
  rw [e1]
  have h2 := bornLawI_convC ((lv.toI σ).slice κ) st path hs o hWF hocc (lv.toI σ).inp F'
  rw [show convG ((lv.toI σ).slice κ) st path F' = convG lv.B st path F' from
    convG_reflag lv.B st path _ _ _ F'] at h2
  refine Eq.trans ?_ h2
  exact MLocal.bornLawI_of_eq (MLocal.slice_convI (lv.toI σ) st path o κ).symm _ _ HEq.rfl _ _
    HEq.rfl

variable [Fintype Out] [DecidableEq Out]

/-- **The conversion of a level with causal faults as a location refinement**: a causal
realization of the converted level is, on every logical record, a causal realization of the
level whose faults (`convG`, explicit) are confined to the parents of the faulty converted
locations. The causality is kept because the fault of a location reads only the faults of its
block, all owned by the owner of the location. -/
noncomputable def convRefJ (hg : JGood A lv) (hs : SafeWalks st path)
    {o : P → Option lv.B.Q} (hWF : WF st o) (hocc : OccOK st o lv.B.prog)
    (hreg : ∀ r q, st q = st (lv.ι r) → q = lv.ι r)
    (hoccR : ∀ r, o (st (lv.ι r)) = some (lv.ι r)) {σ : Matrix (R → F2) (R → F2) ℂ}
    (hσ : IsDensity σ) :
    LocationRefinement (cnoisy (convJ lv st path) (jgood_convJ hg hs hocc hreg) hσ)
      (cnoisy lv hg hσ) where
  parent y := y.val.1
  sim {Φ} G := by
    have hlaw : (lv.toI σ).lawG (fun κ => convG lv.B st path (G.val κ)) =
        ((convJ lv st path).toI σ).lawG G.val := by
      funext x
      unfold ILevel.lawG
      refine Finset.sum_congr rfl fun κ _ => ?_
      rw [bornLawI_convJ hg hs hWF hocc hreg hoccR σ κ (G.val κ)]
    refine ⟨⟨fun κ => convG lv.B st path (G.val κ), fun κ l hl => ?_, fun κ κ' l h => ?_,
      hlaw ▸ G.property.2.2⟩, hlaw⟩
    · refine convG_eq_zero lv.B st path fun y hy => G.property.1 κ y fun hyΦ => hl ?_
      exact Finset.mem_image.mpr ⟨y, hyΦ, hy⟩
    · exact convG_congr lv.B st path fun y hy => G.property.2.1 κ κ' y fun i hi => h i (hy ▸ hi)

end ConvJ

end DLocal
