/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.BaconShor5Input
import FTQCLean.FT.Tower.SteaneGadgets
import FTQCLean.FT.Tower.MagicTower

/-!
# Magic states injected into the `[[25, 1, 5]]` code: the level reduction with noisy encoders

The universal `[[25, 1, 5]]` towers of `FTQCLean.FT.Tower.BaconShor5Universal` (and the single-line
tower used by `FTQCLean.FT.Tower.BaconShor5Compile`) take their magic states `|A⟩`, `|Y⟩` as a
noiseless input, encoded once per level. This file proves the level reduction that removes that
assumption at one level for the distance-5 Bacon–Shor code: the raw magic states enter as
physical qubits, are encoded by **noisy, non-fault-tolerant encoders** (Gottesman, Section 13.4,
"encode `|ψ⟩` non-fault-tolerantly"), and the faults of an encoder are moved onto the first
location of the simulated circuit acting on the encoded qubit, which is then declared bad. It is
the `t = 2` analogue of `MInj.bornLawI_inj` and `MInj.jReduction` (Steane code).

## The encoder

`encL` (50 locations on one block `Pos = Fin 5 × Fin 5`): the input wait on `(0, 0)`, `|0⟩` on
the first column, `|+⟩` elsewhere, `CNOT`s copying the input down the first column, and `CNOT`s
from every `(i, j)` (`j ≠ 0`) to `(i, 0)`. In the X picture all rows of the output have the
parity of the input (`encX`); in the Z picture (opposite bases) all columns do (`encZ`): a
gauge-fixed codeword in both pictures. Both are checked by kernel `decide` on the 75 basis
vectors of the initial bits and the tape (`encX_basis`, `encZ_basis`), and extended by linearity
(`eq_zero_of_basis`).

## The injected circuit

`injC C R`: for a CSS circuit `C` and a register `R` of its qubits, the encoders `encR` of the
register qubits on their blocks (inputs at `(0, 0)`), followed by `FT(C)` (`BS5Tower.ftProg`,
orientation `false`). Its physical input is `liftM ρ`: the input `ρ` of `C` at the input
positions, `|0⟩` on every other qubit (`isDensity_liftM`). Hypotheses (`InjOK`): the first
location of every register qubit `r` is a wait `wl r`, every other qubit is prepared at its first
location (or unused).

## Main statements

* `run_fresh`: qubits whose first location is a preparation do not influence the records;
  `firstPrep_ft`: a qubit prepared first in `C` has a fresh block in `FT(C)`.
* `frame_move` (**an encoder error is a fault of the first wait**): an error `e` on the block of
  `r` at the start of `FT(C)` is the Pauli frame of the faults `dltF (wl r) e` on the transversal
  wait of the first location of `r`.
* `run_encAll`, `picture_core`: the records of `FT(C)` after the noisy encoders are those of
  `FT(C)` from the encoded point `vStar`, with the encoder errors at the first waits.
* `inj_sim` (**Lemma 14.5 with injection, two-bit model**) and `bornLawI_inj` (**Born rule**): for
  Pauli faults confined to `Φ` there are faults of `C` confined to the bad locations of `phiS Φ`
  (the faulty sites of `FT(C)` plus the transversal waits of the first locations of the register
  qubits with a faulty encoder) such that, for every input `ρ`, the injected circuit on
  `liftM ρ` has the Born law of `C` on `ρ`.
* `injReduction` (**the level reduction with injection**): a `LevelReduction` between the
  injected circuit on `liftM ρ` and `C` on `ρ`; the malignant sets of a location are the triples
  of its extended rectangle, and at the first location of a register qubit also the 50 single
  locations of its encoder. `rate_injReduction_le`: with every location of the injected circuit
  at rate at most `q`, a location of `C` has the rate at most `C(5785, 3) q³`, plus `50 q` at the
  first location of a register qubit (an injected magic state carries an error `O(p)`).
* `exC_injOK`, `exReduction` (non-vacuity): a register qubit starting with a wait, measured in the
  `X` basis, with the magic state `|A⟩` injected.

## What remains (for a single-line universal tower without noiseless magic)

* **The tower with injection**: iterating `injReduction` (the register of the next level is the
  set of encoder inputs; `InjOK` must be shown to propagate, the ancillas of the EC gadgets being
  prepared first), for the adaptive circuits `BS5Tower.UCirc` (one slice per logical record, as
  `BS5Tower.ULevel`), with the bound `O(|L| (c p)^(2^n)) + O(|R| p)`.
* **Causality**: the faults `G` of `inj_sim` come from `BS5Tower.exists_simR` by `obtain`;
  distillation inside the tower (as `CTower` for the Steane code) needs them causal in the
  logical record (`DistillTower.CausalG`), i.e. Lemma 14.5 for the `[[25, 1, 5]]` code run in
  time order (the analogue of `CFrame.simG_local`).
* **Distillation** in the class of `BS5Tower.UCirc` (`CNOT`s, `Z`/`X` measurements, feed-forward):
  15-to-1 for `|A⟩` and 7-to-1 for `|Y⟩` with Pauli-frame corrections.
* **The line**: the encoders' `CNOT`s routed by SWAP gates in the line tower
  (`BS5Tower.ULevel.lnext`, `CSSLine.lineConv`).
* Pauli faults only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Sections 13.2, 13.4 (non-fault-tolerant encoding of magic states), 14.2–14.4 (Lemma 14.5,
Procedure 14.1, Theorem 14.6), 15.2.2 (a distance-5 code), 18.3 (Bacon–Shor codes).
-/

open Finset Matrix

open scoped ComplexOrder

set_option synthInstance.maxSize 1024

namespace BS5Inj

open CSSTower BS5Tower CSSInput

/-! ### Fresh qubits: the first location on them is a preparation -/

section Fresh

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

/-- **The first location of `P` acting on `q` is a preparation of `q`** (or no location acts on
`q`). -/
def FirstPrep : List (L × Op Q) → Q → Prop
  | [], _ => True
  | x :: P, q => if q ∈ x.2.supp then x.2 = .prep q else FirstPrep P q

omit [DecidableEq L] in
theorem firstPrep_cons_of_notMem {x : L × Op Q} {P : List (L × Op Q)} {q : Q}
    (h : q ∉ x.2.supp) : FirstPrep (x :: P) q ↔ FirstPrep P q := by
  simp [FirstPrep, h]

omit [DecidableEq L] in
theorem firstPrep_append_of_notMem {A B : List (L × Op Q)} {q : Q}
    (h : ∀ x ∈ A, q ∉ x.2.supp) (hB : FirstPrep B q) : FirstPrep (A ++ B) q := by
  induction A with
  | nil => exact hB
  | cons x A ih =>
    rw [List.cons_append, firstPrep_cons_of_notMem (h x List.mem_cons_self)]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

omit [DecidableEq L] in
theorem firstPrep_append_of_first {A B : List (L × Op Q)} {q : Q} (hA : FirstPrep A q)
    (hm : ∃ x ∈ A, q ∈ x.2.supp) : FirstPrep (A ++ B) q := by
  induction A with
  | nil => simp at hm
  | cons x A ih =>
    by_cases hq : q ∈ x.2.supp
    · simp only [FirstPrep, hq, ↓reduceIte, List.cons_append] at hA ⊢
      exact hA
    · rw [List.cons_append, firstPrep_cons_of_notMem hq]
      rw [firstPrep_cons_of_notMem hq] at hA
      obtain ⟨y, hy, hqy⟩ := hm
      rcases List.mem_cons.mp hy with rfl | hy
      · exact absurd hqy hq
      · exact ih hA ⟨y, hy, hqy⟩

/-- A location changes the bits of its qubits only. -/
theorem step_v_of_notMem (b : Bool) (l : L) (op : Op Q) (f : PF) (w : Bool) (s : PSt Q L)
    {q : Q} (hq : q ∉ op.supp) : (step b l op f w s).v q = s.v q := by
  cases op with
  | prep a =>
    have : q ≠ a := by simpa [Op.supp] using hq
    simp [step, this]
  | cnot a c h =>
    have h1 : q ≠ a := fun e => hq (by simp [Op.supp, e])
    have h2 : q ≠ c := fun e => hq (by simp [Op.supp, e])
    cases b <;> simp [step, h1, h2]
  | meas a =>
    have : q ≠ a := by simpa [Op.supp] using hq
    cases b <;> simp [step, this]
  | wait a =>
    have : q ≠ a := by simpa [Op.supp] using hq
    simp [step, this]

/-- **One step from two states agreeing on the qubits of the location** (or differing only on the
qubit it prepares): the bits of its qubits and the records agree after it. -/
theorem step_agree (b : Bool) (l : L) (op : Op Q) (f : PF) (w : Bool) {s s' : PSt Q L}
    (hr : s.r = s'.r) (hv : ∀ q ∈ op.supp, s.v q ≠ s'.v q → op = .prep q) :
    (step b l op f w s).r = (step b l op f w s').r ∧
      ∀ q ∈ op.supp, (step b l op f w s).v q = (step b l op f w s').v q := by
  cases op with
  | prep a =>
    refine ⟨by simp [step, hr], fun q hq => ?_⟩
    have : q = a := by simpa [Op.supp] using hq
    subst this
    simp [step]
  | cnot a c h =>
    have ha : s.v a = s'.v a := by
      by_contra hne
      exact absurd (hv a (by simp [Op.supp]) hne) (by simp)
    have hc : s.v c = s'.v c := by
      by_contra hne
      exact absurd (hv c (by simp [Op.supp]) hne) (by simp)
    refine ⟨by cases b <;> simp [step, hr], fun q hq => ?_⟩
    have hq' : q = a ∨ q = c := by simpa [Op.supp] using hq
    rcases hq' with rfl | rfl <;> cases b <;> simp [step, Function.update_apply, ha, hc]
  | meas a =>
    have ha : s.v a = s'.v a := by
      by_contra hne
      exact absurd (hv a (by simp [Op.supp]) hne) (by simp)
    refine ⟨by cases b <;> simp [step, hr, ha], fun q hq => ?_⟩
    have : q = a := by simpa [Op.supp] using hq
    subst this
    cases b <;> simp [step, ha]
  | wait a =>
    have ha : s.v a = s'.v a := by
      by_contra hne
      exact absurd (hv a (by simp [Op.supp]) hne) (by simp)
    refine ⟨by simp [step, hr], fun q hq => ?_⟩
    have : q = a := by simpa [Op.supp] using hq
    subst this
    simp [step, ha]

/-- **Fresh qubits do not matter**: two initial states differing only on qubits whose first
location is a preparation give the same records. -/
theorem run_fresh (β : L → Bool) (P : List (L × Op Q)) (F : L → PF) (ω : L → Bool) :
    ∀ (s s' : PSt Q L), s.r = s'.r → (∀ q, s.v q ≠ s'.v q → FirstPrep P q) →
      (run β P F ω s).r = (run β P F ω s').r := by
  induction P with
  | nil => intro s s' hr _; exact hr
  | cons x P ih =>
    intro s s' hr hv
    simp only [run_cons]
    have hx : ∀ q ∈ x.2.supp, s.v q ≠ s'.v q → x.2 = .prep q := fun q hq hne => by
      have := hv q hne
      simpa [FirstPrep, hq] using this
    obtain ⟨h1, h2⟩ := step_agree (β x.1) x.1 x.2 (F x.1) (ω x.1) hr hx
    refine ih _ _ h1 fun q hne => ?_
    by_cases hq : q ∈ x.2.supp
    · exact absurd (h2 q hq) hne
    · rw [step_v_of_notMem _ _ _ _ _ _ hq, step_v_of_notMem _ _ _ _ _ _ hq] at hne
      exact (firstPrep_cons_of_notMem hq).mp (hv q hne)

theorem bz0 : (0 : Bool) = false := rfl

/-- **A program not acting on the support of a frame keeps it**: without faults and tape, the
run from `⟨E, 0⟩` ends in `⟨E, 0⟩` if no location acts on a qubit where `E` is `1`. -/
theorem run_frame_notMem (β : L → Bool) (P : List (L × Op Q)) (E : Q → Bool)
    (h : ∀ x ∈ P, ∀ q ∈ x.2.supp, E q = false) :
    run β P 0 0 ⟨E, 0⟩ = ⟨E, 0⟩ := by
  induction P with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons]
    have hs : step (β x.1) x.1 x.2 ((0 : L → PF) x.1) ((0 : L → Bool) x.1) ⟨E, 0⟩ = ⟨E, 0⟩ := by
      obtain ⟨l, op⟩ := x
      have hq : ∀ q ∈ op.supp, E q = false := h _ List.mem_cons_self
      cases op with
      | prep a =>
        have ha := hq a (by simp [Op.supp])
        ext q
        · by_cases e : q = a
          · subst e; cases β l <;> simp [step, ha] <;> rfl
          · simp [step, e]
        · rfl
      | cnot a c hac =>
        have ha := hq a (by simp [Op.supp])
        have hc := hq c (by simp [Op.supp])
        ext q
        · cases β l <;> by_cases e1 : q = a <;> by_cases e2 : q = c <;>
            simp_all [step]
        · cases β l <;> rfl
      | meas a =>
        have ha := hq a (by simp [Op.supp])
        ext q
        · by_cases e : q = a
          · subst e; cases β l <;> simp [step, ha]
          · cases β l <;> simp [step]
        · cases β l
          · by_cases e : q = l
            · subst e; simp [step, ha, bz0]
            · simp [step, e]
          · rfl
      | wait a =>
        have ha := hq a (by simp [Op.supp])
        ext q
        · by_cases e : q = a
          · subst e; simp [step, ha]
          · simp [step]
        · rfl
    rw [hs]
    exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

end Fresh

/-! ### Additive maps on bit vectors vanishing on a basis -/

section Basis

variable {α γ : Type} [Fintype α] [DecidableEq α] [Fintype γ] [DecidableEq γ]
  {M : Type} [AddCommGroup M]

theorem sum_single_bool (v : α → Bool) : ∑ a, Pi.single a (v a) = v := by
  funext b
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · simp
  · intro a _ hab
    simp [Ne.symm hab]
  · simp

omit [Fintype α] [Fintype γ] in
/-- **An additive function of two bit vectors vanishing on the basis vectors vanishes.** -/
theorem eq_zero_of_basis [Finite α] [Finite γ] (f : (α → Bool) → (γ → Bool) → M)
    (hadd : ∀ v v' w w', f (v + v') (w + w') = f v w + f v' w')
    (h1 : ∀ a, f (Pi.single a true) 0 = 0) (h2 : ∀ c, f 0 (Pi.single c true) = 0) :
    ∀ v w, f v w = 0 := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite γ
  have h00 : f 0 0 = 0 := by
    have := hadd 0 0 0 0
    simp only [add_zero] at this
    exact left_eq_add.mp this
  have hv : ∀ (s : Finset α) (v : α → Bool), f (∑ a ∈ s, Pi.single a (v a)) 0 = 0 := by
    intro s v
    induction s using Finset.induction_on with
    | empty => simpa using h00
    | insert a s ha ih =>
      rw [Finset.sum_insert ha, show (0 : γ → Bool) = 0 + 0 from (add_zero 0).symm, hadd, ih,
        add_zero]
      cases v a
      · rw [show (Pi.single a false : α → Bool) = 0 from Pi.single_zero a]; exact h00
      · exact h1 a
  have hw : ∀ (s : Finset γ) (w : γ → Bool), f 0 (∑ c ∈ s, Pi.single c (w c)) = 0 := by
    intro s w
    induction s using Finset.induction_on with
    | empty => simpa using h00
    | insert c s hc ih =>
      rw [Finset.sum_insert hc, show (0 : α → Bool) = 0 + 0 from (add_zero 0).symm, hadd, ih,
        add_zero]
      cases w c
      · rw [show (Pi.single c false : γ → Bool) = 0 from Pi.single_zero c]; exact h00
      · exact h2 c
  intro v w
  have := hadd v 0 0 w
  rw [add_zero, zero_add] at this
  rw [this, ← sum_single_bool v, ← sum_single_bool w, hv, hw, add_zero]

end Basis

/-! ### The injection encoder of the `[[25, 1, 5]]` code, on its own block -/

section LocalEnc

/-- The positions of a block in column-major order. -/
def posT : List Pos := (List.finRange 5).flatMap fun j => (List.finRange 5).map fun i => (i, j)

/-- The first stage at a position: the input wait at `(0, 0)`, a preparation elsewhere. -/
def st1 (p : Pos) : Op Pos := if p = (0, 0) then .wait p else .prep p

/-- The basis of the first stage: `|0⟩` on the first column, `|+⟩` elsewhere. -/
def bs1 (p : Pos) : Bool := decide (p.2 ≠ 0)

/-- The second stage at a position: a `CNOT` from the input to `(i, 0)` (`i ≠ 0`), a `CNOT` from
`(i, j)` to `(i, 0)` (`j ≠ 0`), a wait at `(0, 0)`. -/
def st2 (p : Pos) : Op Pos :=
  if h : p.2 = 0 then
    (if h0 : p.1 = 0 then .wait p else .cnot (0, 0) p fun e => h0 (by rw [← e]))
  else .cnot p (p.1, 0) fun e => h (by rw [e])

/-- The labels of the encoder: the two stages at every position. -/
abbrev EL : Type := Pos ⊕ Pos

/-- **The injection encoder** on its own block (50 locations): the input wait on `(0, 0)`, the
preparations of `|0⟩` on the first column and `|+⟩` elsewhere, the `CNOT`s copying the input down
the first column, and the `CNOT`s from every `(i, j)` (`j ≠ 0`) to `(i, 0)`. It maps `|a⟩` to the
state whose rows all have parity `a` (in the X picture) and whose columns all have parity `z`
(in the Z picture): a gauge-fixed Bacon–Shor codeword. -/
def encL : List (EL × Op Pos) :=
  posList.map (fun p => (.inl p, st1 p)) ++ posT.map (fun p => (.inr p, st2 p))

/-- The bases of the encoder. -/
def encB : EL → Bool
  | .inl p => bs1 p
  | .inr _ => false

/-- A basis vector of the initial bits and of the tape. -/
def vb (e : Pos ⊕ EL) : Pos → Bool := match e with
  | .inl p => Pi.single p true
  | .inr _ => 0

/-- A basis vector of the tape. -/
def wb (e : Pos ⊕ EL) : EL → Bool := match e with
  | .inl _ => 0
  | .inr l => Pi.single l true

set_option maxRecDepth 100000 in
theorem encX_basis : ∀ e : Pos ⊕ EL,
    lp false (run encB encL 0 (wb e) ⟨vb e, 0⟩).v = cst5 (vb e (0, 0)) := by
  decide

set_option maxRecDepth 100000 in
theorem encZ_basis : ∀ e : Pos ⊕ EL,
    lp true (run (fun l => !encB l) encL 0 (wb e) ⟨vb e, 0⟩).v = cst5 (vb e (0, 0)) := by
  decide

theorem cst5_add (a b : Bool) : cst5 (a + b) = cst5 a + cst5 b := rfl

theorem w5_add_self (w : W5) : w + w = 0 := funext fun i => bool_add_self (w i)

theorem enc_lp_of (β : EL → Bool) (o : Bool)
    (hb : ∀ e : Pos ⊕ EL, lp o (run β encL 0 (wb e) ⟨vb e, 0⟩).v = cst5 (vb e (0, 0)))
    (v : Pos → Bool) (ω : EL → Bool) :
    lp o (run β encL 0 ω ⟨v, 0⟩).v = cst5 (v (0, 0)) := by
  have key := eq_zero_of_basis (M := W5)
    (fun v ω => lp o (run β encL 0 ω ⟨v, 0⟩).v + cst5 (v (0, 0)))
    (fun v v' w w' => by
      have e := run_add β encL 0 0 w w' ⟨v, 0⟩ ⟨v', 0⟩
      have e0 : (⟨v, 0⟩ : PSt Pos EL) + ⟨v', 0⟩ = ⟨v + v', 0⟩ := by ext <;> simp
      rw [add_zero, e0] at e
      rw [e, PSt.add_v, lp_add, Pi.add_apply, cst5_add]
      abel)
    (fun a => by
      have h := hb (.inl a)
      simp only [vb, wb] at h
      simp only [h, w5_add_self])
    (fun c => by
      have h := hb (.inr c)
      simp only [vb, wb] at h
      simp only [h, w5_add_self]) v ω
  have := congrArg (· + cst5 (v (0, 0))) key
  simpa [add_assoc, w5_add_self] using this

/-- **The fault-free encoder, X picture**: the rows all have the parity of the input. -/
theorem encX (v : Pos → Bool) (ω : EL → Bool) :
    lp false (run encB encL 0 ω ⟨v, 0⟩).v = cst5 (v (0, 0)) :=
  enc_lp_of encB false encX_basis v ω

/-- **The fault-free encoder, Z picture** (the opposite bases): the columns all have the parity
of the input. -/
theorem encZ (v : Pos → Bool) (ω : EL → Bool) :
    lp true (run (fun l => !encB l) encL 0 ω ⟨v, 0⟩).v = cst5 (v (0, 0)) :=
  enc_lp_of _ true encZ_basis v ω

theorem encL_noMeas : ∀ x ∈ encL, ∀ q, x.2 ≠ .meas q := by
  intro x hx q
  simp only [encL, List.mem_append, List.mem_map] at hx
  rcases hx with ⟨p, _, rfl⟩ | ⟨p, _, rfl⟩
  · simp only [st1]; split_ifs <;> simp
  · simp only [st2]; split_ifs <;> simp

end LocalEnc

/-! ### `FT(C)` preceded by the injection encoders of the register -/

section Inj

variable {Out : Type} (C : Circuit Out) (R : Finset C.Q)

/-- The register qubits. -/
abbrev RQ : Type := {q // q ∈ R}

/-- The block of a qubit in `FT(C)`. -/
def blk (q : C.Q) : Pos → BQ C.prog := fun p => .inl (q, p)

theorem blk_inj (q : C.Q) : Function.Injective (blk C q) := fun p p' h => by
  simp only [blk, Sum.inl.injEq, Prod.mk.injEq, true_and] at h
  exact h

/-- **The injection encoder of the register qubit `r`**, on the block of `r`. -/
def encR (r : RQ C R) : List ((RQ C R × EL) × Op (BQ C.prog)) :=
  encL.map fun x => ((r, x.1), x.2.map (blk C r.val) (blk_inj C r.val))

/-- The encoders of all register qubits. -/
noncomputable def encAll : List ((RQ C R × EL) × Op (BQ C.prog)) :=
  R.attach.toList.flatMap (encR C R)

/-- The labels of the injected circuit: the encoder locations and the sites of `FT(C)`. -/
abbrev IL : Type := (RQ C R × EL) ⊕ BS5Tower.Site C.prog

/-- The program of the injected circuit: the encoders, then `FT(C)`. -/
noncomputable def injProg : List (IL C R × Op (BQ C.prog)) :=
  (encAll C R).map (fun x => (.inl x.1, x.2)) ++
    (BS5Tower.ftProg C.prog).map fun x => (.inr x.1, x.2)

/-- The bases of the injected circuit (orientation `false`). -/
def injBasis : IL C R → Bool
  | .inl e => encB e.2
  | .inr s => BS5Tower.ftBasis C.prog C.basis false s

theorem encL_nodup : (encL.map Prod.fst).Nodup := by decide

theorem encL_complete : ∀ e : EL, e ∈ encL.map Prod.fst := by decide

theorem encAll_fst : (encAll C R).map Prod.fst =
    R.attach.toList.flatMap fun r => (encL.map Prod.fst).map fun e => (r, e) := by
  simp [encAll, encR, List.map_flatMap, Function.comp_def]

theorem nodup_injProg : ((injProg C R).map Prod.fst).Nodup := by
  rw [injProg, List.map_append, List.nodup_append, List.map_map, List.map_map]
  refine ⟨?_, ?_, ?_⟩
  · rw [show (Prod.fst ∘ fun x : (RQ C R × EL) × Op (BQ C.prog) =>
      ((Sum.inl x.1 : IL C R), x.2)) = Sum.inl ∘ Prod.fst from rfl, ← List.map_map]
    refine List.Nodup.map Sum.inl_injective ?_
    rw [encAll_fst, List.nodup_flatMap]
    refine ⟨fun r _ => encL_nodup.map fun _ _ h => (Prod.mk.inj h).2, ?_⟩
    refine (Finset.nodup_toList _).imp fun {r r'} hne => ?_
    intro a ha hb
    simp only [List.mem_map] at ha hb
    obtain ⟨e, -, rfl⟩ := ha
    obtain ⟨e', -, hab⟩ := hb
    exact hne (Prod.mk.inj hab).1.symm
  · rw [show (Prod.fst ∘ fun x : BS5Tower.Site C.prog × Op (BQ C.prog) =>
      ((Sum.inr x.1 : IL C R), x.2)) = Sum.inr ∘ Prod.fst from rfl, ← List.map_map]
    exact (BS5Tower.nodup_ftProg C.nodup).map Sum.inr_injective
  · intro a ha b hb
    simp only [List.mem_map, Function.comp_apply] at ha hb
    obtain ⟨_, _, rfl⟩ := ha
    obtain ⟨_, _, rfl⟩ := hb
    exact Sum.inl_ne_inr

theorem complete_injProg (l : IL C R) : l ∈ (injProg C R).map Prod.fst := by
  rw [injProg, List.map_append, List.mem_append]
  rcases l with ⟨r, e⟩ | s
  · left
    have h1 : (r, e) ∈ (encAll C R).map Prod.fst := by
      rw [encAll_fst]
      exact List.mem_flatMap.mpr ⟨r, by simp, List.mem_map.mpr ⟨e, encL_complete e, rfl⟩⟩
    obtain ⟨y, hy, hye⟩ := List.mem_map.mp h1
    exact List.mem_map.mpr ⟨(Sum.inl y.1, y.2), List.mem_map.mpr ⟨y, hy, rfl⟩, by rw [hye]⟩
  · right
    obtain ⟨y, hy, he⟩ := List.mem_map.mp (BS5Tower.mem_ftProg C.complete s)
    exact List.mem_map.mpr ⟨(Sum.inr y.1, y.2), List.mem_map.mpr ⟨y, hy, rfl⟩, by rw [he]⟩

/-- **The injected circuit**: the noisy injection encoders of the register qubits (on their
blocks, their inputs at the position `(0, 0)`), followed by `FT(C)`; the readout of `FT(C)`. -/
noncomputable abbrev injC : Circuit Out where
  Q := BQ C.prog
  L := IL C R
  prog := injProg C R
  nodup := nodup_injProg C R
  complete := complete_injProg C R
  basis := injBasis C R
  readout r := (ftR false C).readout fun s => r (.inr s)

end Inj

/-! ### The supports of the locations of `FT(C)` -/

section Support

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

theorem supp_map_eq {A B : Type} (ι : A → B) (hι : Function.Injective ι) (op : Op A) :
    (op.map ι hι).supp = op.supp.map ι := by
  cases op <;> rfl

/-- A program not acting on `q` keeps its bit. -/
theorem run_v_of_notMem (β : L → Bool) (P : List (L × Op Q)) (F : L → PF) (ω : L → Bool)
    {q : Q} (h : ∀ x ∈ P, q ∉ x.2.supp) (s : PSt Q L) : (run β P F ω s).v q = s.v q := by
  induction P generalizing s with
  | nil => rfl
  | cons x P ih =>
    rw [run_cons, ih (fun y hy => h y (List.mem_cons_of_mem _ hy)),
      step_v_of_notMem _ _ _ _ _ _ (h x List.mem_cons_self)]

/-- **The block of a location acts on the blocks of its qubits and on ancillas only.** -/
theorem blockProg_supp (P : List (L × Op Q)) (x : L × Op Q) :
    ∀ y ∈ BS5Tower.blockProg P x, ∀ b ∈ y.2.supp,
      (∃ q ∈ x.2.supp, ∃ p, b = .inl (q, p)) ∨ ∃ a, b = .inr a := by
  intro y hy b hb
  rw [BS5Tower.blockProg, List.mem_append] at hy
  rcases hy with hy | hy
  · obtain ⟨p, -, rfl⟩ := List.mem_map.mp hy
    left
    obtain ⟨l, op⟩ := x
    cases op with
    | cnot a c hac =>
      simp only [BS5Tower.gadOp, Op.supp, List.mem_cons, List.not_mem_nil, or_false] at hb ⊢
      rcases hb with rfl | rfl
      · exact ⟨a, Or.inl rfl, p, rfl⟩
      · exact ⟨c, Or.inr rfl, p, rfl⟩
    | _ =>
      simp only [BS5Tower.gadOp, Op.supp, List.mem_singleton] at hb ⊢
      exact ⟨_, rfl, p, hb⟩
  · obtain ⟨q, hq, hy⟩ := List.mem_flatMap.mp hy
    by_cases hl : BitTower.IsLink (skel P) (x.1, q)
    · rw [dite_eq_left hl] at hy
      obtain ⟨z, -, rfl⟩ := List.mem_map.mp hy
      rw [supp_map_eq] at hb
      obtain ⟨c, -, rfl⟩ := List.mem_map.mp hb
      rcases c with p | c
      · exact Or.inl ⟨q, hq, p, rfl⟩
      · exact Or.inr ⟨_, rfl⟩
    · rw [dite_eq_right hl] at hy
      exact absurd hy List.not_mem_nil

omit [DecidableEq L] in
/-- A program of preparations of distinct qubits: every qubit is fresh. -/
theorem firstPrep_of_allPrep (P : List (L × Op Q)) (h : ∀ x ∈ P, ∃ q, x.2 = .prep q) (b : Q) :
    FirstPrep P b := by
  induction P with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨q, hq⟩ := h x List.mem_cons_self
    by_cases hb : b ∈ x.2.supp
    · simp only [FirstPrep, hb, ↓reduceIte]
      rw [hq] at hb ⊢
      simp only [Op.supp, List.mem_singleton] at hb
      rw [hb]
    · rw [firstPrep_cons_of_notMem hb]
      exact ih fun y hy => h y (List.mem_cons_of_mem _ hy)

/-- **A qubit prepared at its first location has a fresh block in `FT(C)`**: the first location
of `FT(C)` acting on `(q, p)` is a preparation of `(q, p)`. -/
theorem firstPrep_ft (P : List (L × Op Q)) {q : Q} (hq : FirstPrep P q) (p : Pos) :
    FirstPrep (BS5Tower.ftProg P) (.inl (q, p)) := by
  have key : ∀ (A : List (L × Op Q)), FirstPrep A q →
      FirstPrep (A.flatMap (BS5Tower.blockProg P)) (.inl (q, p)) := by
    intro A
    induction A with
    | nil => intro _; trivial
    | cons x A ih =>
      intro hA
      rw [List.flatMap_cons]
      by_cases hx : q ∈ x.2.supp
      · simp only [FirstPrep, hx, ↓reduceIte] at hA
        rw [BS5Tower.blockProg, List.append_assoc]
        refine firstPrep_append_of_first ?_ ?_
        · refine firstPrep_of_allPrep _ (fun y hy => ?_) _
          obtain ⟨p', -, rfl⟩ := List.mem_map.mp hy
          rw [hA]
          exact ⟨_, rfl⟩
        · refine ⟨(BS5Tower.gs P x.1 p, BS5Tower.gadOp P x.2 p),
            List.mem_map.mpr ⟨p, mem_posList p, rfl⟩, ?_⟩
          rw [hA]
          simp [BS5Tower.gadOp, Op.supp]
      · rw [firstPrep_cons_of_notMem hx] at hA
        refine firstPrep_append_of_notMem (fun y hy hm => ?_) (ih hA)
        rcases blockProg_supp P x y hy _ hm with ⟨q', hq', p', he⟩ | ⟨a, he⟩
        · simp only [Sum.inl.injEq, Prod.mk.injEq] at he
          exact hx (he.1 ▸ hq')
        · exact Sum.inl_ne_inr he
  exact key P hq

end Support

/-! ### An error on the block of a register qubit is a fault of its first wait -/

section FrameMove

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}

/-- The error `e` on the block of `r`. -/
def blkE (r : Q) (e : Pos → Bool) : BQ P → Bool
  | .inl (q, p) => if q = r then e p else false
  | .inr _ => false

/-- The faults flipping the block of `r` by `e` at the transversal gadget of the location
`l₀`. -/
def dltF (l₀ : L) (e : Pos → Bool) : BS5Tower.Site P → PF
  | Sum.inl _ => 0
  | Sum.inr ⟨l, g⟩ => if l = l₀ then ((e g, false), false) else 0

theorem dltF_of_owner {l₀ : L} (e : Pos → Bool) {s : BS5Tower.Site P}
    (h : BS5Tower.owner P s ≠ l₀) : dltF l₀ e s = 0 := by
  rcases s with ⟨k, c⟩ | ⟨l, g⟩
  · rfl
  · simp only [BS5Tower.owner] at h
    simp [dltF, h]

/-- Waits with no fault keep the state. -/
theorem run_waits_zero (β : BS5Tower.Site P → Bool) (l₀ : L) (r : Q) :
    ∀ (A : List Pos) (s : PSt (BQ P) (BS5Tower.Site P)),
      run β (A.map fun p => (BS5Tower.gs P l₀ p, (Op.wait (.inl (r, p)) : Op (BQ P)))) 0 0 s = s
  | [], _ => rfl
  | p :: A, s => by
    rw [List.map_cons, run_cons, run_waits_zero β l₀ r A]
    ext b
    · simp only [step, Pi.zero_apply]
      by_cases hb : b = .inl (r, p)
      · subst hb
        simp only [Function.update_self]
        change s.v _ + false = s.v _
        cases s.v (Sum.inl (r, p)) <;> rfl
      · simp [hb]
    · rfl

/-- The partial error: `e` on the positions of `A` of the block of `r`. -/
def blkEL (r : Q) (e : Pos → Bool) (A : List Pos) : BQ P → Bool
  | .inl (q, p) => if q = r ∧ p ∈ A then e p else false
  | .inr _ => false

/-- Waits with the faults `dltF` add the error. -/
theorem run_waits_dlt (β : BS5Tower.Site P → Bool) (l₀ : L) (r : Q) (e : Pos → Bool) :
    ∀ (A B : List Pos), (B ++ A).Nodup →
      run β (A.map fun p => (BS5Tower.gs P l₀ p, (Op.wait (.inl (r, p)) : Op (BQ P))))
        (dltF l₀ e) 0 ⟨blkEL r e B, 0⟩ = ⟨blkEL r e (B ++ A), 0⟩
  | [], B, _ => by simp
  | p :: A, B, hn => by
    rw [List.map_cons, run_cons]
    have hn' : (B ++ [p] ++ A).Nodup := by simpa using hn
    have hpB : p ∉ B := by
      intro h
      rw [List.nodup_append] at hn
      exact hn.2.2 p h p List.mem_cons_self rfl
    have e1 : step (β (BS5Tower.gs P l₀ p)) (BS5Tower.gs P l₀ p)
        (Op.wait (Sum.inl (r, p)) : Op (BQ P))
        (dltF l₀ e (BS5Tower.gs P l₀ p)) ((0 : BS5Tower.Site P → Bool) (BS5Tower.gs P l₀ p))
        (⟨blkEL r e B, 0⟩ : PSt (BQ P) (BS5Tower.Site P)) = ⟨blkEL r e (B ++ [p]), 0⟩ := by
      ext b
      · simp only [step]
        rcases b with ⟨q, p'⟩ | a
        · by_cases hb : (q, p') = (r, p)
          · simp only [Prod.mk.injEq] at hb
            obtain ⟨rfl, rfl⟩ := hb
            simp [blkEL, dltF, BS5Tower.gs, DagExRec.Site.gad, hpB]
          · have hb' : (Sum.inl (q, p') : BQ P) ≠ .inl (r, p) := fun h => hb (Sum.inl_injective h)
            rw [Function.update_of_ne hb']
            simp only [blkEL, List.mem_append, List.mem_singleton]
            by_cases hq : q = r
            · have : p' ≠ p := fun h => hb (by rw [hq, h])
              simp [hq, this]
            · simp [hq]
        · simp [blkEL]
      · rfl
    rw [e1, run_waits_dlt β l₀ r e A (B ++ [p]) hn', List.append_assoc]
    rfl

theorem blkEL_posList (r : Q) (e : Pos → Bool) : blkEL (P := P) r e posList = blkE r e := by
  funext b
  rcases b with ⟨q, p⟩ | a
  · simp [blkEL, blkE, mem_posList]
  · rfl

theorem blkEL_nil (r : Q) (e : Pos → Bool) : blkEL (P := P) r e [] = 0 := by
  funext b
  rcases b with ⟨q, p⟩ | a <;> simp [blkEL] <;> rfl

/-- **Moving an error to the first wait**: if the first location of `P` on `r` is the wait
`l₀`, the Pauli frame of the error `e` on the block of `r` at the start of `FT(P)` is the frame of
the faults `dltF l₀ e` (on the transversal wait of `l₀`). -/
theorem frame_move (β : BS5Tower.Site P → Bool) (hP : (P.map Prod.fst).Nodup) {l₀ : L} {r : Q}
    {pre post : List (L × Op Q)} (hsplit : P = pre ++ (l₀, .wait r) :: post)
    (hpre : ∀ x ∈ pre, r ∉ x.2.supp) (e : Pos → Bool) :
    run β (BS5Tower.ftProg P) 0 0 ⟨blkE r e, 0⟩ = run β (BS5Tower.ftProg P) (dltF l₀ e) 0 0 := by
  have hn := hP
  rw [hsplit, List.map_append, List.map_cons, List.nodup_append, List.nodup_cons] at hn
  have hl0pre : ∀ x ∈ pre, x.1 ≠ l₀ := fun x hx he =>
    hn.2.2 x.1 (List.mem_map.mpr ⟨x, hx, rfl⟩) l₀ List.mem_cons_self he
  have hl0post : ∀ x ∈ post, x.1 ≠ l₀ := fun x hx he =>
    hn.2.1.1 (he ▸ List.mem_map.mpr ⟨x, hx, rfl⟩)
  have hft : BS5Tower.ftProg P = pre.flatMap (BS5Tower.blockProg P) ++
      ((posList.map fun p => (BS5Tower.gs P l₀ p, (Op.wait (.inl (r, p)) : Op (BQ P)))) ++
        (BS5Tower.ecsOf P l₀ [r] ++ post.flatMap (BS5Tower.blockProg P))) := by
    have h : P.flatMap (BS5Tower.blockProg P) =
        (pre ++ (l₀, .wait r) :: post).flatMap (BS5Tower.blockProg P) :=
      congrArg (fun A => A.flatMap (BS5Tower.blockProg P)) hsplit
    rw [BS5Tower.ftProg, h, List.flatMap_append, List.flatMap_cons, BS5Tower.blockProg,
      List.append_assoc]
    rfl
  -- the faults vanish outside the gadget of `l₀`
  have hz : ∀ (A : List (L × Op Q)), (∀ x ∈ A, x.1 ≠ l₀) →
      ∀ y ∈ A.flatMap (BS5Tower.blockProg P), dltF l₀ e y.1 = 0 := by
    intro A hA y hy
    obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.mp hy
    refine dltF_of_owner e ?_
    rw [BS5Tower.owner_of_mem_block (List.mem_map.mpr ⟨y, hyx, rfl⟩)]
    exact hA x hx
  have hzE : ∀ y ∈ BS5Tower.ecsOf P l₀ [r], dltF l₀ e y.1 = 0 := by
    intro y hy
    obtain ⟨k, c, -, -, he⟩ := BS5Tower.mem_ecsOf (List.mem_map.mpr ⟨y, hy, rfl⟩)
    rw [he]
    rfl
  rw [hft, run_append, run_append, run_append, run_append, run_append, run_append]
  -- the blocks before `l₀`
  have h1 : run β (pre.flatMap (BS5Tower.blockProg P)) 0 0 ⟨blkE r e, 0⟩ = ⟨blkE r e, 0⟩ := by
    refine run_frame_notMem β _ _ fun y hy b hb => ?_
    obtain ⟨x, hx, hyx⟩ := List.mem_flatMap.mp hy
    rcases blockProg_supp P x y hyx b hb with ⟨q, hq, p, rfl⟩ | ⟨a, rfl⟩
    · have : q ≠ r := fun h => hpre x hx (h ▸ hq)
      simp [blkE, this]
    · rfl
  have h2 : run β (pre.flatMap (BS5Tower.blockProg P)) (dltF l₀ e) 0 0 = 0 := by
    rw [run_congr (F' := 0) (ω' := 0) fun y hy => ⟨rfl, hz pre hl0pre y hy, rfl⟩]
    exact run_zero β _
  rw [h1, h2, run_waits_zero]
  have h3 := run_waits_dlt β l₀ r e posList [] (by simpa using nodup_posList)
  rw [List.nil_append, blkEL_nil, blkEL_posList] at h3
  rw [show (0 : PSt (BQ P) (BS5Tower.Site P)) = ⟨0, 0⟩ from rfl, h3]
  rw [run_congr (F' := 0) (ω' := 0) (fun y hy => ⟨rfl, hzE y hy, rfl⟩),
    run_congr (P := post.flatMap (BS5Tower.blockProg P)) (F' := 0) (ω' := 0)
      (fun y hy => ⟨rfl, hz post hl0post y hy, rfl⟩)]

end FrameMove

/-! ### The run of the encoders -/

section EncRun

variable {Q L : Type} [DecidableEq Q] [DecidableEq L]

theorem step_v_indep (b : Bool) (l : L) (op : Op Q) (f : PF) (w : Bool) (v : Q → Bool)
    (r r' : L → Bool) : (step b l op f w ⟨v, r⟩).v = (step b l op f w ⟨v, r'⟩).v := by
  cases op <;> cases b <;> rfl

/-- The bits of a run do not depend on the initial record. -/
theorem run_v_indep (β : L → Bool) (P : List (L × Op Q)) (F : L → PF) (ω : L → Bool) :
    ∀ (v : Q → Bool) (r r' : L → Bool),
      (run β P F ω ⟨v, r⟩).v = (run β P F ω ⟨v, r'⟩).v := by
  induction P with
  | nil => intro v r r'; rfl
  | cons x P ih =>
    intro v r r'
    simp only [run_cons]
    have e1 : step (β x.1) x.1 x.2 (F x.1) (ω x.1) ⟨v, r⟩ =
        ⟨(step (β x.1) x.1 x.2 (F x.1) (ω x.1) ⟨v, r⟩).v,
          (step (β x.1) x.1 x.2 (F x.1) (ω x.1) ⟨v, r⟩).r⟩ := rfl
    have e2 : step (β x.1) x.1 x.2 (F x.1) (ω x.1) ⟨v, r'⟩ =
        ⟨(step (β x.1) x.1 x.2 (F x.1) (ω x.1) ⟨v, r⟩).v,
          (step (β x.1) x.1 x.2 (F x.1) (ω x.1) ⟨v, r'⟩).r⟩ :=
      PSt.ext (step_v_indep _ _ _ _ _ v r' r) rfl
    rw [e1, e2]
    exact ih _ _ _

end EncRun

section InjRun

variable {Out : Type} (C : Circuit Out) (R : Finset C.Q)

/-- The encoder part of the injected circuit. -/
noncomputable def encPart : List (IL C R × Op (BQ C.prog)) :=
  (encAll C R).map fun x => (.inl x.1, x.2)

/-- The program of the encoder of `r`, with the labels of the injected circuit. -/
def encPr (r : RQ C R) : List (IL C R × Op (BQ C.prog)) :=
  (encR C R r).map fun x => (.inl x.1, x.2)

theorem encPart_eq : encPart C R = R.attach.toList.flatMap (encPr C R) := by
  simp only [encPart, encAll, List.map_flatMap]
  rfl

/-- The local run of the encoder of `r` from the bits of its block. -/
def locRun (β : IL C R → Bool) (F : IL C R → PF) (ω : IL C R → Bool) (r : RQ C R)
    (v : BQ C.prog → Bool) : Pos → Bool :=
  (run (fun e => β (.inl (r, e))) encL (fun e => F (.inl (r, e))) (fun e => ω (.inl (r, e)))
    ⟨fun p => v (.inl (r.val, p)), 0⟩).v

theorem encPr_noMeas (r : RQ C R) : ∀ x ∈ encPr C R r, ∀ q, x.2 ≠ .meas q := by
  intro x hx q
  simp only [encPr, encR, List.map_map, List.mem_map, Function.comp_apply] at hx
  obtain ⟨y, hy, rfl⟩ := hx
  have := encL_noMeas y hy
  obtain ⟨l, op⟩ := y
  cases op <;> simp_all [Op.map]

theorem encPr_supp (r : RQ C R) : ∀ x ∈ encPr C R r, ∀ b ∈ x.2.supp, ∃ p, b = .inl (r.val, p) := by
  intro x hx b hb
  simp only [encPr, encR, List.map_map, List.mem_map, Function.comp_apply] at hx
  obtain ⟨y, -, rfl⟩ := hx
  simp only [supp_map_eq, List.mem_map] at hb
  obtain ⟨p, -, rfl⟩ := hb
  exact ⟨p, rfl⟩

/-- **One encoder**: it changes the bits of its block only, by the local run, and no record. -/
theorem run_encPr (β : IL C R → Bool) (F : IL C R → PF) (ω : IL C R → Bool) (r : RQ C R)
    (s : PSt (BQ C.prog) (IL C R)) :
    (run β (encPr C R r) F ω s).r = s.r ∧
    (∀ b, (∀ p, b ≠ .inl (r.val, p)) → (run β (encPr C R r) F ω s).v b = s.v b) ∧
    ∀ p, (run β (encPr C R r) F ω s).v (.inl (r.val, p)) = locRun C R β F ω r s.v p := by
  refine ⟨run_r_of_noMeas β _ F ω (encPr_noMeas C R r) s, fun b hb => ?_, fun p => ?_⟩
  · refine run_v_of_notMem β _ F ω (fun x hx hm => ?_) s
    obtain ⟨p, rfl⟩ := encPr_supp C R r x hx b hm
    exact hb p rfl
  · have hlab : Function.Injective fun e : EL => (Sum.inl (r, e) : IL C R) :=
      fun _ _ h => (Prod.mk.inj (Sum.inl_injective h)).2
    have e1 : encPr C R r = ((encL.map fun x => (x.1, x.2.map (blk C r.val) (blk_inj C r.val))).map
        fun x => ((Sum.inl (r, x.1) : IL C R), x.2)) := by
      simp [encPr, encR, Function.comp_def]
    have h1 := run_relab (fun e : EL => (Sum.inl (r, e) : IL C R)) hlab β
      (encL.map fun x => (x.1, x.2.map (blk C r.val) (blk_inj C r.val))) F ω s
    have h2 := run_map (blk C r.val) (blk_inj C r.val) (β ∘ fun e : EL => (Sum.inl (r, e) : IL C R))
      encL (F ∘ fun e => Sum.inl (r, e)) (ω ∘ fun e => Sum.inl (r, e))
      (PSt.relab (fun e : EL => (Sum.inl (r, e) : IL C R)) s)
    rw [← e1] at h1
    have h3 := congrArg (fun t => (PSt.comap (blk C r.val) t).v p) h1
    rw [h2] at h3
    simp only [PSt.comap, PSt.relab, Function.comp_apply] at h3
    rw [blk] at h3
    rw [h3, locRun]
    exact congrFun (run_v_indep _ _ _ _ _ _ _) p

/-- **All encoders**: the bits of every register block are the local runs of its encoder, the
other bits and the records are unchanged. -/
theorem run_encAll (β : IL C R → Bool) (F : IL C R → PF) (ω : IL C R → Bool) :
    ∀ (l : List (RQ C R)), l.Nodup → ∀ s : PSt (BQ C.prog) (IL C R),
      (run β (l.flatMap (encPr C R)) F ω s).r = s.r ∧
      (∀ b, (∀ r ∈ l, ∀ p, b ≠ .inl (r.val, p)) → (run β (l.flatMap (encPr C R)) F ω s).v b =
        s.v b) ∧
      ∀ r ∈ l, ∀ p, (run β (l.flatMap (encPr C R)) F ω s).v (.inl (r.val, p)) =
        locRun C R β F ω r s.v p := by
  intro l
  induction l with
  | nil => intro _ s; exact ⟨rfl, fun _ _ => rfl, fun r hr => absurd hr List.not_mem_nil⟩
  | cons r l ih =>
    intro hn s
    rw [List.nodup_cons] at hn
    rw [List.flatMap_cons, run_append]
    obtain ⟨a1, b1, c1⟩ := run_encPr C R β F ω r s
    obtain ⟨a2, b2, c2⟩ := ih hn.2 (run β (encPr C R r) F ω s)
    have hloc : ∀ r' ∈ l, locRun C R β F ω r' (run β (encPr C R r) F ω s).v =
        locRun C R β F ω r' s.v := by
      intro r' hr'
      have hne : r' ≠ r := fun h => hn.1 (h ▸ hr')
      unfold locRun
      congr 3
      funext p
      refine b1 _ fun p' he => hne ?_
      exact Subtype.ext (Prod.mk.inj (Sum.inl_injective he)).1
    refine ⟨a2.trans a1, fun b hb => ?_, fun r' hr' p => ?_⟩
    · rw [b2 b fun r' hr' => hb r' (List.mem_cons_of_mem _ hr'), b1 b (hb r List.mem_cons_self)]
    · rcases List.mem_cons.mp hr' with rfl | hr'
      · rw [b2 _ fun r'' hr'' p' he => ?_, c1]
        exact hn.1 ((Subtype.ext (Prod.mk.inj (Sum.inl_injective he)).1) ▸ hr'')
      · rw [c2 r' hr' p, hloc r' hr']

end InjRun

/-! ### One picture of the injected circuit -/

section Picture

variable {Out : Type} (C : Circuit Out) (R : Finset C.Q)

/-- **The hypotheses of injection**: the first location of every register qubit `r` is the wait
`wl r`, and every other qubit is prepared at its first location (or never used). -/
structure InjOK (wl : C.Q → C.L) : Prop where
  /-- The first location on a register qubit is a wait. -/
  wait : ∀ r ∈ R, ∃ pre post, C.prog = pre ++ (wl r, .wait r) :: post ∧ ∀ x ∈ pre, r ∉ x.2.supp
  /-- The other qubits are fresh. -/
  fresh : ∀ q ∉ R, FirstPrep C.prog q

/-- The bases of one picture of the injected circuit. -/
def pBasis (βe : EL → Bool) (βf : BS5Tower.Site C.prog → Bool) : IL C R → Bool
  | .inl e => βe e.2
  | .inr s => βf s

/-- The error left by the faulty encoder of `r` in one picture. -/
def encErr (βe : EL → Bool) (Fp : IL C R → PF) (r : RQ C R) : Pos → Bool :=
  (run βe encL (fun e => Fp (.inl (r, e))) 0 0).v

/-- The faults of `FT(C)` carrying the errors of the encoders, at the first waits. -/
noncomputable def dltAll (wl : C.Q → C.L) (βe : EL → Bool) (Fp : IL C R → PF) :
    BS5Tower.Site C.prog → PF :=
  ∑ r : RQ C R, dltF (wl r.val) (encErr C R βe Fp r)

/-- The encoded initial point: the fault-free encoder outputs on the register blocks, zero on
the other blocks, the ancillas unchanged. -/
def vStar (βe : EL → Bool) (ω : IL C R → Bool) (X : BQ C.prog → Bool) : BQ C.prog → Bool
  | .inl (q, p) => if h : q ∈ R then
      (run βe encL 0 (fun e => ω (.inl (⟨q, h⟩, e))) ⟨fun p => X (.inl (q, p)), 0⟩).v p
    else false
  | .inr a => X (.inr a)

/-- The sum of the encoder errors on the register blocks. -/
noncomputable def errAll (βe : EL → Bool) (Fp : IL C R → PF) : BQ C.prog → Bool :=
  ∑ r : RQ C R, blkE r.val (encErr C R βe Fp r)

/-- The other blocks, as they are at the start. -/
def junk (X : BQ C.prog → Bool) : BQ C.prog → Bool
  | .inl (q, p) => if q ∈ R then false else X (.inl (q, p))
  | .inr _ => false

theorem blkE_sum_apply (e : RQ C R → Pos → Bool) (q : C.Q) (p : Pos) :
    (∑ r : RQ C R, blkE (P := C.prog) r.val (e r)) (.inl (q, p)) =
      if h : q ∈ R then e ⟨q, h⟩ p else false := by
  rw [Finset.sum_apply]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨q, h⟩]
    · simp [blkE]
    · intro r _ hr
      have : q ≠ r.val := fun he => hr (Subtype.ext he.symm)
      rw [show (0 : Bool) = false from rfl]
      simp [blkE, this]
    · simp
  · refine Finset.sum_eq_zero fun r _ => ?_
    have : q ≠ r.val := fun he => h (he ▸ r.property)
    simp [blkE, this]
    rfl

theorem blkE_sum_inr (e : RQ C R → Pos → Bool) (a : Lnk C.prog × Chk) :
    (∑ r : RQ C R, blkE (P := C.prog) r.val (e r)) (.inr a) = false := by
  rw [Finset.sum_apply]
  exact Finset.sum_eq_zero fun r _ => rfl

theorem run_sum {Q L ι : Type} [DecidableEq Q] [DecidableEq L] (β : L → Bool)
    (P : List (L × Op Q)) (s : Finset ι) (F : ι → L → PF) (E : ι → Q → Bool)
    (h : ∀ i ∈ s, run β P 0 0 ⟨E i, 0⟩ = run β P (F i) 0 0) :
    run β P 0 0 ⟨∑ i ∈ s, E i, 0⟩ = run β P (∑ i ∈ s, F i) 0 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (run_zero β P).trans (run_zero β P).symm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have e0 : (⟨E i + ∑ j ∈ s, E j, 0⟩ : PSt Q L) = ⟨E i, 0⟩ + ⟨∑ j ∈ s, E j, 0⟩ := by
      ext <;> simp
    have e1 := run_add β P 0 0 0 0 ⟨E i, 0⟩ ⟨∑ j ∈ s, E j, 0⟩
    have e2 := run_add β P (F i) (∑ j ∈ s, F j) 0 0 0 0
    rw [add_zero, add_zero, ← e0] at e1
    have z0 : (0 : PSt Q L) + 0 = 0 := by ext <;> simp
    rw [add_zero, z0] at e2
    rw [e1, e2, h i (Finset.mem_insert_self i s),
      ih fun j hj => h j (Finset.mem_insert_of_mem hj)]

theorem badd_false (a : Bool) : a + false = a := by cases a <;> rfl

/-- **One picture of the injected circuit**: the records of `FT(C)` after the noisy encoders
are those of `FT(C)` from the encoded point `vStar`, with the encoder errors moved to faults at
the first waits of the register qubits. -/
theorem picture_core {wl : C.Q → C.L} (hok : InjOK C R wl) (βe : EL → Bool)
    (βf : BS5Tower.Site C.prog → Bool) (Fp : IL C R → PF) (ω : IL C R → Bool)
    (X : BQ C.prog → Bool) :
    (fun s => (run (pBasis C R βe βf) (injProg C R) Fp ω ⟨X, 0⟩).r (.inr s)) =
      (run βf (BS5Tower.ftProg C.prog) (fun s => Fp (.inr s) + dltAll C R wl βe Fp s)
        (fun s => ω (.inr s)) ⟨vStar C R βe ω X, 0⟩).r := by
  set β := pBasis C R βe βf
  set T := run β (encPart C R) Fp ω ⟨X, 0⟩ with hT
  obtain ⟨hTr, hTo, hTb⟩ := run_encAll C R β Fp ω R.attach.toList (Finset.nodup_toList _) ⟨X, 0⟩
  rw [← encPart_eq] at hTr hTo hTb
  set F' : BS5Tower.Site C.prog → PF := fun s => Fp (.inr s)
  set ω' : BS5Tower.Site C.prog → Bool := fun s => ω (.inr s)
  -- the encoders, then `FT(C)` relabelled
  have hL : (fun s => (run β (injProg C R) Fp ω ⟨X, 0⟩).r (.inr s)) =
      (run βf (BS5Tower.ftProg C.prog) F' ω' ⟨T.v, 0⟩).r := by
    have hrel := run_relab (Sum.inr : BS5Tower.Site C.prog → IL C R) Sum.inr_injective β
      (BS5Tower.ftProg C.prog) Fp ω T
    have e1 : PSt.relab (Sum.inr : BS5Tower.Site C.prog → IL C R) T = ⟨T.v, 0⟩ := by
      ext b
      · rfl
      · change T.r (.inr b) = false
        rw [hTr]
        rfl
    rw [e1] at hrel
    have e2 : injProg C R = encPart C R ++
        (BS5Tower.ftProg C.prog).map fun x => ((Sum.inr x.1 : IL C R), x.2) := rfl
    rw [e2, run_append, ← hT]
    exact congrArg PSt.r hrel
  -- the decomposition of the bits after the encoders
  have hdec : ∀ b, T.v b = (vStar C R βe ω X + errAll C R βe Fp) b + junk C R X b := by
    intro b
    rcases b with ⟨q, p⟩ | a
    · by_cases h : q ∈ R
      · rw [hTb ⟨q, h⟩ (by simp) p, locRun]
        have e := run_add (fun e => β (.inl (⟨q, h⟩, e))) encL 0 (fun e => Fp (.inl (⟨q, h⟩, e)))
          (fun e => ω (.inl (⟨q, h⟩, e))) 0 ⟨fun p => X (.inl (q, p)), 0⟩ 0
        have e0 : (⟨fun p => X (.inl (q, p)), 0⟩ : PSt Pos EL) + 0 =
            ⟨fun p => X (.inl (q, p)), 0⟩ := by ext <;> simp
        rw [zero_add, add_zero, e0] at e
        rw [e, PSt.add_v, Pi.add_apply, Pi.add_apply, errAll, blkE_sum_apply]
        simp only [vStar, junk, h, ↓reduceDIte, ↓reduceIte, encErr]
        rw [badd_false]
        rfl
      · rw [hTo _ fun r _ p' he => h (by
          have := (Prod.mk.inj (Sum.inl_injective he)).1
          rw [this]; exact r.property)]
        rw [Pi.add_apply, errAll, blkE_sum_apply]
        simp [vStar, junk, h]
    · rw [hTo _ fun r _ p' he => Sum.inr_ne_inl he]
      rw [Pi.add_apply, errAll, blkE_sum_inr]
      simp [vStar, junk]
  -- the other blocks are fresh
  have hfr : (run βf (BS5Tower.ftProg C.prog) F' ω' ⟨T.v, 0⟩).r =
      (run βf (BS5Tower.ftProg C.prog) F' ω'
        ⟨vStar C R βe ω X + errAll C R βe Fp, 0⟩).r := by
    refine run_fresh βf _ F' ω' _ _ rfl fun b hb => ?_
    rw [hdec b] at hb
    rcases b with ⟨q, p⟩ | a
    · by_cases h : q ∈ R
      · simp [junk, h] at hb
      · exact firstPrep_ft C.prog (hok.fresh q h) p
    · simp [junk] at hb
  -- the encoder errors are faults at the first waits
  have hmove : run βf (BS5Tower.ftProg C.prog) 0 0 ⟨errAll C R βe Fp, 0⟩ =
      run βf (BS5Tower.ftProg C.prog) (dltAll C R wl βe Fp) 0 0 := by
    refine run_sum βf _ univ _ _ fun r _ => ?_
    obtain ⟨pre, post, hs, hpre⟩ := hok.wait r.val r.property
    exact frame_move βf C.nodup hs hpre _
  have z0 : (0 : PSt (BQ C.prog) (BS5Tower.Site C.prog)) + 0 = 0 := by ext <;> simp
  have hlin1 := run_add βf (BS5Tower.ftProg C.prog) F' 0 ω' 0 ⟨vStar C R βe ω X, 0⟩
    ⟨errAll C R βe Fp, 0⟩
  have hlin2 := run_add βf (BS5Tower.ftProg C.prog) F' (dltAll C R wl βe Fp) ω' 0
    ⟨vStar C R βe ω X, 0⟩ 0
  have e3 : (⟨vStar C R βe ω X, 0⟩ : PSt (BQ C.prog) (BS5Tower.Site C.prog)) +
      ⟨errAll C R βe Fp, 0⟩ = ⟨vStar C R βe ω X + errAll C R βe Fp, 0⟩ := by ext <;> simp
  have e4 : (⟨vStar C R βe ω X, 0⟩ : PSt (BQ C.prog) (BS5Tower.Site C.prog)) + 0 =
      ⟨vStar C R βe ω X, 0⟩ := by ext <;> simp
  rw [add_zero, add_zero, e3] at hlin1
  rw [add_zero, e4] at hlin2
  rw [hL, hfr, hlin1, hmove, ← hlin2]
  rfl

/-- The encoded point satisfies the encoding condition of `BS5Tower`. -/
theorem encP_vStar (βe : EL → Bool) (o : Bool)
    (henc : ∀ v ω, lp o (run βe encL 0 ω ⟨v, 0⟩).v = cst5 (v (0, 0))) (ω : IL C R → Bool)
    (X : BQ C.prog → Bool) :
    EncP o (fun q => if q ∈ R then X (.inl (q, (0, 0))) else false) (vStar C R βe ω X) := by
  intro q
  by_cases h : q ∈ R
  · have e : blkW (vStar C R βe ω X) q =
        (run βe encL 0 (fun e => ω (.inl (⟨q, h⟩, e))) ⟨fun p => X (.inl (q, p)), 0⟩).v := by
      funext p
      simp [blkW, vStar, h]
    rw [e, henc]
    simp [h]
  · have e : blkW (vStar C R βe ω X) q = 0 := by
      funext p
      simp [blkW, vStar, h]
      rfl
    rw [e, lp_zero]
    simp [h]
    rfl

end Picture

/-! ### Lemma 14.5 with injection, in the two-bit model -/

section Sim

variable {Out : Type} (C : Circuit Out) (R : Finset C.Q)

open Classical in
/-- **The faulty sites of `FT(C)` seen by the simulation**: the faulty sites of `FT(C)`, and the
transversal wait of the first location `wl r` of every register qubit `r` whose encoder has a
faulty location. -/
noncomputable def phiS (wl : C.Q → C.L) (Φ : Finset (IL C R)) : Finset (BS5Tower.Site C.prog) :=
  Φ.preimage Sum.inr Sum.inr_injective.injOn ∪
    (univ.filter fun r : RQ C R => ∃ e, (Sum.inl (r, e) : IL C R) ∈ Φ).biUnion
      fun r => univ.image (BS5Tower.gs C.prog (wl r.val))

/-- The faults of `FT(C)` of the simulation: the faults of the sites of `FT(C)` and the encoder
errors at the first waits, in both pictures. -/
noncomputable def simF (wl : C.Q → C.L) (F : IL C R → Fault) : BS5Tower.Site C.prog → Fault :=
  fun s => ((F (.inr s)).1 + dltAll C R wl encB (fun l => (F l).1) s,
    (F (.inr s)).2 + dltAll C R wl (fun e => !encB e) (fun l => (F l).2) s)

theorem dltF_zero {P : List (C.L × Op C.Q)} (l₀ : C.L) (s : BS5Tower.Site P) :
    dltF l₀ (0 : Pos → Bool) s = 0 := by
  rcases s with ⟨k, c⟩ | ⟨l, g⟩
  · rfl
  · by_cases h : l = l₀
    · simp [dltF, h]
      rfl
    · simp [dltF, h]

theorem dltAll_eq_zero (wl : C.Q → C.L) (βe : EL → Bool) (Fp : IL C R → PF)
    {Φ : Finset (IL C R)} (hF : ∀ l, l ∉ Φ → Fp l = 0) {s : BS5Tower.Site C.prog}
    (hs : s ∉ phiS C R wl Φ) : dltAll C R wl βe Fp s = 0 := by
  rw [dltAll, Finset.sum_apply]
  refine Finset.sum_eq_zero fun r _ => ?_
  by_cases hr : ∃ e, (Sum.inl (r, e) : IL C R) ∈ Φ
  · rcases s with ⟨k, c⟩ | ⟨l, g⟩
    · rfl
    · simp only [dltF]
      split_ifs with hl
      · exfalso
        refine hs (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, by simp [hr], ?_⟩))
        subst hl
        exact Finset.mem_image.mpr ⟨g, Finset.mem_univ _, rfl⟩
      · rfl
  · simp only [not_exists] at hr
    have he : encErr C R βe Fp r = 0 := by
      rw [encErr, run_congr (P := encL) (F' := 0) (ω' := 0)
        fun x _ => ⟨rfl, hF (Sum.inl (r, x.1)) (hr x.1), rfl⟩]
      rw [run_zero]
      rfl
    rw [he]
    exact dltF_zero C (wl r.val) s

theorem simF_eq_zero (wl : C.Q → C.L) {Φ : Finset (IL C R)} {F : IL C R → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) (s : BS5Tower.Site C.prog) (hs : s ∉ phiS C R wl Φ) :
    simF C R wl F s = 0 := by
  have h1 : F (.inr s) = 0 := hF _ fun h => hs (Finset.mem_union_left _ (by simpa using h))
  simp only [simF, h1]
  rw [dltAll_eq_zero C R wl _ _ (fun l hl => by rw [hF l hl]; rfl) hs,
    dltAll_eq_zero C R wl _ _ (fun l hl => by rw [hF l hl]; rfl) hs]
  rfl

/-- **Fresh qubits do not change the record of `C`.** -/
theorem grecord_fresh {wl : C.Q → C.L} (hok : InjOK C R wl) (G : C.L → Fault) (τ : C.L → Bool)
    {x x' z z' : C.Q → Bool} (hx : ∀ r ∈ R, x r = x' r) (hz : ∀ r ∈ R, z r = z' r) :
    grecord C x z G τ = grecord C x' z' G τ := by
  have h1 := run_fresh C.basis C.prog (fun l => (G l).1) τ ⟨x, 0⟩ ⟨x', 0⟩ rfl fun q hq =>
    hok.fresh q fun hr => hq (hx q hr)
  have h2 := run_fresh (fun l => !C.basis l) C.prog (fun l => (G l).2) τ ⟨z, 0⟩ ⟨z', 0⟩ rfl
    fun q hq => hok.fresh q fun hr => hq (hz q hr)
  funext l
  simp only [grecord, grec, grun, h1, h2]

/-- **The injected circuit simulates `C` with the faults `G` and the tape shift `h`**: from every
initial point whose encoder inputs carry the bits `(x r, z r)` of the register, its outcome is the
outcome of `C` from `(x, z)`. -/
def InjSim (F : IL C R → Fault) (G : C.L → Fault) (h : C.L → Bool) : Prop :=
  ∀ (X Z : BQ C.prog → Bool) (x z : C.Q → Bool), (∀ r ∈ R, X (.inl (r, (0, 0))) = x r) →
    (∀ r ∈ R, Z (.inl (r, (0, 0))) = z r) → ∀ ω : IL C R → Bool,
      (injC C R).readout (grecord (injC C R) X Z F ω) =
        C.readout (grecord C x z G
          (BS5Tower.piHom C.prog C.basis false (fun s => ω (.inr s)) + h))

/-- If `C` with the faults `G` simulates `FT(C)` with the encoder errors moved to the first waits
(`simF`), it simulates the injected circuit. -/
theorem injSim_of_sim {wl : C.Q → C.L} (hok : InjOK C R wl) {F : IL C R → Fault}
    {G : C.L → Fault} {h : C.L → Bool}
    (hsim : ∀ (x z : C.Q → Bool) (X Z : BQ C.prog → Bool), EncP false x X → EncP (!false) z Z →
      ∀ ω, (BS5Tower.ftR false C).readout (grecord (BS5Tower.ftR false C) X Z (simF C R wl F) ω) =
        C.readout (grecord C x z G (BS5Tower.piHom C.prog C.basis false ω + h))) :
    InjSim C R F G h := by
  intro X Z x z hx hz ω
  set ω' : BS5Tower.Site C.prog → Bool := fun s => ω (.inr s)
  set VX := vStar C R encB ω X
  set VZ := vStar C R (fun e => !encB e) ω Z
  have hX : EncP false (fun q => if q ∈ R then X (.inl (q, (0, 0))) else false) VX :=
    encP_vStar C R encB false encX ω X
  have hZ : EncP (!false) (fun q => if q ∈ R then Z (.inl (q, (0, 0))) else false) VZ :=
    encP_vStar C R (fun e => !encB e) true encZ ω Z
  have key := hsim _ _ VX VZ hX hZ ω'
  have hrec : (fun s => grecord (injC C R) X Z F ω (.inr s)) =
      grecord (BS5Tower.ftR false C) VX VZ (simF C R wl F) ω' := by
    have cX := picture_core C R hok encB (BS5Tower.ftBasis C.prog C.basis false)
      (fun l => (F l).1) ω X
    have cZ := picture_core C R hok (fun e => !encB e)
      (fun s => !BS5Tower.ftBasis C.prog C.basis false s) (fun l => (F l).2) ω Z
    have bX : pBasis C R encB (BS5Tower.ftBasis C.prog C.basis false) = (injC C R).basis := by
      funext l
      rcases l with e | s <;> rfl
    have bZ : pBasis C R (fun e => !encB e) (fun s => !BS5Tower.ftBasis C.prog C.basis false s) =
        fun l => !(injC C R).basis l := by
      funext l
      rcases l with e | s <;> rfl
    rw [bX] at cX
    rw [bZ] at cZ
    funext s
    have eX := congrFun cX s
    have eZ := congrFun cZ s
    change (if (injC C R).basis (.inr s) then
        (run (fun l => !(injC C R).basis l) (injC C R).prog (fun l => (F l).2) ω ⟨Z, 0⟩).r
          (.inr s)
      else (run (injC C R).basis (injC C R).prog (fun l => (F l).1) ω ⟨X, 0⟩).r (.inr s)) =
      (if (BS5Tower.ftR false C).basis s then
        (run (fun l => !(BS5Tower.ftR false C).basis l) (BS5Tower.ftR false C).prog
          (fun l => (simF C R wl F l).2) ω' ⟨VZ, 0⟩).r s
      else (run (BS5Tower.ftR false C).basis (BS5Tower.ftR false C).prog
          (fun l => (simF C R wl F l).1) ω' ⟨VX, 0⟩).r s)
    have hb : (injC C R).basis (.inr s) = (BS5Tower.ftR false C).basis s := rfl
    rw [hb]
    split_ifs
    · exact eZ
    · exact eX
  change (BS5Tower.ftR false C).readout (fun s => grecord (injC C R) X Z F ω (.inr s)) = _
  rw [hrec, key]
  congr 1
  refine grecord_fresh C R hok _ _ (fun r hr => ?_) (fun r hr => ?_)
  · simp [hr, hx r hr]
  · simp [hr, hz r hr]

/-- **Lemma 14.5 and Theorem 14.6 with injection, two-bit model** (`[[25, 1, 5]]` code, `t = 2`):
for Pauli faults `F` of the injected circuit confined to `Φ` there are faults `G` of `C`
confined to the bad locations of `phiS Φ` (the faulty sites of `FT(C)`, plus the transversal
wait of the first location of every register qubit with a faulty encoder) and a tape shift `h`
such that, from every initial point whose encoder inputs carry the bits `(x r, z r)` of the
register, the outcome of the injected circuit is the outcome of `C` from `(x, z)`. -/
theorem inj_sim {wl : C.Q → C.L} (hok : InjOK C R wl) {Φ : Finset (IL C R)}
    {F : IL C R → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badS C.nodup (phiS C R wl Φ) → G l = 0) ∧ ∃ h : C.L → Bool,
      ∀ (X Z : BQ C.prog → Bool) (x z : C.Q → Bool), (∀ r ∈ R, X (.inl (r, (0, 0))) = x r) →
        (∀ r ∈ R, Z (.inl (r, (0, 0))) = z r) → ∀ ω : IL C R → Bool,
          (injC C R).readout (grecord (injC C R) X Z F ω) =
            C.readout (grecord C x z G
              (BS5Tower.piHom C.prog C.basis false (fun s => ω (.inr s)) + h)) := by
  obtain ⟨G, hG, h, hsim⟩ := exists_simR false C (Φ := phiS C R wl Φ) (F := simF C R wl F)
    (simF_eq_zero C R wl hF)
  exact ⟨G, hG, h, injSim_of_sim C R hok hsim⟩

end Sim

/-! ### The input of the injected circuit, and the Born rule -/

section Lift

variable {Out : Type} (C : Circuit Out)

/-- The input position `(q, (0, 0))` of the block of `q`. -/
def inp (q : C.Q) : BQ C.prog := .inl (q, (0, 0))

/-- The bits away from the input positions. -/
def offPart (U : BQ C.prog → F2) : BQ C.prog → F2
  | .inl (q, p) => if p = (0, 0) then 0 else U (.inl (q, p))
  | .inr a => U (.inr a)

/-- **The physical input of the injected circuit**: the input `ρ` of `C`, the qubit `q` at the
input position of its block, every other qubit in `|0⟩`. -/
noncomputable def liftM (M : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    Matrix (BQ C.prog → F2) (BQ C.prog → F2) ℂ :=
  Matrix.of fun U V => if offPart C U = 0 ∧ offPart C V = 0 then
    M (fun q => U (inp C q)) (fun q => V (inp C q)) else 0

/-- A point of `C` placed at the input positions. -/
def liftB (x : C.Q → Bool) : BQ C.prog → Bool
  | .inl (q, p) => decide (p = (0, 0)) && x q
  | .inr _ => false

/-- A point with `z` at the input positions and `w` elsewhere. -/
def extZ (z : C.Q → Bool) (w : BQ C.prog → Bool) : BQ C.prog → Bool
  | .inl (q, p) => if p = (0, 0) then z q else w (.inl (q, p))
  | .inr a => w (.inr a)

theorem sum_pos_single {M : Type} [AddCommMonoid M] (a : M) :
    ∑ p : Pos, (if p = (0, 0) then a else 0) = a := by
  rw [Finset.sum_ite_eq']
  simp

theorem dot_extZ (z : C.Q → Bool) (w : BQ C.prog → Bool) (D : BQ C.prog → F2) :
    toF (extZ C z w) ⬝ᵥ D = toF z ⬝ᵥ (fun q => D (inp C q)) + toF w ⬝ᵥ offPart C D := by
  simp only [dotProduct]
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type, Fintype.sum_prod_type]
  have e : ∀ q, ∑ p : Pos, toF (extZ C z w) (.inl (q, p)) * D (.inl (q, p)) =
      toF z q * D (inp C q) + ∑ p : Pos, toF w (.inl (q, p)) * offPart C D (.inl (q, p)) := by
    intro q
    have e' : ∀ p : Pos, toF (extZ C z w) (.inl (q, p)) * D (.inl (q, p)) =
        (if p = (0, 0) then toF z q * D (inp C q) else 0) +
          toF w (.inl (q, p)) * offPart C D (.inl (q, p)) := by
      intro p
      by_cases hp : p = (0, 0)
      · subst hp
        simp [extZ, offPart, inp]
      · simp [extZ, offPart, hp]
    rw [Finset.sum_congr rfl fun p _ => e' p, Finset.sum_add_distrib, sum_pos_single]
  rw [Finset.sum_congr rfl fun q _ => e q, Finset.sum_add_distrib, add_assoc]
  simp only [Fintype.sum_prod_type]
  rfl

theorem toF_liftB_off (x : C.Q → Bool) : offPart C (toF (liftB C x)) = 0 := by
  funext b
  rcases b with ⟨q, p⟩ | a
  · by_cases hp : p = (0, 0) <;> simp [offPart, liftB, hp]
  · simp [offPart, liftB]

theorem toF_liftB_inp (x : C.Q → Bool) : (fun q => toF (liftB C x) (inp C q)) = toF x := by
  funext q
  simp [liftB, inp]

theorem offPart_add (U V : BQ C.prog → F2) : offPart C (U + V) = offPart C U + offPart C V := by
  funext b
  rcases b with ⟨q, p⟩ | a
  · by_cases hp : p = (0, 0) <;> simp [offPart, hp]
  · simp [offPart]

/-- `V` is the lift of `x` iff it vanishes off the inputs and is `x` on them. -/
theorem eq_liftB_iff (x : C.Q → Bool) (V : BQ C.prog → F2) :
    V = toF (liftB C x) ↔ offPart C V = 0 ∧ (fun q => V (inp C q)) = toF x := by
  constructor
  · rintro rfl
    exact ⟨toF_liftB_off C x, toF_liftB_inp C x⟩
  · rintro ⟨h1, h2⟩
    funext b
    rcases b with ⟨q, p⟩ | a
    · by_cases hp : p = (0, 0)
      · subst hp
        have := congrFun h2 q
        simp only [inp] at this
        simp [liftB, this]
      · have := congrFun h1 (.inl (q, p))
        simp only [offPart, hp, ↓reduceIte, Pi.zero_apply] at this
        simp [liftB, hp, this]
    · have := congrFun h1 (.inr a)
      simp only [offPart, Pi.zero_apply] at this
      simp [liftB, this]

/-- **A lifted phase point**: the lift of `A(x, z)` is the average of the phase points
`A(x↑, z↑ + w)`, `x` and `z` at the input positions, `w` arbitrary elsewhere. -/
theorem liftM_ppoB (x z : C.Q → Bool) :
    liftM C (ppoB x z) = ((2 : ℂ) ^ Fintype.card (BQ C.prog))⁻¹ •
      ∑ w : BQ C.prog → Bool, ppoB (liftB C x) (extZ C z w) := by
  ext U V
  rw [Matrix.smul_apply, Matrix.sum_apply]
  simp only [liftM, Matrix.of_apply, ppoB, ppo_apply, smul_eq_mul]
  by_cases hV : V = toF (liftB C x)
  · obtain ⟨hV1, hV2⟩ := (eq_liftB_iff C x V).mp hV
    simp only [hV, ↓reduceIte]
    have e : ∀ w : BQ C.prog → Bool, sg (toF (extZ C z w) ⬝ᵥ (U + toF (liftB C x))) =
        sg (toF z ⬝ᵥ (fun q => U (inp C q) + toF x q)) * sg (toF w ⬝ᵥ offPart C U) := by
      intro w
      rw [dot_extZ, sg_add, offPart_add, toF_liftB_off, add_zero]
      congr 3
    simp only [e]
    rw [← Finset.mul_sum, sum_sg_dot]
    have hU : (offPart C U = 0 ∧ offPart C (toF (liftB C x)) = 0) ↔ offPart C U = 0 :=
      ⟨fun h => h.1, fun h => ⟨h, toF_liftB_off C x⟩⟩
    simp only [hU, toF_liftB_inp]
    split_ifs with h0
    · have : (fun q => U (inp C q)) + toF x = fun q => U (inp C q) + toF x q := rfl
      rw [this]
      field_simp
    · simp
  · have hne : ¬ (offPart C U = 0 ∧ offPart C V = 0 ∧ (fun q => V (inp C q)) = toF x) :=
      fun h => hV ((eq_liftB_iff C x V).mpr h.2)
    simp only [hV, ↓reduceIte, Finset.sum_const_zero, mul_zero]
    split_ifs with h1 h2
    · exact absurd ⟨h1.1, h1.2, h2⟩ hne
    · rfl
    · rfl

end Lift

/-! ### Lemma 14.5 with injection, Born rule -/

section Born

variable {Out : Type} [DecidableEq Out] (C : Circuit Out) (R : Finset C.Q)

/-- The tape of `FT(C)` inside the tape of the injected circuit. -/
def resH : (IL C R → Bool) →+ (BS5Tower.Site C.prog → Bool) where
  toFun ω s := ω (.inr s)
  map_zero' := rfl
  map_add' _ _ := rfl

omit [DecidableEq Out] in
theorem resH_surjective : Function.Surjective (resH C R) := fun τ => ⟨Sum.elim 0 τ, rfl⟩

omit [DecidableEq Out] in
theorem liftM_sum (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    liftM C ρ = ∑ x : C.Q → Bool, ∑ z : C.Q → Bool, ppCoef ρ x z • liftM C (ppoB x z) := by
  conv_lhs => rw [← sum_ppCoef_smul ρ]
  ext U V
  simp only [liftM, Matrix.of_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs
  · rfl
  · simp

/-- **The Born rule from the simulation of points**: if the injected circuit simulates `C` with the
faults `G`, it has on `liftM ρ` the Born-rule outcome distribution of `C` with the faults `G` on
`ρ`. -/
theorem bornLawI_of_injSim {F : IL C R → Fault} {G : C.L → Fault} {h : C.L → Bool}
    (hsim : InjSim C R F G h) (ρ) :
    bornLawI (injC C R) (liftM C ρ) F = bornLawI C ρ G := by
  funext out
  rw [bornLawI_eq_wtr, bornLawI_eq_wtr, liftM_sum]
  conv_rhs => rw [← sum_ppCoef_smul ρ]
  congr 1
  rw [wtr_finsum, wtr_finsum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [wtr_sum, wtr_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  congr 1
  rw [liftM_ppoB, wtr_smul, wtr_finsum]
  have hpt : ∀ w : BQ C.prog → Bool,
      wtr (injC C R) F (fun r => if (injC C R).readout r = out then 1 else 0)
        (ppoB (liftB C x) (extZ C z w)) =
      wtr C G (fun r => if C.readout r = out then 1 else 0) (ppoB x z) := by
    intro w
    rw [wtr_ppoB, wtr_ppoB]
    have e1 := lawOf_eq_avg
      (fun ω => (injC C R).readout (grecord (injC C R) (liftB C x) (extZ C z w) F ω)) out
    have e2 := lawOf_eq_avg (fun τ => C.readout (grecord C x z G τ)) out
    rw [← e1, ← e2]
    refine congrArg Complex.ofReal ?_
    have e3 : (fun ω => (injC C R).readout (grecord (injC C R) (liftB C x) (extZ C z w) F ω)) =
        fun ω => C.readout (grecord C x z G
          (((BS5Tower.piHom C.prog C.basis false).comp (resH C R)) ω + h)) :=
      funext fun ω => hsim _ _ x z (fun r _ => by simp [liftB]) (fun r _ => by simp [extZ]) ω
    rw [e3]
    have hs : Function.Surjective ((BS5Tower.piHom C.prog C.basis false).comp (resH C R)) := by
      rw [AddMonoidHom.coe_comp]
      exact (BS5Tower.piHom_surjective C.basis false).comp (resH_surjective C R)
    exact congrFun (lawOf_comp_add ((BS5Tower.piHom C.prog C.basis false).comp (resH C R)) hs h
      fun τ => C.readout (grecord C x z G τ)) out
  rw [Finset.sum_congr rfl fun w _ => hpt w, Finset.sum_const, Finset.card_univ,
    Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul]
  push_cast
  field_simp

/-- **Lemma 14.5 and Theorem 14.6 with injection, Born rule** (`[[25, 1, 5]]` code, `t = 2`): for
Pauli faults `F` of the injected circuit (noisy encoders, then `FT(C)`) confined to `Φ`, there
are Pauli faults `G` of `C` confined to the bad locations of `phiS Φ` — the faulty sites of
`FT(C)` and the transversal wait of the first location of every register qubit whose encoder has
a faulty location — such that for every input `ρ` of `C`, the injected circuit on the physical
input `liftM ρ` (`ρ` at the input positions, `|0⟩` elsewhere) has the Born-rule outcome
distribution of `C` with the faults `G` on `ρ`. -/
theorem bornLawI_inj {wl : C.Q → C.L} (hok : InjOK C R wl) {Φ : Finset (IL C R)}
    {F : IL C R → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badS C.nodup (phiS C R wl Φ) → G l = 0) ∧
      ∀ ρ, bornLawI (injC C R) (liftM C ρ) F = bornLawI C ρ G := by
  obtain ⟨G, hG, h, hsim⟩ := inj_sim C R hok hF
  exact ⟨G, hG, bornLawI_of_injSim C R hsim⟩

end Born

/-! ### The physical input, and the level reduction with injection -/

section Reduction

variable {Out : Type} (C : Circuit Out) (R : Finset C.Q)

/-- The isometry placing a state of `C` at the input positions, `|0⟩` elsewhere. -/
noncomputable def liftJ : Matrix (BQ C.prog → F2) (C.Q → F2) ℂ :=
  Matrix.of fun U u => if offPart C U = 0 ∧ (fun q => U (inp C q)) = u then 1 else 0

/-- The placed basis vector. -/
def placeF (u : C.Q → F2) : BQ C.prog → F2
  | .inl (q, p) => if p = (0, 0) then u q else 0
  | .inr _ => 0

theorem placeF_spec (u : C.Q → F2) (U : BQ C.prog → F2) :
    (offPart C U = 0 ∧ (fun q => U (inp C q)) = u) ↔ U = placeF C u := by
  constructor
  · rintro ⟨h1, h2⟩
    funext b
    rcases b with ⟨q, p⟩ | a
    · by_cases hp : p = (0, 0)
      · subst hp
        simp [placeF, ← h2, inp]
      · have := congrFun h1 (.inl (q, p))
        simp only [offPart, hp, ↓reduceIte, Pi.zero_apply] at this
        simp [placeF, hp, this]
    · have := congrFun h1 (.inr a)
      simpa [offPart, placeF] using this
  · rintro rfl
    refine ⟨funext fun b => ?_, funext fun q => by simp [placeF, inp]⟩
    rcases b with ⟨q, p⟩ | a
    · by_cases hp : p = (0, 0) <;> simp [offPart, placeF, hp]
    · simp [offPart, placeF]

theorem liftJ_isometry : (liftJ C)ᴴ * liftJ C = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftJ, Matrix.of_apply, placeF_spec]
  rw [Finset.sum_eq_single (placeF C u)]
  · by_cases huv : u = v
    · subst huv; simp
    · have : placeF C u ≠ placeF C v := fun h => huv (by
        funext q
        have := congrFun h (.inl (q, (0, 0)))
        simpa [placeF] using this)
      simp [this, huv]
  · intro U _ hU
    simp [hU]
  · simp

theorem liftM_eq_conj (ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    liftM C ρ = liftJ C * ρ * (liftJ C)ᴴ := by
  ext U V
  simp only [liftM, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, liftJ]
  by_cases hU : offPart C U = 0 <;> by_cases hV : offPart C V = 0
  · simp only [hU, hV, true_and, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single (fun q => V (inp C q))]
    · rw [Finset.sum_eq_single (fun q => U (inp C q))]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  all_goals simp [hU, hV]

/-- **The physical input is a density matrix.** -/
theorem isDensity_liftM {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : MTower.IsDensity ρ) :
    MTower.IsDensity (liftM C ρ) where
  psd := by
    rw [liftM_eq_conj]
    exact hρ.psd.mul_mul_conjTranspose_same _
  trace_eq := by
    rw [liftM_eq_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, liftJ_isometry, Matrix.one_mul,
      hρ.trace_eq]

variable [Fintype Out] [DecidableEq Out]

/-- **The noisy CSS circuit on an input**: Pauli faults fixed in advance, confined to the fault
path, the Born rule on `ρ`. -/
noncomputable def cnoisy (D : Circuit Out) (ρ : Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (hρ : MTower.IsDensity ρ) : NoisyCircuit D.L Out where
  Real Φ := {F : D.L → Fault // ∀ l, l ∉ Φ → F l = 0}
  out F := bornLawI D ρ F.val
  ideal := bornLawI D ρ 0
  isProbDist_out F := isProbDist_bornLawI D hρ F.val
  isProbDist_ideal := isProbDist_bornLawI D hρ 0
  out_empty F := by
    have : F.val = 0 := funext fun l => F.property l (Finset.notMem_empty l)
    change bornLawI D ρ F.val = _
    rw [this]

open Classical in
/-- **The malignant sets with injection**: the triples of the extended rectangle of `l` (sites of
`FT(C)`), and, if `l` is the first location `wl r` of a register qubit, every single location of
the encoder of `r`. -/
noncomputable def malInj (wl : C.Q → C.L) (l : C.L) : Finset (Finset (IL C R)) :=
  (((wir C.nodup).exRec (Le := ELab) (Lg := fun _ => Pos) l fun _ => false).powersetCard 3).image
      (Finset.map ⟨Sum.inr, Sum.inr_injective⟩) ∪
    (univ.filter fun r : RQ C R => wl r.val = l).biUnion
      fun r => univ.image fun e : EL => ({Sum.inl (r, e)} : Finset (IL C R))

/-- **Level reduction with injection** (Lemma 14.5, Theorem 14.6 and Gottesman's
non-fault-tolerant encoding of a magic state, Section 13.4, for the `[[25, 1, 5]]` code): the
injected circuit (noisy encoders of the register, then `FT(C)`) on the physical input
`liftM ρ` and `C` on `ρ` form a `LevelReduction`. The bad locations of a fault path are those of
`phiS`; the malignant sets of a location are the triples of its extended rectangle, and at the
first location of a register qubit also the single locations of its encoder. -/
noncomputable def injReduction {wl : C.Q → C.L} (hok : InjOK C R wl)
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : MTower.IsDensity ρ) :
    LevelReduction (cnoisy (injC C R) (liftM C ρ) (isDensity_liftM C hρ)) (cnoisy C ρ hρ) where
  bad Φ := badS C.nodup (phiS C R wl Φ)
  malignant l := malInj C R wl l
  sim {Φ} F := by
    obtain ⟨G, hG, hlaw⟩ := bornLawI_inj C R hok F.property
    exact ⟨⟨G, hG⟩, (hlaw ρ).symm⟩
  exists_disjoint_witness Φ := by
    classical
    obtain ⟨g, hg, hd⟩ := (wir C.nodup).exists_disjoint_witness_full (Le := ELab)
      (Lg := fun _ => Pos) (t := 2) (phiS C R wl Φ)
    -- a bad location whose witness meets the encoder part is the first wait of a faulty
    -- register qubit
    have key : ∀ l, (∃ s ∈ g l, (Sum.inr s : IL C R) ∉ Φ) → l ∈ badS C.nodup (phiS C R wl Φ) →
        ∃ r : RQ C R, wl r.val = l ∧ ∃ e, (Sum.inl (r, e) : IL C R) ∈ Φ := by
      intro l ⟨s, hs, hsΦ⟩ hl
      have hsP := (hg l hl).2 hs
      rcases Finset.mem_union.mp hsP with h1 | h2
      · exact absurd (by simpa using h1) hsΦ
      · obtain ⟨r, hr, hsr⟩ := Finset.mem_biUnion.mp h2
        obtain ⟨g0, -, rfl⟩ := Finset.mem_image.mp hsr
        have hex := (Finset.mem_powersetCard.mp (hg l hl).1).1 hs
        rw [(wir C.nodup).mem_exRec, (wir C.nodup).inExRec_gad] at hex
        exact ⟨r, hex, by simpa using hr⟩
    refine ⟨fun l => if h : (∃ s ∈ g l, (Sum.inr s : IL C R) ∉ Φ) ∧
        l ∈ badS C.nodup (phiS C R wl Φ) then
          {Sum.inl ((key l h.1 h.2).choose, (key l h.1 h.2).choose_spec.2.choose)}
        else (g l).map ⟨Sum.inr, Sum.inr_injective⟩, fun l hl => ?_, fun l hl l' hl' hne => ?_⟩
    · dsimp only
      by_cases h : ∃ s ∈ g l, (Sum.inr s : IL C R) ∉ Φ
      · rw [dite_eq_left_of_eq_true (eq_true ⟨h, hl⟩)]
        set r := (key l h hl).choose
        have hr := (key l h hl).choose_spec
        refine ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr.1⟩, ?_⟩), ?_⟩
        · exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩
        · simpa using hr.2.choose_spec
      · rw [dite_eq_right_of_eq_false (eq_false fun h' => h h'.1)]
        simp only [not_exists, not_and, not_not] at h
        refine ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨g l, (hg l hl).1, rfl⟩), ?_⟩
        intro x hx
        obtain ⟨s, hs, rfl⟩ := Finset.mem_map.mp hx
        exact h s hs
    · dsimp only
      split_ifs with h1 h2 h2
      · rw [Finset.disjoint_singleton]
        intro he
        have e1 := (key l h1.1 h1.2).choose_spec.1
        have e2 := (key l' h2.1 h2.2).choose_spec.1
        have := (Prod.mk.inj (Sum.inl_injective he)).1
        rw [this] at e1
        exact hne (e1.symm.trans e2)
      · rw [Finset.disjoint_singleton_left]
        simp
      · rw [Finset.disjoint_singleton_right]
        simp
      · exact (Finset.disjoint_map _).mpr (hd l hl l' hl' hne)

omit [Fintype Out] [DecidableEq Out] in
theorem sum_biUnion_le_of_nonneg {α ι : Type} [DecidableEq α] (s : Finset ι) (t : ι → Finset α)
    (f : α → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ i ∈ s, ∑ x ∈ t i, f x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert hi]
    refine le_trans ?_ (add_le_add_right ih _)
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun x _ => hf x)

omit [Fintype Out] [DecidableEq Out] in
/-- At most one register qubit has a given first location. -/
theorem card_wl_le_one {wl : C.Q → C.L} (hok : InjOK C R wl) (l : C.L) :
    #(univ.filter fun r : RQ C R => wl r.val = l) ≤ 1 := by
  refine Finset.card_le_one.mpr fun r hr r' hr' => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr hr'
  obtain ⟨pre, post, hs, -⟩ := hok.wait r.val r.property
  obtain ⟨pre', post', hs', -⟩ := hok.wait r'.val r'.property
  have m1 : (wl r.val, Op.wait r.val) ∈ C.prog := by rw [hs]; simp
  have m2 : (wl r'.val, Op.wait r'.val) ∈ C.prog := by rw [hs']; simp
  have := List.inj_on_of_nodup_map C.nodup m1 m2 (by rw [hr, hr'])
  simp only [Prod.mk.injEq, Op.wait.injEq] at this
  exact Subtype.ext this.2

/-- **The rates of the level reduction with injection**: if every location of the injected
circuit has a rate at most `q`, a location of `C` has the rate at most `C(5785, 3) q³`, plus
`50 q` at the first location of a register qubit (its encoder: injection is not fault
tolerant). -/
theorem rate_injReduction_le {wl : C.Q → C.L} (hok : InjOK C R wl)
    {ρ : Matrix (C.Q → F2) (C.Q → F2) ℂ} (hρ : MTower.IsDensity ρ) {p : IL C R → ℝ} {q : ℝ}
    (hp0 : ∀ l, 0 ≤ p l) (hp : ∀ l, p l ≤ q) (l : C.L) :
    (injReduction C R hok hρ).rate p l ≤ (Nat.choose 5785 3 : ℝ) * q ^ 3 + 50 * q := by
  classical
  have hq : 0 ≤ q := (hp0 (Sum.inr (BS5Tower.gs C.prog l (0, 0)))).trans (hp _)
  unfold LevelReduction.rate
  change ∑ S ∈ malInj C R wl l, ∏ x ∈ S, p x ≤ _
  set A : Finset (Finset (IL C R)) := (((wir C.nodup).exRec (Le := ELab) (Lg := fun _ => Pos) l
    fun _ => false).powersetCard 3).image (Finset.map ⟨Sum.inr, Sum.inr_injective⟩)
  set B : Finset (Finset (IL C R)) := (univ.filter fun r : RQ C R => wl r.val = l).biUnion
    fun r => univ.image fun e : EL => ({Sum.inl (r, e)} : Finset (IL C R))
  have hnn : ∀ S : Finset (IL C R), 0 ≤ ∏ x ∈ S, p x := fun S => Finset.prod_nonneg fun x _ => hp0 x
  have hsplit : ∑ S ∈ A ∪ B, ∏ x ∈ S, p x ≤ ∑ S ∈ A, ∏ x ∈ S, p x + ∑ S ∈ B, ∏ x ∈ S, p x := by
    rw [← Finset.sum_union_inter]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun S _ => hnn S)
  have hA : ∑ S ∈ A, ∏ x ∈ S, p x ≤ (Nat.choose 5785 3 : ℝ) * q ^ 3 := by
    refine (Finset.sum_image_le_of_nonneg fun S _ => hnn S).trans ?_
    have hT : ∀ T ∈ ((wir C.nodup).exRec (Le := ELab) (Lg := fun _ => Pos) l
        fun _ => false).powersetCard 3,
        ∏ x ∈ T.map ⟨Sum.inr, Sum.inr_injective⟩, p x ≤ q ^ 3 := by
      intro T hT
      rw [Finset.prod_map]
      have hc := (Finset.mem_powersetCard.mp hT).2
      calc ∏ x ∈ T, p (Sum.inr x) ≤ ∏ _x ∈ T, q :=
            Finset.prod_le_prod₀ (fun x _ => hp0 _) fun x _ => hp _
        _ = q ^ 3 := by rw [Finset.prod_const, hc]
    refine (Finset.sum_le_sum hT).trans ?_
    rw [Finset.sum_const, Finset.card_powersetCard, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg hq 3)
    exact Nat.cast_le.mpr (Nat.choose_le_choose 3 (BS5Tower.card_exRec_le C l _))
  have hB : ∑ S ∈ B, ∏ x ∈ S, p x ≤ 50 * q := by
    refine (sum_biUnion_le_of_nonneg _ _ _ fun S => hnn S).trans ?_
    have hr : ∀ r ∈ univ.filter fun r : RQ C R => wl r.val = l,
        ∑ S ∈ univ.image (fun e : EL => ({Sum.inl (r, e)} : Finset (IL C R))), ∏ x ∈ S, p x ≤
          50 * q := by
      intro r _
      refine (Finset.sum_image_le_of_nonneg fun S _ => hnn S).trans ?_
      simp only [Finset.prod_singleton]
      calc ∑ e : EL, p (Sum.inl (r, e)) ≤ ∑ _e : EL, q := Finset.sum_le_sum fun e _ => hp _
        _ = 50 * q := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          norm_num [Fintype.card_sum, Fintype.card_prod]
    refine (Finset.sum_le_sum hr).trans ?_
    rw [Finset.sum_const, nsmul_eq_mul]
    have h1 := card_wl_le_one C R hok l
    have h50 : 0 ≤ 50 * q := by positivity
    calc (#(univ.filter fun r : RQ C R => wl r.val = l) : ℝ) * (50 * q) ≤ 1 * (50 * q) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast h1) h50
      _ = 50 * q := one_mul _
  exact hsplit.trans (add_le_add hA hB)

end Reduction

/-! ### An instance: a magic state injected into the `[[25, 1, 5]]` code -/

section Example

/-- **A register qubit, measured**: the qubit `1` (the register) starts with an input wait and is
measured in the `X` basis; the qubit `0` is unused. -/
abbrev exC : Circuit Bool where
  Q := Fin 2
  L := Fin 2
  prog := [(0, .wait 1), (1, .meas 1)]
  nodup := by decide
  complete := by decide
  basis _ := true
  readout r := r 1

/-- The hypotheses of injection hold for `exC` with the register `{1}`. -/
theorem exC_injOK : InjOK exC {1} fun _ => 0 where
  wait r hr := by
    rw [Finset.mem_singleton] at hr
    subst hr
    exact ⟨[], [(1, .meas 1)], rfl, fun x hx => absurd hx List.not_mem_nil⟩
  fresh q hq := by
    have : q = 0 := by
      rw [Finset.mem_singleton] at hq
      fin_cases q
      · rfl
      · exact absurd rfl hq
    subst this
    simp [FirstPrep, Op.supp]

/-- **Non-vacuity**: the level reduction with injection exists for the magic state `|A⟩` on the
qubit `1` of `exC` (`MTower.rhoA`), injected by a noisy encoder into the `[[25, 1, 5]]` code. -/
noncomputable def exReduction :=
  injReduction exC {1} exC_injOK MTower.isDensity_rhoA

end Example

end BS5Inj
