/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Codes.BaconShor.Tower

/-!
# The gadgets of the Bacon–Shor simulation in one picture

This file computes what the elementary gadgets of `FTQCLean.FT.Tower.Codes.BaconShor.Tower` do in
the X picture of the CSS phase-space model, for every orientation `o` (the Z picture being the X
picture of the dual orientation, `BSTower.ftBasis_dual`): first on their local qubits, then
placed in `FT(C)` (`PhaseTower.run_loc`). Only the logical word `lp o` of a block (the parities
of its lines of direction `o`) matters; the gauge degrees of freedom are randomized by the
`X ⊗ X` checks and the cat states and never enter.

Every run splits, by the frame lemma `CSSTower.run_add`, into the fault-free run from the given
state and tape and the run of the faults alone from the zero state (`BSTower.run_split`). The
fault-free parts are computed symbolically; the fault parts are, for a single faulty location,
checked exhaustively by the kernel (`decide +kernel` over the labels and the eight Pauli faults
of a location).

## Main statements

* **A round of gauge checks** (`BSTower.roundL_clean`, `BSTower.roundL_single`): without faults
  it keeps the logical word of the data and its records give the syndrome `synW` of that word
  (the gauge noise of the `X ⊗ X` checks cancels in the line parities); with one faulty location
  the logical word changes by an error of weight at most one (`maj3 e = false`). Its records
  after a fault can be anything: this is why the EC gadget has two rounds.
* **The gadgets**: the preparation outputs the codeword of `0` (basis `false`) or of the fresh
  bit `phT` (basis `true`); the measurement records the logical word of its block (basis
  `false`) or adds `phT` to it (basis `true`); `CNOT` and wait act transversally. With one faulty
  location every error that has to be corrected has weight at most one
  (`BSTower.ePrep_single`, `BSTower.eMeasD_single`, `BSTower.eMeasR_single`,
  `BSTower.eCnot_single`, `BSTower.eWait_single`).
* The placed versions `BSTower.round_x`, `BSTower.gad_prep`, `BSTower.gad_meas`,
  `BSTower.gad_cnot`, `BSTower.gad_wait`, with locality (`BSTower.gad_bw_of_notMem`,
  `BSTower.gad_r_of_notMem`).

Source: P. Aliferis, A. W. Cross, Phys. Rev. Lett. 98, 220502 (2007); D. Gottesman, *Surviving
as a Quantum Computer in a Classical World* (draft of 2026), Section 18.3, Theorem 10.1 (Pauli
faults), Definitions 10.7–10.14 (the gadget properties, here for `t = 1`).
-/

open Finset

set_option synthInstance.maxSize 1024

namespace BSTower

open CSSTower PhaseTower

/-! ### Splitting a run into its ideal part and its fault part -/

section Split

variable {X L : Type} [DecidableEq X] [DecidableEq L]

/-- **The frame lemma, split**: a run is the fault-free run plus the run of the faults alone from
the zero state with the zero tape. -/
theorem run_split (β : L → Bool) (P : List (L × Op X)) (F : L → PF) (ω : L → Bool)
    (s : PSt X L) : run β P F ω s = run β P 0 ω s + run β P F 0 0 := by
  have h := run_add β P 0 F ω 0 s 0
  rw [zero_add, add_zero, CSSTower.pst_add_zero] at h
  exact h

/-- The fault part of a run with one faulty label is that of the single fault. -/
theorem run_faults_single (β : L → Bool) {P : List (L × Op X)} {F : L → PF} {g₀ : L}
    (h : ∀ x ∈ P, x.1 ≠ g₀ → F x.1 = 0) :
    run β P F 0 0 = run β P (Pi.single g₀ (F g₀)) 0 0 := by
  refine run_congr (P := P) (fun (x : L × Op X) hx => ⟨rfl, ?_, rfl⟩) 0
  by_cases hx' : x.1 = g₀
  · rw [hx', Pi.single_eq_same]
  · rw [h x hx hx', Pi.single_eq_of_ne hx']

end Split

/-! ### A round of gauge checks on its local qubits -/

theorem fst_of_mem_roundOps : ∀ (r : Fin 2), ∀ x ∈ roundOps r, x.1.1.1 = r := by
  decide

/-- The data block of a local EC state. -/
def dw (s : PSt EQ ELab) : Pos → Bool := fun p => s.v (.inl p)

theorem round0_lp (o : Bool) (ω : ELab → Bool) (s : PSt EQ ELab) :
    lp o (dw (run (ecBasisL o) (roundOps 0) 0 ω s)) = lp o (dw s) := by
  funext k
  cases o <;> fin_cases k <;>
    simp [dw, lp, cell, roundOps, roundList, chkProg, chkOp, p1, p2, ecBasisL, run_cons, step,
      List.finRange_succ] <;> grind

theorem round1_lp (o : Bool) (ω : ELab → Bool) (s : PSt EQ ELab) :
    lp o (dw (run (ecBasisL o) (roundOps 1) 0 ω s)) = lp o (dw s) := by
  funext k
  cases o <;> fin_cases k <;>
    simp [dw, lp, cell, roundOps, roundList, chkProg, chkOp, p1, p2, ecBasisL, run_cons, step,
      List.finRange_succ] <;> grind

theorem round0_syn (o : Bool) (ω : ELab → Bool) (s : PSt EQ ELab) :
    rSyn o 0 (run (ecBasisL o) (roundOps 0) 0 ω s).r = synW (lp o (dw s)) := by
  funext k
  cases o <;> fin_cases k <;>
    simp [dw, lp, cell, roundOps, roundList, chkProg, chkOp, p1, p2, ecBasisL, run_cons, step,
      List.finRange_succ, rSyn, synW] <;> grind

theorem round1_syn (o : Bool) (ω : ELab → Bool) (s : PSt EQ ELab) :
    rSyn o 1 (run (ecBasisL o) (roundOps 1) 0 ω s).r = synW (lp o (dw s)) := by
  funext k
  cases o <;> fin_cases k <;>
    simp [dw, lp, cell, roundOps, roundList, chkProg, chkOp, p1, p2, ecBasisL, run_cons, step,
      List.finRange_succ, rSyn, synW] <;> grind

/-- **A fault-free round of gauge checks** keeps the logical word of the data, and its records
give the syndrome of that word, whatever the tape and the state. -/
theorem roundL_clean (o : Bool) (r : Fin 2) (ω : ELab → Bool) (s : PSt EQ ELab) :
    lp o (dw (run (ecBasisL o) (roundOps r) 0 ω s)) = lp o (dw s) ∧
    rSyn o r (run (ecBasisL o) (roundOps r) 0 ω s).r = synW (lp o (dw s)) := by
  match r with
  | 0 => exact ⟨round0_lp o ω s, round0_syn o ω s⟩
  | 1 => exact ⟨round1_lp o ω s, round1_syn o ω s⟩

/- The single faults of a round, one kernel decision for each basis and round. -/

theorem roundL_single_f0 : ∀ (g : ELab) (x : PF),
    maj3 (lp false (dw (run (ecBasisL false) (roundOps 0) (Pi.single g x) 0 0))) = false := by
  decide +kernel

theorem roundL_single_f1 : ∀ (g : ELab) (x : PF),
    maj3 (lp false (dw (run (ecBasisL false) (roundOps 1) (Pi.single g x) 0 0))) = false := by
  decide +kernel

theorem roundL_single_t0 : ∀ (g : ELab) (x : PF),
    maj3 (lp true (dw (run (ecBasisL true) (roundOps 0) (Pi.single g x) 0 0))) = false := by
  decide +kernel

theorem roundL_single_t1 : ∀ (g : ELab) (x : PF),
    maj3 (lp true (dw (run (ecBasisL true) (roundOps 1) (Pi.single g x) 0 0))) = false := by
  decide +kernel

/-- **A single faulty location in a round of gauge checks** changes the logical word of the data
by at most one error (checked over all locations and Pauli faults). -/
theorem roundL_single : ∀ (o : Bool) (r : Fin 2) (g : ELab) (x : PF),
    maj3 (lp o (dw (run (ecBasisL o) (roundOps r) (Pi.single g x) 0 0))) = false := by
  intro o r
  match o, r with
  | false, 0 => exact roundL_single_f0
  | false, 1 => exact roundL_single_f1
  | true, 0 => exact roundL_single_t0
  | true, 1 => exact roundL_single_t1

/-- The logical error left by the faults of a round, from the zero state. -/
def eRd (o : Bool) (r : Fin 2) (F : ELab → PF) : W3 :=
  lp o (dw (run (ecBasisL o) (roundOps r) F 0 0))

theorem eRd_zero {o : Bool} {r : Fin 2} {F : ELab → PF} (h : ∀ e : ELab, e.1.1 = r → F e = 0) :
    eRd o r F = 0 := by
  rw [eRd, CSSTower.run_faults_zero _ fun x hx => h x.1 (fst_of_mem_roundOps r x hx)]
  exact lp_zero o

theorem eRd_single {o : Bool} {r : Fin 2} {F : ELab → PF} {e₀ : ELab}
    (h : ∀ e : ELab, e.1.1 = r → e ≠ e₀ → F e = 0) : maj3 (eRd o r F) = false := by
  rw [eRd, run_faults_single _ fun x hx hne => h x.1 (fst_of_mem_roundOps r x hx) hne]
  exact roundL_single o r e₀ (F e₀)

/-- **A round of gauge checks, locally**: the logical word moves by the error of its faults; if
it has no fault, its records give the syndrome of the input. -/
theorem roundL (o : Bool) (r : Fin 2) (F : ELab → PF) (ω : ELab → Bool) (s : PSt EQ ELab) :
    lp o (dw (run (ecBasisL o) (roundOps r) F ω s)) = lp o (dw s) + eRd o r F ∧
    ((∀ e : ELab, e.1.1 = r → F e = 0) →
      rSyn o r (run (ecBasisL o) (roundOps r) F ω s).r = synW (lp o (dw s))) := by
  refine ⟨?_, fun h => ?_⟩
  · rw [run_split, eRd]
    have e : dw (run (ecBasisL o) (roundOps r) 0 ω s + run (ecBasisL o) (roundOps r) F 0 0) =
        dw (run (ecBasisL o) (roundOps r) 0 ω s) + dw (run (ecBasisL o) (roundOps r) F 0 0) :=
      rfl
    rw [e, lp_add, (roundL_clean o r ω s).1]
  · rw [run_congr (β' := ecBasisL o) (F' := 0) (ω' := ω) fun x hx =>
      ⟨rfl, h x.1 (fst_of_mem_roundOps r x hx), rfl⟩]
    exact (roundL_clean o r ω s).2

/-! ### The gadgets on their local qubits -/

/-- The block of a local one-block gadget state. -/
def bw1 (s : PSt G1 GLab) : Pos → Bool := fun p => s.v (.inl p)

/-- The first block of a local `CNOT` gadget state. -/
def bwa (s : PSt G2 GLab) : Pos → Bool := fun p => s.v (.inl (.inl p))

/-- The second block of a local `CNOT` gadget state. -/
def bwc (s : PSt G2 GLab) : Pos → Bool := fun p => s.v (.inl (.inr p))

/-- The fresh logical bit of a local gadget: the sum of the fresh bits of the roots. -/
def phL (ω : GLab → Bool) : Bool := ω (0, 0) + ω (1, 0) + ω (2, 0)

theorem phL_add (ω ω' : GLab → Bool) : phL (ω + ω') = phL ω + phL ω' := by
  simp only [phL, Pi.add_apply]
  abel

/-- **The fault-free preparation gadget**: the codeword of `0` (basis `false`) or of the fresh
bit (basis `true`). -/
theorem prepL_clean (o b : Bool) (ω : GLab → Bool) (s : PSt G1 GLab) :
    lp o (bw1 (run (gBasis b) (progG (prepOpL (xor b o))) 0 ω s)) =
      cst3 (if b then phL ω else 0) := by
  funext k
  cases o <;> cases b <;> fin_cases k <;>
    simp [bw1, lp, cell, progG, gList, prepOpL, gBasis, phL, cst3, run_cons, step,
      List.finRange_succ] <;> grind

/-- **The fault-free measurement gadget**: basis `false` keeps the logical word and records it,
basis `true` adds the fresh bit to it. -/
theorem measL_clean (o b : Bool) (ω : GLab → Bool) (s : PSt G1 GLab) :
    lp o (bw1 (run (gBasis b) (progG (measOpL (xor b o))) 0 ω s)) =
      lp o (bw1 s) + cst3 (if b then phL ω else 0) ∧
    (b = false → (fun ℓ => (run (gBasis b) (progG (measOpL (xor b o))) 0 ω s).r (ℓ, 4)) =
      lp o (bw1 s)) := by
  constructor
  · funext k
    cases o <;> cases b <;> fin_cases k <;>
      simp [bw1, lp, cell, progG, gList, measOpL, gBasis, phL, cst3, run_cons, step,
        List.finRange_succ] <;> grind
  · rintro rfl
    funext k
    cases o <;> fin_cases k <;>
      simp [bw1, lp, cell, progG, gList, measOpL, gBasis, run_cons, step,
        List.finRange_succ]

theorem cnotL_clean_a (o b : Bool) (ω : GLab → Bool) (s : PSt G2 GLab) :
    lp o (bwa (run (gBasis b) (progG cnotOpL) 0 ω s)) =
      lp o (bwa s) + (if b then lp o (bwc s) else 0) := by
  funext k
  cases o <;> cases b <;> fin_cases k <;>
    simp [bwa, bwc, lp, cell, progG, gList, cnotOpL, gBasis, run_cons, step,
      List.finRange_succ] <;> grind

theorem cnotL_clean_c (o b : Bool) (ω : GLab → Bool) (s : PSt G2 GLab) :
    lp o (bwc (run (gBasis b) (progG cnotOpL) 0 ω s)) =
      lp o (bwc s) + (if b then 0 else lp o (bwa s)) := by
  funext k
  cases o <;> cases b <;> fin_cases k <;>
    simp [bwa, bwc, lp, cell, progG, gList, cnotOpL, gBasis, run_cons, step,
      List.finRange_succ] <;> grind

/-- **The fault-free transversal wait** keeps the logical word. -/
theorem waitL_clean (o b : Bool) (ω : GLab → Bool) (s : PSt G1 GLab) :
    lp o (bw1 (run (gBasis b) (progG waitOpL) 0 ω s)) = lp o (bw1 s) := by
  funext k
  cases o <;> cases b <;> fin_cases k <;>
    simp [bw1, lp, cell, progG, gList, waitOpL, run_cons, step, List.finRange_succ]

/-- The logical error left by the faults of the preparation gadget. -/
def ePrep (o b : Bool) (F : GLab → PF) : W3 :=
  lp o (bw1 (run (gBasis b) (progG (prepOpL (xor b o))) F 0 0))

/-- The logical error left on the data by the faults of the measurement gadget. -/
def eMeasD (o b : Bool) (F : GLab → PF) : W3 :=
  lp o (bw1 (run (gBasis b) (progG (measOpL (xor b o))) F 0 0))

/-- The error of the records of the measurement gadget (basis `false`) due to its faults. -/
def eMeasR (o : Bool) (F : GLab → PF) : W3 :=
  fun ℓ => (run (gBasis false) (progG (measOpL (xor false o))) F 0 0).r (ℓ, 4)

/-- The logical errors left by the faults of the `CNOT` gadget on its two blocks. -/
def eCnotA (o b : Bool) (F : GLab → PF) : W3 :=
  lp o (bwa (run (gBasis b) (progG cnotOpL) F 0 0))

/-- See `eCnotA`. -/
def eCnotC (o b : Bool) (F : GLab → PF) : W3 :=
  lp o (bwc (run (gBasis b) (progG cnotOpL) F 0 0))

/-- The logical error left by the faults of the wait gadget. -/
def eWait (o b : Bool) (F : GLab → PF) : W3 :=
  lp o (bw1 (run (gBasis b) (progG waitOpL) F 0 0))

/-- **One fault in the preparation of `|0̄⟩`** leaves at most one error. -/
theorem ePrep_single : ∀ (o : Bool) (g : GLab) (x : PF),
    maj3 (ePrep o false (Pi.single g x)) = false := by
  unfold ePrep
  decide +kernel

/-- **One fault in the `Z` measurement gadget** leaves at most one error on the data and on the
records. -/
theorem eMeasD_single : ∀ (o : Bool) (g : GLab) (x : PF),
    maj3 (eMeasD o false (Pi.single g x)) = false := by
  unfold eMeasD
  decide +kernel

theorem eMeasR_single : ∀ (o : Bool) (g : GLab) (x : PF),
    maj3 (eMeasR o (Pi.single g x)) = false := by
  unfold eMeasR
  decide +kernel

/-- **One fault in the transversal `CNOT`** leaves at most one error on each block. -/
theorem eCnot_single : ∀ (o b : Bool) (g : GLab) (x : PF),
    maj3 (eCnotA o b (Pi.single g x)) = false ∧ maj3 (eCnotC o b (Pi.single g x)) = false := by
  unfold eCnotA eCnotC
  decide +kernel

/-- **One fault in the transversal wait** leaves at most one error. -/
theorem eWait_single : ∀ (o b : Bool) (g : GLab) (x : PF),
    maj3 (eWait o b (Pi.single g x)) = false := by
  unfold eWait
  decide +kernel

theorem ePrep_zero (o b : Bool) : ePrep o b 0 = 0 := by
  rw [ePrep, run_zero]
  exact lp_zero o

theorem eMeasD_zero (o b : Bool) : eMeasD o b 0 = 0 := by
  rw [eMeasD, run_zero]
  exact lp_zero o

theorem eMeasR_zero (o : Bool) : eMeasR o 0 = 0 := by
  funext ℓ
  simp only [eMeasR, run_zero]
  rfl

theorem eCnotA_zero (o b : Bool) : eCnotA o b 0 = 0 := by
  rw [eCnotA, run_zero]
  exact lp_zero o

theorem eCnotC_zero (o b : Bool) : eCnotC o b 0 = 0 := by
  rw [eCnotC, run_zero]
  exact lp_zero o

theorem eWait_zero (o b : Bool) : eWait o b 0 = 0 := by
  rw [eWait, run_zero]
  exact lp_zero o

/-! ### The gadgets placed in `FT(C)` -/

/-- **The error of a gadget for `t = 1`**: none without fault, at most one with one faulty
location. -/
def Err {α S : Type} (F : S → PF) (lab : α → S) (e : W3) : Prop :=
  ((∀ a, F (lab a) = 0) → e = 0) ∧ (SingleOn F lab → maj3 e = false)

theorem err_of {S : Type} {F : S → PF} {lab : GLab → S} (f : (GLab → PF) → W3) (h0 : f 0 = 0)
    (h1 : ∀ g x, maj3 (f (Pi.single g x)) = false) : Err F lab (f (F ∘ lab)) := by
  refine ⟨fun h => ?_, fun ⟨g₀, hg⟩ => ?_⟩
  · rw [show F ∘ lab = 0 from funext h]
    exact h0
  · rw [eq_single (f := F ∘ lab) hg]
    exact h1 _ _

section Placed

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
  {βf : Site P → Bool} {F : Site P → PF} {ω : Site P → Bool}

/-- The data block `q` in a state of `FT(C)`. -/
def bw (s : PSt (BQ P) (Site P)) (q : Q) : Pos → Bool :=
  fun p => s.v (.inl (q, p))

theorem bw_add (s s' : PSt (BQ P) (Site P)) (q : Q) : bw (s + s') q = bw s q + bw s' q := rfl

variable (P) in
/-- The program of the round `r` of the EC gadget of `k`. -/
def rProg (k : Lnk P) (r : Fin 2) : List (Site P × Op (BQ P)) :=
  (roundOps r).map fun x => (es P k x.1, x.2.map (ιE P k.val.2 k) (ιE_injective P k.val.2 k))

theorem ecProg_eq (k : Lnk P) : ecProg P k = rProg P k 0 ++ rProg P k 1 := by
  simp [ecProg, ecOpsL, rProg]

/-- **A round of the EC gadget of `k`** in the X picture of orientation `o`: the logical word of
its block moves by the error of the faults of the round; without fault in the round its records
give the syndrome of the input; it acts on its block and its own records only. -/
theorem round_x (o : Bool) (k : Lnk P) (r : Fin 2) (hβ : ∀ e, βf (es P k e) = ecBasisL o e)
    (s : PSt (BQ P) (Site P)) :
    lp o (bw (run βf (rProg P k r) F ω s) k.val.2) = lp o (bw s k.val.2) + eRd o r (F ∘ es P k) ∧
    ((∀ e : ELab, e.1.1 = r → F (es P k e) = 0) →
      rSyn o r (fun e => (run βf (rProg P k r) F ω s).r (es P k e)) =
        synW (lp o (bw s k.val.2))) ∧
    (∀ q, q ≠ k.val.2 → bw (run βf (rProg P k r) F ω s) q = bw s q) ∧
    (∀ l', (∀ e : ELab, e.1.1 = r → l' ≠ es P k e) →
      (run βf (rProg P k r) F ω s).r l' = s.r l') := by
  have hb : βf ∘ es P k = ecBasisL o := funext hβ
  have hv : bw (run βf (rProg P k r) F ω s) k.val.2 = dw (run (ecBasisL o) (roundOps r)
      (F ∘ es P k) (ω ∘ es P k) ⟨s.v ∘ ιE P k.val.2 k, s.r ∘ es P k⟩) := funext fun p => by
    have := run_loc_v (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (es P k) (es_injective P k) βf
      (roundOps r) F ω s (.inl p)
    rw [hb] at this
    exact this
  have hr : (fun e => (run βf (rProg P k r) F ω s).r (es P k e)) = (run (ecBasisL o) (roundOps r)
      (F ∘ es P k) (ω ∘ es P k) ⟨s.v ∘ ιE P k.val.2 k, s.r ∘ es P k⟩).r := funext fun e => by
    have := run_loc_r (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (es P k) (es_injective P k) βf
      (roundOps r) F ω s e
    rw [hb] at this
    exact this
  obtain ⟨h1, h2⟩ := roundL o r (F ∘ es P k) (ω ∘ es P k) ⟨s.v ∘ ιE P k.val.2 k, s.r ∘ es P k⟩
  refine ⟨by rw [hv, h1]; rfl, fun hc => by rw [hr, h2 hc]; rfl, fun q hq => funext fun p => ?_,
    fun l' hl' => ?_⟩
  · refine run_loc_v_of_notMem (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (es P k) βf _ F ω s ?_
    rintro (j | j) he <;> simp_all [ιE]
  · refine run_r_of_notMem (fun hm => ?_) s
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
    exact hl' y.1 (fst_of_mem_roundOps r y hy) rfl

variable (P) in
/-- **The fresh logical bit of the gadget of `l`**: the sum of the fresh bits of the roots of its
three lines. -/
def phT (ω : Site P → Bool) (l : L) : Bool :=
  phL (ω ∘ gs P l)

variable (l : L)

theorem gad1_v (q : Q) (f : GLab → Op G1) (s : PSt (BQ P) (Site P)) (p : Pos) :
    (run βf ((progG f).map fun x => (gs P l x.1, x.2.map (ι1 P q l) (ι1_injective P q l))) F ω
      s).v (.inl (q, p)) =
    (run (βf ∘ gs P l) (progG f) (F ∘ gs P l) (ω ∘ gs P l) ⟨s.v ∘ ι1 P q l, s.r ∘ gs P l⟩).v
      (.inl p) :=
  run_loc_v (ι1 P q l) (ι1_injective P q l) (gs P l) (gs_injective P l) βf _ F ω s (.inl p)

variable {l}

/-- **The preparation gadget**: the codeword of `0` or of the fresh bit `phT`, up to the error
of its faults. -/
theorem gad_prep {b : Bool} (o : Bool) (hβ : ∀ g, βf (gs P l g) = gBasis b g) (q : Q)
    (s : PSt (BQ P) (Site P)) :
    lp o (bw (run βf (gadProg P l (xor b o) (.prep q)) F ω s) q) =
      cst3 (if b then phT P ω l else 0) + ePrep o b (F ∘ gs P l) := by
  have hb : βf ∘ gs P l = gBasis b := funext hβ
  have e : bw (run βf (gadProg P l (xor b o) (.prep q)) F ω s) q =
      bw1 (run (gBasis b) (progG (prepOpL (xor b o))) (F ∘ gs P l) (ω ∘ gs P l)
        ⟨s.v ∘ ι1 P q l, s.r ∘ gs P l⟩) := funext fun p => by
    simp only [bw, gadProg]
    rw [gad1_v, hb]
    rfl
  rw [e, run_split, show ∀ s s' : PSt G1 GLab, bw1 (s + s') = bw1 s + bw1 s' from fun _ _ => rfl,
    lp_add, prepL_clean]
  rfl

/-- **The measurement gadget**: basis `false` keeps the logical word and records it, basis
`true` adds the fresh bit `phT`, up to the errors of its faults. -/
theorem gad_meas {b : Bool} (o : Bool) (hβ : ∀ g, βf (gs P l g) = gBasis b g) (q : Q)
    (s : PSt (BQ P) (Site P)) :
    lp o (bw (run βf (gadProg P l (xor b o) (.meas q)) F ω s) q) =
      lp o (bw s q) + cst3 (if b then phT P ω l else 0) + eMeasD o b (F ∘ gs P l) ∧
    (b = false → mRec P l (run βf (gadProg P l (xor b o) (.meas q)) F ω s).r =
      lp o (bw s q) + eMeasR o (F ∘ gs P l)) := by
  have hb : βf ∘ gs P l = gBasis b := funext hβ
  set sl : PSt G1 GLab := ⟨s.v ∘ ι1 P q l, s.r ∘ gs P l⟩
  have e : bw (run βf (gadProg P l (xor b o) (.meas q)) F ω s) q =
      bw1 (run (gBasis b) (progG (measOpL (xor b o))) (F ∘ gs P l) (ω ∘ gs P l) sl) :=
    funext fun p => by
      simp only [bw, gadProg]
      rw [gad1_v, hb]
      rfl
  refine ⟨?_, fun hb' => ?_⟩
  · rw [e, run_split, show ∀ s s' : PSt G1 GLab, bw1 (s + s') = bw1 s + bw1 s' from
      fun _ _ => rfl, lp_add, (measL_clean o b _ sl).1]
    rfl
  · subst hb'
    have er : mRec P l (run βf (gadProg P l (xor false o) (.meas q)) F ω s).r =
        fun ℓ => (run (gBasis false) (progG (measOpL (xor false o))) (F ∘ gs P l) (ω ∘ gs P l)
          sl).r (ℓ, 4) := funext fun ℓ => by
      simp only [mRec, gadProg]
      rw [run_loc_r (ι1 P q l) (ι1_injective P q l) (gs P l) (gs_injective P l) βf _ F ω s, hb]
    rw [er, run_split]
    have h2 := (measL_clean o false (ω ∘ gs P l) sl).2 rfl
    funext ℓ
    have := congrFun h2 ℓ
    simp only [PSt.add_r, Pi.add_apply, eMeasR] at this ⊢
    rw [this]
    rfl

theorem gad2_v (a c : Q) (h : a ≠ c) (d : Bool) (s : PSt (BQ P) (Site P)) (x : G2) :
    (run βf (gadProg P l d (.cnot a c h)) F ω s).v (ι2 P a c l x) =
    (run (βf ∘ gs P l) (progG cnotOpL) (F ∘ gs P l) (ω ∘ gs P l)
      ⟨s.v ∘ ι2 P a c l, s.r ∘ gs P l⟩).v x :=
  run_loc_v (ι2 P a c l) (ι2_injective P h l) (gs P l) (gs_injective P l) βf _ F ω s x

/-- **The `CNOT` gadget**: a logical `CNOT` (from `a` to `c` for basis `false`) on the logical
words, up to the errors of its faults. -/
theorem gad_cnot {b : Bool} (o d : Bool) (hβ : ∀ g, βf (gs P l g) = gBasis b g) (a c : Q)
    (h : a ≠ c) (s : PSt (BQ P) (Site P)) :
    lp o (bw (run βf (gadProg P l d (.cnot a c h)) F ω s) a) =
      lp o (bw s a) + (if b then lp o (bw s c) else 0) + eCnotA o b (F ∘ gs P l) ∧
    lp o (bw (run βf (gadProg P l d (.cnot a c h)) F ω s) c) =
      lp o (bw s c) + (if b then 0 else lp o (bw s a)) + eCnotC o b (F ∘ gs P l) := by
  have hb : βf ∘ gs P l = gBasis b := funext hβ
  set sl : PSt G2 GLab := ⟨s.v ∘ ι2 P a c l, s.r ∘ gs P l⟩
  have ea : bw (run βf (gadProg P l d (.cnot a c h)) F ω s) a =
      bwa (run (gBasis b) (progG cnotOpL) (F ∘ gs P l) (ω ∘ gs P l) sl) := funext fun p => by
    have := gad2_v (βf := βf) (F := F) (ω := ω) (l := l) a c h d s (.inl (.inl p))
    rw [hb] at this
    exact this
  have ec : bw (run βf (gadProg P l d (.cnot a c h)) F ω s) c =
      bwc (run (gBasis b) (progG cnotOpL) (F ∘ gs P l) (ω ∘ gs P l) sl) := funext fun p => by
    have := gad2_v (βf := βf) (F := F) (ω := ω) (l := l) a c h d s (.inl (.inr p))
    rw [hb] at this
    exact this
  have sa : ∀ s s' : PSt G2 GLab, bwa (s + s') = bwa s + bwa s' := fun _ _ => rfl
  have sc : ∀ s s' : PSt G2 GLab, bwc (s + s') = bwc s + bwc s' := fun _ _ => rfl
  refine ⟨?_, ?_⟩
  · rw [ea, run_split, sa, lp_add, cnotL_clean_a]
    rfl
  · rw [ec, run_split, sc, lp_add, cnotL_clean_c]
    rfl

/-- **The wait gadget** keeps the logical word, up to the error of its faults. -/
theorem gad_wait {b : Bool} (o d : Bool) (hβ : ∀ g, βf (gs P l g) = gBasis b g) (q : Q)
    (s : PSt (BQ P) (Site P)) :
    lp o (bw (run βf (gadProg P l d (.wait q)) F ω s) q) =
      lp o (bw s q) + eWait o b (F ∘ gs P l) := by
  have hb : βf ∘ gs P l = gBasis b := funext hβ
  have e : bw (run βf (gadProg P l d (.wait q)) F ω s) q =
      bw1 (run (gBasis b) (progG waitOpL) (F ∘ gs P l) (ω ∘ gs P l)
        ⟨s.v ∘ ι1 P q l, s.r ∘ gs P l⟩) := funext fun p => by
    simp only [bw, gadProg]
    rw [gad1_v, hb]
    rfl
  rw [e, run_split, show ∀ s s' : PSt G1 GLab, bw1 (s + s') = bw1 s + bw1 s' from fun _ _ => rfl,
    lp_add, waitL_clean]
  rfl

/-- **A gadget acts on the blocks of its location only.** -/
theorem gad_bw_of_notMem (l : L) (d : Bool) (op : Op Q) {q : Q} (hq : q ∉ op.supp)
    (s : PSt (BQ P) (Site P)) : bw (run βf (gadProg P l d op) F ω s) q = bw s q := by
  funext i
  cases op with
  | prep q₀ =>
    refine run_loc_v_of_notMem (ι1 P q₀ l) (ι1_injective P q₀ l) (gs P l) βf _ F ω s ?_
    rintro (j | j) he <;> simp_all [ι1, Op.supp]
  | cnot a c h =>
    refine run_loc_v_of_notMem (ι2 P a c l) (ι2_injective P h l) (gs P l) βf _ F ω s ?_
    rintro ((j | j) | j) he <;> simp_all [ι2, Op.supp]
  | meas q₀ =>
    refine run_loc_v_of_notMem (ι1 P q₀ l) (ι1_injective P q₀ l) (gs P l) βf _ F ω s ?_
    rintro (j | j) he <;> simp_all [ι1, Op.supp]
  | wait q₀ =>
    refine run_loc_v_of_notMem (ι1 P q₀ l) (ι1_injective P q₀ l) (gs P l) βf _ F ω s ?_
    rintro (j | j) he <;> simp_all [ι1, Op.supp]

/-- **A gadget writes the records of its own sites only.** -/
theorem gad_r_of_notMem (l : L) (d : Bool) (op : Op Q) {l' : Site P}
    (hl : ∀ g, l' ≠ gs P l g) (s : PSt (BQ P) (Site P)) :
    (run βf (gadProg P l d op) F ω s).r l' = s.r l' := by
  cases op with
  | prep q₀ => exact run_loc_r_of_notMem _ _ (gs P l) βf _ F ω s fun g he => hl g he.symm
  | cnot a c h => exact run_loc_r_of_notMem _ _ (gs P l) βf _ F ω s fun g he => hl g he.symm
  | meas q₀ => exact run_loc_r_of_notMem _ _ (gs P l) βf _ F ω s fun g he => hl g he.symm
  | wait q₀ => exact run_loc_r_of_notMem _ _ (gs P l) βf _ F ω s fun g he => hl g he.symm

end Placed

end BSTower
