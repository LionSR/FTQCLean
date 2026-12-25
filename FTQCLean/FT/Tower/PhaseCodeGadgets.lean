/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.PhaseCode

/-!
# The gadgets of the phase-code simulation, picture by picture

This file computes what the elementary gadgets of `FTQCLean.FT.Tower.PhaseCode` do in the two
pictures of the CSS phase-space model, first on their local qubits (`run` of the local programs,
by evaluation), then placed in `PFT(D)` (`PhaseTower.run_loc`), and proves the finite facts about
the three-qubit repetition code that the simulation proof uses.

* **Z picture** (phase errors): every gadget is computed with its faults. The EC gadget
  (`PhaseTower.ec_z`) leaves the data block unchanged up to the faults of its transversal
  `CNOT`s (`datZ`) and records the data block plus the cat state (`catZ`) plus the faults of its
  ancilla side (`ancZ`). Its two properties (ECRP and ECCP for one fault,
  `PhaseTower.ec_step_z` of `FTQCLean.FT.Tower.PhaseCodeSim`) rest on the finite check over the
  `11 · 8` single faults `PhaseTower.ecCore_small`: one fault leaves at most one error on a
  codeword input.
* **X picture** (the parity of a block): only the fault-free gadgets are needed (a good extended
  rectangle has no non-phase fault); each acts on the parities as the simulated location.

## Main statements

* `PhaseTower.ec_z`, `PhaseTower.ec_x`, `PhaseTower.ec_loc`: the EC gadget placed on a link.
* `PhaseTower.gad_prep_z`, `PhaseTower.gad_cnot_z`, `PhaseTower.gad_meas_z`,
  `PhaseTower.gad_wait_z`, and `PhaseTower.gad_prep_x`, …: the gadgets placed at a location.
* `PhaseTower.gad_bw_of_notMem`, `PhaseTower.gad_r_of_notMem`: gadgets act on their own blocks
  and records only.
* `PhaseTower.ecCore_small`, `PhaseTower.single_tl`, `PhaseTower.ec_single`: single faults leave
  at most one error.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2, Definitions 10.7–10.14 (the gadget properties, here for phase errors and `t = 1`).
-/

open Finset

namespace PhaseTower

open CSSTower

theorem finRange7 : List.finRange 7 = [0, 1, 2, 3, 4, 5, 6] := by decide

theorem finRange11 : List.finRange 11 = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10] := by decide

/-! ### The EC gadget on its local qubits -/

/-- The cat state of the EC gadget in the Z picture, with its faults: without fault the
constant word of the fresh bit `w` of its `|0⟩`. -/
def catZ (F : Fin 11 → PF) (w : Bool) : W3 :=
  ![w + (F 0).1.1 + (F 3).1.2 + (F 4).1.2, (F 1).1.1 + (w + (F 0).1.1) + (F 3).1.1,
    (F 2).1.1 + (w + (F 0).1.1 + (F 3).1.2) + (F 4).1.1]

/-- The faults of the ancilla side of the transversal `CNOT`s and of the measurements. -/
def ancZ (F : Fin 11 → PF) : W3 := fun i => (F (ecT i)).1.1 + (F (ecM i)).2

/-- The phase faults left on the data by the transversal `CNOT`s. -/
def datZ (F : Fin 11 → PF) : W3 := fun i => (F (ecT i)).1.2

theorem catZ_zero (w : Bool) : catZ 0 w = cst3 w := by
  funext i; fin_cases i <;> simp [catZ, cst3]

theorem ancZ_zero : ancZ 0 = 0 := by
  funext i; simp [ancZ]

theorem datZ_zero : datZ 0 = 0 := by
  funext i; simp [datZ]

/-- **The EC gadget in the Z picture**, locally: the data change by `datZ`, and the record is the
data plus the cat state plus `ancZ`. -/
theorem ecL_z (F : Fin 11 → PF) (ω : Fin 11 → Bool) (s : PSt EQ (Fin 11)) :
    (fun i => (run (fun e => !ecBasisL e) (progL ecOpL) F ω s).v (.inl i)) =
      (fun i => s.v (.inl i)) + datZ F ∧
    (fun i => (run (fun e => !ecBasisL e) (progL ecOpL) F ω s).r (ecM i)) =
      catZ F (ω 0) + (fun i => s.v (.inl i)) + ancZ F := by
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · fin_cases i <;>
      simp [progL, finRange11, run_cons, run_nil, step, ecOpL, ecBasisL, datZ, ecT]
  · fin_cases i <;>
      simp [progL, finRange11, run_cons, run_nil, step, ecOpL, ecBasisL, catZ, ancZ, ecT, ecM,
        Matrix.vecHead, Matrix.vecTail] <;> grind

/-- **The fault-free EC gadget in the X picture**, locally, keeps the parity of the data. -/
theorem ecL_x (ω : Fin 11 → Bool) (s : PSt EQ (Fin 11)) :
    par3 (fun i => (run ecBasisL (progL ecOpL) 0 ω s).v (.inl i)) = par3 (fun i => s.v (.inl i))
    := by
  simp [par3, progL, finRange11, run_cons, run_nil, step, ecOpL, ecBasisL]
  grind

/-! ### The gadgets on their local qubits -/

section LocalGad

variable (F : Fin 7 → PF) (ω : Fin 7 → Bool)

theorem prepL_z_true (s : PSt GQ1 (Fin 7)) (i : Fin 3) :
    (run (fun g => !gBasis true g) (progL (prepOpL true)) F ω s).v (.inl i) = (F (tl i)).1.1 := by
  fin_cases i <;> simp [progL, finRange7, run_cons, run_nil, step, prepOpL, gBasis, tl]

theorem prepL_z_false (s : PSt GQ1 (Fin 7)) (i : Fin 3) :
    (run (fun g => !gBasis false g) (progL (prepOpL false)) 0 ω s).v (.inl i) = ω 2 := by
  fin_cases i <;> simp [progL, finRange7, run_cons, run_nil, step, prepOpL, gBasis]

theorem prepL_x_true (s : PSt GQ1 (Fin 7)) :
    par3 (fun i => (run (fun g => gBasis true g) (progL (prepOpL true)) 0 ω s).v (.inl i)) =
      ω 2 + ω 3 + ω 4 := by
  simp [par3, progL, finRange7, run_cons, run_nil, step, prepOpL, gBasis]

theorem prepL_x_false (s : PSt GQ1 (Fin 7)) :
    par3 (fun i => (run (fun g => gBasis false g) (progL (prepOpL false)) 0 ω s).v (.inl i)) =
      0 := by
  simp [par3, progL, finRange7, run_cons, run_nil, step, prepOpL, gBasis]
  grind

theorem measL_z_true (s : PSt GQ1 (Fin 7)) (i : Fin 3) :
    (run (fun g => !gBasis true g) (progL (measOpL true)) F ω s).v (.inl i) =
      s.v (.inl i) + (F (tl i)).1.1 ∧
    (run (fun g => !gBasis true g) (progL (measOpL true)) F ω s).r (tl i) =
      s.v (.inl i) + (F (tl i)).2 := by
  fin_cases i <;> simp [progL, finRange7, run_cons, run_nil, step, measOpL, gBasis, tl]

theorem measL_z_false (s : PSt GQ1 (Fin 7)) (i : Fin 3) :
    (run (fun g => !gBasis false g) (progL (measOpL false)) 0 ω s).v (.inl i) =
      s.v (.inl i) + ω 2 := by
  fin_cases i <;> simp [progL, finRange7, run_cons, run_nil, step, measOpL, gBasis]

theorem measL_x_true (s : PSt GQ1 (Fin 7)) :
    par3 (fun i => (run (fun g => gBasis true g) (progL (measOpL true)) 0 ω s).v (.inl i)) =
      par3 (fun i => s.v (.inl i)) + (ω 2 + ω 3 + ω 4) := by
  simp [par3, progL, finRange7, run_cons, run_nil, step, measOpL, gBasis]
  grind

theorem measL_x_false (s : PSt GQ1 (Fin 7)) :
    par3 (fun i => (run (fun g => gBasis false g) (progL (measOpL false)) 0 ω s).v (.inl i)) =
      par3 (fun i => s.v (.inl i)) ∧
    (run (fun g => gBasis false g) (progL (measOpL false)) 0 ω s).r 6 =
      par3 (fun i => s.v (.inl i)) := by
  simp [par3, progL, finRange7, run_cons, run_nil, step, measOpL, gBasis]

theorem waitL_z (β : Fin 7 → Bool) (s : PSt GQ1 (Fin 7)) (i : Fin 3) :
    (run β (progL waitOpL) F ω s).v (.inl i) = s.v (.inl i) + (F (tl i)).1.1 := by
  fin_cases i <;> simp [progL, finRange7, run_cons, run_nil, step, waitOpL, tl]

theorem cnotL_z (b : Bool) (s : PSt GQ2 (Fin 7)) (i : Fin 3) :
    (run (fun g => !gBasis b g) (progL cnotOpL) F ω s).v (.inl (.inl i)) =
      s.v (.inl (.inl i)) + (if b then 0 else s.v (.inl (.inr i))) + (F (tl i)).1.1 ∧
    (run (fun g => !gBasis b g) (progL cnotOpL) F ω s).v (.inl (.inr i)) =
      s.v (.inl (.inr i)) + (if b then s.v (.inl (.inl i)) else 0) + (F (tl i)).1.2 := by
  constructor <;> cases b <;> fin_cases i <;>
    simp [progL, finRange7, run_cons, run_nil, step, cnotOpL, gBasis, tl]

theorem cnotL_x (b : Bool) (s : PSt GQ2 (Fin 7)) :
    par3 (fun i => (run (fun g => gBasis b g) (progL cnotOpL) 0 ω s).v (.inl (.inl i))) =
      par3 (fun i => s.v (.inl (.inl i))) + (if b then par3 (fun i => s.v (.inl (.inr i)))
        else 0) ∧
    par3 (fun i => (run (fun g => gBasis b g) (progL cnotOpL) 0 ω s).v (.inl (.inr i))) =
      par3 (fun i => s.v (.inl (.inr i))) + (if b then 0
        else par3 (fun i => s.v (.inl (.inl i)))) := by
  cases b <;> simp [par3, progL, finRange7, run_cons, run_nil, step, cnotOpL, gBasis] <;> grind

end LocalGad

/-! ### The gadgets placed in `PFT(D)` -/

section Placed

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] {P : List (L × Op Q)}
  {βf : PSite P → Bool} {F : PSite P → PF} {ω : PSite P → Bool}

/-- The word of the data block `q` in a state of `PFT(D)`. -/
def bw (s : PSt (PQ P) (PSite P)) (q : Q) : W3 :=
  fun i => s.v (.inl (q, i))

theorem bw_add (s s' : PSt (PQ P) (PSite P)) (q : Q) : bw (s + s') q = bw s q + bw s' q := rfl

theorem bw_zero (q : Q) : bw (0 : PSt (PQ P) (PSite P)) q = 0 := rfl

/-- **The EC gadget of `k` in the Z picture.** -/
theorem ec_z (k : Lnk P) (hβ : ∀ e, βf (pe P k e) = !ecBasisL e) (s : PSt (PQ P) (PSite P)) :
    bw (run βf (ecProg P k) F ω s) k.val.2 = bw s k.val.2 + datZ (F ∘ pe P k) ∧
    ecRec P k (run βf (ecProg P k) F ω s).r =
      catZ (F ∘ pe P k) (ω (pe P k 0)) + bw s k.val.2 + ancZ (F ∘ pe P k) ∧
    (∀ q, q ≠ k.val.2 → bw (run βf (ecProg P k) F ω s) q = bw s q) ∧
    ∀ l', (∀ e, l' ≠ pe P k e) → (run βf (ecProg P k) F ω s).r l' = s.r l' := by
  have hb : βf ∘ pe P k = fun e => !ecBasisL e := funext hβ
  obtain ⟨h1, h2⟩ := ecL_z (F ∘ pe P k) (ω ∘ pe P k) ⟨s.v ∘ ιE P k.val.2 k, s.r ∘ pe P k⟩
  refine ⟨funext fun i => ?_, funext fun i => ?_, fun q hq => funext fun i => ?_,
    fun l' hl' => ?_⟩
  · have := run_loc_v (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (pe P k) (pe_injective P k) βf
      (progL ecOpL) F ω s (.inl i)
    rw [hb] at this
    exact this.trans (congrFun h1 i)
  · have := run_loc_r (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (pe P k) (pe_injective P k) βf
      (progL ecOpL) F ω s (ecM i)
    rw [hb] at this
    exact this.trans (congrFun h2 i)
  · refine run_loc_v_of_notMem (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (pe P k) βf _ F ω s ?_
    rintro (j | j) he <;> simp_all [ιE]
  · exact run_loc_r_of_notMem (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (pe P k) βf _ F ω s
      fun e he => hl' e he.symm

/-- **The EC gadget of `k` is local**, whatever its faults and bases: it acts on its block and
writes its own records only. -/
theorem ec_loc (k : Lnk P) (s : PSt (PQ P) (PSite P)) :
    (∀ q, q ≠ k.val.2 → bw (run βf (ecProg P k) F ω s) q = bw s q) ∧
    ∀ l', (∀ e, l' ≠ pe P k e) → (run βf (ecProg P k) F ω s).r l' = s.r l' := by
  refine ⟨fun q hq => funext fun i => ?_, fun l' hl' => ?_⟩
  · refine run_loc_v_of_notMem (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (pe P k) βf _ F ω s ?_
    rintro (j | j) he <;> simp_all [ιE]
  · exact run_loc_r_of_notMem (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (pe P k) βf _ F ω s
      fun e he => hl' e he.symm

/-- **The fault-free EC gadget of `k` in the X picture** keeps the parity of its block. -/
theorem ec_x (k : Lnk P) (hβ : ∀ e, βf (pe P k e) = ecBasisL e) (hF : ∀ e, F (pe P k e) = 0)
    (s : PSt (PQ P) (PSite P)) :
    par3 (bw (run βf (ecProg P k) F ω s) k.val.2) = par3 (bw s k.val.2) ∧
    (∀ q, q ≠ k.val.2 → bw (run βf (ecProg P k) F ω s) q = bw s q) ∧
    ∀ l', (∀ e, l' ≠ pe P k e) → (run βf (ecProg P k) F ω s).r l' = s.r l' := by
  have hb : βf ∘ pe P k = ecBasisL := funext hβ
  have hF' : F ∘ pe P k = 0 := funext hF
  refine ⟨?_, fun q hq => funext fun i => ?_, fun l' hl' => ?_⟩
  · have e : bw (run βf (ecProg P k) F ω s) k.val.2 = fun i =>
        (run ecBasisL (progL ecOpL) 0 (ω ∘ pe P k) ⟨s.v ∘ ιE P k.val.2 k, s.r ∘ pe P k⟩).v
          (.inl i) := funext fun i => by
      have := run_loc_v (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (pe P k) (pe_injective P k) βf
        (progL ecOpL) F ω s (.inl i)
      rw [hb, hF'] at this
      exact this
    rw [e, ecL_x]
    rfl
  · refine run_loc_v_of_notMem (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (pe P k) βf _ F ω s ?_
    rintro (j | j) he <;> simp_all [ιE]
  · exact run_loc_r_of_notMem (ιE P k.val.2 k) (ιE_injective P k.val.2 k) (pe P k) βf _ F ω s
      fun e he => hl' e he.symm

/-- **A gadget acts on the blocks of its location only.** -/
theorem gad_bw_of_notMem (l : L) (b : Bool) (op : Op Q) {q : Q} (hq : q ∉ op.supp)
    (s : PSt (PQ P) (PSite P)) : bw (run βf (gadProg P l b op) F ω s) q = bw s q := by
  funext i
  cases op with
  | prep q₀ =>
    refine run_loc_v_of_notMem (ι1 P q₀ l) (ι1_injective P q₀ l) (pg P l) βf _ F ω s ?_
    rintro (j | j) he <;> simp_all [ι1, Op.supp]
  | cnot a c h =>
    refine run_loc_v_of_notMem (ι2 P a c l) (ι2_injective P h l) (pg P l) βf _ F ω s ?_
    rintro ((j | j) | j) he <;> simp_all [ι2, Op.supp]
  | meas q₀ =>
    refine run_loc_v_of_notMem (ι1 P q₀ l) (ι1_injective P q₀ l) (pg P l) βf _ F ω s ?_
    rintro (j | j) he <;> simp_all [ι1, Op.supp]
  | wait q₀ =>
    refine run_loc_v_of_notMem (ι1 P q₀ l) (ι1_injective P q₀ l) (pg P l) βf _ F ω s ?_
    rintro (j | j) he <;> simp_all [ι1, Op.supp]

/-- **A gadget writes the records of its own sites only.** -/
theorem gad_r_of_notMem (l : L) (b : Bool) (op : Op Q) {l' : PSite P}
    (hl : ∀ g, l' ≠ pg P l g) (s : PSt (PQ P) (PSite P)) :
    (run βf (gadProg P l b op) F ω s).r l' = s.r l' := by
  cases op with
  | prep q₀ => exact run_loc_r_of_notMem _ _ (pg P l) βf _ F ω s fun g he => hl g he.symm
  | cnot a c h => exact run_loc_r_of_notMem _ _ (pg P l) βf _ F ω s fun g he => hl g he.symm
  | meas q₀ => exact run_loc_r_of_notMem _ _ (pg P l) βf _ F ω s fun g he => hl g he.symm
  | wait q₀ => exact run_loc_r_of_notMem _ _ (pg P l) βf _ F ω s fun g he => hl g he.symm

variable (l : L)

theorem gad1_v (q : Q) (f : Fin 7 → Op GQ1) (s : PSt (PQ P) (PSite P)) (i : Fin 3) :
    (run βf ((progL f).map fun x => (pg P l x.1, x.2.map (ι1 P q l) (ι1_injective P q l))) F ω
      s).v (.inl (q, i)) =
    (run (βf ∘ pg P l) (progL f) (F ∘ pg P l) (ω ∘ pg P l) ⟨s.v ∘ ι1 P q l, s.r ∘ pg P l⟩).v
      (.inl i) :=
  run_loc_v (ι1 P q l) (ι1_injective P q l) (pg P l) (pg_injective P l) βf _ F ω s (.inl i)

theorem gad1_r (q : Q) (f : Fin 7 → Op GQ1) (s : PSt (PQ P) (PSite P)) (g : Fin 7) :
    (run βf ((progL f).map fun x => (pg P l x.1, x.2.map (ι1 P q l) (ι1_injective P q l))) F ω
      s).r (pg P l g) =
    (run (βf ∘ pg P l) (progL f) (F ∘ pg P l) (ω ∘ pg P l) ⟨s.v ∘ ι1 P q l, s.r ∘ pg P l⟩).r g :=
  run_loc_r (ι1 P q l) (ι1_injective P q l) (pg P l) (pg_injective P l) βf _ F ω s g

variable {l}

/-- **The preparation gadgets in the Z picture**: `|+̄⟩` outputs its phase faults; the
fault-free `|0̄⟩` outputs the constant word of the fresh bit of its `|0⟩`. -/
theorem gad_prep_z {b : Bool} (hβ : ∀ g, βf (pg P l g) = !gBasis b g) (q : Q)
    (s : PSt (PQ P) (PSite P)) :
    (b = true → bw (run βf (gadProg P l b (.prep q)) F ω s) q =
      fun i => (F (pg P l (tl i))).1.1) ∧
    (b = false → (∀ g, F (pg P l g) = 0) →
      bw (run βf (gadProg P l b (.prep q)) F ω s) q = cst3 (ω (pg P l 2))) := by
  have hb : βf ∘ pg P l = fun g => !gBasis b g := funext hβ
  refine ⟨fun hb' => funext fun i => ?_, fun hb' hF => funext fun i => ?_⟩
  · subst hb'
    simp only [bw, gadProg]
    rw [gad1_v, hb, prepL_z_true]
    rfl
  · subst hb'
    simp only [bw, gadProg]
    rw [gad1_v, hb, show F ∘ pg P l = 0 from funext hF, prepL_z_false]
    rfl

/-- **The preparation gadgets in the X picture** (fault-free): the parity of `|+̄⟩` is the sum of
the fresh bits of its three `|+⟩`; that of `|0̄⟩` is `0`. -/
theorem gad_prep_x {b : Bool} (hβ : ∀ g, βf (pg P l g) = gBasis b g)
    (hF : ∀ g, F (pg P l g) = 0) (q : Q) (s : PSt (PQ P) (PSite P)) :
    par3 (bw (run βf (gadProg P l b (.prep q)) F ω s) q) =
      if b then ω (pg P l 2) + ω (pg P l 3) + ω (pg P l 4) else 0 := by
  have hb : βf ∘ pg P l = fun g => gBasis b g := funext hβ
  have e : bw (run βf (gadProg P l b (.prep q)) F ω s) q = fun i =>
      (run (fun g => gBasis b g) (progL (prepOpL b)) 0 (ω ∘ pg P l)
        ⟨s.v ∘ ι1 P q l, s.r ∘ pg P l⟩).v (.inl i) := funext fun i => by
    simp only [bw, gadProg]
    rw [gad1_v, hb, show F ∘ pg P l = 0 from funext hF]
  rw [e]
  cases b
  · exact prepL_x_false _ _
  · exact prepL_x_true _ _

/-- **The measurement gadgets in the Z picture**: the transversal `X` measurement records the
block plus its record flips and leaves its phase faults; the fault-free `Z` measurement adds the
constant word of the fresh bit of its ancilla. -/
theorem gad_meas_z {b : Bool} (hβ : ∀ g, βf (pg P l g) = !gBasis b g) (q : Q)
    (s : PSt (PQ P) (PSite P)) :
    (b = true → bw (run βf (gadProg P l b (.meas q)) F ω s) q =
        bw s q + (fun i => (F (pg P l (tl i))).1.1) ∧
      gRec P l (run βf (gadProg P l b (.meas q)) F ω s).r =
        bw s q + (fun i => (F (pg P l (tl i))).2)) ∧
    (b = false → (∀ g, F (pg P l g) = 0) →
      bw (run βf (gadProg P l b (.meas q)) F ω s) q = bw s q + cst3 (ω (pg P l 2))) := by
  have hb : βf ∘ pg P l = fun g => !gBasis b g := funext hβ
  refine ⟨fun hb' => ⟨funext fun i => ?_, funext fun i => ?_⟩, fun hb' hF => funext fun i => ?_⟩
  · subst hb'
    simp only [bw, gadProg]
    rw [gad1_v, hb, (measL_z_true _ _ _ i).1]
    rfl
  · subst hb'
    simp only [gRec, gadProg]
    rw [gad1_r, hb, (measL_z_true _ _ _ i).2]
    rfl
  · subst hb'
    simp only [bw, gadProg]
    rw [gad1_v, hb, show F ∘ pg P l = 0 from funext hF, measL_z_false]
    rfl

/-- **The measurement gadgets in the X picture** (fault-free): the `X` measurement adds the sum
of three fresh bits to the parity; the `Z` measurement keeps the parity and records it. -/
theorem gad_meas_x {b : Bool} (hβ : ∀ g, βf (pg P l g) = gBasis b g)
    (hF : ∀ g, F (pg P l g) = 0) (q : Q) (s : PSt (PQ P) (PSite P)) :
    par3 (bw (run βf (gadProg P l b (.meas q)) F ω s) q) =
      par3 (bw s q) + (if b then ω (pg P l 2) + ω (pg P l 3) + ω (pg P l 4) else 0) ∧
    (b = false → (run βf (gadProg P l b (.meas q)) F ω s).r (pg P l 6) = par3 (bw s q)) := by
  have hb : βf ∘ pg P l = fun g => gBasis b g := funext hβ
  have hF' : F ∘ pg P l = 0 := funext hF
  have e : bw (run βf (gadProg P l b (.meas q)) F ω s) q = fun i =>
      (run (fun g => gBasis b g) (progL (measOpL b)) 0 (ω ∘ pg P l)
        ⟨s.v ∘ ι1 P q l, s.r ∘ pg P l⟩).v (.inl i) := funext fun i => by
    simp only [bw, gadProg]
    rw [gad1_v, hb, hF']
  refine ⟨?_, fun hb' => ?_⟩
  · rw [e]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, add_zero]
      exact (measL_x_false _ _).1
    · exact measL_x_true _ _
  · subst hb'
    simp only [gadProg]
    rw [gad1_r, hb, hF']
    exact (measL_x_false _ _).2

/-- **The wait gadget in the Z picture** adds its phase faults. -/
theorem gad_wait_z (b : Bool) (q : Q) (s : PSt (PQ P) (PSite P)) :
    bw (run βf (gadProg P l b (.wait q)) F ω s) q = bw s q + fun i => (F (pg P l (tl i))).1.1 := by
  funext i
  simp only [bw, gadProg]
  rw [gad1_v, waitL_z]
  rfl

/-- **The fault-free wait gadget in the X picture** keeps the parity. -/
theorem gad_wait_x (b : Bool) (hF : ∀ g, F (pg P l g) = 0) (q : Q) (s : PSt (PQ P) (PSite P)) :
    par3 (bw (run βf (gadProg P l b (.wait q)) F ω s) q) = par3 (bw s q) := by
  have e : bw (run βf (gadProg P l b (.wait q)) F ω s) q = bw s q := by
    rw [gad_wait_z, show (fun i => (F (pg P l (tl i))).1.1) = 0 from funext fun i => by
      simp [hF]]
    exact add_zero _
  rw [e]

theorem gad2_v (b : Bool) (a c : Q) (h : a ≠ c) (s : PSt (PQ P) (PSite P)) (x : GQ2) :
    (run βf (gadProg P l b (.cnot a c h)) F ω s).v (ι2 P a c l x) =
    (run (βf ∘ pg P l) (progL cnotOpL) (F ∘ pg P l) (ω ∘ pg P l)
      ⟨s.v ∘ ι2 P a c l, s.r ∘ pg P l⟩).v x :=
  run_loc_v (ι2 P a c l) (ι2_injective P h l) (pg P l) (pg_injective P l) βf _ F ω s x

/-- **The `CNOT` gadget in the Z picture**: the transversal `CNOT` with its faults. -/
theorem gad_cnot_z {b : Bool} (hβ : ∀ g, βf (pg P l g) = !gBasis b g) (a c : Q) (h : a ≠ c)
    (s : PSt (PQ P) (PSite P)) :
    bw (run βf (gadProg P l b (.cnot a c h)) F ω s) a =
      bw s a + (if b then 0 else bw s c) + (fun i => (F (pg P l (tl i))).1.1) ∧
    bw (run βf (gadProg P l b (.cnot a c h)) F ω s) c =
      bw s c + (if b then bw s a else 0) + (fun i => (F (pg P l (tl i))).1.2) := by
  have hb : βf ∘ pg P l = fun g => !gBasis b g := funext hβ
  refine ⟨funext fun i => ?_, funext fun i => ?_⟩
  · have := gad2_v (βf := βf) (F := F) (ω := ω) (l := l) b a c h s (.inl (.inl i))
    rw [hb, (cnotL_z _ _ b _ i).1] at this
    simp only [bw]
    rw [show (Sum.inl (a, i) : PQ P) = ι2 P a c l (.inl (.inl i)) from rfl, this]
    cases b <;> rfl
  · have := gad2_v (βf := βf) (F := F) (ω := ω) (l := l) b a c h s (.inl (.inr i))
    rw [hb, (cnotL_z _ _ b _ i).2] at this
    simp only [bw]
    rw [show (Sum.inl (c, i) : PQ P) = ι2 P a c l (.inl (.inr i)) from rfl, this]
    cases b <;> rfl

/-- **The fault-free `CNOT` gadget in the X picture** acts on the parities as a `CNOT`. -/
theorem gad_cnot_x {b : Bool} (hβ : ∀ g, βf (pg P l g) = gBasis b g)
    (hF : ∀ g, F (pg P l g) = 0) (a c : Q) (h : a ≠ c) (s : PSt (PQ P) (PSite P)) :
    par3 (bw (run βf (gadProg P l b (.cnot a c h)) F ω s) a) =
      par3 (bw s a) + (if b then par3 (bw s c) else 0) ∧
    par3 (bw (run βf (gadProg P l b (.cnot a c h)) F ω s) c) =
      par3 (bw s c) + (if b then 0 else par3 (bw s a)) := by
  have hb : βf ∘ pg P l = fun g => gBasis b g := funext hβ
  have hF' : F ∘ pg P l = 0 := funext hF
  have ea : bw (run βf (gadProg P l b (.cnot a c h)) F ω s) a = fun i =>
      (run (fun g => gBasis b g) (progL cnotOpL) 0 (ω ∘ pg P l)
        ⟨s.v ∘ ι2 P a c l, s.r ∘ pg P l⟩).v (.inl (.inl i)) := funext fun i => by
    have := gad2_v (βf := βf) (F := F) (ω := ω) (l := l) b a c h s (.inl (.inl i))
    rw [hb, hF'] at this
    exact this
  have ec : bw (run βf (gadProg P l b (.cnot a c h)) F ω s) c = fun i =>
      (run (fun g => gBasis b g) (progL cnotOpL) 0 (ω ∘ pg P l)
        ⟨s.v ∘ ι2 P a c l, s.r ∘ pg P l⟩).v (.inl (.inr i)) := funext fun i => by
    have := gad2_v (βf := βf) (F := F) (ω := ω) (l := l) b a c h s (.inl (.inr i))
    rw [hb, hF'] at this
    exact this
  rw [ea, ec]
  exact cnotL_x _ b _

end Placed

/-! ### Finite facts: single faults leave at most one error -/

section Finite

/-- **The core of the EC gadget**: the error it leaves on a codeword input, relative to the
codeword. -/
def ecCore (F : Fin 11 → PF) (w : Bool) : W3 :=
  datZ F + cw3 (catZ F w + ancZ F)

/-- **ECRP and ECCP for one fault** (`t = 1`): a single fault in the EC gadget leaves at most one
error on a codeword input (checked over the `11 · 8` single faults). -/
theorem ecCore_small : ∀ (e : Fin 11) (x : PF) (w : Bool), maj3 (ecCore (Pi.single e x) w) =
    false := by
  decide

/-- A function with at most one nonzero value is a `Pi.single`. -/
theorem eq_single {α : Type} [DecidableEq α] {f : α → PF} {a₀ : α}
    (h : ∀ a, a ≠ a₀ → f a = 0) : f = Pi.single a₀ (f a₀) := by
  funext a
  by_cases ha : a = a₀
  · subst ha; simp
  · rw [h a ha, Pi.single_eq_of_ne ha]

theorem small_tl1 : ∀ (g : Fin 7) (x : PF),
    maj3 (fun i => ((Pi.single g x : Fin 7 → PF) (tl i)).1.1) = false := by
  decide

theorem small_tl12 : ∀ (g : Fin 7) (x : PF),
    maj3 (fun i => ((Pi.single g x : Fin 7 → PF) (tl i)).1.2) = false := by
  decide

theorem small_tl2 : ∀ (g : Fin 7) (x : PF),
    maj3 (fun i => ((Pi.single g x : Fin 7 → PF) (tl i)).2) = false := by
  decide

/-- At most one faulty label among the locations `lab`. -/
def SingleOn {α S : Type} (F : S → PF) (lab : α → S) : Prop :=
  ∃ a₀, ∀ a, a ≠ a₀ → F (lab a) = 0

theorem single_tl {S : Type} {F : S → PF} {lab : Fin 7 → S} (h : SingleOn F lab) :
    maj3 (fun i => (F (lab (tl i))).1.1) = false ∧
    maj3 (fun i => (F (lab (tl i))).1.2) = false ∧
    maj3 (fun i => (F (lab (tl i))).2) = false := by
  obtain ⟨g, hg⟩ := h
  have e := eq_single (f := F ∘ lab) hg
  refine ⟨?_, ?_, ?_⟩
  · change maj3 (fun i => ((F ∘ lab) (tl i)).1.1) = false
    rw [e]
    exact small_tl1 _ _
  · change maj3 (fun i => ((F ∘ lab) (tl i)).1.2) = false
    rw [e]
    exact small_tl12 _ _
  · change maj3 (fun i => ((F ∘ lab) (tl i)).2) = false
    rw [e]
    exact small_tl2 _ _

theorem ec_single {S : Type} {F : S → PF} {lab : Fin 11 → S} (h : SingleOn F lab) (w : Bool) :
    maj3 (ecCore (F ∘ lab) w) = false := by
  obtain ⟨e, he⟩ := h
  rw [eq_single (f := F ∘ lab) he]
  exact ecCore_small _ _ _

end Finite

end PhaseTower
