/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCSkel.FT.Hamiltonian.Uniform157DevRead

/-!
# Lemma 15.7: Lemma 14.5 at every cut of the run

`STower.exists_run_s` runs Lemma 14.5 through the program of `E` and returns classical gauge
faults of `E` whose records are the decoded records. The deviation of Lemma 15.7 needs more of
the same run: the invariants of Lemma 14.5 at every cut of the program (to read the
preparation blocks of the preparations of `E`), the gauge bit of every good measurement (the
decoded word of its measured ancilla in the picture of its sign), and the data blocks at the
end, which no EC gadget follows.

## Main statements

* `QHam.runInv_step`: Lemma 14.5 through one location, with the gauge bit of a good
  measurement named and the data blocks left by their last location decoded.
* `QHam.untouched_of_notMem`: the blocks of later locations leave a data block, its tracked
  frames and its classical bits alone.
* `QHam.exists_runInv`: Lemma 14.5 along the whole run (`QHam.RunInv`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 14.5; Section 14.4.2; Lemma 15.7 (L15755).
-/

open Finset Matrix

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

-- SKEL unit=g15.ld_run size=L route=the step of exists_run_s; good_meas gauge, exists_fault at bad
/-- **Lemma 14.5 through one location**: from the invariants before `(l, op)`, a fault `g` of
`l` (a gauge fault if `l` is good, with the decoded word of the measured ancilla as gauge bit
at a good measurement) gives the invariants after the block of `l`, and every data block that
no later location uses decodes, in the tracked frame, to the bit of `E`. -/
theorem runInv_step (E : STower.Circuit Out) {Φ : Finset (Site E.fixC.prog)}
    {F : Site E.fixC.prog → Fault} (hF : ∀ s, s ∉ Φ → F s = 0)
    {pre rest : List (E.L × Op E.Q)} {l : E.L} {op : Op E.Q}
    (hpre : pre ++ (l, op) :: rest = E.fixC.prog) {sC : PSt E.Q E.L × PSt E.Q E.L}
    {t : TrSt E.Q E.L × TrSt E.Q E.L}
    (hix : Inv E.fixC.nodup E.fixC.basis Φ (fun s => (F s).1) ((l, op) :: rest) sC.1
      (clSft E F pre).1 t.1)
    (hiz : Inv E.fixC.nodup (fun l => !E.fixC.basis l) Φ (fun s => (F s).2) ((l, op) :: rest)
      sC.2 (clSft E F pre).2 t.2)
    (hj : JInv E.fixC.nodup Φ ((l, op) :: rest) (clSft E F pre) t.1 t.2) :
    ∃ g : Fault,
      (l ∉ badX E.fixC.nodup Φ → ∃ b, g = gaugeF (E.fixC.basis l) op b) ∧
      (∀ q, op = Op.meas q → l ∉ badX E.fixC.nodup Φ →
        g = gaugeF (E.fixC.basis l) (Op.meas q) (dec fun i =>
          if E.fixC.basis l then
            (clSft E F E.fixC.prog).1.v ((Sum.inr (Sum.inl (l, 0)), i) : FQ E.fixC.prog)
          else (clSft E F E.fixC.prog).2.v ((Sum.inr (Sum.inl (l, 0)), i) : FQ E.fixC.prog))) ∧
      Inv E.fixC.nodup E.fixC.basis Φ (fun s => (F s).1) rest
        (fstepS (E.fixC.basis l) (E.fixC.had l) (E.fixC.ph l) l op g sC).1
        (clSft E F (pre ++ [(l, op)])).1
        (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).1 ∧
      Inv E.fixC.nodup (fun l => !E.fixC.basis l) Φ (fun s => (F s).2) rest
        (fstepS (E.fixC.basis l) (E.fixC.had l) (E.fixC.ph l) l op g sC).2
        (clSft E F (pre ++ [(l, op)])).2
        (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).2 ∧
      JInv E.fixC.nodup Φ rest (clSft E F (pre ++ [(l, op)]))
        (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).1
        (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
          (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).2 ∧
      ∀ q ∈ op.supp, (∀ y ∈ rest, q ∉ y.2.supp) →
        dec (CSSTower.bw (clSft E F (pre ++ [(l, op)])).1 q +
          (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
            (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).1.est q) =
          (fstepS (E.fixC.basis l) (E.fixC.had l) (E.fixC.ph l) l op g sC).1.v q ∧
        dec (CSSTower.bw (clSft E F (pre ++ [(l, op)])).2 q +
          (trStepS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false
            (clSft E F E.fixC.prog).1.r (clSft E F E.fixC.prog).2.r t (l, op)).2.est q) =
          (fstepS (E.fixC.basis l) (E.fixC.had l) (E.fixC.ph l) l op g sC).2.v q := by
  sorry

-- SKEL unit=g15.ld_run size=S route=bw_gad_of_notMem, trGad_est_of_notMem, EC and step locality
/-- **Later locations leave a data block alone**: the blocks of locations not acting on `q`
change neither the data block of `q`, nor its tracked frames, nor its classical bits. -/
theorem untouched_of_notMem (E : STower.Circuit Out) (F : Site E.fixC.prog → Fault)
    (G : E.L → Fault) {B : List (E.L × Op E.Q)} {q : E.Q} (hq : ∀ y ∈ B, q ∉ y.2.supp)
    (rX rZ : Site E.fixC.prog → Bool)
    (sF : PSt (FQ E.fixC.prog) (Site E.fixC.prog) × PSt (FQ E.fixC.prog) (Site E.fixC.prog))
    (t : TrSt E.Q E.L × TrSt E.Q E.L) (sC : PSt E.Q E.L × PSt E.Q E.L) :
    CSSTower.bw (STower.frun (ftBasis E.fixC.prog E.fixC.basis false)
        (ftHad E.fixC.prog E.fixC.had) (ftHad E.fixC.prog E.fixC.ph) F
        (B.flatMap (blockProg E.fixC.prog)) sF).1 q = CSSTower.bw sF.1 q ∧
      CSSTower.bw (STower.frun (ftBasis E.fixC.prog E.fixC.basis false)
        (ftHad E.fixC.prog E.fixC.had) (ftHad E.fixC.prog E.fixC.ph) F
        (B.flatMap (blockProg E.fixC.prog)) sF).2 q = CSSTower.bw sF.2 q ∧
      (trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false rX rZ B t).1.est q =
        t.1.est q ∧
      (trackS E.fixC.prog E.fixC.had E.fixC.ph E.fixC.basis false rX rZ B t).2.est q =
        t.2.est q ∧
      (STower.frun E.fixC.basis E.fixC.had E.fixC.ph G B sC).1.v q = sC.1.v q ∧
      (STower.frun E.fixC.basis E.fixC.had E.fixC.ph G B sC).2.v q = sC.2.v q := by
  sorry

-- SKEL unit=g15.ld_run size=M route=recursion on the program from inv_init, jinv_init; runInv_step
/-- **Lemma 14.5 along the whole run**: classical faults of `E` satisfying `QHam.RunInv`. -/
theorem exists_runInv (E : STower.Circuit Out) {Φ : Finset (Site E.fixC.prog)}
    {F : Site E.fixC.prog → Fault} (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : E.L → Fault, RunInv E Φ F G := by
  sorry

end QHam
