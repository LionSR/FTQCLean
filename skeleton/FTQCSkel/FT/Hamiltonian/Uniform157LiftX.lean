/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Hamiltonian.Uniform157Lift
import FTQCLean.FT.Hamiltonian.Uniform157SymFr
import FTQCLean.FT.Hamiltonian.Uniform157Exact
import FTQCLean.FT.Hamiltonian.Uniform157Supp
import FTQCSkel.FT.Hamiltonian.Uniform157Prepared

/-!
# Lemma 15.7: the lift of the exact frames on the ideal run

An exact frame of `E` (`QHam.xfr`) lifts to the simulation: with a fixed word of odd weight of
the Hamming code on every block, the transversal gates commute exactly with the lifted Pauli
operator, phase included, and on the configurations of the ideal run the phase of the lifted
frame is the phase of the frame of `E` at the decoded configuration (`QHam.lift_xfr`).

The change of basis of the decoder is handled once (`QHam.lift_of_frame`): a stabilizer of the
ideal run of the simulation whose flips and `X` part are those of the frame `QHam.flFrame` of
the flips of the blocks, and whose phase is that of `QHam.flFrame` times a phase that the change
of basis does not see, gives the lift as soon as that phase is the phase of the frame of `E` at
the decoded configuration on the configurations of the ideal run.

## Main statements

* `QHam.decB_mul`: the change of basis of the decoder does not see the other coordinates.
* `QHam.runB0_eq_of_frame`, `QHam.lift_of_frame`: the lift from a stabilizer of the simulation.
* `QHam.lift_xfr`: the lift of an exact frame on the ideal run.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (L15755), eq. (15.63); Section 14.4.2.
-/

open Finset

namespace QHam

open QCoh CSSTower HTower STower CoherentTower NonMarkovianModel NonMarkovianLimit

variable {Out : Type}

/-! ### The change of basis of the decoder -/

/-- **The Hadamard transform of the cells of `C` does not see a phase that depends on the
other coordinates**: if `φ` takes the value `φ p` at every configuration that agrees with `p`
off `C`, multiplying by `φ` commutes with the transform at `p`. -/
theorem cellHad_mul_of_agree {L Q : Type} [Fintype L] [DecidableEq L] (C : Finset L)
    (φ ξ : Cfg L Q → ℂ) (p : Cfg L Q)
    (h : ∀ s : L → Bool, (∀ l, l ∉ C → s l = p.1 l) → φ (s, p.2) = φ p) :
    cellHad C (fun r => φ r * ξ r) p = φ p * cellHad C ξ p := by
  rw [cellHad_apply, cellHad_apply, mul_left_comm, mul_sum _ _ (φ p)]
  refine congrArg (_ * ·) (sum_congr rfl fun s _ => ?_)
  split_ifs with hs
  · rw [h s hs]
    ring
  · simp

/-- **The change of basis of the decoder does not see a phase that depends on the other
coordinates**: multiplying by a function of the configuration that depends neither on the
cells of `QHam.prepCells` nor on the measured ancillas commutes with `QHam.decB`. -/
theorem decB_mul (E : STower.Circuit Out) (σ : E.L → ℕ)
    (φ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ)
    (hφ : ∀ p p' : Cfg (ftW E σ).L (ftW E σ).Q, (∀ l, l ∉ prepCells E σ → p.1 l = p'.1 l) →
      (∀ y, (∀ l i, ancQub E σ l i ≠ y) → p.2 y = p'.2 y) → φ p = φ p')
    (ξ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    decB E σ (fun r => φ r * ξ r) p = φ p * decB E σ ξ p := by
  have hm : ∀ y, (∀ l i, ancQub E σ l i ≠ y) → mCopy E σ p.1 y = 0 := fun y hy =>
    sum_eq_zero fun l _ => sum_eq_zero fun i _ => ite_eq_right_iff.2 fun h => absurd h.2 (hy l i)
  have hp : φ (mShift E σ p) = φ p :=
    hφ _ _ (fun _ _ => rfl) fun y hy => by simp [mShift, hm y hy]
  change mSign E σ p * cellHad (prepCells E σ) (fun r => φ r * ξ r) (mShift E σ p) =
    φ p * (mSign E σ p * cellHad (prepCells E σ) ξ (mShift E σ p))
  rw [cellHad_mul_of_agree (prepCells E σ) φ ξ (mShift E σ p) fun s hs =>
    hφ (s, (mShift E σ p).2) (mShift E σ p) hs fun _ _ => rfl, hp]
  ring

/-- **The ideal run in the basis of the decoder from a stabilizer of the simulation**: a frame
`U` that fixes the ideal run of the simulation, with the flips and the `X` part of the frame
`QHam.flFrame E σ T x` of a flip after the change of basis, and with the phase of that frame
times a phase `φ` that the change of basis does not see, gives the ideal run in the basis of
the decoder at a configuration as `φ` times its value at the configuration flipped by `T` and
`x`. -/
theorem runB0_eq_of_frame (E : STower.Circuit Out) (σ : E.L → ℕ) (T : (ftW E σ).L → Bool)
    (x : (ftW E σ).Q → F2)
    (hx : ∀ l i, measKind E l = some true → x (ancQub E σ l i) = 0)
    (U : PFrame (ftW E σ).L (ftW E σ).Q)
    (hU : U.act (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)))
    (hfl : U.flip = (flFrame E σ T x).flip) (hpx : U.pauli.x = (flFrame E σ T x).pauli.x)
    (φ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ)
    (hφ : ∀ p, U.mono p = φ p * (flFrame E σ T x).mono p)
    (hinv : ∀ p p' : Cfg (ftW E σ).L (ftW E σ).Q, (∀ l, l ∉ prepCells E σ → p.1 l = p'.1 l) →
      (∀ y, (∀ l i, ancQub E σ l i ≠ y) → p.2 y = p'.2 y) → φ p = φ p')
    (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    runB0 E σ p = φ p * runB0 E σ (p.1 + T, p.2 + x) := by
  set R := runC (ftW E σ).prog (idealM (ftW E σ))
  have hsh : U.shiftE = (flFrame E σ T x).shiftE := by
    simp only [PFrame.shiftE, hfl, hpx]
  have hact : U.act R = fun r => φ r * (flFrame E σ T x).act R r := by
    rw [PFrame.act_eq_mono, PFrame.act_eq_mono, hsh]
    funext r
    rw [hφ, mul_assoc]
  rw [runB0_eq_decB]
  calc decB E σ R p = decB E σ (U.act R) p := by rw [hU]
    _ = φ p * decB E σ ((flFrame E σ T x).act R) p := by rw [hact]; exact decB_mul E σ φ hinv _ p
    _ = φ p * decB E σ R (p.1 + T, p.2 + x) := by rw [decB_shift E σ T x hx]

/-! ### The flips of the blocks -/

/-- The cells flipped by the flips of a list of blocks of the \*-decoder by representatives. -/
noncomputable def flLCells (E : STower.Circuit Out) (σ : E.L → ℕ)
    (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) : (ftW E σ).L → Bool :=
  (is.map fun i => blkT E σ i (oddRep (o i))).sum

/-- The qubits flipped by the flips of a list of blocks of the \*-decoder by representatives. -/
noncomputable def flLQubs (E : STower.Circuit Out) (σ : E.L → ℕ)
    (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) : (ftW E σ).Q → F2 :=
  (is.map fun i => blkX E σ i (oddRep (o i))).sum

/-- **The flips of a list of blocks of the \*-decoder** by representatives are the flip of the
cells `QHam.flLCells` and of the qubits `QHam.flLQubs`. -/
theorem starFam_flL_eq (E : STower.Circuit Out) (σ : E.L → ℕ)
    (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) (p : Cfg (ftW E σ).L (ftW E σ).Q) :
    (starFam E σ).flL o is p = (p.1 + flLCells E σ o is, p.2 + flLQubs E σ o is) := by
  induction is with
  | nil => simp [BlockFam.flL, flLCells, flLQubs]
  | cons i is ih =>
    change (starFam E σ).fl i _ ((starFam E σ).flL o is p) = _
    rw [ih, starFam_fl_eq]
    simp only [flLCells, flLQubs, List.map_cons, List.sum_cons]
    exact Prod.ext (add_right_comm _ _ _ |>.trans (add_assoc _ _ _))
      (add_right_comm _ _ _ |>.trans (add_assoc _ _ _))

/-- The flips of the blocks do not touch the measured ancillas. -/
theorem flLQubs_ancQub (E : STower.Circuit Out) (σ : E.L → ℕ)
    (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (is : List ({l : E.L // IsLive E l} ⊕ E.Q)) (l : E.L) (j : Fin 7) :
    flLQubs E σ o is (ancQub E σ l j) = 0 := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [flLQubs, List.map_cons, List.sum_cons, Pi.add_apply] at ih ⊢
    rw [blkX_ancQub, ih, add_zero]

/-- **The lift of a frame of `E` from a stabilizer of the simulation** (Lemma 15.7, eq. (15.63),
the change of basis of the decoder): if a frame `U` that fixes the ideal run of the simulation
has the flips and the `X` part of the frame `QHam.flFrame` of the flips of the blocks that `t`
flips by the representatives `o`, and the phase of that frame times a nowhere-zero phase `φ`
that the change of basis does not see and that is, on the configurations of the ideal run, the
phase of `W` at the decoded configuration, then the ideal run in the basis of the decoder is
its value at the flipped configuration times this phase. -/
theorem lift_of_frame (E : STower.Circuit Out) (σ : E.L → ℕ) (t : Cfg E.L E.Q)
    (W : PFrame E.L E.Q) (o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7))
    (U : PFrame (ftW E σ).L (ftW E σ).Q)
    (hU : U.act (runC (ftW E σ).prog (idealM (ftW E σ))) =
      runC (ftW E σ).prog (idealM (ftW E σ)))
    (hfl : U.flip = (flFrame E σ (flLCells E σ o (flipped E t)) (flLQubs E σ o (flipped E t))).flip)
    (hpx : U.pauli.x =
      (flFrame E σ (flLCells E σ o (flipped E t)) (flLQubs E σ o (flipped E t))).pauli.x)
    (φ : Cfg (ftW E σ).L (ftW E σ).Q → ℂ)
    (hφ : ∀ p, U.mono p =
      φ p * (flFrame E σ (flLCells E σ o (flipped E t)) (flLQubs E σ o (flipped E t))).mono p)
    (hinv : ∀ p p' : Cfg (ftW E σ).L (ftW E σ).Q, (∀ l, l ∉ prepCells E σ → p.1 l = p'.1 l) →
      (∀ y, (∀ l i, ancQub E σ l i ≠ y) → p.2 y = p'.2 y) → φ p = φ p')
    (h0 : ∀ p, φ p ≠ 0)
    (hsupp : ∀ p, runB0 E σ p ≠ 0 → φ p = W.mono ((starFam E σ).dCfg (IsLive E) p)) :
    (∀ p, runB0 E σ p = 0 → runB0 E σ ((starFam E σ).flL o (flipped E t) p) = 0) ∧
      ∀ p, runB0 E σ p ≠ 0 →
        runB0 E σ p = W.mono ((starFam E σ).dCfg (IsLive E) p) *
          runB0 E σ ((starFam E σ).flL o (flipped E t) p) := by
  have key : ∀ p, runB0 E σ p = φ p * runB0 E σ ((starFam E σ).flL o (flipped E t) p) :=
    fun p => by
      rw [starFam_flL_eq]
      exact runB0_eq_of_frame E σ _ _ (fun l j _ => flLQubs_ancQub E σ o _ l j) U hU hfl hpx φ hφ
        hinv p
  refine ⟨fun p hp => ?_, fun p hp => by rw [← hsupp p hp]; exact key p⟩
  have := key p
  rw [hp, eq_comm, mul_eq_zero] at this
  exact this.resolve_left (h0 p)

-- SKEL unit=g15.ls_lift size=L route=E.fixC.prog = E.prog (fixC_prog_of_prepFirstS); the exact frame U of the simulation (xRun on sft E, sources at the encoders and at the ancillas) with the invariant after every block: the operator is the lift of the operator of E with one odd word of the Hamming code per block, phase equal; then lift_of_frame with phi the product of the phases of the ancilla and encoder cells, using runC_xfr, runC_ftW, decB_shift and dec_e_of_runB0_ne_zero
/-- **The lift of an exact frame on the ideal run** (Lemma 15.7, eq. (15.63), without faults;
Section 14.4.2): for an exact frame of `E` there are representatives `o` of the logical
operator on the blocks such that the flips of the blocks that the frame flips keep the
configurations of the ideal run, and on them the ideal run is its value at the flipped
configuration times the phase of the frame at the decoded configuration. Every location of `E`,
waits included, acts on prepared qubits (`hW`). -/
theorem lift_xfr (E : STower.Circuit Out) (σ : E.L → ℕ)
    (hW : PrepFirstS ∅ E.prog) (hσ : IsSched E.prog σ) (g : E.L → Bool)
    (z₀ : E.Q → F2) :
    ∃ o : {l : E.L // IsLive E l} ⊕ E.Q → Option (Fin 7),
      (∀ p, runB0 E σ p = 0 →
        runB0 E σ ((starFam E σ).flL o (flipped E ((xfr E g z₀).c, (xfr E g z₀).π.x)) p) = 0) ∧
      ∀ p, runB0 E σ p ≠ 0 →
        runB0 E σ p = (xfr E g z₀).toP.mono ((starFam E σ).dCfg (IsLive E) p) *
          runB0 E σ ((starFam E σ).flL o (flipped E ((xfr E g z₀).c, (xfr E g z₀).π.x)) p) := by
  sorry

end QHam
