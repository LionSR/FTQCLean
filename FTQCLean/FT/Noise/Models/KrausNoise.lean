/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Noise.Models.Purification

/-!
# Independent noise as a class of coherent noise

In Gottesman's independent error model (Section 15.8.2, eqs. (15.31)-(15.33)) every location of a
noisy circuit performs a quantum operation of its own. The coherent model `QCoh.QNoise` of the
threshold theorems contains it: every location writes the label of its Kraus operator into a bath
(`QCoh.QNoise.ofKraus`). This file names the class of the coherent noises that arise in this way,
so that the independent models of the library are classes of coherent noise and not structures of
their own.

## Main definitions

* `QCoh.bathVac`: the vacuum of the bath, the empty word of Kraus labels.
* `QCoh.QNoise.ofInstruments`: the coherent noise of an instrument at every location, given by its
  Kraus operators and amplitudes.
* `QCoh.QNoise.IsKraus`: the coherent noise is the purification of independent noise.
* `QCoh.QNoise.lawOn`, `QCoh.QNoise.law`: the outcome distribution of a noisy circuit with the bath
  started in its vacuum, on an input vector and on `|0…0⟩`.
* `QCoh.QNoise.mono`: coherent noise with a larger bound on the amplitude.

## Main statements

* `QCoh.QNoise.IsKraus.isIsometric`: independent noise is isometric.
* `QCoh.QNoise.lawOn_ofInstruments`, `QCoh.QNoise.law_ofInstruments`: the outcome distribution of
  independent noise is the Born rule over Kraus labels and records.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.8.2, eqs. (15.31)-(15.38).
-/

open Matrix Finset
open scoped ComplexOrder

namespace QCoh

open CSSTower HTower STower CoherentTower

variable {Out : Type}

open scoped Classical in
/-- **The vacuum of the bath**: the state of the empty word of Kraus labels. -/
noncomputable def bathVac (K : Type) : Bath K := lp.single 2 [] 1

/-- The vacuum of the bath is normalized. -/
theorem norm_bathVac (K : Type) : ‖bathVac K‖ = 1 := by
  classical
  rw [bathVac, lp.norm_single (by norm_num), norm_one]

namespace QNoise

variable {D : STower.Circuit Out} {K : Type} [Fintype K] {q : ℝ}

/-- **Monotonicity in the amplitude**: coherent noise of amplitude `q` has every larger amplitude,
with the same operators. -/
@[simps V G]
def mono {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (N : QNoise D H q)
    {q' : ℝ} (h : q ≤ q') : QNoise D H q' where
  V := N.V
  G := N.G
  norm_V_le := N.norm_V_le
  ideal := N.ideal
  local_fault := N.local_fault
  norm_sub_le l := (N.norm_sub_le l).trans h

variable {hq : 0 ≤ q} {M : D.L → K → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ}
  {c : D.L → K → Bool → ℂ}
  {hloc : ∀ x ∈ D.prog, ∀ k b, IsLocalMat (opSupp x.2) (M x.1 k b)}
  {hsum : ∀ l, ∑ k, ∑ b, (M l k b)ᴴ * M l k b = 1}
  {hclose : ∀ x ∈ D.prog, (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix (D.Q → F2) (D.Q → F2) ℂ) -
    ∑ k, ∑ b, (M x.1 k b - c x.1 k b • idealK D x b)ᴴ *
      (M x.1 k b - c x.1 k b • idealK D x b)).PosSemidef}

open scoped Classical in
/-- **The coherent noise of independent instruments** (eqs. (15.31)-(15.33)): every location
performs an instrument with the Kraus operators `M l k b` on its own qubits (`k` a Kraus label,
`b` the recorded bit), trace preserving and within `q` of the ideal instrument for the amplitudes
`c l k b`, and writes its Kraus label into the bath of the finite words of labels
(`QCoh.QNoise.ofKraus` with the isometries `QCoh.bathS`). -/
noncomputable def ofInstruments (hq : 0 ≤ q)
    (M : D.L → K → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ) (c : D.L → K → Bool → ℂ)
    (hloc : ∀ x ∈ D.prog, ∀ k b, IsLocalMat (opSupp x.2) (M x.1 k b))
    (hsum : ∀ l, ∑ k, ∑ b, (M l k b)ᴴ * M l k b = 1)
    (hclose : ∀ x ∈ D.prog, (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix (D.Q → F2) (D.Q → F2) ℂ) -
      ∑ k, ∑ b, (M x.1 k b - c x.1 k b • idealK D x b)ᴴ *
        (M x.1 k b - c x.1 k b • idealK D x b)).PosSemidef) : QNoise D (Bath K) q :=
  ofKraus hq M c bathS bathS_orth hloc hsum hclose

/-- **Independent noise is the class of coherent noise that purifies instruments of the
locations** (eqs. (15.31)-(15.33)): every location performs an instrument with Kraus operators
labelled by `K` on its own qubits, trace preserving and within `q` of the ideal one, and writes
its Kraus label into the bath (`QCoh.QNoise.ofInstruments`). -/
def IsKraus (N : QNoise D (Bath K) q) : Prop :=
  ∃ (hq : 0 ≤ q) (M : D.L → K → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ)
    (c : D.L → K → Bool → ℂ) (hloc : ∀ x ∈ D.prog, ∀ k b, IsLocalMat (opSupp x.2) (M x.1 k b))
    (hsum : ∀ l, ∑ k, ∑ b, (M l k b)ᴴ * M l k b = 1)
    (hclose : ∀ x ∈ D.prog, (((q ^ 2 : ℝ) : ℂ) • (1 : Matrix (D.Q → F2) (D.Q → F2) ℂ) -
      ∑ k, ∑ b, (M x.1 k b - c x.1 k b • idealK D x b)ᴴ *
        (M x.1 k b - c x.1 k b • idealK D x b)).PosSemidef),
    N = ofInstruments hq M c hloc hsum hclose

/-- The purification of independent noise is independent noise. -/
theorem isKraus_ofInstruments : (ofInstruments hq M c hloc hsum hclose).IsKraus :=
  ⟨hq, M, c, hloc, hsum, hclose, rfl⟩

/-- **Independent noise is isometric.** -/
theorem IsKraus.isIsometric {N : QNoise D (Bath K) q} (h : N.IsKraus) : N.IsIsometric := by
  obtain ⟨hq, M, c, hloc, hsum, hclose, rfl⟩ := h
  exact ofKraus_isIsometric

open scoped Classical in
/-- The noisy location of independent instruments. -/
theorem ofInstruments_V (l : D.L) : (ofInstruments hq M c hloc hsum hclose).V l =
    slotSum l (M l) bathS := rfl

open scoped Classical in
/-- The ideal part of a location of independent instruments. -/
theorem ofInstruments_G (l : D.L) : (ofInstruments hq M c hloc hsum hclose).G l =
    slotOp l (idealK D (l, opOf D l)) fun b => ∑ k, c l k b • (bathS k).toContinuousLinearMap := rfl

/-- **The weights of independent noise**: the squared norm of the component of the final state at
the configuration `p`, the bath started in its vacuum, is the total weight of the runs with the
register of `p`, at the qubit configuration of `p`, summed over the Kraus labels. -/
theorem norm_sq_ofInstruments_evolution_apply (φ : (D.Q → F2) → ℂ) (p : Cfg D.L D.Q) :
    ‖(ofInstruments hq M c hloc hsum hclose).evolution (vec 0 φ (bathVac K)) p‖ ^ 2 =
      ∑ κ : D.L → K, Complex.normSq
        (((D.prog.map fun x => M x.1 (κ x.1) (p.1 x.1)).reverse.prod *ᵥ φ) p.2) :=
  norm_sq_ofKraus_evolution_apply φ (norm_bathVac K) p

/-- **The outcome distribution of a noisy circuit on the input `φ`**, read out through `f`: the
bath starts in its vacuum and is traced out at the end. -/
noncomputable def lawOn [DecidableEq Out] (N : QNoise D (Bath K) q) (φ : (D.Q → F2) → ℂ)
    (f : (D.L → Bool) → Out) : Out → ℝ :=
  outDistQ (fun p : Cfg D.L D.Q => f p.1) (N.evolution (vec 0 φ (bathVac K)))

/-- **The outcome distribution of a noisy circuit**, from `|0…0⟩`. -/
noncomputable def law [DecidableEq Out] (N : QNoise D (Bath K) q) : Out → ℝ :=
  outDistQ (readQ D) (N.evolution (initVec _ _ (bathVac K)))

/-- **The outcome distribution of independent noise is the Born rule** over the Kraus labels `κ`
and the records `s`, on every input and for every readout of the register. -/
theorem lawOn_ofInstruments [DecidableEq Out] (φ : (D.Q → F2) → ℂ) (f : (D.L → Bool) → Out)
    (o : Out) :
    (ofInstruments hq M c hloc hsum hclose).lawOn φ f o =
      ∑ κ : D.L → K, ∑ s with f s = o, ∑ y, Complex.normSq
        (((D.prog.map fun x => M x.1 (κ x.1) (s x.1)).reverse.prod *ᵥ φ) y) :=
  outDistQ_ofKraus φ (norm_bathVac K) f o

/-- **The outcome distribution of independent noise is the Born rule**, from `|0…0⟩`. -/
theorem law_ofInstruments [DecidableEq Out] (o : Out) :
    (ofInstruments hq M c hloc hsum hclose).law o =
      ∑ κ : D.L → K, ∑ s with D.readout (regRec D.prog s) = o, ∑ y, Complex.normSq
        (((D.prog.map fun x => M x.1 (κ x.1) (s x.1)).reverse.prod *ᵥ
          fun u => if u = 0 then 1 else 0) y) :=
  outDistQ_ofKraus _ (norm_bathVac K) (fun s => D.readout (regRec D.prog s)) o

end QNoise

end QCoh
