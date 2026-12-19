/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LineCP5.Prepared

/-!
# Magic states injected into the compact `[[25, 1, 5]]` block

Gottesman, Section 15.2.2 (p. 284) with Section 13.4: on a single line of qubits the non-Clifford
resources cannot be supplied as noiseless encoded states; they are raw physical states, encoded
by noisy, non-fault-tolerant encoders. `BS5Inj.injC` (the encoders of a register followed by
`FT(C)`) uses one ancilla qubit per check of every error correction gadget. This file puts the
injected circuit on the blocks of 26 sites of `BS5Line.ftC` (25 data sites and one ancilla site
per block), the form that the conversion to a line needs, with its physical input: the raw
states at the input sites of their blocks, `|0⟩` on every other site.

## Main definitions

* `BS5Line.injCc`: the injected circuit with one ancilla site per block.
* `BS5Line.inS`, `BS5Line.liftVc`, `BS5Line.liftMc`: the input site of a block, and a vector or a
  density matrix placed at the input sites.

## Main statements

* `BS5Line.liftMc_vecMulVec`, `BS5Line.isDensity_liftMc`: the physical input of a pure state is
  pure; that of a density matrix is a density matrix.
* `BS5Line.bornLawI_injCc` (**Lemma 14.5 with noisy encoders, compact blocks**).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.2.2 (p. 284), Section 13.4, Lemma 14.5, Theorem 14.6.
-/

open Finset Matrix BS5Tower BS5Inj
open CSSTower (Circuit Op Fault)
open CSSInput (bornLawI)

set_option synthInstance.maxSize 1024

namespace BS5Line

/-! ### The input site and the physical input -/

section Input

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **The input site of a block**: the site of the position `(0, 0)`, where the injection
encoder of the block takes its input. -/
def inS : Fin 26 := (idx (0, 0)).succ

/-- The bits away from the input sites. -/
def offC (U : Q × Fin 26 → F2) : Q × Fin 26 → F2 := fun x => if x.2 = inS then 0 else U x

/-- The bits at the input sites. -/
def atC (U : Q × Fin 26 → F2) : Q → F2 := fun q => U (q, inS)

/-- **A vector placed at the input sites**: the amplitude of `v` at the bits of the input sites
when every other site is in `|0⟩`. -/
noncomputable def liftVc (v : (Q → F2) → ℂ) : (Q × Fin 26 → F2) → ℂ :=
  fun U => if offC U = 0 then v (atC U) else 0

/-- **The physical input of the compact injected circuit**: the input `M` of the circuit, the
qubit `q` at the input site of its block, every other site in `|0⟩`. -/
noncomputable def liftMc (M : Matrix (Q → F2) (Q → F2) ℂ) :
    Matrix (Q × Fin 26 → F2) (Q × Fin 26 → F2) ℂ :=
  Matrix.of fun U V => if offC U = 0 ∧ offC V = 0 then M (atC U) (atC V) else 0

omit [DecidableEq Q] in
/-- **The physical input of a pure state is pure.** -/
theorem liftMc_vecMulVec (v : (Q → F2) → ℂ) :
    liftMc (vecMulVec v (star v)) = vecMulVec (liftVc v) (star (liftVc v)) := by
  ext U V
  simp only [liftMc, liftVc, Matrix.of_apply, vecMulVec_apply, Pi.star_apply]
  by_cases hU : offC U = 0 <;> by_cases hV : offC V = 0 <;> simp [hU, hV]

omit [Fintype Q] [DecidableEq Q] in
/-- A configuration of the input sites placed at the input sites, `0` elsewhere. -/
def placeC (u : Q → F2) : Q × Fin 26 → F2 := fun x => if x.2 = inS then u x.1 else 0

omit [Fintype Q] [DecidableEq Q] in
/-- A configuration vanishes off the input sites and carries `u` on them iff it is the placed
configuration of `u`. -/
theorem placeC_spec (u : Q → F2) (U : Q × Fin 26 → F2) :
    (offC U = 0 ∧ atC U = u) ↔ U = placeC u := by
  constructor
  · rintro ⟨h1, rfl⟩
    funext ⟨q, i⟩
    by_cases hi : i = inS
    · subst hi
      simp [placeC, atC]
    · have := congrFun h1 (q, i)
      simp only [offC, hi, ↓reduceIte, Pi.zero_apply] at this
      simp [placeC, hi, this]
  · rintro rfl
    refine ⟨funext fun x => ?_, funext fun q => by simp [atC, placeC]⟩
    by_cases hi : x.2 = inS <;> simp [offC, placeC, hi]

/-- **Placing a vector at the input sites preserves its norm.** -/
theorem sum_norm_liftVc (v : (Q → F2) → ℂ) : ∑ U, ‖liftVc v U‖ ^ 2 = ∑ u, ‖v u‖ ^ 2 := by
  have e : ∀ U, ‖liftVc v U‖ ^ 2 = ∑ u, if U = placeC u then ‖v u‖ ^ 2 else 0 := by
    intro U
    simp only [← placeC_spec, liftVc, ite_and]
    by_cases h : offC U = 0 <;> simp [h]
  rw [Finset.sum_congr rfl fun U _ => e U, Finset.sum_comm]
  simp

/-- The isometry placing a state of the input sites at the input sites, `|0⟩` elsewhere. -/
noncomputable def liftJc : Matrix (Q × Fin 26 → F2) (Q → F2) ℂ :=
  Matrix.of fun U u => if offC U = 0 ∧ atC U = u then 1 else 0

/-- The placing map `liftJc` is an isometry. -/
theorem liftJc_isometry : (liftJc (Q := Q))ᴴ * liftJc (Q := Q) = 1 := by
  ext u v
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, liftJc, Matrix.of_apply, placeC_spec]
  rw [Finset.sum_eq_single (placeC u)]
  · by_cases huv : u = v
    · subst huv
      simp
    · have : placeC u ≠ placeC v := fun h => huv (funext fun q => by
        simpa [placeC] using congrFun h (q, inS))
      simp [this, huv]
  · intro U _ hU
    simp [hU]
  · simp

/-- The physical input is the conjugation of the input by the placing isometry. -/
theorem liftMc_eq_conj (ρ : Matrix (Q → F2) (Q → F2) ℂ) : liftMc ρ = liftJc * ρ * liftJcᴴ := by
  ext U V
  simp only [liftMc, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, liftJc]
  by_cases hU : offC U = 0 <;> by_cases hV : offC V = 0
  · simp only [hU, hV, true_and, and_self, ↓reduceIte]
    rw [Finset.sum_eq_single (atC V)]
    · rw [Finset.sum_eq_single (atC U)]
      · simp
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    · intro v _ hv
      simp [Ne.symm hv]
    · simp
  all_goals simp [hU, hV]

open scoped ComplexOrder in
/-- **The physical input of a density matrix is a density matrix.** -/
theorem isDensity_liftMc {ρ : Matrix (Q → F2) (Q → F2) ℂ} (hρ : MTower.IsDensity ρ) :
    MTower.IsDensity (liftMc ρ) where
  psd := by
    rw [liftMc_eq_conj]
    exact hρ.psd.mul_mul_conjTranspose_same _
  trace_eq := by
    rw [liftMc_eq_conj, Matrix.trace_mul_comm, ← Matrix.mul_assoc, liftJc_isometry,
      Matrix.one_mul, hρ.trace_eq]

end Input

/-! ### The compact injected circuit -/

section Compact

variable {Out : Type}

/-- **The injected circuit with one ancilla site per block**: the noisy injection encoders of
the register `R` on the data sites of their blocks (inputs at `BS5Line.inS`), followed by the
compact `FT(C)` (`BS5Line.ftC`), every check preparing the ancilla site of its block anew. The
locations, bases and readout are those of `BS5Inj.injC`. -/
noncomputable def injCc (C : Circuit Out) (R : Finset C.Q) : Circuit Out where
  Q := C.Q × Fin 26
  L := IL C R
  prog := (injProg C R).map fun x => (x.1, cmap (σB C.prog) x.2)
  nodup := by
    rw [List.map_map]
    exact nodup_injProg C R
  complete := by
    intro l
    rw [List.map_map]
    exact complete_injProg C R l
  basis := injBasis C R
  readout r := (ftR false C).readout fun s => r (.inr s)

-- SKEL unit=g15.lm5_compact size=L route=RelO along injProg (relO_run), then as bornLawI_inj
/-- **Lemma 14.5 with noisy encoders, on compact blocks, in the Born rule** (Gottesman,
Section 13.4 and Lemma 14.5 for the `[[25, 1, 5]]` code): for Pauli faults `F` of the compact
injected circuit confined to `Φ` there are Pauli faults `G` of `C` confined to the bad locations
of `phiS Φ` (the faulty sites of `FT(C)` and the first waits of the register qubits with a
faulty encoder) such that, for every input `ρ`, the compact injected circuit on the physical
input `liftMc ρ` has the Born law of `C` on `ρ`. -/
theorem bornLawI_injCc [DecidableEq Out] (C : Circuit Out) (R : Finset C.Q) {wl : C.Q → C.L}
    (hok : InjOK C R wl) {Φ : Finset (injCc C R).L} {F : (injCc C R).L → Fault}
    (hF : ∀ s, s ∉ Φ → F s = 0) :
    ∃ G : C.L → Fault, (∀ l, l ∉ badS C.nodup (phiS C R wl Φ) → G l = 0) ∧
      ∀ ρ, bornLawI (injCc C R) (liftMc ρ) F = bornLawI C ρ G := by
  sorry

end Compact

end BS5Line
