/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Clifford.Frame
import FTQCLean.Clifford.Gate

/-!
# Gadgets for dominant phase errors, and Pauli frames for slow measurements

Two pieces of Gottesman's Chapter 15 that are bookkeeping with the stabilizer formalism of
Section 6.2, done here with the frames of `FTQCLean.Clifford.Frame`: a frame lists stabilizer
generators and logical operators; Theorem 6.6 (`StabFrame.measure`) updates it when a Pauli
operator is measured, and a Pauli correction absorbed into the Pauli frame acts by conjugation
(`StabFrame.map (PauliAut.inner R)`). That these rules describe the states is proved in
`FTQCLean.Clifford.Matrix.Stabilizer`; here every frame is computed exactly and checked by
`decide`, and is valid (`StabFrame.IsValid`) at every step.

**The measurement-based CNOT of Figure 15.9** (Section 15.7.2). Data qubits `A`, `B` and ancillas
`1`, `2` (here the qubits `0, 1, 2, 3`) start with stabilizer `⟨Z₁, Z₂⟩` and logical operators
`X_A, Z_A, X_B, Z_B` (eqs. (15.14)-(15.17), `cnotFrame0`). The gadget measures `X_B X₂`,
`X_A X_B X₁`, `Z_A`, `Z_B`, and corrects the outcomes in the Pauli frame. For every one of the
`16` outcome sequences the frames are those of eqs. (15.18)-(15.21) (`cnotFrame1_eq`),
(15.22)-(15.25) (`cnotFrame2_eq`) and (15.26)-(15.29) (`cnotFrame4_eq`): finally the stabilizer is
`⟨±Z_A, ±Z_B⟩` and the logical operators are `X₁X₂, Z₁, X₂, Z₁Z₂` up to stabilizer elements, the
images of `X₁, Z₁, X₂, Z₂` under `CNOT₁₂` (`cnotFrame4_eq_map_cnot`): the gadget performs the
CNOT while moving the data to the ancillas.

*Errata.* (i) The book restores the `-1` outcome of the first measurement `X_B X₂` with `Z_B`;
`Z_B` anticommutes with the logical operator `X_B`, so it applies a logical `Z` to the second data
qubit (`cnotFrame1_book_correction`). The correction must be `Z₂`, which anticommutes with
`X_B X₂` and commutes with `Z₁` and all four logical operators. (ii) Figure 15.9 labels the
ancillas `|+⟩`, but the unencoded analysis (stabilizer `⟨Z₁, Z₂⟩`) needs `|0⟩`; the label is
right only when read as the transversal physical preparation of the logical `|0⟩` of the phase
code. Read as unencoded `|+⟩`, the first measurement measures the logical `X_B`
(`cnotPlus_measures_logical`).

**The `Q` gate of Figure 15.10.** With an ancilla in `|0⟩ + i|1⟩` (stabilizer `Y`), a CNOT, an
`X` measurement and a `Y` correction in the Pauli frame, the logical qubit is moved to the ancilla
with `X̄ = X`, `Z̄ = Y` (`qFrame_eq`): the gate `Q` with `Q X Q† = X`, `Q Z Q† = Y`, which
exchanges `Y` and `Z` up to sign.

**Pauli frames for slow measurements** (Section 15.3.2). Errors `e_t` occurring between the gates
`u_t` of a circuit can be moved to the end: the actual evolution is `f_T` times the ideal one,
with the frame `f` updated by `f_{t+1} = u_t e_t f_t u_t⁻¹` (`prod_eq_frame_mul_ideal`); for
Clifford gates this is the classical update `f_{t+1} = φ_t (e_t f_t)` by the Pauli automorphisms
`φ_t`. A measurement of `M` at time `τ` on the actual state is a measurement of `±M` on the ideal
state, the sign given by the commutation of `M` with `f_τ` (`inner_frame_apply`), and `f_τ`
depends only on the errors before `τ` (`frame_congr`): syndromes collected after the measurement
of a magic-state injection are not needed to interpret it.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Section 15.7.2 (Figures 15.9, 15.10, eqs. (15.14)-(15.29)), Section 15.3.2; Section 6.2
(Procedure 6.3, Theorem 6.6) for the stabilizer rules, Section 12.5.2 for Pauli frames.

## Main definitions

* `BiasGadgets.ifOne b P`: `P` when `b = 1`, the identity when `b = 0`.
* `BiasGadgets.cnotFrame0`, `cnotFrame1`, `cnotFrame2`, `cnotFrame3`, `cnotFrame4`: the frames of
  the gadget of Figure 15.9.
* `BiasGadgets.qFrame0`, `BiasGadgets.qFrame`: the frames of Figure 15.10.
* `BiasGadgets.physEvol`, `BiasGadgets.idealEvol`, `BiasGadgets.frame`: noisy and ideal evolutions
  and the Pauli frame.

## Main statements

* `BiasGadgets.isValid_cnotFrame4`, `BiasGadgets.cnotFrame1_eq`, `BiasGadgets.cnotFrame2_eq`,
  `BiasGadgets.cnotFrame4_eq`, `BiasGadgets.cnotFrame4_eq_map_cnot`: Figure 15.9.
* `BiasGadgets.cnotFrame1_book_correction`, `BiasGadgets.cnotPlus_measures_logical`: errata
  and the reading of Figure 15.9.
* `BiasGadgets.isValid_qFrame`, `BiasGadgets.qFrame_eq`: Figure 15.10.
* `BiasGadgets.prod_eq_frame_mul_ideal`, `BiasGadgets.frame_congr`,
  `BiasGadgets.inner_frame_apply`: Pauli frames.
-/

open GenPauli PauliAut

namespace BiasGadgets

/-- `P` if the bit `b` is `1`, and the identity if it is `0`: a Pauli-frame correction applied
for the outcome `(-1)^b`. -/
def ifOne {ι : Type*} (b : F2) (P : Pauli ι) : Pauli ι := if b = 0 then 1 else P

/-! ### The measurement-based CNOT of Figure 15.9 -/

section CNOT

/-- The frame before the gadget (eqs. (15.14)-(15.17)): data qubits `A = 0`, `B = 1`, ancillas
`1 = 2`, `2 = 3` in `|0⟩`; stabilizer `⟨Z₁, Z₂⟩`, logical operators `X_A, X_B`, `Z_A, Z_B`. -/
def cnotFrame0 : StabFrame (Fin 4) (Fin 2) (Fin 2) := ⟨![Z 2, Z 3], ![X 0, X 1], ![Z 0, Z 1]⟩

/-- After measuring `X_B X₂` with outcome `(-1)^b₁` (replacing the generator `Z₂`) and correcting
with `Z₂` in the Pauli frame. -/
def cnotFrame1 (b₁ : F2) : StabFrame (Fin 4) (Fin 2) (Fin 2) :=
  (cnotFrame0.measure (X 1 * X 3) 1 b₁).map (inner (ifOne b₁ (Z 3)))

/-- After measuring `X_A X_B X₁` with outcome `(-1)^b₂` (replacing the generator `Z₁`) and
correcting with `Z₁`. -/
def cnotFrame2 (b₁ b₂ : F2) : StabFrame (Fin 4) (Fin 2) (Fin 2) :=
  ((cnotFrame1 b₁).measure (X 0 * X 1 * X 2) 0 b₂).map (inner (ifOne b₂ (Z 2)))

/-- After measuring `Z_A` with outcome `(-1)^{b_A}`. -/
def cnotFrame3 (b₁ b₂ bA : F2) : StabFrame (Fin 4) (Fin 2) (Fin 2) :=
  (cnotFrame2 b₁ b₂).measure (Z 0) 0 bA

/-- After measuring `Z_B` with outcome `(-1)^{b_B}` and the final corrections: `X₁` if
`b_A = 1`, and `X₂` if exactly one of the outcomes is `-1`. -/
def cnotFrame4 (b₁ b₂ bA bB : F2) : StabFrame (Fin 4) (Fin 2) (Fin 2) :=
  ((cnotFrame3 b₁ b₂ bA).measure (Z 1) 1 bB).map (inner (ifOne bA (X 2) * ifOne (bA + bB) (X 3)))

theorem isValid_cnotFrame0 : cnotFrame0.IsValid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  rw [Fintype.linearIndependent_iff]
  decide

theorem isValid_cnotFrame1 (b₁ : F2) : (cnotFrame1 b₁).IsValid :=
  (isValid_cnotFrame0.measure (by decide) (by decide) b₁).map _

theorem isValid_cnotFrame2 (b₁ b₂ : F2) : (cnotFrame2 b₁ b₂).IsValid := by
  refine ((isValid_cnotFrame1 b₁).measure (by decide) ?_ b₂).map _
  revert b₁
  decide

theorem isValid_cnotFrame3 (b₁ b₂ bA : F2) : (cnotFrame3 b₁ b₂ bA).IsValid := by
  refine (isValid_cnotFrame2 b₁ b₂).measure (by decide) ?_ bA
  revert b₁ b₂
  decide

/-- Every frame of the gadget is valid. -/
theorem isValid_cnotFrame4 (b₁ b₂ bA bB : F2) : (cnotFrame4 b₁ b₂ bA bB).IsValid := by
  refine ((isValid_cnotFrame3 b₁ b₂ bA).measure (by decide) ?_ bB).map _
  revert b₁ b₂ bA
  decide

/-- **Eqs. (15.18)-(15.21)**: after the first measurement and its correction the stabilizer is
`⟨Z₁, X_B X₂⟩` and the logical operators are `X_A, X_B, Z_A, Z_B Z₂`, for both outcomes. -/
theorem cnotFrame1_eq (b₁ : F2) :
    (cnotFrame1 b₁).gen = ![Z 2, X 1 * X 3] ∧ (cnotFrame1 b₁).logX = ![X 0, X 1] ∧
      (cnotFrame1 b₁).logZ = ![Z 0, Z 1 * Z 3] := by
  revert b₁
  decide

/-- **Erratum to eq. (15.18)**: correcting the outcome `-1` of `X_B X₂` with `Z_B`, as in the
book, also flips the sign of the logical `X_B`: it applies a logical `Z_B`. -/
theorem cnotFrame1_book_correction :
    ((cnotFrame0.measure (X 1 * X 3) 1 1).map (inner (Z 1))).logX 1 = -X 1 ∧
      ((cnotFrame0.measure (X 1 * X 3) 1 1).map (inner (Z 1))).gen 1 = X 1 * X 3 := by
  decide

/-- **Eqs. (15.22)-(15.25)**: after the second measurement and its correction the stabilizer is
`⟨X_A X_B X₁, X_B X₂⟩` and the logical operators are `X_A, X_B, Z_A Z₁, Z_B Z₁ Z₂`. -/
theorem cnotFrame2_eq (b₁ b₂ : F2) :
    (cnotFrame2 b₁ b₂).gen = ![X 0 * X 1 * X 2, X 1 * X 3] ∧
      (cnotFrame2 b₁ b₂).logX = ![X 0, X 1] ∧
      (cnotFrame2 b₁ b₂).logZ = ![Z 0 * Z 2, Z 1 * Z 2 * Z 3] := by
  revert b₁ b₂
  decide

/-- **Eqs. (15.26)-(15.29)**: at the end the stabilizer is `⟨(-1)^{b_A} Z_A, (-1)^{b_B} Z_B⟩`
(the measured data qubits), and the logical operators are `X₁ X₂`, `X₂`, and `Z₁`, `Z₁ Z₂`
times stabilizer generators, for all `16` outcome sequences. -/
theorem cnotFrame4_eq (b₁ b₂ bA bB : F2) :
    (cnotFrame4 b₁ b₂ bA bB).gen = ![Pauli.signed bA (Z 0), Pauli.signed bB (Z 1)] ∧
      (cnotFrame4 b₁ b₂ bA bB).logX = ![X 2 * X 3, X 3] ∧
      (cnotFrame4 b₁ b₂ bA bB).logZ =
        ![Pauli.signed bA (Z 0) * Z 2, Pauli.signed bB (Z 1) * (Z 2 * Z 3)] := by
  revert b₁ b₂ bA bB
  decide

/-- The frame of the data held by the ancillas `1, 2`, with the data qubits `A, B` left in the
basis states `|b_A⟩, |b_B⟩`. -/
def movedFrame (bA bB : F2) : StabFrame (Fin 4) (Fin 2) (Fin 2) :=
  ⟨![Pauli.signed bA (Z 0), Pauli.signed bB (Z 1)], ![X 2, X 3], ![Z 2, Z 3]⟩

/-- **The gadget is a CNOT** (Gottesman, end of Section 15.7.2): the final frame is that of the
data moved to the ancillas and acted on by `CNOT₁₂`, up to multiplying the logical `Z`'s by
stabilizer generators (which does not change their action on the code space). -/
theorem cnotFrame4_eq_map_cnot (b₁ b₂ bA bB : F2) :
    (cnotFrame4 b₁ b₂ bA bB).gen = ((movedFrame bA bB).map (cnot 2 3 (by decide))).gen ∧
      (cnotFrame4 b₁ b₂ bA bB).logX = ((movedFrame bA bB).map (cnot 2 3 (by decide))).logX ∧
      ∀ j, (cnotFrame4 b₁ b₂ bA bB).logZ j =
        (cnotFrame4 b₁ b₂ bA bB).gen j *
          ((movedFrame bA bB).map (cnot 2 3 (by decide))).logZ j := by
  revert b₁ b₂ bA bB
  decide

/-- The frame of Figure 15.9 as drawn, with the ancillas in `|+⟩`: stabilizer `⟨X₁, X₂⟩`. -/
def cnotFramePlus : StabFrame (Fin 4) (Fin 2) (Fin 2) := ⟨![X 2, X 3], ![X 0, X 1], ![Z 0, Z 1]⟩

/-- **Figure 15.9 read literally**: with the ancillas in `|+⟩` the first measurement `X_B X₂`
commutes with the stabilizer and equals the logical operator `X_B` times the generator `X₂`; it
anticommutes with the logical `Z_B`. So it measures the logical `X_B` of the data (the case of
Theorem 6.6 in which the measured operator is a logical operator), instead of entangling the data
with the ancilla. -/
theorem cnotPlus_measures_logical :
    (∀ i, Commute (cnotFramePlus.gen i) (X 1 * X 3)) ∧
      (X 1 * X 3 : Pauli (Fin 4)) = cnotFramePlus.logX 1 * cnotFramePlus.gen 1 ∧
      ¬ Commute (cnotFramePlus.logZ 1) (X 1 * X 3) := by
  decide

end CNOT

/-! ### The `Q` gate of Figure 15.10 -/

section QGate

/-- The frame before Figure 15.10: the data on qubit `0` (logical operators `X₀`, `Z₀`) and the
ancilla `1` in `|0⟩ + i |1⟩`, stabilized by `Y₁`. -/
def qFrame0 : StabFrame (Fin 2) (Fin 1) (Fin 1) := ⟨![Pauli.Y 1], ![X 0], ![Z 0]⟩

/-- The frame after the CNOT from the data to the ancilla, the `X` measurement of the data qubit
with outcome `(-1)^m`, and the correction `Y` on the ancilla when `m = 1`. -/
def qFrame (m : F2) : StabFrame (Fin 2) (Fin 1) (Fin 1) :=
  (((qFrame0.map (cnot 0 1 (by decide))).measure (X 0) 0 m)).map (inner (ifOne m (Pauli.Y 1)))

theorem isValid_qFrame0 : qFrame0.IsValid := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    ⟨by decide, by decide, by decide, by decide⟩, ?_⟩
  rw [Fintype.linearIndependent_iff]
  decide

theorem isValid_qFrame (m : F2) : (qFrame m).IsValid :=
  ((isValid_qFrame0.map _).measure (by decide) (by decide) m).map _

/-- **Figure 15.10**: after the circuit the data has moved to the ancilla with logical operators
`X̄ = X₁` (times the stabilizer generator `(-1)^m X₀`) and `Z̄ = Y₁`: the ancilla holds `Q |ψ⟩`
for the Clifford gate `Q` with `Q X Q† = X` and `Q Z Q† = Y` (so `Q Y Q† = -Z`). -/
theorem qFrame_eq (m : F2) :
    (qFrame m).gen = ![Pauli.signed m (X 0)] ∧
      (qFrame m).logX = ![Pauli.signed m (X 0) * X 1] ∧ (qFrame m).logZ = ![Pauli.Y 1] := by
  revert m
  decide

end QGate

/-! ### Pauli frames and slow measurements (Section 15.3.2) -/

section Frame

variable {G : Type*} [Group G]

/-- The actual evolution: gate `u t` after the error `e t`, at each time step. -/
def physEvol (u e : ℕ → G) : ℕ → G
  | 0 => 1
  | t + 1 => u t * e t * physEvol u e t

/-- The ideal evolution: the gates alone. -/
def idealEvol (u : ℕ → G) : ℕ → G
  | 0 => 1
  | t + 1 => u t * idealEvol u t

/-- The Pauli frame: the accumulated error, moved past the gates,
`f_{t+1} = u_t (e_t f_t) u_t⁻¹`. -/
def frame (u e : ℕ → G) : ℕ → G
  | 0 => 1
  | t + 1 => u t * (e t * frame u e t) * (u t)⁻¹

/-- **Errors can be moved to the end**: the actual evolution is the frame times the ideal
evolution. With Clifford gates and Pauli errors the frame is a Pauli operator, computed
classically, and no gate needs to wait for a measurement outcome. -/
theorem prod_eq_frame_mul_ideal (u e : ℕ → G) (t : ℕ) :
    physEvol u e t = frame u e t * idealEvol u t := by
  induction t with
  | zero => simp [physEvol, frame, idealEvol]
  | succ t ih =>
    simp only [physEvol, frame, idealEvol, ih]
    group

/-- **The frame at time `τ` depends only on the errors before `τ`**: syndromes collected after
a measurement do not enter its interpretation. -/
theorem frame_congr {u e e' : ℕ → G} {τ : ℕ} (h : ∀ t < τ, e t = e' t) :
    frame u e τ = frame u e' τ := by
  induction τ with
  | zero => rfl
  | succ τ ih =>
    simp only [frame]
    rw [h τ (Nat.lt_succ_self τ), ih fun t ht => h t (Nat.lt_succ_of_lt ht)]

/-- For Clifford gates acting on Pauli operators by the automorphisms `φ t` (`φ t P = u_t P u_t⁻¹`),
the frame is updated classically: `f_{t+1} = φ_t (e_t f_t)`. -/
theorem frame_succ_of_aut {ι : Type*} [Fintype ι] (φ : ℕ → PauliAut ι) (u : ℕ → G)
    (ι' : Pauli ι →* G) (hφ : ∀ t P, ι' (φ t P) = u t * ι' P * (u t)⁻¹) (e : ℕ → Pauli ι)
    (f : ℕ → Pauli ι) (hf0 : f 0 = 1) (hf : ∀ t, f (t + 1) = φ t (e t * f t)) (t : ℕ) :
    ι' (f t) = frame u (fun s => ι' (e s)) t := by
  induction t with
  | zero => simp [hf0, frame]
  | succ t ih => rw [hf, hφ, map_mul, ih, frame]

/-- **Interpreting a measurement through the frame**: measuring the Pauli operator `M` on the
actual state `f |ψ⟩` is measuring `f⁻¹ M f = ±M` on the ideal state `|ψ⟩`, with the sign `-1`
exactly when `M` anticommutes with the frame `f`. -/
theorem inner_frame_apply {ι : Type*} [Fintype ι] [DecidableEq ι] (f M : Pauli ι) :
    inner f⁻¹ M = if Commute f M then M else -M := by
  split_ifs with h
  · exact inner_apply_of_commute (h.inv_left)
  · refine inner_apply_of_not_commute fun h' => h ?_
    simpa using h'.inv_left

end Frame

end BiasGadgets
