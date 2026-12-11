/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.DistillTower

/-!
# Measurement-free circuits: unitary gates, Pauli faults, one terminal measurement

Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 15.3.1 (p. 286-289):
a protocol without intermediate measurements keeps every classical bit in a qubit, replaces a
measurement by a `CNOT` onto such a qubit, and replaces every classically controlled gate by a
gate controlled by qubits. This file fixes the class of such circuits and its Born-rule
semantics on state vectors; no location measures or resets a qubit.

## Main definitions

* `MFU.G1`, `MFU.G1.mat`: the single-qubit gates `I, X, Z, H, S, S†` and their matrices.
* `MFU.Gate`: a `CNOT`, or a multiplexed gate `mux S sel t`: the single-qubit gate `sel u` on the
  target `t`, chosen by the values `u` of the control qubits `S` (`t ∉ S`). `MFU.Gate.u1` is the
  gate without controls; a Toffoli gate is a multiplexed `X` with two controls.
* `MFU.Gate.fsupp full`: the qubits on which the fault of a location acts: both qubits of a
  `CNOT`; for a multiplexed gate the target and, if `full`, the controls.
* `MFU.Circuit`: qubits, labelled gates in time order, the qubits that start in the raw magic
  state `|T⟩` (the others start in `|0⟩`), and the readout of the terminal `Z` measurement of
  all qubits.
* `MFU.evol`, `MFU.Circuit.lawFrom`, `MFU.Circuit.law`: the evolution with a Pauli fault after
  every gate, and the Born-rule outcome distribution.
* `MFU.Circuit.noisy full`: the circuit as a `NoisyCircuit`, for adversarial local stochastic
  Pauli noise (`AdvNoise`).
* `MFU.Circuit.FanIn k`: every gate has at most `k` control qubits.
* `MFU.imageNoise`: the image of an adversarial noise under a map of the locations.

## Main statements

* `MFU.Gate.conjTranspose_mat_mul_mat`, `MFU.conjTranspose_evol_mul_evol`: gates and the
  evolution are unitary.
* `MFU.Circuit.isProbDist_law`: the outcome distribution is a probability distribution.
* `MFU.sum_superset_image_le`: the image of a local stochastic fault path under a map of the
  locations is local stochastic, with the rates summed over the fibers.
-/

open Matrix Finset

namespace MFU

open CSSTower GateTeleportation

/-- **The single-qubit gates** of a measurement-free circuit: `I`, `X`, `Z`, `H`, `S`, `S†`. -/
inductive G1 where
  /-- The identity (a wait). -/
  | id
  /-- The Pauli `X`. -/
  | x
  /-- The Pauli `Z`. -/
  | z
  /-- The Hadamard gate. -/
  | h
  /-- The phase gate `S`. -/
  | s
  /-- The inverse phase gate `S†`. -/
  | sdg
  deriving DecidableEq

section Gates

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- The matrix of a single-qubit gate on the qubit `q`. -/
noncomputable def G1.mat : G1 → Q → Matrix (Q → F2) (Q → F2) ℂ
  | .id, _ => 1
  | .x, q => pmat (Pi.single q 1) 0
  | .z, q => pmat 0 (Pi.single q 1)
  | .h, q => Clifford.hadamard q
  | .s, q => Clifford.phaseGate q
  | .sdg, q => (Clifford.phaseGate q)ᴴ

/-- **A gate of a measurement-free circuit**: a `CNOT` on two distinct qubits, or a multiplexed
gate: the single-qubit gate `sel u` on the target `t`, where `sel u` depends only on the values
of `u` on the control qubits `S`, and `t` is not a control. -/
inductive Gate (Q : Type) where
  /-- The `CNOT` with control `c` and target `t`. -/
  | cx (c t : Q) (h : c ≠ t)
  /-- The gate `sel u` on `t`, chosen by the values of the control qubits `S`. -/
  | mux (S : Finset Q) (sel : (Q → F2) → G1) (t : Q)
      (hsel : ∀ u v : Q → F2, (∀ q ∈ S, u q = v q) → sel u = sel v) (ht : t ∉ S)

/-- The single-qubit gate `g` on `t`, without controls. -/
def Gate.u1 (g : G1) (t : Q) : Gate Q :=
  .mux ∅ (fun _ => g) t (fun _ _ _ => rfl) (Finset.notMem_empty t)

/-- The control qubits of a gate. -/
def Gate.ctrl : Gate Q → Finset Q
  | .cx c _ _ => {c}
  | .mux S _ _ _ _ => S

/-- **The matrix of a gate**: the `CNOT`, or the matrix whose row `u` is the row `u` of the
single-qubit gate `sel u` on the target (block diagonal in the values of the controls). -/
noncomputable def Gate.mat : Gate Q → Matrix (Q → F2) (Q → F2) ℂ
  | .cx c t _ => Clifford.cnot c t
  | .mux _ sel t _ _ => Matrix.of fun u v => (sel u).mat t u v

/-- **The qubits on which the fault of a location acts**: both qubits of a `CNOT`; the target of
a multiplexed gate and, if `full`, its controls. -/
def Gate.fsupp (full : Bool) : Gate Q → Finset Q
  | .cx c t _ => {c, t}
  | .mux S _ t _ _ => if full then insert t S else {t}

/-- A Pauli fault: the `X` part and the `Z` part. -/
abbrev Flt (Q : Type) : Type := (Q → F2) × (Q → F2)

/-- The restriction of a vector of bits to the set `T` of qubits. -/
def maskTo (T : Finset Q) (a : Q → F2) : Q → F2 := fun q => if q ∈ T then a q else 0

/-- **A location with its fault**: the gate, followed by the Pauli operator of the fault
restricted to the qubits on which a fault of this location acts. -/
noncomputable def Gate.kraus (full : Bool) (g : Gate Q) (f : Flt Q) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  pmat (maskTo (g.fsupp full) f.1) (maskTo (g.fsupp full) f.2) * g.mat

/-- **The evolution of a program** with the Pauli faults `F`, one after every gate. -/
noncomputable def evol {L : Type} (full : Bool) (F : L → Flt Q) (P : List (L × Gate Q)) :
    Matrix (Q → F2) (Q → F2) ℂ :=
  P.foldl (fun M x => x.2.kraus full (F x.1) * M) 1

/-- The evolution of the empty program is the identity. -/
theorem evol_nil {L : Type} (full : Bool) (F : L → Flt Q) :
    evol full F ([] : List (L × Gate Q)) = 1 := rfl

/-- The evolution of a program followed by one more gate. -/
theorem evol_snoc {L : Type} (full : Bool) (F : L → Flt Q) (P : List (L × Gate Q))
    (x : L × Gate Q) : evol full F (P ++ [x]) = x.2.kraus full (F x.1) * evol full F P := by
  simp [evol, List.foldl_append]

-- SKEL unit=g15.mfu_model size=S route=cnot is an involution; mux is block diagonal in the controls
/-- **Gates are unitary.** -/
theorem Gate.conjTranspose_mat_mul_mat (g : Gate Q) : g.matᴴ * g.mat = 1 := by
  sorry

-- SKEL unit=g15.mfu_model size=S route=induction with evol_snoc, unitarity of pmat and of gates
/-- **The evolution is unitary**, for every assignment of Pauli faults. -/
theorem conjTranspose_evol_mul_evol {L : Type} (full : Bool) (F : L → Flt Q)
    (P : List (L × Gate Q)) : (evol full F P)ᴴ * evol full F P = 1 := by
  sorry

end Gates

/-- **A measurement-free circuit** with outcomes in `Out`: qubits `Q`, a program of gates
labelled by `L` in time order, the qubits that start in the raw magic state `|T⟩` (all others
start in `|0⟩`), and the classical readout of the terminal `Z` measurement of all qubits. -/
structure Circuit (Out : Type) where
  /-- The qubits (data, records and controls alike). -/
  Q : Type
  /-- The labels of the locations. -/
  L : Type
  [fintypeQ : Fintype Q]
  [decEqQ : DecidableEq Q]
  [fintypeL : Fintype L]
  [decEqL : DecidableEq L]
  /-- The gates, in the order in which they act. -/
  prog : List (L × Gate Q)
  /-- The qubits that start in the raw magic state `|T⟩`. -/
  magic : Finset Q
  /-- The readout of the terminal measurement of all qubits in the `Z` basis. -/
  readout : (Q → F2) → Out

attribute [instance] Circuit.fintypeQ Circuit.decEqQ Circuit.fintypeL Circuit.decEqL

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- Distinct locations have distinct labels (so that a fault of a label hits one gate). -/
def Nodup : Prop := (C.prog.map Prod.fst).Nodup

/-- Every gate has at most `k` control qubits. -/
def FanIn (k : ℕ) : Prop := ∀ x ∈ C.prog, x.2.ctrl.card ≤ k

/-- **The initial state**: `|T⟩` on the magic qubits, `|0⟩` on the others. -/
noncomputable def init (u : C.Q → F2) : ℂ :=
  ∏ q, if q ∈ C.magic then magicStateT (u q) else if u q = 0 then 1 else 0

-- SKEL unit=g15.mfu_model size=S route=product over the qubits of one-qubit sums
/-- The initial state is a unit vector. -/
theorem sum_normSq_init : ∑ u, Complex.normSq (C.init u) = 1 := by
  sorry

variable [DecidableEq Out]

/-- **The Born-rule outcome distribution from the initial vector `v`** with the Pauli faults
`F`: the terminal measurement of all qubits in the `Z` basis, read out. -/
noncomputable def lawFrom (full : Bool) (v : (C.Q → F2) → ℂ) (F : C.L → Flt C.Q) (x : Out) : ℝ :=
  ∑ u, if C.readout u = x then Complex.normSq ((evol full F C.prog *ᵥ v) u) else 0

/-- **The outcome distribution of the circuit** with the Pauli faults `F`. -/
noncomputable def law (full : Bool) (F : C.L → Flt C.Q) (x : Out) : ℝ :=
  C.lawFrom full C.init F x

variable [Fintype Out]

-- SKEL unit=g15.mfu_model size=S route=sum the indicator over x, then unitarity of evol
/-- From a unit vector the outcome distribution is a probability distribution. -/
theorem isProbDist_lawFrom (full : Bool) {v : (C.Q → F2) → ℂ}
    (hv : ∑ u, Complex.normSq (v u) = 1) (F : C.L → Flt C.Q) :
    IsProbDist (C.lawFrom full v F) := by
  sorry

/-- **The outcome distribution is a probability distribution.** -/
theorem isProbDist_law (full : Bool) (F : C.L → Flt C.Q) : IsProbDist (C.law full F) :=
  C.isProbDist_lawFrom full C.sum_normSq_init F

/-- **The noisy measurement-free circuit**: a realization confined to the fault path `Φ` is a
Pauli fault at every location of `Φ`, acting after the gate on the qubits `Gate.fsupp full` of
the location. With `full = true` a fault acts on every qubit of its location; with
`full = false` the fault of a multiplexed gate acts on its target only. -/
noncomputable def noisy (full : Bool) : NoisyCircuit C.L Out where
  Real Φ := {F : C.L → Flt C.Q // ∀ l, l ∉ Φ → F l = 0}
  out F := C.law full F.1
  ideal := C.law full 0
  isProbDist_out F := C.isProbDist_law full F.1
  isProbDist_ideal := C.isProbDist_law full 0
  out_empty F := by
    have : F.1 = 0 := funext fun l => F.2 l (Finset.notMem_empty l)
    change C.law full F.1 = _
    rw [this]

/-- The outcome distribution of a realization is the outcome distribution of its faults. -/
theorem noisy_out (full : Bool) {Φ : Finset C.L} (F : (C.noisy full).Real Φ) :
    (C.noisy full).out F = C.law full F.1 := rfl

end Circuit

/-! ### The image of an adversarial noise under a map of the locations -/

section Image

variable {Loc Loc' : Type} [Fintype Loc] [DecidableEq Loc] [DecidableEq Loc']
  {Out Out' : Type} [Fintype Out] [Fintype Out'] {I : Type} [Fintype I]

-- SKEL unit=g15.mfu_model size=M route=Finset.prod_sum over sections of π on S, sum_superset_le
/-- **The image of a local stochastic fault path is local stochastic**, with the rate of a
location the sum of the rates over its fiber. -/
theorem sum_superset_image_le {N : NoisyCircuit Loc Out} (ν : AdvNoise N I) (π : Loc → Loc')
    (S : Finset Loc') :
    ∑ i with S ⊆ (ν.path i).image π, ν.w i ≤ ∏ l' ∈ S, ∑ l with π l = l', ν.rate l := by
  sorry

/-- **The image of an adversarial noise** under the map `π` of the locations: the same hidden
variable and weights, the image fault paths, given realizations `r'` confined to them, and the
rates summed over the fibers of `π`. -/
def imageNoise {N : NoisyCircuit Loc Out} (ν : AdvNoise N I) (N' : NoisyCircuit Loc' Out')
    (π : Loc → Loc') (r' : ∀ i, N'.Real ((ν.path i).image π)) : AdvNoise N' I where
  w := ν.w
  w_nonneg := ν.w_nonneg
  w_sum := ν.w_sum
  path i := (ν.path i).image π
  real := r'
  rate l' := ∑ l with π l = l', ν.rate l
  sum_superset_le := sum_superset_image_le ν π

end Image

end MFU
