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

/-- An entry of a single-qubit gate on the qubit `t` vanishes between basis vectors that differ
on a qubit other than `t`. -/
theorem onSite_apply_eq_zero (t : Q) (K : Matrix F2 F2 ℂ) {u v : Q → F2}
    (h : ¬ ∀ q ≠ t, u q = v q) : Qubit.onSite t K u v = 0 := by
  unfold Qubit.onSite
  rw [Matrix.piKron_update_apply]
  simp only [Matrix.one_apply, Finset.prod_ite_zero, Finset.prod_const_one, Finset.mem_compl,
    Finset.mem_singleton, mul_ite, mul_one, mul_zero]
  exact ite_eq_right h

/-- An entry of a single-qubit gate on the qubit `t` vanishes between basis vectors that differ
on a qubit other than `t`. -/
theorem G1.mat_apply_eq_zero (g : G1) (t : Q) {u v : Q → F2} (h : ¬ ∀ q ≠ t, u q = v q) :
    g.mat t u v = 0 := by
  cases g with
  | id =>
    rw [G1.mat, Matrix.one_apply_ne]
    rintro rfl
    exact h fun _ _ => rfl
  | x =>
    rw [G1.mat, pmat_apply, ite_eq_right]
    rintro rfl
    exact h fun q hq => by simp [Pi.single_eq_of_ne hq]
  | z =>
    rw [G1.mat, pmat_apply, ite_eq_right]
    rintro rfl
    exact h fun q _ => by simp
  | h => exact onSite_apply_eq_zero t _ h
  | s => exact onSite_apply_eq_zero t _ h
  | sdg =>
    rw [G1.mat, Matrix.conjTranspose_apply, Clifford.phaseGate, Clifford.rot,
      onSite_apply_eq_zero t _ fun h' => h fun q hq => (h' q hq).symm, star_zero]

/-- **Single-qubit gates are unitary.** -/
theorem G1.conjTranspose_mat_mul_mat (g : G1) (t : Q) : (g.mat t)ᴴ * g.mat t = 1 := by
  cases g with
  | id => simp [G1.mat]
  | x => exact pmat_conjTranspose_mul_self _ _
  | z => exact pmat_conjTranspose_mul_self _ _
  | h =>
    have := Clifford.hadamard_mem_unitaryGroup t
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at this
  | s =>
    have := Clifford.rot_mem_unitaryGroup (Real.pi / 4) t
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at this
  | sdg =>
    have := Clifford.rot_mem_unitaryGroup (Real.pi / 4) t
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose] at this
    rw [G1.mat, conjTranspose_conjTranspose]
    exact this

/-- **Gates are unitary.** -/
theorem Gate.conjTranspose_mat_mul_mat (g : Gate Q) : g.matᴴ * g.mat = 1 := by
  cases g with
  | cx c t h =>
    have := Clifford.cnot_mem_unitaryGroup h
    rwa [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose] at this
  | mux S sel t hsel ht =>
    ext v w
    rw [← G1.conjTranspose_mat_mul_mat (sel v) t, Matrix.mul_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Gate.mat, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases huv : ∀ q ≠ t, u q = v q
    · rw [hsel u v fun q hq => huv q fun hqt => ht (hqt ▸ hq)]
    · rw [G1.mat_apply_eq_zero _ t huv, G1.mat_apply_eq_zero _ t huv, star_zero, zero_mul,
        zero_mul]

/-- A location with its fault is unitary. -/
theorem Gate.conjTranspose_kraus_mul_kraus (full : Bool) (g : Gate Q) (f : Flt Q) :
    (g.kraus full f)ᴴ * g.kraus full f = 1 := by
  rw [Gate.kraus, Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc _ (pmat _ _),
    pmat_conjTranspose_mul_self, Matrix.one_mul, g.conjTranspose_mat_mul_mat]

/-- **The evolution is unitary**, for every assignment of Pauli faults. -/
theorem conjTranspose_evol_mul_evol {L : Type} (full : Bool) (F : L → Flt Q)
    (P : List (L × Gate Q)) : (evol full F P)ᴴ * evol full F P = 1 := by
  induction P using List.reverseRecOn with
  | nil => simp [evol_nil]
  | append_singleton P x ih =>
    rw [evol_snoc, Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc _ (Gate.kraus _ _ _), Gate.conjTranspose_kraus_mul_kraus, Matrix.one_mul,
      ih]

/-- A unitary matrix preserves the squared norm `∑ u, |v u|²` of a vector. -/
theorem sum_normSq_mulVec_of_unitary {U : Matrix (Q → F2) (Q → F2) ℂ} (hU : Uᴴ * U = 1)
    (v : (Q → F2) → ℂ) : ∑ u, Complex.normSq ((U *ᵥ v) u) = ∑ u, Complex.normSq (v u) := by
  have key : ∀ w : (Q → F2) → ℂ, ((∑ u, Complex.normSq (w u) : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro w
    simp [dotProduct, Complex.normSq_eq_conj_mul_self]
  apply Complex.ofReal_injective
  rw [key, key, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hU,
    Matrix.one_mulVec]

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

/-- The initial state is a unit vector. -/
theorem sum_normSq_init : ∑ u, Complex.normSq (C.init u) = 1 := by
  simp only [init, map_prod]
  rw [← Fintype.prod_sum (fun q (a : F2) => Complex.normSq
    (if q ∈ C.magic then magicStateT a else if a = 0 then 1 else 0))]
  refine Finset.prod_eq_one fun q _ => ?_
  split_ifs
  · simpa [Complex.sq_norm] using DistillTower.sum_norm_magicStateT
  · simp

variable [DecidableEq Out]

/-- **The Born-rule outcome distribution from the initial vector `v`** with the Pauli faults
`F`: the terminal measurement of all qubits in the `Z` basis, read out. -/
noncomputable def lawFrom (full : Bool) (v : (C.Q → F2) → ℂ) (F : C.L → Flt C.Q) (x : Out) : ℝ :=
  ∑ u, if C.readout u = x then Complex.normSq ((evol full F C.prog *ᵥ v) u) else 0

/-- **The outcome distribution of the circuit** with the Pauli faults `F`. -/
noncomputable def law (full : Bool) (F : C.L → Flt C.Q) (x : Out) : ℝ :=
  C.lawFrom full C.init F x

variable [Fintype Out]

/-- From a unit vector the outcome distribution is a probability distribution. -/
theorem isProbDist_lawFrom (full : Bool) {v : (C.Q → F2) → ℂ}
    (hv : ∑ u, Complex.normSq (v u) = 1) (F : C.L → Flt C.Q) :
    IsProbDist (C.lawFrom full v F) where
  nonneg x := Finset.sum_nonneg fun u _ => by split_ifs <;> simp [Complex.normSq_nonneg]
  sum_eq_one := by
    simp only [lawFrom]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [← hv, sum_normSq_mulVec_of_unitary (conjTranspose_evol_mul_evol full F C.prog)]

/-- **The outcome distribution is a probability distribution.** -/
theorem isProbDist_law (full : Bool) (F : C.L → Flt C.Q) : IsProbDist (C.law full F) :=
  C.isProbDist_lawFrom full C.sum_normSq_init F

/-- **The noisy measurement-free circuit**: a realization confined to the fault path `Φ` is a
Pauli fault at every location of `Φ`, acting after the gate on the qubits `Gate.fsupp full` of
the location. With `full = true` a fault acts on every qubit of its location; with
`full = false` the fault of a multiplexed gate acts on its target only. -/
noncomputable def noisy (full : Bool) : NoisyCircuit C.L Out where
  Real Φ := {F : C.L → Flt C.Q // ∀ l, l ∉ Φ → F l = 0}
  out F := C.law full F.val
  ideal := C.law full 0
  isProbDist_out F := C.isProbDist_law full F.val
  isProbDist_ideal := C.isProbDist_law full 0
  out_empty F := by
    have : F.val = 0 := funext fun l => F.property l (Finset.notMem_empty l)
    change C.law full F.val = _
    rw [this]

/-- The outcome distribution of a realization is the outcome distribution of its faults. -/
theorem noisy_out (full : Bool) {Φ : Finset C.L} (F : (C.noisy full).Real Φ) :
    (C.noisy full).out F = C.law full F.val := rfl

end Circuit

/-! ### The image of an adversarial noise under a map of the locations -/

section Image

variable {Loc Loc' : Type} [Fintype Loc] [DecidableEq Loc] [DecidableEq Loc']
  {Out Out' : Type} [Fintype Out] [Fintype Out'] {I : Type} [Fintype I]

/-- **The image of a local stochastic fault path is local stochastic**, with the rate of a
location the sum of the rates over its fiber. -/
theorem sum_superset_image_le {N : NoisyCircuit Loc Out} (ν : AdvNoise N I) (π : Loc → Loc')
    (S : Finset Loc') :
    ∑ i with S ⊆ (ν.path i).image π, ν.w i ≤ ∏ l' ∈ S, ∑ l with π l = l', ν.rate l := by
  classical
  set fib : Loc' → Finset Loc := fun l' => {l | π l = l'}
  -- the image of a section of `π` over `S`
  set T : (∀ a ∈ S, Loc) → Finset Loc := fun p => S.attach.image fun x => p x.val x.property
  have hT : ∀ p ∈ S.pi fib, ∏ l ∈ T p, ν.rate l = ∏ x ∈ S.attach, ν.rate (p x.val x.property) := by
    intro p hp
    refine Finset.prod_image fun x _ y _ hxy => Subtype.ext ?_
    have hx := (Finset.mem_filter.1 (Finset.mem_pi.1 hp x.val x.property)).2
    have hy := (Finset.mem_filter.1 (Finset.mem_pi.1 hp y.val y.property)).2
    rw [← hx, ← hy]
    exact congrArg π hxy
  have hex : ∀ i, S ⊆ (ν.path i).image π → ∃ p ∈ S.pi fib, T p ⊆ ν.path i := by
    intro i hi
    have h : ∀ a ∈ S, ∃ l ∈ ν.path i, π l = a := fun a ha => Finset.mem_image.1 (hi ha)
    choose p hp hπ using h
    refine ⟨p, Finset.mem_pi.2 fun a ha => by simp [fib, hπ a ha], fun l hl => ?_⟩
    obtain ⟨x, -, rfl⟩ := Finset.mem_image.1 hl
    exact hp x.val x.property
  calc ∑ i with S ⊆ (ν.path i).image π, ν.w i
      ≤ ∑ i with S ⊆ (ν.path i).image π, ∑ p ∈ S.pi fib with T p ⊆ ν.path i, ν.w i := by
        refine Finset.sum_le_sum fun i hi => ?_
        obtain ⟨p, hp, hpi⟩ := hex i (Finset.mem_filter.1 hi).2
        exact Finset.single_le_sum (f := fun _ => ν.w i) (fun _ _ => ν.w_nonneg i)
          (Finset.mem_filter.2 ⟨hp, hpi⟩)
    _ ≤ ∑ i, ∑ p ∈ S.pi fib with T p ⊆ ν.path i, ν.w i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ =>
          Finset.sum_nonneg fun _ _ => ν.w_nonneg i
    _ = ∑ p ∈ S.pi fib, ∑ i with T p ⊆ ν.path i, ν.w i := by
        simp only [Finset.sum_filter]
        exact Finset.sum_comm
    _ ≤ ∑ p ∈ S.pi fib, ∏ x ∈ S.attach, ν.rate (p x.val x.property) :=
        Finset.sum_le_sum fun p hp => (ν.sum_superset_le (T p)).trans_eq (hT p hp)
    _ = ∏ l' ∈ S, ∑ l with π l = l', ν.rate l :=
        (Finset.prod_sum S fib fun _ l => ν.rate l).symm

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
