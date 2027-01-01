/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.BornControl

/-!
# The two-bit model of CSS circuits is the Born rule

The semantics of the CSS circuits of `FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit` is a two-bit
sampling model, taken there as a definition. This file proves that it is quantum mechanics: for
every circuit and every Pauli fault pattern, the outcome distribution of the sampling model is the
Born-rule outcome distribution of the corresponding quantum circuit, acting on the register
`Q → F2` with the library's matrices.

## The quantum circuit

A location with basis `β`, fault `f` and outcome bit `m` acts by the Kraus operator
(`CSSTower.kraus`) `P_f K_β(m)`, where `P_f = X^a Z^b` is its Pauli fault (`Pauli.toMatrix`) and

* preparation of `|0⟩` on `q`: `K(m) = X_q^m Π^Z_q(m)` (measure `Z_q`, then flip to `0`),
  preparation of `|+⟩`: `K(m) = Z_q^m Π^X_q(m)`; the outcome `m` is not recorded;
* `CNOT`: `K(0) = CNOT` (`Clifford.cnot`), `K(1) = 0`; wait: `K(0) = 1`, `K(1) = 0`;
* `Z` (`X`) measurement: `K(m) = Π^Z_q(m)` (`Π^X_q(m)`), the projections `Pauli.measProj` of
  Gottesman's eq. (6.61); the recorded bit is `m` plus the record flip of the fault.

A branch is an outcome bit `m l` for every location; its Kraus operator is the product along the
program (`CSSTower.kprod`), its probability on `|0…0⟩` is `‖K_m |0…0⟩‖²`
(`CSSTower.Circuit.branchProb`), and the Born-rule outcome distribution
(`CSSTower.Circuit.bornLaw`) is the law of the readout of the recorded bits of the branch. The
Kraus operators of every location form an instrument (`CSSTower.sum_kraus_conjTranspose_mul`:
`∑_m K(m)ᴴ K(m) = 1`), and `bornLaw` is a probability distribution
(`CSSTower.Circuit.isProbDist_bornLaw`).

## The theorem

The sampling model starts every qubit at the phase-space point `(x, z) = (0, 0)`, which is the
phase-point operator `A(0, 0)` (`FTQCLean.FT.Tower.CSS.Circuits.PhasePoint`), not the state `|0⟩`;
the state `|0…0⟩` is the average of `A(0, z₀)` over the initial `Z` frames `z₀`. The exact statement
is therefore:

* `CSSTower.Circuit.bornLaw_eq_avg`: **the Born-rule outcome distribution of the quantum circuit
  with Pauli faults `F`, on `|0…0⟩`, is the average over the initial `Z` frames `z₀` of the
  outcome distributions of the sampling model started at `(0, z₀)`**. It is proved by tracking,
  location by location, the identity of operators
  `2^k ∑_m g(rec m) K_m ρ₀ K_mᴴ = ∑_ω g(rec ω) A(x(ω), z(ω))` (`CSSTower.inv_prog`), every
  location acting on phase-point operators as the two-bit model acts on points. The identity is
  the case without classical control of `AGP.inv_progA` (`FTQCLean.FT.Tower.AGP.BornControl`); the
  local identities are in `FTQCLean.FT.Tower.CSS.Circuits.BornLocal`.
* `CSSTower.Circuit.bornLaw_eq_lawOf`: when every `CNOT` and every measurement acts on qubits
  prepared before (`CSSTower.PrepFirst`), the initial frame is erased before it is seen, and the
  sampling semantics `lawOf (C.outcome F)` is exactly the Born rule. In particular the ideal
  outcome distribution of such a circuit (`CSSTower.Circuit.bornLaw_zero`) is the Born rule of
  the ideal quantum circuit.

## Main statements

* `CSSTower.li`: the local identity — a location, summed over its outcome, acts on phase-point
  operators as the two-bit model acts on points, averaged over the fresh bit.
* `CSSTower.inv_prog`: the operator identity along a program.
* `CSSTower.sum_kraus_conjTranspose_mul`: the Kraus operators of a location form an instrument.
* `CSSTower.Circuit.bornLaw_eq_avg`, `CSSTower.Circuit.isProbDist_bornLaw`.
* `CSSTower.run_r_eq_zero_of_prepFirst`, `CSSTower.Circuit.bornLaw_eq_lawOf`,
  `CSSTower.Circuit.bornLaw_zero`.

## Restrictions

* The circuit class of `FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit` (CSS: no Hadamard, no phase
  gate), with Pauli faults fixed in advance (not depending on the outcomes).
* The initial state is `|0…0⟩`; the identification with the sampling semantics needs
  `CSSTower.PrepFirst` (a qubit measured or acted on by a `CNOT` before its first preparation
  would be seen by the sampling model in the non-physical state `A(0, 0)`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 2.3 (the Born rule, Kraus operators), 6.2 (eq. (6.61)), 10.1 (the model
of locations), 12.3 (CSS circuits).
-/

open Matrix Finset

namespace CSSTower

section Global

variable {Q L : Type} [DecidableEq Q] [DecidableEq L] (β : L → Bool) (F : L → Fault)
  [Fintype Q] [Fintype L]

omit [Fintype L] in
theorem kprod_eq_akprod (P : List (L × Op Q)) (m : L → Bool) :
    kprod β F P m = AGP.akprod β F AGP.ctlM 0 m (AGP.locs P) := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P x ih =>
    rw [kprod_snoc β F P x m,
      AGP.locs_snoc, AGP.akprod_snoc, ih]
    rfl

omit [Fintype Q] [Fintype L] in
theorem prun_eq_prunA (P : List (L × Op Q)) (ω : L → Bool) (z₀ : Q → Bool) :
    prun β F P ω z₀ = AGP.prunA β F (AGP.locs P) ω z₀ := by
  induction P using List.reverseRecOn with
  | nil => rfl
  | append_singleton P x ih =>
    rw [prun_snoc β F P x ω z₀, AGP.locs_snoc,
      AGP.prunA_snoc, ← ih]
    rfl

omit [Fintype Q] [Fintype L] in
theorem prec_eq_precA (P : List (L × Op Q)) (ω : L → Bool) (z₀ : Q → Bool) :
    prec β F P ω z₀ = AGP.precA β F (AGP.locs P) ω z₀ := by
  funext l
  simp only [prec, AGP.precA, prun_eq_prunA]


/-- **The invariant of the run** (the heart of the identification of the two-bit model with the
Born rule). For every program `P` with distinct labels and every weight `g` of the records,
`2^|P| ∑_m g(rec m) K_m A(0, z₀) K_mᴴ = ∑_ω g(rec ω) A(x(ω), z(ω))`: the Kraus evolution of the
phase-point operator of the initial point, summed over the branches, is the mixture of the
phase-point operators of the points of the two-bit run, over the tapes. -/
theorem inv_prog (z₀ : Q → Bool) (P : List (L × Op Q)) (hP : (P.map Prod.fst).Nodup)
    (g : (L → Bool) → ℂ) :
    (2 : ℂ) ^ P.length • ∑ m, g (qrec β F P m) •
        (kprod β F P m * ppoB 0 z₀ * (kprod β F P m)ᴴ) =
      ∑ ω, g (prec β F P ω z₀) • ppS (prun β F P ω z₀) := by
  have h := AGP.inv_progA β F z₀ (AGP.locs P) (by rwa [AGP.labels_locs]) g
  simp only [AGP.labels_locs, List.length_map, AGP.arec, AGP.opsOf_locs, ← kprod_eq_akprod,
    ← prec_eq_precA, ← prun_eq_prunA] at h
  exact h

end Global

/-! ### Circuits: the Born rule -/

section PrepFirst

variable {Q L : Type}

/-- **Every `CNOT` and every measurement acts on prepared qubits**: `PrepFirst S P` says that in
the program `P`, run after the qubits of `S` are prepared, every `CNOT` and every measurement
acts on qubits that are in `S` or were prepared earlier in `P` (waits are unrestricted). -/
def PrepFirst (S : Set Q) : List (L × Op Q) → Prop
  | [] => True
  | x :: P =>
    match x.2 with
    | .prep q => PrepFirst (insert q S) P
    | .cnot a b _ => a ∈ S ∧ b ∈ S ∧ PrepFirst S P
    | .meas q => q ∈ S ∧ PrepFirst S P
    | .wait _ => PrepFirst S P

/-- `PrepFirst` is monotone in the set of qubits that already hold a state. -/
theorem PrepFirst.mono {S S' : Set Q} (h : S ⊆ S') {P : List (L × Op Q)} (hP : PrepFirst S P) :
    PrepFirst S' P := by
  induction P generalizing S S' with
  | nil => trivial
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q => exact ih (Set.insert_subset_insert h) hP
    | cnot a b _ => exact ⟨h hP.1, h hP.2.1, ih h hP.2.2⟩
    | meas q => exact ⟨h hP.1, ih h hP.2⟩
    | wait q => exact ih h hP

/-- The qubits prepared by a program. -/
def prepSet (A : List (L × Op Q)) : Set Q :=
  {q | ∃ l, (l, Op.prep q) ∈ A}

theorem mem_prepSet_cons {A : List (L × Op Q)} {x : L × Op Q} {q : Q}
    (h : q ∈ prepSet (x :: A)) : x.2 = .prep q ∨ q ∈ prepSet A := by
  obtain ⟨l', hl'⟩ := h
  rcases List.mem_cons.mp hl' with he | he
  · exact Or.inl (by rw [← he])
  · exact Or.inr ⟨l', he⟩

theorem PrepFirst.append {S : Set Q} {A B : List (L × Op Q)} (hA : PrepFirst S A)
    (hB : PrepFirst (S ∪ prepSet A) B) : PrepFirst S (A ++ B) := by
  induction A generalizing S with
  | nil => exact hB.mono (by simp [prepSet])
  | cons x A ih =>
    obtain ⟨l, op⟩ := x
    cases op with
    | prep q =>
      refine ih hA (hB.mono fun r hr => ?_)
      rcases hr with hr | hr
      · exact Or.inl (Set.mem_insert_of_mem _ hr)
      · rcases mem_prepSet_cons hr with he | he
        · cases he
          exact Or.inl (Set.mem_insert _ _)
        · exact Or.inr he
    | cnot a b h =>
      refine ⟨hA.1, hA.2.1, ih hA.2.2 (hB.mono fun r hr => ?_)⟩
      rcases hr with hr | hr
      · exact Or.inl hr
      · rcases mem_prepSet_cons hr with he | he
        · cases he
        · exact Or.inr he
    | meas q =>
      refine ⟨hA.1, ih hA.2 (hB.mono fun r hr => ?_)⟩
      rcases hr with hr | hr
      · exact Or.inl hr
      · rcases mem_prepSet_cons hr with he | he
        · cases he
        · exact Or.inr he
    | wait q =>
      refine ih hA (hB.mono fun r hr => ?_)
      rcases hr with hr | hr
      · exact Or.inl hr
      · rcases mem_prepSet_cons hr with he | he
        · cases he
        · exact Or.inr he

variable [DecidableEq Q] [DecidableEq L]

/-- **An initial frame on unprepared qubits is never seen**: without faults and tape, a run of a
`PrepFirst` program from a state vanishing on the prepared qubits writes no record. -/
theorem run_r_eq_zero_of_prepFirst (β : L → Bool) {S : Set Q} {P : List (L × Op Q)}
    (hP : PrepFirst S P) (s : PSt Q L) (hr : s.r = 0) (hv : ∀ q ∈ S, s.v q = false) :
    (run β P 0 0 s).r = 0 := by
  induction P generalizing S s with
  | nil => exact hr
  | cons x P ih =>
    obtain ⟨l, op⟩ := x
    rw [run_cons]
    cases op with
    | prep q =>
      refine ih hP _ hr fun q' hq' => ?_
      simp only [step, Pi.zero_apply]
      by_cases h : q' = q
      · subst h
        rw [Function.update_self]
        cases β l <;> rfl
      · rw [Function.update_of_ne h]
        exact hv q' (Set.mem_of_mem_insert_of_ne hq' h)
    | cnot a c h =>
      obtain ⟨ha, hc, hP⟩ := hP
      refine ih hP _ ?_ fun q' hq' => ?_
      · simp only [step, Pi.zero_apply]
        split_ifs <;> exact hr
      · have ha' := hv a ha
        have hc' := hv c hc
        simp only [step, Pi.zero_apply]
        split_ifs <;> simp only [Function.update_apply] <;> split_ifs <;>
          simp_all
    | meas q =>
      obtain ⟨hq, hP⟩ := hP
      have hq' := hv q hq
      refine ih hP _ ?_ fun q' hq'' => ?_
      · simp only [step, Pi.zero_apply]
        split_ifs
        · exact hr
        · rw [hr, hq']
          funext l'
          simp only [Function.update_apply]
          split_ifs <;> rfl
      · simp only [step, Pi.zero_apply]
        split_ifs <;> simp only [Function.update_apply] <;> split_ifs <;> simp_all
    | wait q =>
      refine ih hP _ hr fun q' hq' => ?_
      simp only [step, Pi.zero_apply, Function.update_apply]
      split_ifs with h
      · subst h
        rw [hv q' hq']
        rfl
      · exact hv q' hq'

/-- Under `PrepFirst`, the record of the two-bit run does not depend on the initial `Z` frame. -/
theorem prec_eq_of_prepFirst (β : L → Bool) (F : L → Fault) {P : List (L × Op Q)}
    (hP : PrepFirst ∅ P) (ω : L → Bool) (z₀ : Q → Bool) :
    prec β F P ω z₀ = prec β F P ω 0 := by
  have h : run (fun l => !β l) P (fun l => (F l).2) ω ⟨z₀, 0⟩ =
      run (fun l => !β l) P (fun l => (F l).2) ω 0 + run (fun l => !β l) P 0 0 ⟨z₀, 0⟩ := by
    rw [← run_add]
    congr 1 <;> ext <;> simp
  have h0 := run_r_eq_zero_of_prepFirst (fun l => !β l) hP ⟨z₀, 0⟩ rfl (by simp)
  funext l
  simp only [prec, prun, h, PSt.add_r, h0, add_zero]
  rfl

end PrepFirst

namespace Circuit

variable {Out : Type} (C : Circuit Out)

/-- **The Kraus operator of the branch `m`** of the quantum circuit `C` with the Pauli faults
`F`: the product of the Kraus operators of the locations along the program. -/
noncomputable def krausOf (F : C.L → Fault) (m : C.L → Bool) : Matrix (C.Q → F2) (C.Q → F2) ℂ :=
  kprod C.basis F C.prog m

/-- The record of the branch `m`: the outcome of every measurement plus its record flip. -/
def qrecord (F : C.L → Fault) (m : C.L → Bool) : C.L → Bool :=
  qrec C.basis F C.prog m

/-- **The Born probability of the branch `m`** on the initial state `|0…0⟩`: the squared norm of
`K_m |0…0⟩`. -/
noncomputable def branchProb (F : C.L → Fault) (m : C.L → Bool) : ℝ :=
  ∑ u, Complex.normSq (C.krausOf F m u 0)

/-- **The Born-rule outcome distribution** of the quantum circuit `C` with the Pauli faults `F`,
started in `|0…0⟩`: the probability of the outcome `x` is the total Born probability of the
branches whose record is read out as `x`. -/
noncomputable def bornLaw [DecidableEq Out] (F : C.L → Fault) (x : Out) : ℝ :=
  ∑ m with C.readout (C.qrecord F m) = x, C.branchProb F m

/-- The record of the two-bit run started at the point `(0, z₀)`. -/
def recordFrom (z₀ : C.Q → Bool) (F : C.L → Fault) (ω : C.L → Bool) : C.L → Bool :=
  prec C.basis F C.prog ω z₀

theorem record_eq_recordFrom (F : C.L → Fault) (ω : C.L → Bool) :
    C.record F ω = C.recordFrom 0 F ω := rfl

theorem length_prog : C.prog.length = Fintype.card C.L := by
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup C.nodup]
  congr 1
  exact Finset.eq_univ_of_forall fun l => List.mem_toFinset.mpr (C.complete l)

theorem trace_conj_single (K : Matrix (C.Q → F2) (C.Q → F2) ℂ) :
    (K * Matrix.single 0 0 1 * Kᴴ).trace = ((∑ u, Complex.normSq (K u 0) : ℝ) : ℂ) := by
  rw [Matrix.trace, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Matrix.diag_apply, Matrix.mul_apply, Finset.sum_eq_single 0]
  · rw [Matrix.mul_apply, Finset.sum_eq_single 0]
    · rw [Matrix.single_apply_same, mul_one, conjTranspose_apply, Complex.star_def,
        Complex.mul_conj]
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro b _ hb
    rw [Matrix.mul_apply, Finset.sum_eq_zero fun a _ => by simp [Ne.symm hb],
      zero_mul]
  · simp

/-- **The Born rule is the two-bit model with a random initial `Z` frame**: for every weight `g`
of the records, the Born-weighted sum over the branches of `C` (on `|0…0⟩`) is the average, over
the initial frames `z₀` and the tapes `ω`, of the weight of the record of the two-bit run. -/
theorem sum_branchProb (F : C.L → Fault) (g : (C.L → Bool) → ℂ) :
    ∑ m, g (C.qrecord F m) * (C.branchProb F m : ℂ) =
      ((2 : ℂ) ^ Fintype.card C.Q)⁻¹ * ∑ z₀ : C.Q → Bool,
        ((2 : ℂ) ^ Fintype.card C.L)⁻¹ * ∑ ω, g (C.recordFrom z₀ F ω) := by
  have hz : ∀ z₀ : C.Q → Bool, (2 : ℂ) ^ Fintype.card C.L * ∑ m, g (C.qrecord F m) *
      (C.krausOf F m * ppoB 0 z₀ * (C.krausOf F m)ᴴ).trace = ∑ ω, g (C.recordFrom z₀ F ω) := by
    intro z₀
    have h := congrArg Matrix.trace (inv_prog C.basis F z₀ C.prog C.nodup g)
    rw [Matrix.trace_smul, Matrix.trace_sum, Matrix.trace_sum, C.length_prog] at h
    simp only [Matrix.trace_smul, trace_ppo, smul_eq_mul, mul_one] at h
    exact h
  have h0 : (Matrix.single 0 0 1 : Matrix (C.Q → F2) (C.Q → F2) ℂ) =
      ((2 : ℂ) ^ Fintype.card C.Q)⁻¹ • ∑ z₀ : C.Q → Bool, ppoB 0 z₀ := by
    rw [sum_ppoB_zero, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_smul]
  have hb : ∀ m, (C.branchProb F m : ℂ) = ((2 : ℂ) ^ Fintype.card C.Q)⁻¹ *
      ∑ z₀ : C.Q → Bool, (C.krausOf F m * ppoB 0 z₀ * (C.krausOf F m)ᴴ).trace := by
    intro m
    rw [branchProb, ← trace_conj_single, h0, conj_smul, Matrix.trace_smul, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul, Matrix.trace_sum]
  simp only [hb, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z₀ _ => ?_
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← hz z₀, ← mul_assoc ((2 : ℂ) ^ Fintype.card C.L)⁻¹,
    inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

variable [DecidableEq Out]

/-- **The Born-rule outcome distribution of a CSS circuit with Pauli faults** (on `|0…0⟩`) **is
the average over the initial `Z` frames of the outcome distributions of the two-bit model.** -/
theorem bornLaw_eq_avg (F : C.L → Fault) (x : Out) :
    C.bornLaw F x = ((2 : ℝ) ^ Fintype.card C.Q)⁻¹ *
      ∑ z₀ : C.Q → Bool, lawOf (fun ω => C.readout (C.recordFrom z₀ F ω)) x := by
  have h := C.sum_branchProb F fun r => if C.readout r = x then 1 else 0
  have hl : ∀ z₀ : C.Q → Bool, ((lawOf (fun ω => C.readout (C.recordFrom z₀ F ω)) x : ℝ) : ℂ) =
      ((2 : ℂ) ^ Fintype.card C.L)⁻¹ *
        ∑ ω, (if C.readout (C.recordFrom z₀ F ω) = x then 1 else 0 : ℂ) := by
    intro z₀
    rw [lawOf, Finset.sum_boole]
    push_cast
    ring
  have hb : ((C.bornLaw F x : ℝ) : ℂ) =
      ∑ m, (if C.readout (C.qrecord F m) = x then 1 else 0 : ℂ) * (C.branchProb F m : ℂ) := by
    rw [bornLaw, Complex.ofReal_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ => ?_
    split_ifs <;> simp
  apply Complex.ofReal_injective
  rw [hb, h]
  push_cast
  simp only [hl]

/-- The Born-rule outcome distribution is a probability distribution. -/
theorem isProbDist_bornLaw [Fintype Out] (F : C.L → Fault) : IsProbDist (C.bornLaw F) where
  nonneg x := by
    rw [bornLaw_eq_avg]
    exact mul_nonneg (inv_nonneg.mpr (pow_nonneg zero_le_two _))
      (Finset.sum_nonneg fun z₀ _ => (isProbDist_lawOf _).nonneg x)
  sum_eq_one := by
    simp only [bornLaw_eq_avg]
    rw [← Finset.mul_sum, Finset.sum_comm]
    simp only [(isProbDist_lawOf _).sum_eq_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul, mul_one]
    push_cast
    exact inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero)

/-- **The two-bit semantics is the Born rule** for every circuit whose `CNOT`s and measurements
act on prepared qubits: with every Pauli fault pattern `F`, the outcome distribution
`lawOf (C.outcome F)` of the sampling model of `FTQCLean.FT.Tower.CSS.Circuits.PauliCircuit` is the
Born-rule outcome distribution of the quantum circuit with the faults `F`, on `|0…0⟩`. -/
theorem bornLaw_eq_lawOf (hC : PrepFirst ∅ C.prog) (F : C.L → Fault) :
    C.bornLaw F = lawOf (C.outcome F) := by
  funext x
  rw [bornLaw_eq_avg]
  have h : ∀ z₀ : C.Q → Bool, lawOf (fun ω => C.readout (C.recordFrom z₀ F ω)) x =
      lawOf (C.outcome F) x := by
    intro z₀
    congr 1
    funext ω
    rw [Circuit.outcome, record_eq_recordFrom, recordFrom, recordFrom,
      prec_eq_of_prepFirst C.basis F hC ω z₀]
  simp only [h, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool,
    nsmul_eq_mul]
  push_cast
  rw [← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ two_ne_zero), one_mul]

/-- **The ideal outcome distribution is the Born rule of the ideal quantum circuit** (for a
circuit whose `CNOT`s and measurements act on prepared qubits). -/
theorem bornLaw_zero [Fintype Out] (hC : PrepFirst ∅ C.prog) : C.bornLaw 0 = (noisy C).ideal := by
  rw [bornLaw_eq_lawOf C hC, noisy_ideal]

end Circuit

end CSSTower
