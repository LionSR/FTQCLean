/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.NeutralAtoms.PulseCircuit
import FTQCLean.Semantics.ParityLaw
import FTQCLean.Semantics.XStabilizerState

/-!
# Checked detectors of circuits of pulses, controlled-`Z` gates and measurements

A detector of a circuit is a set of measurements whose total parity is the same in every run without
errors. For a circuit that starts in `|0 … 0⟩` the computation of `PulseCircuit.lean` decides this
for all detectors at once, and it gives the parities without errors. This file proves that a
successful check has the expected meaning for the probabilities of the outcomes, given by the Born
rule.

Source: `2103.02202`, Section 2, for detectors and logical observables.

## Main definitions

* `PulseOp.detectorData`: the detectors and the observable given by lists of measurements.
* `PulseOp.check`: the check.
* `PulseOp.zeroState`: the stabilizers of `|0 … 0⟩`.

## Main results

* `PulseOp.isStateDeterministic_of_check`: **a successful check proves that all detectors and the
  observable are deterministic**.
* `PulseOp.cleanDetObsProb_of_check`: **without errors the detectors and the observable have the
  computed values with probability one**.
* `PulseOp.noisyDetObsProb_of_check`: the distribution of the outcomes with errors.
* `PulseOp.single_mem_zeroState`: the input state is `|0 … 0⟩`.
-/

open Matrix FlatCircuit Finset FTQCLean.Cert

namespace PulseOp

/-! ### Detectors and observables -/

section Detectors

variable (n : ℕ) [NeZero n] (L : List PulseOp) (dets : List (List ℕ)) (obs : List ℕ)

/-- The detectors `dets` and the logical observable `obs` of the circuit `L`. Each of them is given
by the list of its measurements. The measurements are numbered from `0` in the order of the
circuit. -/
def detectorData : DetectorData (toCircuit n L) (Fin dets.length) Unit where
  det := Matrix.of fun d => rowVec (toCircuit n L) 0 (dets.get d)
  obs := Matrix.of fun _ => rowVec (toCircuit n L) 0 obs

/-- The operators of all detectors and of the observable at the start of the circuit. The observable
is the last one. -/
def startRows : PackedRows :=
  pullBack n (dets.length + 1) (packFrom (dets.length + 1) 0 (dets ++ [obs])) 0 L

/-- The check of all detectors and of the observable of a circuit that starts in `|0 … 0⟩`: all of
them are deterministic, and the bits of `v` are their values without errors. -/
def check (v : ℕ) : Bool :=
  (startRows n L dets obs).ok && (Nat.beq (startRows n L dets obs).xs 0 &&
    Nat.beq (startRows n L dets obs).sign v)

theorem measHermitian_toCircuit : ∀ L : List PulseOp, MeasHermitian (toCircuit n L)
  | [] => trivial
  | sqrtY _ :: L => measHermitian_toCircuit L
  | sqrtYDag _ :: L => measHermitian_toCircuit L
  | y _ :: L => measHermitian_toCircuit L
  | cz a b :: L => by
    rw [toCircuit]
    split_ifs
    · exact measHermitian_toCircuit L
    · exact measHermitian_toCircuit L
  | meas _ :: L => ⟨Pauli.isHermitian_Z _, measHermitian_toCircuit L⟩

variable {n L dets obs}

theorem bitAt_packFrom_zero {rows : List (List ℕ)} {k : ℕ} (hk : k < rows.length) (m : ℕ) :
    F2.ofNatBit (packFrom rows.length 0 rows) (rows.length * m + k) =
      if m ∈ rows.getD k [] then 1 else 0 := by
  rw [F2.ofNatBit, testBit_packFrom hk rows 0 (by simp) (Nat.zero_le _)]
  simp

/-- Every detector and the observable of a checked circuit commute with all measurements. Up to the
computed sign, the product of the measured operators at the start is a product of `Z` operators. -/
theorem isPulledBack_of_check {v : ℕ} (h : check n L dets obs v = true) {k : ℕ}
    (hk : k < dets.length + 1) :
    ∃ z : Fin n → F2, IsPulledBack (toCircuit n L) 0 ((dets ++ [obs]).getD k [])
      (Pauli.signed (F2.ofNatBit v k) (Pauli.ofZ z)) := by
  simp only [check, Bool.and_eq_true] at h
  obtain ⟨h1, h2, h3⟩ := h
  replace h2 := Nat.eq_of_beq_eq_true h2
  replace h3 := Nat.eq_of_beq_eq_true h3
  have hlen : (dets ++ [obs]).length = dets.length + 1 := by simp
  have hR := bitAt_packFrom_zero (rows := dets ++ [obs]) (hlen ▸ hk)
  rw [hlen] at hR
  have h4 := pullBack_sound (n := n) hk hR L 0 h1
  refine ⟨fun q => F2.ofNatBit (startRows n L dets obs).zs ((dets.length + 1) * q.val + k), ?_⟩
  convert h4 using 1
  change _ = (startRows n L dets obs).pauli n (dets.length + 1) k
  ext i
  · simp [PackedRows.pauli, Pauli.signed, h2]
  · rfl
  · simp [PackedRows.pauli, Pauli.signed, h3]

/-- **Without errors the detectors and observables have fixed values** if the products of their
measured operators at the start of the circuit are stabilizers of the input state with these
signs. -/
theorem cleanDetObsProb_eq_ite_of_signed_mem {Q D O : Type} [Fintype Q] [DecidableEq Q]
    [Fintype D] [Fintype O] [DecidableEq D] [DecidableEq O] (c : FlatCircuit Q)
    (hc : MeasHermitian c) (δ : DetectorData c D O) (S : StabCode Q) {d₀ : D → F2} {o₀ : O → F2}
    (hD : ∀ d, IsCommutingCheck c (δ.det.row d) ∧
      Pauli.signed (d₀ d) (backPropPauli c (δ.det.row d)) ∈ S)
    (hO : ∀ o, IsCommutingCheck c (δ.obs.row o) ∧
      Pauli.signed (o₀ o) (backPropPauli c (δ.obs.row o)) ∈ S)
    {ψ : (Q → F2) → ℂ} (hψ : ψ ∈ S.codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
    (x : (D → F2) × (O → F2)) :
    cleanDetObsProb c δ (Matrix.vecMulVec ψ (star ψ)) x = if x = (d₀, o₀) then 1 else 0 := by
  have hmem : ∀ {w : Fin (FlatCircuit.numMeas c) → F2} {b : F2},
      Pauli.signed b (backPropPauli c w) ∈ S → DeterministicCheck c S w := by
    intro w b h
    rw [DeterministicCheck, ← toSymp_backPropPauli, ← Pauli.toSymp_signed b]
    exact StabCode.toSymp_mem_hat h
  obtain ⟨d₁, o₁, h⟩ := cleanDetObsProb_deterministic_of_isStateDeterministic c hc δ S
    ⟨fun d => hmem (hD d).2, fun o => hmem (hO o).2⟩ (fun d => (hD d).1) fun o => (hO o).1
  have hvanish : ∀ {w : Fin (FlatCircuit.numMeas c) → F2} {b : F2}, IsCommutingCheck c w →
      Pauli.signed b (backPropPauli c w) ∈ S → ∀ r, w ⬝ᵥ r ≠ b → branchOp c r *ᵥ ψ = 0 := by
    intro w b hw hmem r hr
    have hfix : Pauli.toMatrix (Pauli.signed b (backPropPauli c w)) *ᵥ ψ = ψ := hψ _ hmem
    have h1 := congrArg (· *ᵥ ψ) (branchOp_mul_toMatrix_backPropPauli c hc hw r)
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · rw [Pauli.signed_zero] at hfix
      have h2 : (w ⬝ᵥ r).val = 1 := by
        rw [(F2.eq_zero_or_eq_one _).resolve_left hr]; rfl
      simp only [← Matrix.mulVec_mulVec, hfix, h2, pow_one, neg_smul, one_smul,
        Matrix.neg_mulVec] at h1
      exact funext fun s => CharZero.eq_neg_self_iff.1 (congrFun h1 s)
    · rw [Pauli.signed_one, Pauli.toMatrix_neg, Matrix.neg_mulVec, neg_eq_iff_eq_neg] at hfix
      have h2 : (w ⬝ᵥ r).val = 0 := by
        rw [(F2.eq_zero_or_eq_one _).resolve_right hr]; rfl
      simp only [← Matrix.mulVec_mulVec, hfix, h2, pow_zero, one_smul, Matrix.mulVec_neg] at h1
      exact funext fun s => CharZero.eq_neg_self_iff.1 (congrFun h1.symm s)
  have hex : ∃ p : (toQICCircuit c).Index, cleanDetObsReadout c δ p = (d₁, o₁) ∧
      branchOp c (readout c p) *ᵥ ψ ≠ 0 := by
    by_contra hno
    push Not at hno
    have h1 := (h hψ hnorm (d₁, o₁)).trans (ite_eq_left rfl)
    refine one_ne_zero (h1.symm.trans ?_)
    rw [cleanDetObsProb, QuantumCircuit.Circuit.outcomeProb]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [QuantumCircuit.Circuit.prob, toQICCircuit_kraus_eq_branchOp c p, Matrix.mul_vecMulVec,
      hno p (Finset.mem_filter.1 hp).2]
    simp [Matrix.vecMulVec_eq (Fin 1)]
  obtain ⟨p, hp, hne⟩ := hex
  have hd : d₁ = d₀ := funext fun d => by
    by_contra hd
    refine hne (hvanish (hD d).1 (hD d).2 _ fun h0 => hd ?_)
    exact (congrFun (congrArg Prod.fst hp) d).symm.trans h0
  have ho : o₁ = o₀ := funext fun o => by
    by_contra ho
    refine hne (hvanish (hO o).1 (hO o).2 _ fun h0 => ho ?_)
    exact (congrFun (congrArg Prod.snd hp) o).symm.trans h0
  rw [h hψ hnorm x, hd, ho]

variable (n) in
/-- The stabilizers of the state `|0 … 0⟩`: all products of `Z` operators. -/
def zeroState : StabCode (Fin n) := xStateCode ⊥

omit [NeZero n] in
theorem ofZ_mem_zeroState (z : Fin n → F2) : Pauli.ofZ z ∈ zeroState n :=
  CSSCode.ofZ_mem_toStabCode_iff.2 (LinearCode.mem_dual.2 fun x hx => by
    rw [Submodule.mem_bot] at hx
    rw [hx, zero_dotProduct])

omit [NeZero n] in
theorem signed_signed_ofZ_mem (b : F2) (z : Fin n → F2) :
    Pauli.signed b (Pauli.signed b (Pauli.ofZ z)) ∈ zeroState n := by
  have h : Pauli.signed b (Pauli.signed b (Pauli.ofZ z)) = Pauli.ofZ z := by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;> simp
  rw [h]
  exact ofZ_mem_zeroState z

/-- The detectors and the observable of a checked circuit, with their signs. -/
theorem signed_mem_of_check {v : ℕ} (h : check n L dets obs v = true) :
    (∀ d : Fin dets.length, IsCommutingCheck (toCircuit n L)
        ((detectorData n L dets obs).det.row d) ∧ Pauli.signed (F2.ofNatBit v d)
          (backPropPauli (toCircuit n L) ((detectorData n L dets obs).det.row d)) ∈
            zeroState n) ∧
      ∀ u : Unit, IsCommutingCheck (toCircuit n L) ((detectorData n L dets obs).obs.row u) ∧
        Pauli.signed (F2.ofNatBit v dets.length) (backPropPauli (toCircuit n L)
          ((detectorData n L dets obs).obs.row u)) ∈ zeroState n := by
  constructor
  · intro d
    obtain ⟨z, h1, h2⟩ := isPulledBack_of_check h (d.isLt.trans (Nat.lt_succ_self _))
    rw [List.getD_append _ _ _ _ d.isLt, List.getD_eq_getElem _ _ d.isLt] at h1 h2
    refine ⟨h1, ?_⟩
    have h3 := signed_signed_ofZ_mem (F2.ofNatBit v d) z
    rwa [← h2] at h3
  · intro u
    obtain ⟨z, h1, h2⟩ := isPulledBack_of_check h (Nat.lt_succ_self _)
    have h4 : (dets ++ [obs]).getD dets.length [] = obs := by simp
    rw [h4] at h1 h2
    refine ⟨h1, ?_⟩
    have h3 := signed_signed_ofZ_mem (F2.ofNatBit v dets.length) z
    rwa [← h2] at h3

/-- **A successful check proves that all detectors and the observable are deterministic** on the
input state `|0 … 0⟩`. -/
theorem isStateDeterministic_of_check {v : ℕ} (h : check n L dets obs v = true) :
    (detectorData n L dets obs).IsStateDeterministic (zeroState n) := by
  have hmem : ∀ {w : Fin (FlatCircuit.numMeas (toCircuit n L)) → F2} {b : F2},
      Pauli.signed b (backPropPauli (toCircuit n L) w) ∈ zeroState n →
        DeterministicCheck (toCircuit n L) (zeroState n) w := by
    intro w b h
    rw [DeterministicCheck, ← toSymp_backPropPauli, ← Pauli.toSymp_signed b]
    exact StabCode.toSymp_mem_hat h
  exact ⟨fun d => hmem ((signed_mem_of_check h).1 d).2,
    fun u => hmem ((signed_mem_of_check h).2 u).2⟩

variable (dets) in
/-- The values of the detectors that are the first bits of `v`. -/
def detValues (v : ℕ) : Fin dets.length → F2 := fun d => F2.ofNatBit v d

variable (dets) in
/-- The value of the observable that is the last bit of `v`. -/
def obsValue (v : ℕ) : Unit → F2 := fun _ => F2.ofNatBit v dets.length

/-- **The values of the detectors and of the observable without errors.** If the circuit starts in
the state `|0 … 0⟩`, then with probability one the detector `d` has the value of the bit `d` of `v`,
and the observable has the value of the last bit. The probabilities are those of the Born rule. -/
theorem cleanDetObsProb_of_check {v : ℕ} (h : check n L dets obs v = true)
    {ψ : (Fin n → F2) → ℂ} (hψ : ψ ∈ (zeroState n).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1)
    (x : (Fin dets.length → F2) × (Unit → F2)) :
    cleanDetObsProb (toCircuit n L) (detectorData n L dets obs) (Matrix.vecMulVec ψ (star ψ)) x =
      if x = (detValues dets v, obsValue dets v) then 1 else 0 :=
  cleanDetObsProb_eq_ite_of_signed_mem _ (measHermitian_toCircuit n L) _ (zeroState n)
    (signed_mem_of_check h).1 (signed_mem_of_check h).2 hψ hnorm x

/-- **The distribution of the detectors and of the observable with errors.** For every model of
faults the outcomes are the values `v` without errors, changed by the columns of the detector error
model for the faults that happen. -/
theorem noisyDetObsProb_of_check {v : ℕ} (h : check n L dets obs v = true)
    (Λ : FaultModel (toCircuit n L)) (ν : (Λ.Mech → F2) → ℝ) {ψ : (Fin n → F2) → ℂ}
    (hψ : ψ ∈ (zeroState n).codeSpace) (hnorm : star ψ ⬝ᵥ ψ = 1) (d : Fin dets.length → F2)
    (o : Unit → F2) :
    noisyDetObsProb (toCircuit n L) (detectorData n L dets obs) Λ ν
        (Matrix.vecMulVec ψ (star ψ)) (d, o) =
      ∑ f ∈ Finset.univ.filter (fun f =>
        (detValues dets v + (dem _ (detectorData n L dets obs) Λ).H *ᵥ f,
          obsValue dets v + (dem _ (detectorData n L dets obs) Λ).L *ᵥ f) = (d, o)), ν f :=
  dem_sound_law _ _ Λ ν _ _ _ (cleanDetObsProb_of_check h hψ hnorm) d o

omit [NeZero n] in
/-- The state `|0 … 0⟩` is a normalized state with the stabilizers `zeroState`. -/
theorem single_mem_zeroState :
    (Pi.single 0 1 : (Fin n → F2) → ℂ) ∈ (zeroState n).codeSpace ∧
      star (Pi.single 0 1 : (Fin n → F2) → ℂ) ⬝ᵥ Pi.single 0 1 = 1 := by
  refine ⟨fun P hP => ?_, by simp⟩
  obtain ⟨hx, -, hp⟩ := CSSCode.mem_toStabCode.1 hP
  have hP : P = Pauli.ofZ P.z := by
    ext i
    · exact congrFun ((Submodule.mem_bot F2).1 hx) i
    · rfl
    · exact hp
  rw [hP, Pauli.toMatrix_ofZ_mulVec]
  funext s
  by_cases hs : s = 0
  · subst hs
    simp
  · simp [hs]

end Detectors

end PulseOp
