/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.Dual
import FTQCLean.FT.Postselection.Gap.MagicState

/-!
# Joint measurement of two patches by merge and split: the output laws

The quantum side of `Outcome.lean` and `Dual.lean`, by the Born rule for the noisy circuit. Two
patches of the surface code with distances `k + 1` and `m - k` are merged by `T + 1` rounds of the
printed circuit of Fowler (`1206.0800v2`) and split again. Let `L₁`, `L₂` be the logical operators
of the basis `b` of the two patches, and let every operation fail with probability `p`.

* `tvDist_surgeryLaw_le`: **the outcome and the logical operators of the measured basis.** For every
  state `ψ` of the two patches the joint law of the decoded values of `L₁`, `L₂` after the split and
  of the decoded outcome is within the sum of the three failure probabilities of the ideal law. In
  the ideal law (`idealSurgeryLaw_eq`) the outcome is **always** the product of `L₁` and `L₂`, and
  `L₁`, `L₂` have the joint law that they have in `ψ`.
* `tvDist_preservedLaw_le`: **the logical operator that commutes with the measurement**, the product
  of the logical operators of the other basis, keeps the law that it has in `ψ`.

So merge and split has the four correlations of an ideal measurement of `L₁ L₂`: the outcome equals
`L₁ L₂`, and `L₁`, `L₂` and the product of the conjugate logical operators are preserved.

## What is not proved

* The two statements are about two experiments, which end with a measurement of all data qubits in
  the basis `b` or in the other one. The correlation of the outcome with the preserved operator, and
  logical operators such as `Y ⊗ X`, are not treated.
* The input is a state of the two patches without errors, and after the split the data qubits are
  measured at once. Rounds before the merge and after the split are not part of the circuit.
* In the circuit of the preserved sector the noise of the preparation and of the measurement of a
  seam qubit is that of the other data qubits. The outcomes of the seam qubits are not used there.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {k : ℕ}

/-! ### Measured parities of functions on the vertices -/

theorem potential_add (f g : ℤ × ℤ × ℤ → F2) (n : ℕ) (q : Qubit m T) :
    potential b (f + g) n q = potential b f n q + potential b g n q := by
  unfold potential
  cases link b n q with
  | none => simp
  | some e =>
    induction e with
    | _ u v =>
      simp only [Option.elim_some, endSum_mk, Pi.add_apply]
      ring

theorem potential_zero_fun (n : ℕ) (q : Qubit m T) : potential b 0 n q = 0 := by
  unfold potential
  cases link b n q with
  | none => rfl
  | some e =>
    induction e with
    | _ u v => simp [endSum_mk]

/-- The measured qubits whose parity is flipped by the ends of a line, with the values `f`. -/
noncomputable def regionMask (b : CheckBasis) (m T : ℕ) (f : ℤ × ℤ × ℤ → F2) :
    Fin (circuit b m T).flat.numMeas → F2 :=
  FlatCircuit.parityMask (fun q => potential b f (measStep q) (q.role b)) (circuit b m T).flat

theorem regionMask_add (f g : ℤ × ℤ × ℤ → F2) :
    regionMask b m T (f + g) = regionMask b m T f + regionMask b m T g := by
  funext i
  simp only [regionMask, FlatCircuit.parityMask, Pi.add_apply]
  rw [← add_dotProduct]
  congr 1
  funext q
  exact potential_add f g _ _

theorem regionMask_zero : regionMask b m T 0 = 0 := by
  funext i
  simp only [regionMask, FlatCircuit.parityMask, potential_zero_fun]
  exact zero_dotProduct _

/-- The operator at the start of the circuit that a parity measures. -/
theorem regionMask_spec {f : ℤ × ℤ × ℤ → F2} {a a' : F2} (ha : ∀ t Y, f (t, 0, Y) = a)
    (hb : ∀ t Y, f (t, (m : ℤ) + 1, Y) = a') :
    FlatCircuit.IsCommutingCheck (circuit b m T).flat (regionMask b m T f) ∧
      FlatCircuit.backPropPauli (circuit b m T).flat (regionMask b m T f) =
        startOp b fun q => potential b f 0 q :=
  have h := (isRegion_potential (b := b) (T := T) ha hb).hasRegion_tail (Nat.zero_le _)
  ⟨h.comm, h.backProp⟩

open Classical in
/-- The indicator function of a set of vertices. -/
noncomputable def vertexFun (S : Set (ℤ × ℤ × ℤ)) : ℤ × ℤ × ℤ → F2 := fun v =>
  if v ∈ S then 1 else 0

theorem det_eq_regionMask (d : Det m T) :
    (detectors b m T).det d = regionMask b m T (vertexFun {detPos d}) := by
  change FlatCircuit.parityMask _ _ = _
  simp only [detParity_eq (b := b) d, measStep_role]
  unfold regionMask vertexFun
  congr!

theorem obs_eq_regionMask (j : Fin 3) :
    (surgeryDetectors b m T k).obs j = regionMask b m T (vertexFun (readSet m k j)) := by
  change FlatCircuit.parityMask _ _ = _
  simp only [surgeryParity_eq (b := b) j, measStep_role]
  rfl

/-- The operator at the start of the circuit that is the parity of a set of vertices. -/
noncomputable def startParity (b : CheckBasis) (m T : ℕ) (S : Set (ℤ × ℤ × ℤ)) : Qubit m T → F2 :=
  fun q => potential b (vertexFun S) 0 q

open Classical in
/-- The operator of a detector: the check of the first round, and the ancillas. -/
theorem startParity_det (t : Fin (T + 2)) (i : Fin m) (Y : Fin (m + 1)) :
    startParity b m T {detPos ((t, i, Y) : Det m T)} =
      (if t.val = 0 then checkSupport i Y else 0) +
        ∑ r : Fin (T + 1),
          if t.val = r ∨ t.val = r + 1 then Pi.single (Qubit.za r i Y) 1 else 0 := by
  rw [← potential_zero_eq (b := b)]
  unfold startParity vertexFun
  congr!

/-! ### Operators that fix a state -/

/-- The operator with the support `r` in the basis `b` fixes the state `ψ`. -/
def Fixes (b : CheckBasis) (ψ : (Qubit m T → F2) → ℂ) (r : Qubit m T → F2) : Prop :=
  Pauli.toMatrix (startOp b r) *ᵥ ψ = ψ

section Fixes

variable {ψ : (Qubit m T → F2) → ℂ}

theorem Fixes.zero : Fixes b ψ 0 := by
  unfold Fixes
  rw [startOp_zero, map_one, one_mulVec]

theorem Fixes.add {r r' : Qubit m T → F2} (h : Fixes b ψ r) (h' : Fixes b ψ r') :
    Fixes b ψ (r + r') := by
  unfold Fixes at *
  rw [startOp_add, map_mul, ← mulVec_mulVec, h', h]

theorem Fixes.sum {κ : Type*} (s : Finset κ) {r : κ → Qubit m T → F2}
    (h : ∀ x ∈ s, Fixes b ψ (r x)) : Fixes b ψ (∑ x ∈ s, r x) :=
  sum_induction _ (Fixes b ψ) (fun _ _ => Fixes.add) Fixes.zero h

/-- Two supports that differ by a fixed one act in the same way. -/
theorem Fixes.mulVec_eq {r r' : Qubit m T → F2} (h : Fixes b ψ (r + r')) :
    Pauli.toMatrix (startOp b r) *ᵥ ψ = Pauli.toMatrix (startOp b r') *ᵥ ψ := by
  have h1 : r = r' + (r + r') := by
    funext q
    simp only [Pi.add_apply]
    rw [add_comm (r q), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  unfold Fixes at h
  conv_lhs => rw [h1, startOp_add, map_mul, ← mulVec_mulVec, h]

/-- The ancillas part of a detector. -/
theorem Fixes.ancillas (h : ∀ r i Y, Fixes b ψ (Pi.single (Qubit.za r i Y) 1)) (t : Fin (T + 2))
    (i : Fin m) (Y : Fin (m + 1)) : Fixes b ψ (∑ r : Fin (T + 1),
      if t.val = r ∨ t.val = r + 1 then Pi.single (Qubit.za r i Y) 1 else 0) :=
  Fixes.sum _ fun r _ => by
    split_ifs
    · exact h r i Y
    · exact Fixes.zero

end Fixes

/-! ### The measured sector -/

/-- **An input of the joint measurement for the measured basis `b`**: a unit vector that the checks
of the two patches fix, with the ancillas in `|0⟩`. The logical qubits are in an arbitrary state,
which may be entangled. -/
structure IsSurgeryInput (b : CheckBasis) (m T k : ℕ) (ψ : (Qubit m T → F2) → ℂ) : Prop where
  /-- The state is normalized. -/
  norm : star ψ ⬝ᵥ ψ = 1
  /-- The checks of the basis `b` of the two patches fix the state. -/
  check : ∀ (i : Fin m) Y, i.val ≠ k → Fixes b ψ (checkSupport i Y)
  /-- The ancillas of the checks are in `|0⟩`. -/
  ancilla : ∀ r i Y, Fixes b ψ (Pi.single (Qubit.za r i Y) 1)

variable {ψ : (Qubit m T → F2) → ℂ}

/-- Every detector except the first outcomes of the seam measures an operator that fixes the
input. -/
theorem IsSurgeryInput.fixes_det (h : IsSurgeryInput b m T k ψ) (d : Det m T)
    (hd : ¬ (d.2.1.val = k ∧ d.1.val = 0)) : Fixes b ψ (startParity b m T {detPos d}) := by
  classical
  obtain ⟨t, i, Y⟩ := d
  rw [startParity_det]
  refine Fixes.add ?_ (Fixes.ancillas h.ancilla t i Y)
  split_ifs with ht
  · exact h.check i Y fun hi => hd ⟨hi, ht⟩
  · exact Fixes.zero

theorem vertexFun_det_side (d : Det m T) : (∀ t Y, vertexFun {detPos d} (t, 0, Y) = 0) ∧
    ∀ t Y, vertexFun {detPos d} (t, (m : ℤ) + 1, Y) = 0 := by
  have := d.2.1.isLt
  constructor <;> intro t Y <;> refine ite_eq_right ?_ <;>
    simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq] <;> omega

theorem IsSurgeryInput.cleanDetObsProb_eq_zero (h : IsSurgeryInput b m T k ψ)
    (d : SeamDet m T k → F2) (o : Fin 3 → F2) (hd : d ≠ 0) :
    FlatCircuit.cleanDetObsProb (circuit b m T).flat (surgeryDetectors b m T k)
      (vecMulVec ψ (star ψ)) (d, o) = 0 := by
  refine FlatCircuit.cleanDetObsProb_eq_zero_of_fixed (circuit b m T).measHermitian_flat _
    (fun d => isCommutingCheck_det d.val) (fun d => ?_) d o hd
  have h1 := regionMask_spec (b := b) (T := T) (vertexFun_det_side d.val).1
    (vertexFun_det_side d.val).2
  change Pauli.toMatrix (FlatCircuit.backPropPauli _ ((detectors b m T).det d.val)) *ᵥ ψ = ψ
  rw [det_eq_regionMask, h1.2]
  exact h.fixes_det d.val fun h' => d.property ⟨h'.1, Or.inl h'.2⟩

/-- The ideal joint law of the two logical operators and of the outcome. -/
noncomputable def idealSurgeryLaw (b : CheckBasis) (m T k : ℕ) (ψ : (Qubit m T → F2) → ℂ) :
    (Fin 3 → F2) → ℝ :=
  cleanObsLaw (circuit b m T).flat (surgeryDetectors b m T k) (vecMulVec ψ (star ψ))

theorem IsSurgeryInput.isProbDist (h : IsSurgeryInput b m T k ψ) :
    IsProbDist (idealSurgeryLaw b m T k ψ) :=
  isProbDist_cleanObsLaw _ (circuit b m T).measHermitian_flat _ h.norm

/-- The law of the decoded values of the two logical operators and of the outcome, by the Born rule
for the noisy circuit. -/
noncomputable def surgeryLaw (p : ℝ) (dec : Decoder (surgeryProblem b m T k))
    (ρ : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ) : OptionOutLaw (Fin 3 → F2) :=
  mixedDecodedOutLaw (circuit b m T).flat (surgeryDetectors b m T k) (circuit b m T).faultModel dec
    0 ρ ((circuit b m T).depolWeight (strength p p))

/-- **The measured sector of merge and split** (circuit-level noise). Two patches of distances
`k + 1` and `m - k` are merged for `T + 1` rounds and split, and every operation fails with
probability `p < 1/980`. For every state of the two patches, the joint law of the decoded values of
the two logical operators after the split and of the outcome of the joint measurement is within

* `5 (T + 2) (m + 1) (ρ ^ (k + 1) + ρ ^ (m - k)) / (1 - ρ)`, for the two logical operators, plus
* `5 (m + 1) ρ ^ (T + 1) / (1 - ρ)`, for a time-like failure of the outcome, plus
* `5 (m + 1) ρ ^ min (k + 1) (m - k) / (1 - ρ)`, for a space-like failure of the outcome,

of the ideal law, in total variation, with `ρ = √(980 p)`. -/
theorem tvDist_surgeryLaw_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 980) (hk : k < m)
    {dec : Decoder (surgeryProblem b m T k)} (hdec : IsSurgeryDecoder p dec)
    (hψ : IsSurgeryInput b m T k ψ) :
    tvDist (surgeryLaw p dec (vecMulVec ψ (star ψ))) (liftIdeal (idealSurgeryLaw b m T k ψ)) ≤
      5 * (T + 2) * (m + 1) * (√(p * 980) ^ (k + 1) + √(p * 980) ^ (m - k)) / (1 - √(p * 980)) +
        5 * (m + 1) * √(p * 980) ^ (T + 1) / (1 - √(p * 980)) +
          5 * (m + 1) * √(p * 980) ^ min (k + 1) (m - k) / (1 - √(p * 980)) := by
  classical
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  refine (tvDist_mixedDecodedOutLaw_le _ _ _ dec hψ.cleanDetObsProb_eq_zero hψ.isProbDist
    hw.nonneg hw.sum_eq_one).trans ?_
  have h1 : dec.failProb ((circuit b m T).depolWeight (strength p p)) ≤
      ∑ j : Fin 3, surgeryFail p dec j := by
    rw [hdec.1.failProb_eq, sum_filter_eq_eventProb]
    refine eventProb_le_sum hw.nonneg univ (fun j Φ =>
      ((surgeryProblem b m T k).L *ᵥ (F2.indicator Φ +
        dec.decode ((surgeryProblem b m T k).H *ᵥ F2.indicator Φ))) j ≠ 0) (fun Φ h => ?_)
      fun j _ => le_rfl
    obtain ⟨j, hj⟩ := Function.ne_iff.1 h
    exact ⟨j, mem_univ _, hj⟩
  refine h1.trans ?_
  rw [Fin.sum_univ_three]
  have h2 : surgeryFail p dec 0 ≤ _ := patchFail_le hp hp0 hk hdec 0
  have h3 : surgeryFail p dec 1 ≤ _ := patchFail_le hp hp0 hk hdec 1
  have h4 := outcomeFail_le hp hp0 hk hdec
  have e : 5 * ((T : ℝ) + 2) * (m + 1) * (√(p * 980) ^ (k + 1) + √(p * 980) ^ (m - k)) /
      (1 - √(p * 980)) =
      5 * (T + 2) * (m + 1) * √(p * 980) ^ patchDist m k 0 / (1 - √(p * 980)) +
        5 * (T + 2) * (m + 1) * √(p * 980) ^ patchDist m k 1 / (1 - √(p * 980)) := by
    change _ = 5 * (T + 2) * (m + 1) * √(p * 980) ^ (k + 1) / (1 - √(p * 980)) +
        5 * (T + 2) * (m + 1) * √(p * 980) ^ (m - k) / (1 - √(p * 980))
    ring
  rw [e]
  linarith

/-! ### The ideal law -/

/-- The operator that the observable of the first patch measures at the start. -/
theorem startParity_near : startParity b m T boundaryA = obsParity := by
  have hl := lag_mem b
  funext q
  unfold startParity
  cases q with
  | h X Y =>
    rw [potential_h _ (s := 0) (s' := 0) (by omega) (by omega) (by omega)]
    have : ¬ ((X.val : ℤ) + 1 = 0) := by omega
    simp [vertexFun, boundaryA, obsParity, this]
  | v i Y =>
    rw [potential_v _ (s := 0) (s' := 0) (by omega) (by omega) (by omega)]
    have : ¬ ((i.val : ℤ) + 1 = 0) := by omega
    simp [vertexFun, boundaryA, obsParity, this]
  | za r i Y =>
    rw [potential_za _ (by omega)]
    have : ¬ ((i.val : ℤ) + 1 = 0) := by omega
    simp [vertexFun, boundaryA, obsParity, this]
  | xa r X Y => exact potential_xa_eq_zero _ (by omega) (by omega) (by omega) _ _

/-- The operator that the observable of the second patch measures at the start. -/
theorem startParity_far : startParity b m T (boundaryB m) = farParity := by
  have hl := lag_mem b
  funext q
  unfold startParity
  cases q with
  | h X Y =>
    rw [potential_h _ (s := 0) (s' := 0) (by omega) (by omega) (by omega)]
    have : ¬ ((X.val : ℤ) = m + 1) := by omega
    simp [vertexFun, boundaryB, farParity, this]
  | v i Y =>
    rw [potential_v _ (s := 0) (s' := 0) (by omega) (by omega) (by omega)]
    have : ¬ (i.val = m) := by omega
    simp [vertexFun, boundaryB, farParity, this]
  | za r i Y =>
    rw [potential_za _ (by omega)]
    have : ¬ (i.val = m) := by omega
    simp [vertexFun, boundaryB, farParity, this]
  | xa r X Y => exact potential_xa_eq_zero _ (by omega) (by omega) (by omega) _ _

theorem startParity_add_fun (f g : ℤ × ℤ × ℤ → F2) :
    (fun q : Qubit m T => potential b (f + g) 0 q) =
      (fun q => potential b f 0 q) + fun q => potential b g 0 q :=
  funext fun q => potential_add f g 0 q

theorem potential_sum {κ : Type*} (s : Finset κ) (f : κ → ℤ × ℤ × ℤ → F2) :
    (fun q : Qubit m T => potential b (∑ x ∈ s, f x) 0 q) =
      ∑ x ∈ s, fun q => potential b (f x) 0 q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [sum_empty, sum_empty]
    exact funext fun q => potential_zero_fun 0 q
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, startParity_add_fun, ih]

/-- **The product of all checks**: every vertex lies on one of the two sides, at the start of the
seam, or at the position of another detector. -/
theorem sum_startParity (hk : k < m) :
    startParity b m T boundaryA + startParity b m T (boundaryB m) +
      startParity b m T (seamStart k) +
      ∑ d : Det m T with ¬ (d.2.1.val = k ∧ d.1.val = 0), startParity b m T {detPos d} = 0 := by
  classical
  unfold startParity
  rw [← potential_sum, ← startParity_add_fun, ← startParity_add_fun, ← startParity_add_fun]
  set F : ℤ × ℤ × ℤ → F2 := vertexFun boundaryA + vertexFun (boundaryB m) +
    vertexFun (seamStart k) +
      ∑ d : Det m T with ¬ (d.2.1.val = k ∧ d.1.val = 0), vertexFun {detPos d} with hF
  have hone : ∀ v : ℤ × ℤ × ℤ, (0 ≤ v.1 ∧ v.1 ≤ T + 1) → (0 ≤ v.2.1 ∧ v.2.1 ≤ m + 1) →
      (0 ≤ v.2.2 ∧ v.2.2 ≤ m) → F v = 1 := by
    intro v ht hX hY
    have hsum : (∑ d : Det m T with ¬ (d.2.1.val = k ∧ d.1.val = 0), vertexFun {detPos d}) v =
        if v ∈ boundaryA ∨ v ∈ boundaryB m ∨ v ∈ seamStart k then 0 else 1 := by
      rw [Finset.sum_apply]
      split_ifs with h
      · refine sum_eq_zero fun d hd => ite_eq_right ?_
        rintro rfl
        have h1 := (mem_filter.1 hd).2
        have := d.2.1.isLt
        simp only [detPos, boundaryA, boundaryB, seamStart, Set.mem_ofPred_eq] at h
        omega
      · push Not at h
        obtain ⟨d, rfl⟩ := exists_detPos ht hX hY h.1 h.2.1
        rw [sum_eq_single d]
        · exact ite_eq_left rfl
        · intro d' _ hne
          refine ite_eq_right fun h' => hne ?_
          rcases d with ⟨t₁, i₁, Y₁⟩; rcases d' with ⟨t₂, i₂, Y₂⟩
          simp only [Set.mem_singleton_iff, detPos, Prod.mk.injEq] at h'
          simp only [Prod.mk.injEq, Fin.ext_iff]
          omega
        · intro hd
          refine absurd (mem_filter.2 ⟨mem_univ _, fun h' => h.2.2 ?_⟩) hd
          simp only [detPos, seamStart, Set.mem_ofPred_eq]
          omega
    rw [hF, Pi.add_apply, Pi.add_apply, Pi.add_apply, hsum]
    unfold vertexFun
    by_cases h1 : v ∈ boundaryA
    · have h2 : v ∉ boundaryB m := by
        simp only [boundaryA, boundaryB, Set.mem_ofPred_eq] at h1 ⊢; omega
      have h3 : v ∉ seamStart k := by
        simp only [boundaryA, seamStart, Set.mem_ofPred_eq] at h1 ⊢; omega
      simp [h1, h2, h3]
    · by_cases h2 : v ∈ boundaryB m
      · have h3 : v ∉ seamStart k := by
          simp only [boundaryB, seamStart, Set.mem_ofPred_eq] at h2 ⊢; omega
        simp [h1, h2, h3]
      · by_cases h3 : v ∈ seamStart k <;> simp [h1, h2, h3]
  funext q
  change potential b F 0 q = 0
  unfold potential
  cases h : link b 0 q with
  | none => rfl
  | some e =>
    induction e with
    | _ u v =>
      obtain ⟨a1, a2, a3⟩ := mem_box_of_link h (Sym2.mem_mk_left u v)
      obtain ⟨b1, b2, b3⟩ := mem_box_of_link h (Sym2.mem_mk_right u v)
      rw [Option.elim_some, endSum_mk, hone u a1 a2 a3, hone v b1 b2 b3]
      rfl

/-- **The seam measures the product of the logical operators**: on an input, the first outcomes of
the seam checks measure the product of the logical operators of the two patches. -/
theorem IsSurgeryInput.fixes_seam (h : IsSurgeryInput b m T k ψ) (hk : k < m) :
    Fixes b ψ (obsParity + farParity + startParity b m T (seamStart k)) := by
  classical
  have h1 := sum_startParity (b := b) (T := T) hk
  rw [startParity_near, startParity_far] at h1
  have h2 : obsParity + farParity + startParity b m T (seamStart k) =
      ∑ d : Det m T with ¬ (d.2.1.val = k ∧ d.1.val = 0), startParity b m T {detPos d} := by
    funext q
    exact CharTwo.add_eq_zero.1 (congrFun h1 q)
  rw [h2]
  exact Fixes.sum _ fun d hd => h.fixes_det d (mem_filter.1 hd).2

/-- The expectation in `ψ` of the operator with the support `r` in the basis `b`. -/
noncomputable def expect (b : CheckBasis) (ψ : (Qubit m T → F2) → ℂ) (r : Qubit m T → F2) : ℝ :=
  (star ψ ⬝ᵥ (Pauli.toMatrix (startOp b r) *ᵥ ψ)).re

/-- **The joint law of the logical operators of the two patches** in the state `ψ`, by the Born
rule: the probability of the values `x` and `y`. -/
noncomputable def patchLaw (b : CheckBasis) (ψ : (Qubit m T → F2) → ℂ) (x y : F2) : ℝ :=
  (1 + (-1) ^ x.val * expect b ψ obsParity + (-1) ^ y.val * expect b ψ farParity +
    (-1) ^ (x + y).val * expect b ψ (obsParity + farParity)) / 4

/-- **The ideal law is that of a joint measurement**: the outcome is the sum (in `F2`) of the values
of the two logical operators, and these have their joint law in the state `ψ`. -/
theorem idealSurgeryLaw_eq (hk : k < m) (h : IsSurgeryInput b m T k ψ) (o : Fin 3 → F2) :
    idealSurgeryLaw b m T k ψ o = if o 2 = o 0 + o 1 then patchLaw b ψ (o 0) (o 1) else 0 := by
  classical
  -- the parity of the observables with the coefficients `s`
  set f : (Fin 3 → F2) → ℤ × ℤ × ℤ → F2 := fun s => ∑ j, s j • vertexFun (readSet m k j) with hf
  have hsmul : ∀ (c : F2) (g : ℤ × ℤ × ℤ → F2),
      regionMask b m T (c • g) = c • regionMask b m T g := by
    intro c g
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · rw [zero_smul, zero_smul, regionMask_zero]
    · rw [one_smul, one_smul]
  have hmask : ∀ s, s ᵥ* (surgeryDetectors b m T k).obs = regionMask b m T (f s) := by
    intro s
    rw [hf]
    simp only [Fin.sum_univ_three]
    rw [regionMask_add, regionMask_add, hsmul, hsmul, hsmul]
    simp only [← obs_eq_regionMask]
    funext i
    simp only [vecMul, dotProduct, Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hside : ∀ s, (∀ t Y, f s (t, 0, Y) = s 0) ∧ ∀ t Y, f s (t, (m : ℤ) + 1, Y) = s 1 := by
    intro s
    rw [hf]
    constructor <;> intro t Y <;>
      simp only [Fin.sum_univ_three, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    · have h1 : vertexFun (readSet m k 0) (t, 0, Y) = 1 := ite_eq_left rfl
      have h2 : vertexFun (readSet m k 1) (t, 0, Y) = 0 := ite_eq_right fun h' => by
        have h' : (0 : ℤ) = m + 1 := h'
        omega
      have h3 : vertexFun (readSet m k 2) (t, 0, Y) = 0 := ite_eq_right fun h' => by
        have h' : (0 : ℤ) = k + 1 := h'.2
        omega
      rw [h1, h2, h3]; simp
    · have h1 : vertexFun (readSet m k 0) (t, (m : ℤ) + 1, Y) = 0 := ite_eq_right fun h' => by
        have h' : (m : ℤ) + 1 = 0 := h'
        omega
      have h2 : vertexFun (readSet m k 1) (t, (m : ℤ) + 1, Y) = 1 := ite_eq_left rfl
      have h3 : vertexFun (readSet m k 2) (t, (m : ℤ) + 1, Y) = 0 := ite_eq_right fun h' => by
        have h' : (m : ℤ) + 1 = k + 1 := h'.2
        omega
      rw [h1, h2, h3]; simp
  have hspec := fun s => regionMask_spec (b := b) (T := T) (hside s).1 (hside s).2
  have hsm : ∀ (c : F2) (S : Set (ℤ × ℤ × ℤ)),
      (fun q : Qubit m T => potential b (c • vertexFun S) 0 q) = c • startParity b m T S := by
    intro c S
    rcases F2.eq_zero_or_eq_one c with rfl | rfl
    · rw [zero_smul, zero_smul]
      exact funext fun q => potential_zero_fun 0 q
    · rw [one_smul, one_smul]
      rfl
  have hstart : ∀ s, (fun q : Qubit m T => potential b (f s) 0 q) =
      s 0 • obsParity + s 1 • farParity + s 2 • startParity b m T (seamStart k) := by
    intro s
    rw [hf, potential_sum, Fin.sum_univ_three, hsm, hsm, hsm]
    exact congrArg₂ (· + ·) (congrArg₂ (· + ·) (congrArg (s 0 • ·) startParity_near)
      (congrArg (s 1 • ·) startParity_far)) rfl
  -- its expectation in the input
  have hact : ∀ s, Pauli.toMatrix (startOp b fun q => potential b (f s) 0 q) *ᵥ ψ =
      Pauli.toMatrix (startOp b ((s 0 + s 2) • obsParity + (s 1 + s 2) • farParity)) *ᵥ ψ := by
    intro s
    refine Fixes.mulVec_eq ?_
    rw [hstart]
    have h2 : s 0 • obsParity + s 1 • farParity + s 2 • startParity b m T (seamStart k) +
        ((s 0 + s 2) • obsParity + (s 1 + s 2) • farParity) =
          s 2 • (obsParity + farParity + startParity b m T (seamStart k)) := by
      funext q
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linear_combination (s 0 * obsParity q + s 1 * farParity q) *
        (CharTwo.two_eq_zero : (2 : F2) = 0)
    rw [h2]
    rcases F2.eq_zero_or_eq_one (s 2) with hs | hs <;> rw [hs]
    · rw [zero_smul]; exact Fixes.zero
    · rw [one_smul]; exact h.fixes_seam hk
  have hborn := FlatCircuit.sum_cleanDetObsProb_eq (circuit b m T).flat
    (circuit b m T).measHermitian_flat (surgeryDetectors b m T k)
    (fun s => by rw [hmask]; exact (hspec s).1) (vecMulVec ψ (star ψ)) o
  rw [sum_eq_single 0 (fun d _ hd => h.cleanDetObsProb_eq_zero d o hd)
    (fun h' => absurd (mem_univ _) h')] at hborn
  have hterm : ∀ s : Fin 3 → F2, ((-1 : ℂ) ^ (s ⬝ᵥ o).val * (Pauli.toMatrix
      (FlatCircuit.backPropPauli (circuit b m T).flat (s ᵥ* (surgeryDetectors b m T k).obs)) *
        vecMulVec ψ (star ψ)).trace).re = (-1 : ℝ) ^ (s ⬝ᵥ o).val *
          expect b ψ ((s 0 + s 2) • obsParity + (s 1 + s 2) • farParity) := by
    intro s
    rw [hmask, (hspec s).2, mul_vecMulVec, trace_vecMulVec, dotProduct_comm _ (star ψ), hact,
      show ((-1 : ℂ) ^ (s ⬝ᵥ o).val) = (((-1 : ℝ) ^ (s ⬝ᵥ o).val : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
    rfl
  refine Eq.trans ((cleanObsLaw_apply h.cleanDetObsProb_eq_zero o).trans hborn) ?_
  rw [show ((2 : ℂ) ^ Fintype.card (Fin 3))⁻¹ = (((8 : ℝ)⁻¹ : ℝ) : ℂ) by
    rw [Fintype.card_fin]; push_cast; norm_num, Complex.re_ofReal_mul, Complex.re_sum,
    sum_congr rfl fun s _ => hterm s]
  -- the sum over the eight values of `s`
  let e : F2 × F2 × F2 ≃ (Fin 3 → F2) :=
    { toFun := fun x => ![x.1, x.2.1, x.2.2]
      invFun := fun s => (s 0, s 1, s 2)
      left_inv := fun x => rfl
      right_inv := fun s => by funext j; fin_cases j <;> rfl }
  rw [← e.sum_comp]
  have htwo : ∀ g : F2 → ℝ, ∑ x, g x = g 0 + g 1 := Fin.sum_univ_two
  simp only [Fintype.sum_prod_type, htwo]
  have hdot : ∀ x : F2 × F2 × F2, e x ⬝ᵥ o = x.1 * o 0 + x.2.1 * o 1 + x.2.2 * o 2 := fun x => by
    rw [dotProduct, Fin.sum_univ_three]
    rfl
  have he0 : ∀ x y z, e (x, y, z) 0 = x := fun _ _ _ => rfl
  have he1 : ∀ x y z, e (x, y, z) 1 = y := fun _ _ _ => rfl
  have he2 : ∀ x y z, e (x, y, z) 2 = z := fun _ _ _ => rfl
  have h0 : expect b ψ 0 = 1 := by
    unfold expect
    rw [startOp_zero, map_one, one_mulVec, h.norm, Complex.one_re]
  simp only [hdot]
  have h11 : (1 : F2) + 1 = 0 := rfl
  have v0 : (0 : F2).val = 0 := rfl
  have v1 : (1 : F2).val = 1 := rfl
  have h01 : ¬ ((0 : F2) = 1) := by decide
  simp only [he0, he1, he2, patchLaw]
  rcases F2.eq_zero_or_eq_one (o 0) with a | a <;>
    rcases F2.eq_zero_or_eq_one (o 1) with c | c <;>
    rcases F2.eq_zero_or_eq_one (o 2) with d | d <;>
    simp only [a, c, d, mul_zero, mul_one, add_zero, zero_add, h11, v0, v1, pow_zero,
      pow_one, one_mul, zero_smul, one_smul, h0, h01, one_ne_zero, ite_true, ite_false] <;>
    ring

/-! ### The preserved sector -/

/-- The part of a check that lies in the two patches: without the seam qubits, which have the roles
`v i k` in the basis of the preserved sector. -/
def patchCheck (k : ℕ) (i : Fin m) (Y : Fin (m + 1)) : Qubit m T → F2
  | .v i' Y' => if Y'.val = k then 0 else checkSupport (T := T) i Y (.v i' Y')
  | q => checkSupport i Y q

/-- **An input of the joint measurement for the preserved basis `b`**: a unit vector that the checks
of the two patches fix, with the ancillas in `|0⟩`. The logical qubits and the seam qubits are in an
arbitrary state. -/
structure IsPreservedInput (b : CheckBasis) (m T k : ℕ) (ψ : (Qubit m T → F2) → ℂ) : Prop where
  /-- The state is normalized. -/
  norm : star ψ ⬝ᵥ ψ = 1
  /-- The checks of the basis `b` of the two patches fix the state. -/
  check : ∀ (i : Fin m) Y, Fixes b ψ (patchCheck k i Y)
  /-- The ancillas of the checks are in `|0⟩`. -/
  ancilla : ∀ r i Y, Fixes b ψ (Pi.single (Qubit.za r i Y) 1)

theorem patchCheck_eq (i : Fin m) {Y : Fin (m + 1)} (h1 : Y.val ≠ k) (h2 : Y.val ≠ k + 1) :
    (patchCheck k i Y : Qubit m T → F2) = checkSupport i Y := by
  funext q
  cases q with
  | v i' Y' =>
    simp only [patchCheck]
    split_ifs with h
    · refine (ite_eq_right ?_).symm
      omega
    · rfl
  | _ => rfl

/-- The product of two neighbouring checks at the seam does not contain a seam qubit. -/
theorem patchCheck_add (hk : k < m) (i : Fin m) :
    (patchCheck k i ⟨k, by omega⟩ + patchCheck k i ⟨k + 1, by omega⟩ : Qubit m T → F2) =
      checkSupport i ⟨k, by omega⟩ + checkSupport i ⟨k + 1, by omega⟩ := by
  funext q
  cases q with
  | v i' Y' =>
    simp only [Pi.add_apply, patchCheck]
    split_ifs with h
    · by_cases hi : i' = i <;> simp [checkSupport, h, hi, CharTwo.add_self_eq_zero]
    · rfl
  | _ => rfl

theorem IsPreservedInput.fixes_det (hk : k < m) (h : IsPreservedInput b m T k ψ)
    (d : PairDet m T k) : Fixes b ψ (startParity b m T {detPos d.val} +
      if IsEndTime T d.val.1.val ∧ d.val.2.2.val = k then
        startParity b m T {detPos (partner hk d.val)} else 0) := by
  classical
  obtain ⟨⟨t, i, Y⟩, hd⟩ := d
  simp only [partner] at hd ⊢
  rw [startParity_det, startParity_det]
  have ha := Fixes.ancillas h.ancilla t i
  by_cases ht : t.val = 0
  · by_cases hY : Y.val = k
    · have e : Y = ⟨k, by omega⟩ := Fin.ext hY
      rw [ite_eq_left (show IsEndTime T t.val ∧ Y.val = k from ⟨Or.inl ht, hY⟩),
        ite_eq_left ht, ite_eq_left ht, e, add_add_add_comm,
        ← patchCheck_add hk]
      exact ((h.check _ _).add (h.check _ _)).add ((ha _).add (ha _))
    · have hY' : Y.val ≠ k + 1 := fun hY' => hd ⟨Or.inl ht, hY'⟩
      rw [ite_eq_right fun h' : IsEndTime T t.val ∧ Y.val = k => hY h'.2, add_zero,
        ite_eq_left ht, ← patchCheck_eq i hY hY']
      exact (h.check _ _).add (ha _)
  · rw [ite_eq_right ht, ite_eq_right ht, zero_add, zero_add]
    refine (ha _).add ?_
    split_ifs
    · exact ha _
    · exact Fixes.zero

theorem pairDet_spec (hk : k < m) (d : PairDet m T k) :
    FlatCircuit.IsCommutingCheck (circuit b m T).flat ((pairDetectors b m T hk).det d) ∧
      FlatCircuit.backPropPauli (circuit b m T).flat ((pairDetectors b m T hk).det d) =
        startOp b (startParity b m T {detPos d.val} +
          if IsEndTime T d.val.1.val ∧ d.val.2.2.val = k then
            startParity b m T {detPos (partner hk d.val)} else 0) := by
  set g : ℤ × ℤ × ℤ → F2 := if IsEndTime T d.val.1.val ∧ d.val.2.2.val = k then
    vertexFun {detPos (partner hk d.val)} else 0 with hg
  have hmask : (pairDetectors b m T hk).det d =
      regionMask b m T (vertexFun {detPos d.val} + g) := by
    rw [regionMask_add, ← det_eq_regionMask, hg]
    change (detectors b m T).det d.val + (if _ then _ else _) = _
    split_ifs
    · exact congrArg _ (det_eq_regionMask _)
    · rw [regionMask_zero]
  have h1 := vertexFun_det_side d.val
  have h2 := vertexFun_det_side (partner hk d.val)
  have hgs : (∀ t Y, g (t, 0, Y) = 0) ∧ ∀ t Y, g (t, (m : ℤ) + 1, Y) = 0 := by
    rw [hg]
    split_ifs
    · exact h2
    · exact ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  have h3 := regionMask_spec (b := b) (T := T) (f := vertexFun {detPos d.val} + g) (a := 0)
    (a' := 0) (fun t Y => by rw [Pi.add_apply, h1.1, hgs.1, add_zero])
    fun t Y => by rw [Pi.add_apply, h1.2, hgs.2, add_zero]
  rw [hmask]
  refine ⟨h3.1, h3.2.trans (congrArg (startOp b) ?_)⟩
  rw [startParity_add_fun, hg]
  refine congrArg₂ (· + ·) rfl ?_
  split_ifs
  · rfl
  · exact funext fun q => potential_zero_fun 0 q

theorem IsPreservedInput.cleanDetObsProb_eq_zero (hk : k < m) (h : IsPreservedInput b m T k ψ)
    (d : PairDet m T k → F2) (o : Fin 1 → F2) (hd : d ≠ 0) :
    FlatCircuit.cleanDetObsProb (circuit b m T).flat (pairDetectors b m T hk)
      (vecMulVec ψ (star ψ)) (d, o) = 0 := by
  refine FlatCircuit.cleanDetObsProb_eq_zero_of_fixed (circuit b m T).measHermitian_flat _
    (fun d => (pairDet_spec hk d).1) (fun d => ?_) d o hd
  rw [(pairDet_spec hk d).2]
  exact h.fixes_det hk d

/-- The ideal law of the preserved logical operator. -/
noncomputable def idealPreservedLaw (b : CheckBasis) (m T : ℕ) (hk : k < m)
    (ψ : (Qubit m T → F2) → ℂ) : (Fin 1 → F2) → ℝ :=
  cleanObsLaw (circuit b m T).flat (pairDetectors b m T hk) (vecMulVec ψ (star ψ))

theorem IsPreservedInput.isProbDist (hk : k < m) (h : IsPreservedInput b m T k ψ) :
    IsProbDist (idealPreservedLaw b m T hk ψ) :=
  isProbDist_cleanObsLaw _ (circuit b m T).measHermitian_flat _ h.norm

/-- **The ideal law of the preserved operator** is its law in the input state `ψ`: the operator is
the product of the logical operators of the basis `b` of the two patches, with the data qubits of
the roles `h 0 Y`, and the value `o` has probability `(1 ± ⟨ψ, L ψ⟩) / 2`. -/
theorem idealPreservedLaw_eq (hk : k < m) (h : IsPreservedInput b m T k ψ) (o : Fin 1 → F2) :
    idealPreservedLaw b m T hk ψ o = (1 + (-1) ^ (o 0).val * expect b ψ obsParity) / 2 :=
  cleanObsLaw_obs_eq (pairDetectors b m T hk) rfl h.norm (h.cleanDetObsProb_eq_zero hk) o

/-- The law of the decoded value of the preserved logical operator, by the Born rule for the noisy
circuit. -/
noncomputable def preservedLaw (p : ℝ) {hk : k < m} (dec : Decoder (pairProblem b m T hk))
    (ρ : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ) : OptionOutLaw (Fin 1 → F2) :=
  mixedDecodedOutLaw (circuit b m T).flat (pairDetectors b m T hk) (circuit b m T).faultModel dec
    0 ρ ((circuit b m T).depolWeight (strength p p))

/-- **The preserved sector of merge and split** (circuit-level noise). Two patches are merged for
`T + 1` rounds by checks that measure the product of their logical operators of the other basis,
and every operation fails with probability `p < 1/4900`. For every state of the two patches, the
law of the decoded product of the logical operators of the basis `b` is within
`4 (T + 2) (m + 1) ρ ^ (m + 1) / (1 - ρ)`, `ρ = √(4900 p)`, of its law in the input state, in total
variation. -/
theorem tvDist_preservedLaw_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 4900) (hk : k < m)
    {dec : Decoder (pairProblem b m T hk)} (hdec : IsPairDecoder p dec)
    (hψ : IsPreservedInput b m T k ψ) :
    tvDist (preservedLaw p dec (vecMulVec ψ (star ψ))) (liftIdeal (idealPreservedLaw b m T hk ψ)) ≤
      4 * (T + 2) * (m + 1) * √(p * 4900) ^ (m + 1) / (1 - √(p * 4900)) := by
  have hw := (circuit b m T).isLocalStochastic_depolWeight (strength_nonneg hp.le hp.le)
    fun n => by unfold strength; split_ifs <;> linarith
  have h1 : dec.failProb ((circuit b m T).depolWeight (strength p p)) = preservedFail p dec := by
    rw [hdec.1.failProb_eq]
    unfold preservedFail
    rw [sum_filter_eq_eventProb]
  exact (tvDist_mixedDecodedOutLaw_le _ _ _ dec (hψ.cleanDetObsProb_eq_zero hk)
    (hψ.isProbDist hk) hw.nonneg hw.sum_eq_one).trans
      (h1.le.trans (preservedFail_le hp hp0 hk hdec))

/-! ### Examples of inputs -/

/-- An encoded state of the merged patch is an input for the measured basis. -/
theorem IsEncoded.isSurgeryInput (h : IsEncoded b m T ψ) : IsSurgeryInput b m T k ψ where
  norm := h.norm
  check i Y _ := h.check i Y
  ancilla := h.ancilla

/-- The product state of `|0⟩` or `|+⟩` is an input for the preserved basis. -/
theorem isPreservedInput_productKet : IsPreservedInput b m T k (productKet (measBasis b)) where
  norm := star_productKet_dotProduct _
  check i Y := toMatrix_framed_mulVec_productKet fun q hq => by
    cases b <;> cases q <;> first | rfl | exact (hq rfl).elim
  ancilla r i Y := toMatrix_framed_mulVec_productKet fun q hq => by
    cases b <;> cases q <;> first | rfl | exact (hq (by simp [Qubit.role, Qubit.transpose])).elim

end FowlerCircuit
