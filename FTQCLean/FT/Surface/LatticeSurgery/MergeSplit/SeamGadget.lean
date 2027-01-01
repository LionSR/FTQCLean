/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.JointGadget
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.SeamOperators

/-!
# A joint measurement in one circuit: separate rounds, merge, and separate rounds

Two patches of the surface code with distances `k + 1` and `m - k` run `T + 1` rounds of error
correction under circuit-level noise. In the rounds `t₁ ≤ r < t₂` they are merged. The circuit
(`seamCircuit`) contains the rounds of the separate patches before and after the merge, the noisy
preparation of the qubits of the seam, and their noisy measurement at the split. The syndrome of the
whole circuit is decoded at once, separately for the two bases.

* `seamMeasurement`: the encoding, the noisy circuit, and the decoding, as a map of two logical
  qubits.
* `seamMeasurement_eq`: this is the ideal measurement of `Z₁ Z₂` followed by random logical flips.
* `isFaulty_seamMeasurement`, `seamFail_le`: **the joint measurement is ideal except with
  probability at most `seamBound`**.
* `diamondNorm_seamMeasurement_sub_le`: the distance to the ideal measurement in the diamond norm.

The threshold of the proof is `1/1150`. In `PostMeasurement.lean`, where the qubits of the seam are
not measured, it is `1/4900`.

## What is not proved

* The input at the start of the first round is encoded without errors, and the checks after the last
  round are measured without errors. The data qubits do not wait in the last step.
* The measured qubits of the seam are used only as part of the syndrome.
* There is one merge. A circuit with several merges is not treated; in a composition by
  `FaultyOperation.IsFaulty.comp` the qubits are decoded and encoded again between two operations.
* The distances of the two patches are at least two (`1 ≤ k`, `k + 2 ≤ m`).
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT IndependentNoise LogicalQubits
  FaultyOperation
open scoped ComplexOrder

namespace FowlerCircuit

variable {m T : ℕ} {b : CheckBasis} {k t₁ t₂ : ℕ}

/-- **An encoder of two qubits in the two patches**, with the qubits of the seam in the state `|0⟩`
of the preserved basis `b`. -/
structure IsSeamEncoder (b : CheckBasis) (m T k : ℕ) (V : Matrix (Qubit m T → F2) (F2 × F2) ℂ) :
    Prop where
  /-- It is an encoder. -/
  encoder : IsEncoder b m T k V
  /-- The state of the qubits of the seam. -/
  seam : ∀ i Y : Fin m, Y.val = k → ∀ φ, Pauli.toMatrix
    (startOp b (Pi.single (Qubit.v i Y) 1)) *ᵥ (V *ᵥ φ) = V *ᵥ φ

theorem exists_isSeamEncoder (b : CheckBasis) (T : ℕ) (hk : k < m) :
    ∃ V, IsSeamEncoder b m T k V :=
  (exists_isEncoder_seam b T hk).imp fun _ h => ⟨h.1, h.2⟩

theorem IsSeamEncoder.input {V : Matrix (Qubit m T → F2) (F2 × F2) ℂ} (h : IsSeamEncoder b m T k V)
    {φ : F2 × F2 → ℂ} (hφ : star φ ⬝ᵥ φ = 1) : IsSeamInput b m T k (V *ᵥ φ) :=
  ⟨h.encoder.preserved φ hφ, h.encoder.measured φ hφ, fun i Y hY => h.seam i Y hY φ⟩

/-- **The joint measurement by separate rounds, merge, and separate rounds.** The syndrome consists
of the detectors of the measured basis `b.other` and of the preserved basis `b`. Each decoder uses
the detectors of its basis. -/
noncomputable def seamGadget (dec : Decoder (windowProblem b.other b m T k t₁ t₂))
    (dec' : Decoder (seamProblem b m T k t₁ t₂)) :
    JointGadget (Qubit m T) (WindowDet m T k t₁ t₂ ⊕ Det m T) where
  C := seamCircuit b m T k t₁ t₂
  chk := Sum.elim (fun d => seamEndOp b m T k t₁ t₂ b.other (vertexFun {detPos d.val}))
    fun d => seamEndOp b m T k t₁ t₂ b (vertexFun {detPos d})
  par := Sum.elim (fun d => seamMask b m T k t₁ t₂ b.other (vertexFun {detPos d.val}))
    fun d => seamMask b m T k t₁ t₂ b (vertexFun {detPos d})
  out := seamMask b m T k t₁ t₂ b.other (vertexFun (seamPast k t₁))
  L₁ := Pauli.toMatrix (seamEndOp b m T k t₁ t₂ b.other (vertexFun boundaryA))
  L₂ := Pauli.toMatrix (seamEndOp b m T k t₁ t₂ b.other (vertexFun (boundaryB m)))
  L := Pauli.toMatrix (seamEndOp b m T k t₁ t₂ b (vertexFun boundaryA))
  corr s := ![((windowProblem b.other b m T k t₁ t₂).L *ᵥ dec.decode fun d => s (.inl d)) 0,
    ((windowProblem b.other b m T k t₁ t₂).L *ᵥ dec.decode fun d => s (.inl d)) 1,
    ((seamProblem b m T k t₁ t₂).L *ᵥ dec'.decode fun d => s (.inr d)) 0,
    ((windowProblem b.other b m T k t₁ t₂).L *ᵥ dec.decode fun d => s (.inl d)) 2]

/-- The flips of `Z₁`, `Z₂`, `X₁ X₂` and of the outcome that remain after the correction. -/
noncomputable def seamRest (dec : Decoder (windowProblem b.other b m T k t₁ t₂))
    (dec' : Decoder (seamProblem b m T k t₁ t₂)) (E : Finset (seamCircuit b m T k t₁ t₂).Mech) :
    Fin 4 → F2 :=
  let v := (windowProblem b.other b m T k t₁ t₂).L *ᵥ (F2.indicator E +
    dec.decode ((windowProblem b.other b m T k t₁ t₂).H *ᵥ F2.indicator E))
  let v' := (seamProblem b m T k t₁ t₂).L *ᵥ (F2.indicator E +
    dec'.decode ((seamProblem b m T k t₁ t₂).H *ᵥ F2.indicator E))
  ![v 0, v 1, v' 0, v 2]

variable {dec : Decoder (windowProblem b.other b m T k t₁ t₂)}
  {dec' : Decoder (seamProblem b m T k t₁ t₂)} {V : Matrix (Qubit m T → F2) (F2 × F2) ℂ}

open Classical in
/-- The flips of a parity by the faults, from the incidence of the links. -/
theorem sum_endSum {a : CheckBasis} {R : Type} (M : Matrix R (seamCircuit b m T k t₁ t₂).Mech F2)
    (i : R) {P : Set (ℤ × ℤ × ℤ)}
    (hM : ∀ μ, M i μ = (seamLab b m T k t₁ t₂ a μ).elim 0 (Sym2.incidence P))
    (E : Finset (seamCircuit b m T k t₁ t₂).Mech) :
    ∑ μ ∈ E, (seamLab b m T k t₁ t₂ a μ).elim 0 (endSum (vertexFun P)) =
      (M *ᵥ F2.indicator E) i := by
  rw [F2.mulVec_indicator_apply]
  refine sum_congr rfl fun μ _ => ?_
  rw [hM]
  cases seamLab b m T k t₁ t₂ a μ with
  | none => rfl
  | some e =>
    rw [Option.elim_some, Option.elim_some, ← endSum_ite]
    unfold vertexFun
    congr!

/-- The functions of the detectors, of the logical operators and of the outcome have regions. -/
theorem isSeamFun_window (d : WindowDet m T k t₁ t₂) :
    IsSeamFun b m T k t₁ t₂ b.other (vertexFun {detPos d.val}) := by
  have hd := d.property
  have h := vertexFun_det_side d.val
  refine isSeamFun_measured (by cases b <;> decide) h.1 h.2 (c := 0) (c' := 0)
    (fun t Y ht => ite_eq_right fun h' => hd ?_) fun t Y ht => ite_eq_right fun h' => hd ?_ <;>
  · simp only [detPos, Set.mem_singleton_iff, Prod.mk.injEq] at h'
    omega

theorem isSeamFun_boundaryA (a : CheckBasis) (hab : a ≠ b ∨ a = b) :
    IsSeamFun b m T k t₁ t₂ a (vertexFun boundaryA) := by
  have h1 : ∀ t Y : ℤ, vertexFun boundaryA (t, 0, Y) = 1 := fun t Y => ite_eq_left rfl
  have h2 : ∀ t Y : ℤ, vertexFun boundaryA (t, (m : ℤ) + 1, Y) = 0 := fun t Y =>
    ite_eq_right fun h => by
      have h : (m : ℤ) + 1 = 0 := h
      omega
  have h3 : ∀ t Y : ℤ, vertexFun boundaryA (t, (k : ℤ) + 1, Y) = 0 := fun t Y =>
    ite_eq_right fun h => by
      have h : (k : ℤ) + 1 = 0 := h
      omega
  rcases hab with hab | rfl
  · exact isSeamFun_measured hab h1 h2 (fun t Y _ => h3 t Y) fun t Y _ => h3 t Y
  · exact isSeamFun_preserved h1 h2

theorem isSeamFun_boundaryB (hk : k < m) :
    IsSeamFun b m T k t₁ t₂ b.other (vertexFun (boundaryB m)) := by
  refine isSeamFun_measured (by cases b <;> decide) (c₀ := 0) (c₁ := 1) (c := 0) (c' := 0)
    (fun t Y => ite_eq_right fun h => ?_) (fun t Y => ite_eq_left rfl)
    (fun t Y _ => ite_eq_right fun h => ?_) fun t Y _ => ite_eq_right fun h => ?_
  · have h : (0 : ℤ) = m + 1 := h
    omega
  all_goals
    have h : (k : ℤ) + 1 = m + 1 := h
    omega

theorem isSeamFun_past (hk : k < m) (ht : t₁ < t₂) :
    IsSeamFun b m T k t₁ t₂ b.other (vertexFun (seamPast k t₁)) := by
  refine isSeamFun_measured (by cases b <;> decide) (c₀ := 0) (c₁ := 0) (c := 1) (c' := 0)
    (fun t Y => ite_eq_right fun h => ?_) (fun t Y => ite_eq_right fun h => ?_)
    (fun t Y h => ite_eq_left ⟨rfl, h⟩) fun t Y h' => ite_eq_right fun h => ?_
  · have h := h.1
    simp only at h
    omega
  · have h := h.1
    simp only at h
    omega
  · have h := h.2
    simp only at h
    omega

/-- The preserved operator commutes with the operator that the outcome measures. -/
theorem preserved_mul_past (hk : k < m) :
    Pauli.toMatrix (startOp b (obsParity : Qubit m T → F2)) * Pauli.toMatrix (startOp b.other
        (seamStartParity b k t₁ t₂ b.other (vertexFun (seamPast k t₁)))) =
      Pauli.toMatrix (startOp b.other (seamStartParity b k t₁ t₂ b.other
        (vertexFun (seamPast k t₁)))) * Pauli.toMatrix (startOp b obsParity) := by
  have hl := lag_mem b.other
  refine commute_of_form ?_
  rw [form_eq_sum_h (fun _ _ _ => rfl) (fun _ _ _ => seamStartParity_xa _ _ _)
    fun _ _ => zero_mul _]
  have h1 : ∀ X Y : Fin (m + 1), seamStartParity b k t₁ t₂ b.other (vertexFun (seamPast k t₁))
      (Qubit.h Y X : Qubit m T) = if Y.val = k ∨ Y.val = k + 1 then 1 else 0 := by
    intro X Y
    have hs : ¬ IsSeamQubit b k ((Qubit.h Y X : Qubit m T).role b.other) := fun hs => by
      obtain ⟨_, _, ⟨⟩, _⟩ := (isSeamQubit_role_other (by trivial)).1 hs
    rw [seamStartParity_data (by trivial) hs,
      potential_h _ (s := 0) (s' := 0) (by omega) (by omega) (by omega)]
    have h2 : vertexFun (seamPast k t₁) (((0 : ℕ) : ℤ), (Y : ℤ), (X : ℤ)) =
        if Y.val = k + 1 then 1 else 0 := by
      by_cases hY : Y.val = k + 1
      · rw [ite_eq_left hY]
        exact ite_eq_left ⟨by simp only; omega, by simp only; omega⟩
      · rw [ite_eq_right hY]
        exact ite_eq_right fun h => hY (by have h := h.1; simp only at h; omega)
    have h3 : vertexFun (seamPast k t₁) (((0 : ℕ) : ℤ), (Y : ℤ) + 1, (X : ℤ)) =
        if Y.val = k then 1 else 0 := by
      by_cases hY : Y.val = k
      · rw [ite_eq_left hY]
        exact ite_eq_left ⟨by simp only; omega, by simp only; omega⟩
      · rw [ite_eq_right hY]
        exact ite_eq_right fun h => hY (by have h := h.1; simp only at h; omega)
    refine (congrArg₂ (· + ·) h2 h3).trans ?_
    split_ifs <;> first | rfl | (exfalso; omega)
  refine sum_eq_zero fun X _ => ?_
  rw [sum_congr rfl fun Y _ => by rw [h1 X Y]]
  have h4 : ∀ Y : Fin (m + 1), (obsParity (Qubit.h X Y : Qubit m T) *
      if Y.val = k ∨ Y.val = k + 1 then 1 else 0) =
        if Y.val = (⟨k, hk⟩ : Fin m) ∨ Y.val = (⟨k, hk⟩ : Fin m) + 1 then
          obsParity (Qubit.h X 0 : Qubit m T) else 0 := by
    intro Y
    rw [mul_ite, mul_one, mul_zero]
    rfl
  rw [sum_congr rfl fun Y _ => h4 Y, sum_neighbours, CharTwo.add_self_eq_zero]

theorem mulVec_add_flips {R ι : Type} [Fintype ι] (L : Matrix R ι F2) (x y : ι → F2) (i : R) :
    (L *ᵥ y) i + (L *ᵥ x) i = (L *ᵥ (x + y)) i := by
  rw [mulVec_add, Pi.add_apply, add_comm]

/-- The corrections for the syndrome of the faults, plus the flips by the faults. -/
theorem corr_add_flips (E : Finset (seamCircuit b m T k t₁ t₂).Mech) :
    (seamGadget dec dec').corr
      (Sum.elim ((windowProblem b.other b m T k t₁ t₂).H *ᵥ F2.indicator E)
        ((seamProblem b m T k t₁ t₂).H *ᵥ F2.indicator E)) +
      ![((windowProblem b.other b m T k t₁ t₂).L *ᵥ F2.indicator E) 0,
        ((windowProblem b.other b m T k t₁ t₂).L *ᵥ F2.indicator E) 1,
        ((seamProblem b m T k t₁ t₂).L *ᵥ F2.indicator E) 0,
        ((windowProblem b.other b m T k t₁ t₂).L *ᵥ F2.indicator E) 2] = seamRest dec dec' E := by
  funext j
  fin_cases j
  · exact mulVec_add_flips _ _ _ 0
  · exact mulVec_add_flips _ _ _ 1
  · exact mulVec_add_flips _ _ _ 0
  · exact mulVec_add_flips _ _ _ 2

/-- The logical operators move through the noisy circuit with signs that depend only on the
faults. -/
theorem seam_move_read (ht : t₁ < t₂) (ht₂ : t₂ ≤ T + 1) {a : CheckBasis} (j : Fin 2)
    (hf : IsSeamFun b m T k t₁ t₂ a (vertexFun (readSet m k j.castSucc)))
    (E : Finset (seamCircuit b m T k t₁ t₂).Mech) (p : (seamCircuit b m T k t₁ t₂).Branch E) :
    Pauli.toMatrix (seamEndOp b m T k t₁ t₂ a (vertexFun (readSet m k j.castSucc))) *
        (seamCircuit b m T k t₁ t₂).noisyKraus E p =
      F2.sign ℂ (∑ μ ∈ E, (seamLab b m T k t₁ t₂ a μ).elim 0
        (endSum (vertexFun (readSet m k j.castSucc)))) •
        ((seamCircuit b m T k t₁ t₂).noisyKraus E p *
          Pauli.toMatrix (startOp a (surgeryParity k j.castSucc))) := by
  rw [seam_heisenberg ht ht₂ hf E p, seamMask_read, zero_dotProduct, zero_add,
    seamStartParity_read]

/-- A check that fixes the input has a definite value in every branch. -/
theorem seam_eigen (ht : t₁ < t₂) (ht₂ : t₂ ≤ T + 1) {a : CheckBasis} {f : ℤ × ℤ × ℤ → F2}
    {ψ : (Qubit m T → F2) → ℂ} (hf : IsSeamFun b m T k t₁ t₂ a f)
    (hψ : Fixes a ψ (seamStartParity b k t₁ t₂ a f))
    (E : Finset (seamCircuit b m T k t₁ t₂).Mech) (p : (seamCircuit b m T k t₁ t₂).Branch E) :
    Pauli.toMatrix (seamEndOp b m T k t₁ t₂ a f) *ᵥ
        ((seamCircuit b m T k t₁ t₂).noisyKraus E p *ᵥ ψ) =
      F2.sign ℂ (seamMask b m T k t₁ t₂ a f ⬝ᵥ (seamCircuit b m T k t₁ t₂).outcomes E p +
        ∑ μ ∈ E, (seamLab b m T k t₁ t₂ a μ).elim 0 (endSum f)) •
          ((seamCircuit b m T k t₁ t₂).noisyKraus E p *ᵥ ψ) := by
  rw [mulVec_mulVec, seam_heisenberg ht ht₂ hf E p, smul_mulVec, ← mulVec_mulVec, hψ]

/-- The final checks have definite values in every branch. -/
theorem seam_chk_mulVec (ht : t₁ < t₂) (ht₂ : t₂ ≤ T + 1) {ψ : (Qubit m T → F2) → ℂ}
    (hin : IsSeamInput b m T k ψ) (E : Finset (seamCircuit b m T k t₁ t₂).Mech)
    (p : (seamCircuit b m T k t₁ t₂).Branch E) (d : WindowDet m T k t₁ t₂ ⊕ Det m T) :
    Pauli.toMatrix ((seamGadget dec dec').chk d) *ᵥ
        ((seamCircuit b m T k t₁ t₂).noisyKraus E p *ᵥ ψ) =
      F2.sign ℂ ((seamGadget dec dec').par d ⬝ᵥ (seamCircuit b m T k t₁ t₂).outcomes E p +
        Sum.elim ((windowProblem b.other b m T k t₁ t₂).H *ᵥ F2.indicator E)
          ((seamProblem b m T k t₁ t₂).H *ᵥ F2.indicator E) d) •
        ((seamCircuit b m T k t₁ t₂).noisyKraus E p *ᵥ ψ) := by
  rcases d with d | d
  · exact (seam_eigen ht ht₂ (isSeamFun_window d) (hin.fixes_window d) E p).trans
      (congrArg (fun x => F2.sign ℂ (_ + x) • _)
        (sum_endSum (windowProblem b.other b m T k t₁ t₂).H d (fun μ => rfl) E))
  · have hside := vertexFun_det_side d
    exact (seam_eigen ht ht₂ (isSeamFun_preserved hside.1 hside.2) (hin.fixes_seamDet d) E p).trans
      (congrArg (fun x => F2.sign ℂ (_ + x) • _)
        (sum_endSum (seamProblem b m T k t₁ t₂).H d (fun μ => rfl) E))

/-- The operator of the outcome has a definite value in every branch. -/
theorem seam_past (hk : k < m) (ht : t₁ < t₂) (ht₂ : t₂ ≤ T + 1)
    (E : Finset (seamCircuit b m T k t₁ t₂).Mech) (p : (seamCircuit b m T k t₁ t₂).Branch E) :
    (seamCircuit b m T k t₁ t₂).noisyKraus E p * Pauli.toMatrix (startOp b.other
        (seamStartParity b k t₁ t₂ b.other (vertexFun (seamPast k t₁)))) =
      F2.sign ℂ (seamMask b m T k t₁ t₂ b.other (vertexFun (seamPast k t₁)) ⬝ᵥ
        (seamCircuit b m T k t₁ t₂).outcomes E p +
          ((windowProblem b.other b m T k t₁ t₂).L *ᵥ F2.indicator E) 2) •
        (seamCircuit b m T k t₁ t₂).noisyKraus E p := by
  have h1 := seam_heisenberg ht ht₂ (isSeamFun_past (b := b) hk ht) E p
  rw [seamEndOp_past ht ht₂, map_one, Matrix.one_mul] at h1
  exact eq_sgn_smul (h1.trans (congrArg (fun x => F2.sign ℂ (_ + x) • _)
    (sum_endSum (windowProblem b.other b m T k t₁ t₂).L 2 (fun μ => rfl) E)))

/-- **For all faults, the joint measurement in one circuit is the ideal measurement of `Z₁ Z₂`
followed by logical flips.** The flips depend only on the faults. -/
theorem seamGadget_comp_encoder (hk : k < m) (ht : t₁ < t₂) (ht₂ : t₂ ≤ T + 1)
    (hV : IsSeamEncoder b m T k V) (E : Finset (seamCircuit b m T k t₁ t₂).Mech) :
    (seamGadget dec dec').decode E ∘ₗ sandwich V V =
      flipMap (seamRest dec dec' E 0) (seamRest dec dec' E 1) (seamRest dec dec' E 2)
        (seamRest dec dec' E 3) ∘ₗ measureZZ := by
  have hab : b.other ≠ b := by cases b <;> decide
  have h₁ := fun p => (seam_move_read ht ht₂ 0 (isSeamFun_boundaryA _ (Or.inl hab)) E p).trans
    (congrArg (fun x => F2.sign ℂ x • _)
      (sum_endSum (windowProblem b.other b m T k t₁ t₂).L 0 (fun μ => rfl) E))
  have h₂ := fun p => (seam_move_read ht ht₂ 1 (isSeamFun_boundaryB hk) E p).trans
    (congrArg (fun x => F2.sign ℂ x • _)
      (sum_endSum (windowProblem b.other b m T k t₁ t₂).L 1 (fun μ => rfl) E))
  have h₃ := fun p => (seam_move_read ht ht₂ 0 (isSeamFun_boundaryA _ (Or.inr rfl)) E p).trans
    (congrArg (fun x => F2.sign ℂ x • _) (sum_endSum (seamProblem b m T k t₁ t₂).L 0 (fun μ => rfl)
      E))
  have key := JointGadget.decode_comp_encoder (G := seamGadget dec dec') (E := E)
    (r := ![((windowProblem b.other b m T k t₁ t₂).L *ᵥ F2.indicator E) 0,
        ((windowProblem b.other b m T k t₁ t₂).L *ᵥ F2.indicator E) 1,
        ((seamProblem b m T k t₁ t₂).L *ᵥ F2.indicator E) 0,
        ((windowProblem b.other b m T k t₁ t₂).L *ᵥ F2.indicator E) 2])
    hV.encoder.logical (fun φ hφ p d => seam_chk_mulVec ht ht₂ (hV.input hφ) E p d) h₁ h₂ h₃
    (seam_past hk ht ht₂ E) (isSign_startOp _ _) (isSign_startOp _ _) (startOp_mul_comm _ _ _)
    (startOp_mul_comm _ _ _) (preserved_mul_past hk) fun φ hφ => by
      rw [← map_mul, ← startOp_add]
      exact Fixes.mulVec_eq (by rw [add_comm]; exact (hV.input hφ).fixes_past hk ht)
  exact key.trans (congrArg (fun r : Fin 4 → F2 =>
    flipMap (r 0) (r 1) (r 2) (r 3) ∘ₗ measureZZ) (corr_add_flips E))

/-! ### The noisy joint measurement -/

/-- The distribution of the faults: every operation of the circuit fails with probability `p`, by a
uniformly random Pauli error. -/
noncomputable def seamWeight (b : CheckBasis) (m T k t₁ t₂ : ℕ) (p : ℝ) :
    Finset (seamCircuit b m T k t₁ t₂).Mech → ℝ :=
  (seamCircuit b m T k t₁ t₂).depolWeight (strength p p)

theorem isLocalStochastic_seamWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLocalStochastic (seamWeight b m T k t₁ t₂ p)
      ((seamCircuit b m T k t₁ t₂).faultRate (strength p p)) :=
  (seamCircuit b m T k t₁ t₂).isLocalStochastic_depolWeight (strength_nonneg hp0 hp0)
    fun n => by unfold strength; split_ifs <;> linarith

/-- **The joint measurement in one circuit** on two logical qubits: encoding, the noisy circuit with
separate rounds, merge, and separate rounds, and the decoding, averaged over the faults. -/
noncomputable def seamMeasurement (p : ℝ) (dec : Decoder (windowProblem b.other b m T k t₁ t₂))
    (dec' : Decoder (seamProblem b m T k t₁ t₂)) (V : Matrix (Qubit m T → F2) (F2 × F2) ℂ) :
    Matrix (F2 × F2) (F2 × F2) ℂ →ₗ[ℂ] Matrix (F2 × F2 × F2) (F2 × F2 × F2) ℂ :=
  ∑ E, (seamWeight b m T k t₁ t₂ p E : ℂ) • ((seamGadget dec dec').decode E ∘ₗ sandwich V V)

/-- **The joint measurement in one circuit is the ideal measurement of `Z₁ Z₂` followed by random
logical flips.** -/
theorem seamMeasurement_eq (p : ℝ) (hk : k < m) (ht : t₁ < t₂) (ht₂ : t₂ ≤ T + 1)
    (hV : IsSeamEncoder b m T k V) : seamMeasurement p dec dec' V =
      flippedMeasurement (seamWeight b m T k t₁ t₂ p) (seamRest dec dec') :=
  sum_congr rfl fun E _ => by rw [seamGadget_comp_encoder hk ht ht₂ hV E]

/-- **The logical failure probability**: some logical flip remains after the correction. -/
noncomputable def seamFail (p : ℝ) (dec : Decoder (windowProblem b.other b m T k t₁ t₂))
    (dec' : Decoder (seamProblem b m T k t₁ t₂)) : ℝ :=
  ∑ E with seamRest dec dec' E ≠ 0, seamWeight b m T k t₁ t₂ p E

/-- The bound for the logical failure probability. -/
noncomputable def seamBound (m T k t₁ t₂ : ℕ) (p : ℝ) : ℝ :=
  5 * (T + 2) * (m + 1) * √(p * 980) ^ (k + 1) / (1 - √(p * 980)) +
    5 * (T + 2) * (m + 1) * √(p * 980) ^ (m - k) / (1 - √(p * 980)) +
    5 * (T + 2) * (m + 1) * √(p * 1150) ^ (m + 1) / (1 - √(p * 1150)) +
    5 * (t₁ + 1) * (m + 1) * √(p * 980) ^ min (t₂ - t₁) (min (k + 1) (m - k)) /
      (1 - √(p * 980))

/-- **The logical failure probability of the joint measurement in one circuit** (circuit-level
noise). Two patches of distances `k + 1` and `m - k` run `T + 1` rounds and are merged in
`t₂ - t₁` of them, and every operation fails with probability `p < 1/1150`. The failure probability
is at most the sum of

* `5 (T + 2) (m + 1) (ρ ^ (k + 1) + ρ ^ (m - k)) / (1 - ρ)`, `ρ = √(980 p)`, for `Z₁` and `Z₂`,
* `5 (T + 2) (m + 1) ρ' ^ (m + 1) / (1 - ρ')`, `ρ' = √(1150 p)`, for `X₁ X₂`, and
* `5 (t₁ + 1) (m + 1) ρ ^ min (t₂ - t₁) (k + 1) (m - k) / (1 - ρ)`, for the outcome. -/
theorem seamFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 1150) (hk1 : 1 ≤ k) (hk2 : k + 2 ≤ m)
    (ht : t₁ < t₂) (hdec : IsWindowDecoder p dec) (hdec' : IsSeamDecoder p dec') :
    seamFail p dec dec' ≤ seamBound m T k t₁ t₂ p := by
  classical
  have hp2 : p < 1 / 980 := by linarith
  have hw := isLocalStochastic_seamWeight (b := b) (m := m) (T := T) (k := k) (t₁ := t₁)
    (t₂ := t₂) hp.le (by linarith)
  have hab : b.other ≠ b := by cases b <;> decide
  have hρ1 : √(p * 980) < 1 :=
    (Real.sqrt_lt_sqrt (by positivity) (by linarith)).trans_eq Real.sqrt_one
  have hwin := fun j => windowFail_le hab hk1 hk2 ht hp hp2 hw hdec j
  have hcard := fun j => card_windowVertices_le (m := m) (T := T) (t₁ := t₁) (k := k) j
  -- the bounds for the observables of the measured basis in closed form
  have hbound : ∀ (j : Fin 3) (c : ℝ), (#(windowVertices m T t₁ k j) : ℝ) ≤ c →
      (#(windowVertices m T t₁ k j) : ℝ) *
        (5 * √(p * 980) ^ windowDist m k t₁ t₂ j / (1 - √(p * 980))) ≤
          5 * c * √(p * 980) ^ windowDist m k t₁ t₂ j / (1 - √(p * 980)) := by
    intro j c hc
    have h0 : 0 ≤ 5 * √(p * 980) ^ windowDist m k t₁ t₂ j / (1 - √(p * 980)) :=
      div_nonneg (by positivity) (by linarith)
    refine (mul_le_mul_of_nonneg_right hc h0).trans_eq ?_
    ring
  have h0 := (hwin 0).trans (hbound 0 ((T + 2) * (m + 1)) (by exact_mod_cast hcard 0))
  have h1 := (hwin 1).trans (hbound 1 ((T + 2) * (m + 1)) (by exact_mod_cast hcard 1))
  have h2 := (hwin 2).trans (hbound 2 ((t₁ + 1) * (m + 1)) (by exact_mod_cast hcard 2))
  have h3 := preservedSeamFail_le (by omega : 1 ≤ m) ht hp hp0 hw hdec'
  unfold seamFail
  rw [sum_filter_eq_eventProb]
  refine (eventProb_le_sum hw.nonneg (univ : Finset (Fin 4))
    (fun j E => seamRest dec dec' E j ≠ 0) (fun E hE => ?_) (fun j _ => le_rfl)).trans ?_
  · obtain ⟨j, hj⟩ := Function.ne_iff.1 hE
    exact ⟨j, mem_univ _, hj⟩
  · rw [Fin.sum_univ_four]
    have h3' : (eventProb (seamWeight b m T k t₁ t₂ p) fun E => seamRest dec dec' E 2 ≠ 0) ≤ _ :=
      (eventProb_mono hw.nonneg fun E h h' => h (congrFun h' 0)).trans h3
    refine (add_le_add (add_le_add (add_le_add h0 h1) h3') h2).trans_eq ?_
    unfold seamBound
    simp only [← mul_assoc]
    rfl

/-- **The joint measurement in one circuit is ideal except with the logical failure probability.**
By `IsFaulty.comp` such operations can be composed. -/
theorem isFaulty_seamMeasurement {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hk : k < m) (ht : t₁ < t₂)
    (ht₂ : t₂ ≤ T + 1) (hV : IsSeamEncoder b m T k V) :
    IsFaulty (seamFail p dec dec') (seamMeasurement p dec dec' V) measureZZ := by
  have hw := isLocalStochastic_seamWeight (b := b) (m := m) (T := T) (k := k) (t₁ := t₁)
    (t₂ := t₂) hp0 hp1
  rw [seamMeasurement_eq p hk ht ht₂ hV]
  exact isFaulty_of_flips hw.nonneg hw.sum_eq_one

/-- **The joint measurement in one circuit is close to the ideal measurement** in the diamond
norm. -/
theorem diamondNorm_seamMeasurement_sub_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 1150) (hk1 : 1 ≤ k)
    (hk2 : k + 2 ≤ m) (ht : t₁ < t₂) (ht₂ : t₂ ≤ T + 1) (hdec : IsWindowDecoder p dec)
    (hdec' : IsSeamDecoder p dec') (hV : IsSeamEncoder b m T k V) :
    diamondNorm (seamMeasurement p dec dec' V - measureZZ) ≤ 2 * seamBound m T k t₁ t₂ p := by
  have hw := isLocalStochastic_seamWeight (b := b) (m := m) (T := T) (k := k) (t₁ := t₁)
    (t₂ := t₂) hp.le (by linarith)
  rw [seamMeasurement_eq p (by omega) ht ht₂ hV]
  exact (diamondNorm_flips_sub_le hw.nonneg hw.sum_eq_one).trans
    (mul_le_mul_of_nonneg_left (seamFail_le hp hp0 hk1 hk2 ht hdec hdec') two_pos.le)

end FowlerCircuit
