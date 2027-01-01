/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.ParityGadget
import FTQCLean.FT.Surface.LatticeSurgery.MergeSplit.StripOperators

/-!
# Several joint measurements in one circuit

A row of patches of the surface code runs `T + 1` rounds of error correction under circuit-level
noise. At every seam `c` the two patches next to it are merged in the rounds `W.t₁ c ≤ r < W.t₂ c`.
The merges can overlap or follow each other in any order. There is no ideal operation between them:
all merges, the noisy preparations and measurements of the qubits of the seams, and all rounds
before, between and after the merges are one noisy circuit, and its syndrome is decoded at once.

* `stripMeasurement`: the encoding, the noisy circuit, and the decoding, as a map of the logical
  qubits.
* `stripMeasurement_eq`: this is the ideal measurement of `Z Z` for all pairs of neighbouring
  patches, followed by random logical flips.
* `stripFail_le`: **the logical failure probability**.
* `isFaulty_stripMeasurement`, `diamondNorm_stripMeasurement_sub_le`: the circuit is close to the
  ideal measurements.

`SeamGadget.lean` treats one merge of two patches.

## What is not proved

* The input at the start of the first round is encoded without errors, and the checks after the last
  round are measured without errors. The data qubits do not wait in the last step.
* Every seam is merged once.
* All measured products are of the same type and between neighbours in a row. Products of more
  logical operators need a different layout.
* The distances of all patches are at least two.
-/

open Finset Matrix FTQCLean.Semantics QuantumCircuit ComposableFT IndependentNoise LogicalQubits
  FaultyOperation ParityMeasurement ParityGadget
open scoped ComplexOrder

namespace FowlerCircuit.Strip

variable {m T : ℕ} {a b : CheckBasis} {W : Windows}

/-! ### Patches and seams -/

/-- **The patches of the strip**, by their last columns. -/
abbrev Patch (m : ℕ) (W : Windows) : Type := {c : Fin (m + 1) // c.val = m ∨ W.cut c}

/-- **The seams of the strip.** -/
abbrev Seam (m : ℕ) (W : Windows) : Type := {c : Fin m // W.cut c}

noncomputable instance : Fintype (Patch m W) := by
  classical
  exact Subtype.fintype _

noncomputable instance : Fintype (Seam m W) := by
  classical
  exact Subtype.fintype _

/-- The last patch. -/
def lastPatch (m : ℕ) (W : Windows) : Patch m W := ⟨Fin.last m, Or.inl rfl⟩

/-- The patch before a seam. -/
def Seam.left (c : Seam m W) : Patch m W := ⟨c.val.castSucc, Or.inr c.property⟩

/-- The patch after a seam. -/
noncomputable def Seam.right (c : Seam m W) : Patch m W :=
  ⟨⟨W.next m c.val, Nat.lt_succ_of_le (W.next_spec c.val.isLt).2.1⟩,
    (W.next_spec c.val.isLt).1.2⟩

/-- **The measured parities**: `Z Z` for the two patches next to every seam. -/
noncomputable def pairMatrix (m : ℕ) (W : Windows) : Matrix (Seam m W) (Patch m W) F2 :=
  of fun c q => (if q = c.left then 1 else 0) + if q = c.right then 1 else 0

theorem pairMatrix_mulVec (x : Patch m W → F2) (c : Seam m W) :
    (pairMatrix m W *ᵥ x) c = x c.left + x c.right := by
  change ∑ q, ((if q = c.left then 1 else 0) + if q = c.right then 1 else 0) * x q = _
  simp only [add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq', mem_univ, ite_true]

/-- A vector without parities is constant. -/
theorem eq_last_of_pairMatrix {w : Patch m W → F2} (h : pairMatrix m W *ᵥ w = 0) (q : Patch m W) :
    w q = w (lastPatch m W) := by
  obtain ⟨n, hn⟩ : ∃ n, m - q.val.val = n := ⟨_, rfl⟩
  induction n using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    have hq := q.val.isLt
    rcases q.property with h1 | h1
    · exact congrArg w (Subtype.ext (Fin.ext h1))
    · by_cases h2 : q.val.val = m
      · exact congrArg w (Subtype.ext (Fin.ext h2))
      set c : Seam m W := ⟨⟨q.val.val, by omega⟩, h1⟩ with hc
      have h3 : w c.left + w c.right = 0 := (pairMatrix_mulVec w c).symm.trans (congrFun h c)
      have h4 : c.left = q := rfl
      have h5 := (W.next_spec c.val.isLt).1.1
      have h6 : w q = w c.right := by
        have h7 : ∀ x y : F2, x + y = 0 → x = y := by decide
        rw [← h4]
        exact h7 _ _ h3
      rw [h6]
      exact ih (m - W.next m c.val) (by simp only [hc] at h5 ⊢; omega) c.right rfl

/-! ### Products of operators -/

section Products

variable {κ l : Type} [Fintype κ]

theorem mul_diagonal_sgn [Fintype l] [DecidableEq l] {n : Type} (V : Matrix n l ℂ) (f g : l → F2) :
    V * diagonal (fun x => F2.sign ℂ (f x)) * diagonal (fun x => F2.sign ℂ (g x)) =
      V * diagonal fun x => F2.sign ℂ (g x + f x) := by
  rw [Matrix.mul_assoc, diagonal_mul_diagonal]
  congr 2
  funext x
  rw [F2.sign_add, mul_comm]

/-- Products of operators that act as signs behind an encoder. -/
theorem startOp_sum_mul [Fintype l] [DecidableEq l] {r : κ → Qubit m T → F2} {y : κ → l → F2}
    {V : Matrix (Qubit m T → F2) l ℂ}
    (h : ∀ c, Pauli.toMatrix (startOp a (r c)) * V = V * diagonal fun x => F2.sign ℂ (y c x))
    (v : κ → F2) : Pauli.toMatrix (startOp a (∑ c, v c • r c)) * V =
      V * diagonal fun x => F2.sign ℂ (∑ c, v c * y c x) := by
  classical
  suffices H : ∀ s : Finset κ, Pauli.toMatrix (startOp a (∑ c ∈ s, v c • r c)) * V =
      V * diagonal fun x => F2.sign ℂ (∑ c ∈ s, v c * y c x) from H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [startOp_zero]
  | insert c s hc ih =>
    rw [sum_insert hc, startOp_add, map_mul, Matrix.mul_assoc, ih, ← Matrix.mul_assoc]
    simp only [sum_insert hc]
    rcases F2.eq_zero_or_eq_one (v c) with h0 | h0
    · simp only [h0, zero_smul, zero_mul, zero_add, startOp_zero, map_one, Matrix.one_mul]
    · simp only [h0, one_smul, one_mul]
      rw [h, mul_diagonal_sgn]
      simp only [add_comm]

/-- Products of operators that move through a matrix up to signs. -/
theorem startOp_sum_move {r r' : κ → Qubit m T → F2} {e : κ → F2}
    {K : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ}
    (h : ∀ c, Pauli.toMatrix (startOp a (r c)) * K =
      F2.sign ℂ (e c) • (K * Pauli.toMatrix (startOp a (r' c)))) (v : κ → F2) :
    Pauli.toMatrix (startOp a (∑ c, v c • r c)) * K =
      F2.sign ℂ (v ⬝ᵥ e) • (K * Pauli.toMatrix (startOp a (∑ c, v c • r' c))) := by
  classical
  suffices H : ∀ s : Finset κ, Pauli.toMatrix (startOp a (∑ c ∈ s, v c • r c)) * K =
      F2.sign ℂ (∑ c ∈ s, v c * e c) • (K * Pauli.toMatrix (startOp a (∑ c ∈ s,
        v c • r' c))) from H univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [startOp_zero]
  | insert c s hc ih =>
    rw [sum_insert hc, sum_insert hc, sum_insert hc, startOp_add, startOp_add, map_mul, map_mul,
      Matrix.mul_assoc, ih, F2.sign_add, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
    rcases F2.eq_zero_or_eq_one (v c) with h0 | h0
    · simp only [h0, zero_smul, zero_mul, F2.sign_zero, one_mul, startOp_zero, map_one,
        Matrix.mul_one]
    · simp only [h0, one_smul, one_mul]
      rw [h, Matrix.smul_mul, smul_smul, mul_comm (F2.sign ℂ _) (F2.sign ℂ _)]

/-- Products of operators that have definite values behind a matrix. -/
theorem startOp_sum_value {r : κ → Qubit m T → F2} {e : κ → F2}
    {K : Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ}
    (h : ∀ c, K * Pauli.toMatrix (startOp a (r c)) = F2.sign ℂ (e c) • K) (v : κ → F2) :
    K * Pauli.toMatrix (startOp a (∑ c, v c • r c)) = F2.sign ℂ (v ⬝ᵥ e) • K := by
  have h1 := startOp_sum_move (a := a) (r := fun _ : κ => (0 : Qubit m T → F2)) (r' := r) (e := e)
    (K := K) (fun c => by
      rw [startOp_zero, map_one, Matrix.one_mul]
      exact eq_sgn_smul (h c)) v
  simp only [smul_zero, sum_const_zero, startOp_zero, map_one, Matrix.one_mul] at h1
  exact eq_sgn_smul h1

end Products

/-! ### Encoders -/

/-- The last column of qubits `h` of a patch. -/
def patchParity (q : Patch m W) : Qubit m T → F2 := columnParity fun X => if X = q.val then 1 else 0

/-- The products of the logical operators of the measured basis. -/
noncomputable def logicalZ (b : CheckBasis) (m T : ℕ) (W : Windows) (u : Patch m W → F2) :
    Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ :=
  Pauli.toMatrix (startOp b.other (∑ q, u q • patchParity q))

/-- The products of the logical operators of the preserved basis that commute with all measured
parities: only the product over all patches, the row `h 0 Y` of the whole strip. -/
noncomputable def logicalX (b : CheckBasis) (m T : ℕ) (W : Windows) (w : Patch m W → F2) :
    Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ :=
  Pauli.toMatrix (startOp b (w (lastPatch m W) • obsParity))

/-- The operators that the outcomes of the merges measure. -/
noncomputable def measuredOp (b : CheckBasis) (m T : ℕ) (W : Windows) (v : Seam m W → F2) :
    Matrix (Qubit m T → F2) (Qubit m T → F2) ℂ :=
  Pauli.toMatrix (startOp b.other
    (∑ c, v c • stripStart b W b.other (vertexFun (pastSet m W c.val))))

/-- **An encoder of one qubit in every patch**, with the qubits of the seams in the state `|0⟩` of
the preserved basis `b`. -/
structure IsStripEncoder (b : CheckBasis) (m T : ℕ) (W : Windows)
    (V : Matrix (Qubit m T → F2) (Patch m W → F2) ℂ) : Prop where
  /-- It is an isometry. -/
  isometry : Vᴴ * V = 1
  /-- The logical operator of a patch in the measured basis acts as `Z`. -/
  z : ∀ q, Pauli.toMatrix (startOp b.other (patchParity q)) * V =
    V * diagonal fun x => F2.sign ℂ (x q)
  /-- The row of the whole strip in the preserved basis acts as the product of all `X`. -/
  x : Pauli.toMatrix (startOp b obsParity) * V = V * shift 1
  /-- The encoded states are inputs of the circuit. -/
  input : ∀ φ, IsStripInput b m T W (V *ᵥ φ)

variable {V : Matrix (Qubit m T → F2) (Patch m W → F2) ℂ}

theorem shift_zero {P : Type} [Fintype P] [DecidableEq (P → F2)] :
    (shift 0 : Matrix (P → F2) (P → F2) ℂ) = 1 := by
  ext i j
  simp [shift, Matrix.one_apply]

theorem seam_fixes_past (hW : W.Valid T) {ψ : (Qubit m T → F2) → ℂ} (h : IsStripInput b m T W ψ)
    (c : Seam m W) :
    Pauli.toMatrix (startOp b.other (stripStart b W b.other (vertexFun (pastSet m W c.val)))) *ᵥ ψ =
      (Pauli.toMatrix (startOp b.other (patchParity c.left)) *
        Pauli.toMatrix (startOp b.other (patchParity c.right))) *ᵥ ψ := by
  rw [← map_mul, ← startOp_add]
  refine Fixes.mulVec_eq ?_
  have h1 := h.fixes_past hW c.property c.val.isLt
  have h2 : (patchParity c.left + patchParity c.right : Qubit m T → F2) =
      columnParity fun X => (if X = c.val.val then 1 else 0) +
        if X = W.next m c.val then 1 else 0 := (columnParity_add _ _).symm
  rw [h2]
  exact h1

/-- An encoder of the strip is an encoder for the measurement of the parities. -/
theorem IsStripEncoder.parity (hW : W.Valid T) (hV : IsStripEncoder b m T W V) :
    IsParityEncoder (pairMatrix m W) (logicalZ b m T W) (logicalX b m T W) (measuredOp b m T W)
      V where
  isometry := hV.isometry
  z u := startOp_sum_mul hV.z u
  x w hw := by
    unfold logicalX
    have h1 : w = fun _ => w (lastPatch m W) := funext fun q => eq_last_of_pairMatrix hw q
    rcases F2.eq_zero_or_eq_one (w (lastPatch m W)) with h0 | h0
    · rw [h0] at h1 ⊢
      rw [zero_smul, startOp_zero, map_one, Matrix.one_mul, h1]
      exact (Matrix.mul_one V).symm.trans (congrArg (V * ·) shift_zero.symm)
    · rw [h0] at h1 ⊢
      rw [one_smul, hV.x, h1]
      rfl
  m v := by
    refine startOp_sum_mul (y := fun c x => (pairMatrix m W *ᵥ x) c) (fun c => ?_) v
    refine ext_of_mulVec_single fun x => ?_
    rw [← mulVec_mulVec, seam_fixes_past hW (hV.input _) c, mulVec_mulVec, Matrix.mul_assoc,
      hV.z, ← Matrix.mul_assoc, hV.z, mul_diagonal_sgn]
    simp only [pairMatrix_mulVec, add_comm]

/-! ### The circuit as a measurement of parities -/

/-- The sets on which the observables are read: the outcomes of the merges and the logical operators
of the patches. -/
def stripSets (m : ℕ) (W : Windows) : Seam m W ⊕ Patch m W → Set (ℤ × ℤ × ℤ) :=
  Sum.elim (fun c => pastSet m W c.val) fun q => sideSet q.val

/-- **The joint measurements in one circuit.** The syndrome consists of the detectors of the
measured basis `b.other` and of the preserved basis `b`. Each decoder uses the detectors of its
basis. -/
noncomputable def stripGadget (dec : Decoder (stripProblem b.other b m T W (stripSets m W)))
    (dec' : Decoder (seamProblem b m T W)) :
    ParityGadget (Qubit m T) (Patch m W) (Seam m W) (StripDet m T W ⊕ Det m T) where
  C := seamCircuit b m T W
  chk := Sum.elim (fun d => stripEndOp b m T W b.other (vertexFun {detPos d.val}))
    fun d => stripEndOp b m T W b (vertexFun {detPos d})
  par := Sum.elim (fun d => stripMask b m T W b.other (vertexFun {detPos d.val}))
    fun d => stripMask b m T W b (vertexFun {detPos d})
  out c := stripMask b m T W b.other (vertexFun (pastSet m W c.val))
  Z := logicalZ b m T W
  X := logicalX b m T W
  corrOut s c := ((stripProblem b.other b m T W (stripSets m W)).L *ᵥ
    dec.decode fun d => s (.inl d)) (.inl c)
  corrZ s q := ((stripProblem b.other b m T W (stripSets m W)).L *ᵥ
    dec.decode fun d => s (.inl d)) (.inr q)
  corrX s := Pi.single (lastPatch m W)
    (((seamProblem b m T W).L *ᵥ dec'.decode fun d => s (.inr d)) 0)

/-- **The logical flips that remain after the correction**: those of the outcomes, of the operators
`Z`, and of the product of all operators `X`. -/
noncomputable def stripRest (dec : Decoder (stripProblem b.other b m T W (stripSets m W)))
    (dec' : Decoder (seamProblem b m T W)) (E : Finset (seamCircuit b m T W).Mech) :
    (Seam m W → F2) × (Patch m W → F2) × (Patch m W → F2) :=
  let v := (stripProblem b.other b m T W (stripSets m W)).L *ᵥ (F2.indicator E +
    dec.decode ((stripProblem b.other b m T W (stripSets m W)).H *ᵥ F2.indicator E))
  let v' := (seamProblem b m T W).L *ᵥ (F2.indicator E +
    dec'.decode ((seamProblem b m T W).H *ᵥ F2.indicator E))
  (fun c => v (.inl c), fun q => v (.inr q), Pi.single (lastPatch m W) (v' 0))

variable {dec : Decoder (stripProblem b.other b m T W (stripSets m W))}
  {dec' : Decoder (seamProblem b m T W)}

open Classical in
/-- The flips of a parity by the faults, from the incidence of the links. -/
theorem sum_endSum {R : Type} (M : Matrix R (seamCircuit b m T W).Mech F2)
    (i : R) {P : Set (ℤ × ℤ × ℤ)}
    (hM : ∀ μ, M i μ = (seamLab b m T W a μ).elim 0 (Sym2.incidence P))
    (E : Finset (seamCircuit b m T W).Mech) :
    ∑ μ ∈ E, (seamLab b m T W a μ).elim 0 (endSum (vertexFun P)) =
      (M *ᵥ F2.indicator E) i := by
  rw [F2.mulVec_indicator_apply]
  refine sum_congr rfl fun μ _ => ?_
  rw [hM]
  cases seamLab b m T W a μ with
  | none => rfl
  | some e =>
    rw [Option.elim_some, Option.elim_some, ← endSum_ite]
    unfold vertexFun
    congr!

theorem vertexFun_side (c : ℕ) (t : ℤ) (X : ℕ) (Y : ℤ) :
    vertexFun (sideSet c) (t, X, Y) = if X ≤ c then 1 else 0 := by
  have h : ((t, (X : ℤ), Y) ∈ sideSet c) ↔ X ≤ c := Int.ofNat_le
  by_cases hX : X ≤ c
  · rw [ite_eq_left hX]
    exact ite_eq_left (h.2 hX)
  · rw [ite_eq_right hX]
    exact ite_eq_right (mt h.1 hX)

theorem vertexFun_boundaryA (t : ℤ) (X : ℕ) (Y : ℤ) :
    vertexFun boundaryA (t, X, Y) = if X = 0 then 1 else 0 := by
  have h : ((t, (X : ℤ), Y) ∈ boundaryA) ↔ X = 0 := Int.natCast_eq_zero
  by_cases hX : X = 0
  · rw [ite_eq_left hX]
    exact ite_eq_left (h.2 hX)
  · rw [ite_eq_right hX]
    exact ite_eq_right (mt h.1 hX)

theorem isStripFun_side (c : ℕ) : IsStripFun m W (vertexFun (sideSet c)) :=
  ⟨⟨vertexFun (sideSet c) (0, 0, 0), fun _ _ => rfl⟩,
    ⟨vertexFun (sideSet c) (0, (m : ℤ) + 1, 0), fun _ _ => rfl⟩,
    fun k _ => ⟨vertexFun (sideSet c) (0, (k : ℤ) + 1, 0), fun _ _ _ => rfl⟩,
    fun k _ => ⟨vertexFun (sideSet c) (0, (k : ℤ) + 1, 0), fun _ _ _ => rfl⟩⟩

/-- **The logical operator of a patch moves through the noisy circuit** with a sign that depends
only on the faults. -/
theorem side_move (hW : W.Valid T) (q : Patch m W) (E : Finset (seamCircuit b m T W).Mech)
    (p : (seamCircuit b m T W).Branch E) :
    Pauli.toMatrix (startOp b.other (patchParity q)) * (seamCircuit b m T W).noisyKraus E p =
      F2.sign ℂ (((stripProblem b.other b m T W (stripSets m W)).L *ᵥ F2.indicator E) (.inr q)) •
        ((seamCircuit b m T W).noisyKraus E p *
          Pauli.toMatrix (startOp b.other (patchParity q))) := by
  have hab : b.other ≠ b := by cases b <;> decide
  have h := strip_heisenberg hW ((isStripFun_side (m := m) (W := W) q.val).isSeamFun hab) E p
  have hF : (columnParity (fun X => (if X ≤ q.val.val then (1 : F2) else 0) +
      if X + 1 ≤ q.val.val then 1 else 0) : Qubit m T → F2) = patchParity q := by
    refine congrArg columnParity (funext fun X => ?_)
    split_ifs <;> first | rfl | (exfalso; omega)
  rw [stripEndOp_column hW (vertexFun_side q.val), stripMask_column hW (vertexFun_side q.val),
    stripStart_column hW (vertexFun_side q.val), hF, zero_dotProduct, zero_add] at h
  exact h.trans (congrArg (fun x => F2.sign ℂ x • _)
    (sum_endSum (stripProblem b.other b m T W (stripSets m W)).L (.inr q) (fun μ => rfl) E))

/-- **The preserved operator moves through the noisy circuit** with a sign that depends only on the
faults. -/
theorem preserved_move (hW : W.Valid T) (E : Finset (seamCircuit b m T W).Mech)
    (p : (seamCircuit b m T W).Branch E) :
    Pauli.toMatrix (startOp b obsParity) * (seamCircuit b m T W).noisyKraus E p =
      F2.sign ℂ (((seamProblem b m T W).L *ᵥ F2.indicator E) 0) •
        ((seamCircuit b m T W).noisyKraus E p * Pauli.toMatrix (startOp b obsParity)) := by
  have h := strip_heisenberg hW (isSeamFun_preserved (b := b) (m := m) (T := T) (W := W)
    (f := vertexFun boundaryA) (c := vertexFun boundaryA (0, 0, 0))
    (c' := vertexFun boundaryA (0, (m : ℤ) + 1, 0)) (fun _ _ => rfl) fun _ _ => rfl) E p
  have hF : (columnParity (fun X => (if X = 0 then (1 : F2) else 0) +
      if X + 1 = 0 then 1 else 0) : Qubit m T → F2) = obsParity := by
    funext q
    cases q with
    | h X Y => exact add_zero _
    | _ => rfl
  rw [stripEndOp_column hW vertexFun_boundaryA, stripMask_column hW vertexFun_boundaryA,
    stripStart_column hW vertexFun_boundaryA, hF, zero_dotProduct, zero_add] at h
  exact h.trans (congrArg (fun x => F2.sign ℂ x • _)
    (sum_endSum (seamProblem b m T W).L 0 (fun μ => rfl) E))

/-- **The operator of an outcome has a definite value in every branch.** -/
theorem past_value (hW : W.Valid T) (c : Seam m W) (E : Finset (seamCircuit b m T W).Mech)
    (p : (seamCircuit b m T W).Branch E) :
    (seamCircuit b m T W).noisyKraus E p * Pauli.toMatrix (startOp b.other
        (stripStart b W b.other (vertexFun (pastSet m W c.val)))) =
      F2.sign ℂ (stripMask b m T W b.other (vertexFun (pastSet m W c.val)) ⬝ᵥ
        (seamCircuit b m T W).outcomes E p +
          ((stripProblem b.other b m T W (stripSets m W)).L *ᵥ F2.indicator E) (.inl c)) •
        (seamCircuit b m T W).noisyKraus E p := by
  have hab : b.other ≠ b := by cases b <;> decide
  have h := strip_heisenberg hW ((isStripFun_past hW c.property c.val.isLt).isSeamFun hab) E p
  rw [stripEndOp_past hW c.property, map_one, Matrix.one_mul] at h
  exact eq_sgn_smul (h.trans (congrArg (fun x => F2.sign ℂ (_ + x) • _)
    (sum_endSum (stripProblem b.other b m T W (stripSets m W)).L (.inl c) (fun μ => rfl) E)))

/-- A check that fixes the encoded states has a definite value in every branch. -/
theorem strip_eigen (hW : W.Valid T) {f : ℤ × ℤ × ℤ → F2} (hf : IsSeamFun b m T W a f)
    (hV : ∀ φ, Fixes a (V *ᵥ φ) (stripStart b W a f))
    (E : Finset (seamCircuit b m T W).Mech) (p : (seamCircuit b m T W).Branch E) :
    Pauli.toMatrix (stripEndOp b m T W a f) * ((seamCircuit b m T W).noisyKraus E p * V) =
      F2.sign ℂ (stripMask b m T W a f ⬝ᵥ (seamCircuit b m T W).outcomes E p +
        ∑ μ ∈ E, (seamLab b m T W a μ).elim 0 (endSum f)) •
          ((seamCircuit b m T W).noisyKraus E p * V) := by
  have h : Pauli.toMatrix (startOp a (stripStart b W a f)) * V = V :=
    ext_of_mulVec_single fun x => by
      rw [← mulVec_mulVec]
      exact hV _
  rw [← Matrix.mul_assoc, strip_heisenberg hW hf E p, Matrix.smul_mul, Matrix.mul_assoc, h]

/-- The final checks have definite values in every branch. -/
theorem strip_chk (hW : W.Valid T) (hV : IsStripEncoder b m T W V)
    (E : Finset (seamCircuit b m T W).Mech) (p : (seamCircuit b m T W).Branch E)
    (d : StripDet m T W ⊕ Det m T) :
    Pauli.toMatrix ((stripGadget dec dec').chk d) * ((seamCircuit b m T W).noisyKraus E p * V) =
      F2.sign ℂ ((stripGadget dec dec').par d ⬝ᵥ (seamCircuit b m T W).outcomes E p +
        Sum.elim ((stripProblem b.other b m T W (stripSets m W)).H *ᵥ F2.indicator E)
          ((seamProblem b m T W).H *ᵥ F2.indicator E) d) •
        ((seamCircuit b m T W).noisyKraus E p * V) := by
  have hab : b.other ≠ b := by cases b <;> decide
  rcases d with d | d
  · exact (strip_eigen hW ((isStripFun_det hW d).isSeamFun hab)
      (fun φ => (hV.input φ).fixes_det hW d) E p).trans (congrArg (fun x => F2.sign ℂ (_ + x) • _)
        (sum_endSum (stripProblem b.other b m T W (stripSets m W)).H d (fun μ => rfl) E))
  · have hside := vertexFun_det_side d
    exact (strip_eigen hW (isSeamFun_preserved hside.1 hside.2)
      (fun φ => (hV.input φ).fixes_preserved d) E p).trans (congrArg (fun x => F2.sign ℂ (_ + x) •
        _)
        (sum_endSum (seamProblem b m T W).H d (fun μ => rfl) E))

/-- The flips by the faults, before the correction. -/
noncomputable def faultFlips (b : CheckBasis) (m T : ℕ) (W : Windows)
    (E : Finset (seamCircuit b m T W).Mech) :
    (Seam m W → F2) × (Patch m W → F2) × (Patch m W → F2) :=
  (fun c => ((stripProblem b.other b m T W (stripSets m W)).L *ᵥ F2.indicator E) (.inl c),
    fun q => ((stripProblem b.other b m T W (stripSets m W)).L *ᵥ F2.indicator E) (.inr q),
    Pi.single (lastPatch m W) (((seamProblem b m T W).L *ᵥ F2.indicator E) 0))

theorem logicalZ_move (hW : W.Valid T) (E : Finset (seamCircuit b m T W).Mech)
    (p : (seamCircuit b m T W).Branch E) (u : Patch m W → F2) :
    logicalZ b m T W u * (seamCircuit b m T W).noisyKraus E p =
      F2.sign ℂ (u ⬝ᵥ (faultFlips b m T W E).2.1) •
        ((seamCircuit b m T W).noisyKraus E p * logicalZ b m T W u) :=
  startOp_sum_move (fun q => side_move hW q E p) u

theorem logicalX_move (hW : W.Valid T) (E : Finset (seamCircuit b m T W).Mech)
    (p : (seamCircuit b m T W).Branch E) (w : Patch m W → F2) :
    logicalX b m T W w * (seamCircuit b m T W).noisyKraus E p =
      F2.sign ℂ ((faultFlips b m T W E).2.2 ⬝ᵥ w) •
        ((seamCircuit b m T W).noisyKraus E p * logicalX b m T W w) := by
  have h : (faultFlips b m T W E).2.2 ⬝ᵥ w =
      w (lastPatch m W) * ((seamProblem b m T W).L *ᵥ F2.indicator E) 0 :=
    (single_dotProduct _ _ _).trans (mul_comm _ _)
  rw [h]
  unfold logicalX
  rcases F2.eq_zero_or_eq_one (w (lastPatch m W)) with h0 | h0
  · rw [h0, zero_smul, startOp_zero, map_one, Matrix.one_mul, Matrix.mul_one, zero_mul,
      F2.sign_zero,
      one_smul]
  · rw [h0, one_smul, one_mul]
    exact preserved_move hW E p

theorem measuredOp_value (hW : W.Valid T) (E : Finset (seamCircuit b m T W).Mech)
    (p : (seamCircuit b m T W).Branch E) (v : Seam m W → F2) :
    (seamCircuit b m T W).noisyKraus E p * measuredOp b m T W v =
      F2.sign ℂ (v ⬝ᵥ ((stripGadget dec dec').outcome E p + (faultFlips b m T W E).1)) •
        (seamCircuit b m T W).noisyKraus E p := by
  have h := startOp_sum_value (a := b.other) (K := (seamCircuit b m T W).noisyKraus E p)
    (fun c => past_value hW c E p) v
  exact h

theorem corr_add_faultFlips (E : Finset (seamCircuit b m T W).Mech) :
    let σ := Sum.elim ((stripProblem b.other b m T W (stripSets m W)).H *ᵥ F2.indicator E)
      ((seamProblem b m T W).H *ᵥ F2.indicator E)
    (stripGadget dec dec').corrOut σ + (faultFlips b m T W E).1 = (stripRest dec dec' E).1 ∧
      (stripGadget dec dec').corrZ σ + (faultFlips b m T W E).2.1 = (stripRest dec dec' E).2.1 ∧
      (stripGadget dec dec').corrX σ + (faultFlips b m T W E).2.2 = (stripRest dec dec' E).2.2 :=
  ⟨funext fun _ => mulVec_add_flips _ _ _ _, funext fun _ => mulVec_add_flips _ _ _ _,
    (Pi.single_add _ _ _).symm.trans (congrArg _ (mulVec_add_flips _ _ _ 0))⟩

/-- **For all faults, the circuit with several merges is the ideal measurement of `Z Z` for all
neighbouring patches, followed by logical flips.** The flips depend only on the faults. -/
theorem stripGadget_comp_encoder (hW : W.Valid T) (hV : IsStripEncoder b m T W V)
    (E : Finset (seamCircuit b m T W).Mech) :
    (stripGadget dec dec').decode (pairMatrix m W) E ∘ₗ sandwich V V =
      logicalFlip (stripRest dec dec' E).1 (stripRest dec dec' E).2.1 (stripRest dec dec' E).2.2 ∘ₗ
        parityMeasure (pairMatrix m W) := by
  have key := ParityGadget.decode_comp_encoder (G := stripGadget dec dec') (E := E)
    (d := (faultFlips b m T W E).1) (e := (faultFlips b m T W E).2.1)
    (g := (faultFlips b m T W E).2.2) (hV.parity hW) (fun p d => strip_chk hW hV E p d)
    (fun p u => logicalZ_move hW E p u) (fun p w _ => logicalX_move hW E p w)
    fun p v => measuredOp_value hW E p v
  obtain ⟨h1, h2, h3⟩ := corr_add_faultFlips (dec := dec) (dec' := dec') E
  rw [h1, h2, h3] at key
  exact key

/-! ### The noisy circuit -/

/-- The distribution of the faults: every operation of the circuit fails with probability `p`, by a
uniformly random Pauli error. -/
noncomputable def stripWeight (b : CheckBasis) (m T : ℕ) (W : Windows) (p : ℝ) :
    Finset (seamCircuit b m T W).Mech → ℝ :=
  (seamCircuit b m T W).depolWeight (strength p p)

theorem isLocalStochastic_stripWeight {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsLocalStochastic (stripWeight b m T W p)
      ((seamCircuit b m T W).faultRate (strength p p)) :=
  (seamCircuit b m T W).isLocalStochastic_depolWeight (strength_nonneg hp0 hp0)
    fun n => by unfold strength; split_ifs <;> linarith

/-- **The joint measurements in one circuit** on the logical qubits of the patches: encoding, the
noisy circuit with all merges, and the decoding, averaged over the faults. -/
noncomputable def stripMeasurement (p : ℝ)
    (dec : Decoder (stripProblem b.other b m T W (stripSets m W)))
    (dec' : Decoder (seamProblem b m T W)) (V : Matrix (Qubit m T → F2) (Patch m W → F2) ℂ) :
    Matrix (Patch m W → F2) (Patch m W → F2) ℂ →ₗ[ℂ]
      Matrix ((Seam m W → F2) × (Patch m W → F2)) ((Seam m W → F2) × (Patch m W → F2)) ℂ :=
  ∑ E, (stripWeight b m T W p E : ℂ) •
    ((stripGadget dec dec').decode (pairMatrix m W) E ∘ₗ sandwich V V)

/-- **The joint measurements in one circuit are the ideal measurements followed by random logical
flips.** -/
theorem stripMeasurement_eq (p : ℝ) (hW : W.Valid T) (hV : IsStripEncoder b m T W V) :
    stripMeasurement p dec dec' V =
      flippedParities (pairMatrix m W) (stripWeight b m T W p) (stripRest dec dec') :=
  sum_congr rfl fun E _ => by rw [stripGadget_comp_encoder hW hV E]

/-- **The logical failure probability**: some logical flip remains after the correction. -/
noncomputable def stripFail (p : ℝ) (dec : Decoder (stripProblem b.other b m T W (stripSets m W)))
    (dec' : Decoder (seamProblem b m T W)) : ℝ :=
  ∑ E with stripRest dec dec' E ≠ 0, stripWeight b m T W p E

/-- The bound for the logical failure probability. -/
noncomputable def stripBound (m T : ℕ) (W : Windows) (d : ℕ) (p : ℝ) : ℝ :=
  Fintype.card (Patch m W) *
      (5 * (T + 2) * (m + 1) * √(p * 980) ^ d / (1 - √(p * 980)) ^ 2) +
    ∑ c : Seam m W, (5 * (m + 1) * √(p * 980) ^ (W.t₂ c.val - W.t₁ c.val) /
        (1 - √(p * 980)) ^ 2 +
      5 * (W.t₁ c.val + 1) * (m + 1) * √(p * 980) ^ d / (1 - √(p * 980))) +
    5 * (T + 2) * (m + 1) * √(p * 1150) ^ (m + 1) / (1 - √(p * 1150))

/-- **The logical failure probability of several joint measurements in one circuit** (circuit-level
noise). The patches have the distances at least `d`, the circuit has `T + 1` rounds, the two patches
at the seam `c` are merged in `W.t₂ c - W.t₁ c` of them, and every operation fails with probability
`p < 1/1150`. With `ρ = √(980 p)` and `ρ' = √(1150 p)` the failure probability is at most the sum of

* `5 (T + 2) (m + 1) ρ ^ d / (1 - ρ) ^ 2` for every patch,
* `5 (m + 1) ρ ^ (t₂ - t₁) / (1 - ρ) ^ 2 + 5 (t₁ + 1) (m + 1) ρ ^ d / (1 - ρ)` for every outcome,
* `5 (T + 2) (m + 1) ρ' ^ (m + 1) / (1 - ρ')` for the product of all `X`. -/
theorem stripFail_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 1150) {d : ℕ} (hW : W.Spaced m T d)
    (hd : 2 ≤ d) (hdec : IsStripDecoder p dec) (hdec' : IsSeamDecoder p dec') :
    stripFail p dec dec' ≤ stripBound m T W d p := by
  classical
  have hp2 : p < 1 / 980 := by linarith
  have hw := isLocalStochastic_stripWeight (b := b) (m := m) (T := T) (W := W) hp.le (by linarith)
  have hab : b.other ≠ b := by cases b <;> decide
  have hm := hW.total
  have h1 := fun c : Seam m W =>
    pastFail_le hab hW hd hp hp2 hw hdec (.inl c) c.property rfl
  have h2 := fun q : Patch m W =>
    sideFail_le hab hW hd hp hp2 hw hdec (.inr q) q.property rfl
  have h3 := preservedSeamFail_le (by omega : 1 ≤ m) (hW.apart hd) hp hp0 hw hdec'
  unfold stripFail
  rw [sum_filter_eq_eventProb]
  refine (eventProb_le_sum hw.nonneg (univ : Finset ((Seam m W ⊕ Patch m W) ⊕ Unit))
    (fun j E => Sum.elim (fun j => ((stripProblem b.other b m T W (stripSets m W)).L *ᵥ
      (F2.indicator E + dec.decode ((stripProblem b.other b m T W (stripSets m W)).H *ᵥ
        F2.indicator E))) j ≠ 0) (fun _ => (seamProblem b m T W).L *ᵥ (F2.indicator E +
          dec'.decode ((seamProblem b m T W).H *ᵥ F2.indicator E)) ≠ 0) j)
    (fun E hE => ?_) (fun j _ => le_rfl)).trans ?_
  · by_contra h
    simp only [mem_univ, true_and, Sum.exists, Sum.elim_inl, Sum.elim_inr, not_or, not_exists,
      not_not] at h
    refine hE (Prod.ext (funext fun c => h.1.1 c) (Prod.ext (funext fun q => h.1.2 q) ?_))
    refine (congrArg (Pi.single (lastPatch m W)) (congrFun (h.2 ()) 0)).trans ?_
    exact Pi.single_zero _
  · rw [Fintype.sum_sum_type, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, univ_unique, sum_singleton]
    have h4 := sum_le_sum fun c (_ : c ∈ (univ : Finset (Seam m W))) => h1 c
    have h5 := sum_le_sum fun q (_ : q ∈ (univ : Finset (Patch m W))) => h2 q
    rw [sum_const, card_univ, nsmul_eq_mul] at h5
    refine (add_le_add (add_le_add h4 h5) h3).trans_eq ?_
    unfold stripBound
    rw [add_comm (∑ c : Seam m W, _)]

/-- **The joint measurements in one circuit are ideal except with the logical failure
probability.** -/
theorem isFaulty_stripMeasurement {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hW : W.Valid T)
    (hV : IsStripEncoder b m T W V) :
    IsFaulty (stripFail p dec dec') (stripMeasurement p dec dec' V)
      (parityMeasure (pairMatrix m W)) := by
  have hw := isLocalStochastic_stripWeight (b := b) (m := m) (T := T) (W := W) hp0 hp1
  rw [stripMeasurement_eq p hW hV]
  exact isFaulty_of_logicalFlips hw.nonneg hw.sum_eq_one

/-- **The joint measurements in one circuit are close to the ideal measurements** in the diamond
norm. -/
theorem diamondNorm_stripMeasurement_sub_le {p : ℝ} (hp : 0 < p) (hp0 : p < 1 / 1150) {d : ℕ}
    (hW : W.Spaced m T d) (hd : 2 ≤ d) (hdec : IsStripDecoder p dec) (hdec' : IsSeamDecoder p dec')
    (hV : IsStripEncoder b m T W V) :
    diamondNorm (stripMeasurement p dec dec' V - parityMeasure (pairMatrix m W)) ≤
      2 * stripBound m T W d p := by
  have hw := isLocalStochastic_stripWeight (b := b) (m := m) (T := T) (W := W) hp.le (by linarith)
  rw [stripMeasurement_eq p hW.valid hV]
  exact (diamondNorm_logicalFlips_sub_le hw.nonneg hw.sum_eq_one).trans
    (mul_le_mul_of_nonneg_left (stripFail_le hp hp0 hW hd hdec hdec') two_pos.le)

end FowlerCircuit.Strip
