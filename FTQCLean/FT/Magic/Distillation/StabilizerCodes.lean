/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.PreparedAncillaProtocol
import FTQCLean.FT.Magic.Distillation.CSSCodes

/-!
# Protocol 13.4 for every stabilizer code with one logical qubit, and every `t`

Gottesman, Protocol 13.4 (p. 239), with `Q` an arbitrary stabilizer code with one logical qubit
and distance at least `2 t + 1`. Every step after the first is a gadget of Theorem 13.2 with an
ancilla prepared by Shor's method (Theorem 13.1):

* error correction is Knill's gadget with a prepared Bell pair;
* the logical `|0⟩` is prepared by Shor's method;
* the logical Hadamard, the inverse of the logical phase gate, the `CNOT` between two blocks and
  the networks of logical `CNOT`s on the 15 blocks are teleported through prepared ancillas, the
  network being one Clifford gate of the 15 blocks;
* the logical `Z` is measured by repeated cat-state measurements (Lemma 13.5).

## Results

* `IsFTBlockGate.reindex`: relabelling the blocks of a fault-tolerant gate.
* `bitPermMat_mem_clifford`: the permutation matrix of an additive bijection of the bit strings
  is a Clifford gate.
* `exists_netClifford`: every network of `CNOT`s on the 15 blocks is a Clifford gate.
* `NetBranch`, `netBranch_isFTBlockGate`: the teleported network.
* `crossCNOTBlocks_eq_blkCX`: the `CNOT` between two blocks of one logical qubit.
* `Branch`, `Branch.toRound`, `Branch.isFTPrep`: Protocol 13.4 for every stabilizer code with one
  logical qubit and every `t`.
* `exists_branch`: the statement is not vacuous.
-/

open Finset Matrix

namespace Distill134

open QCode DistillGadget Distillation DistillSteps SteaneMagicT CliffordCat
open PauliFrame PauliFrame.ECCircuit PauliFrame.Ancilla HilbertMB.Stab
open StabProtocol.Multi.ShorPrepared

local notation "Q15" => {x : Fin 4 → ZMod 2 // x ≠ 0}

/-! ### Relabelling the blocks -/

section Reindex

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ}
  {L : Type} [Fintype L] [DecidableEq L] {D : QCode.IdealDecoder C t L}
  {B B' : Type} [Fintype B] [DecidableEq B] [Fintype B'] [DecidableEq B']

omit [Fintype ι] [DecidableEq ι] [∀ i, DecidableEq (X i)] [DecidableEq B] [DecidableEq B'] in
/-- A tensor product over the blocks `B`, read on the blocks `B'` relabelled along `e : B ≃ B'`,
is the tensor product of the relabelled factors. -/
theorem piKron_submatrix_comp_equiv {m n : Type} (e : B ≃ B') (f : B → Matrix m n ℂ) :
    (Matrix.piKron f).submatrix (fun x : B' → m => x ∘ e) (fun y : B' → n => y ∘ e) =
      Matrix.piKron fun b => f (e.symm b) := by
  ext x y
  simp only [Matrix.submatrix_apply, Matrix.piKron_apply, Function.comp_apply]
  exact Fintype.prod_equiv e _ _ fun b => by simp

/-- **Relabelling the blocks** of a fault-tolerant gate on several blocks. -/
theorem IsFTBlockGate.reindex (e : B ≃ B') {U : Matrix (B → L) (B → L) ℂ}
    {G : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ} {s : ℕ} (h : D.IsFTBlockGate U G s) :
    D.IsFTBlockGate (B := B') (U.submatrix (fun x : B' → L => x ∘ e) (fun x => x ∘ e))
      (G.submatrix (fun x : B' → ∀ i, X i => x ∘ e) (fun x => x ∘ e)) s := by
  let σX : (B' → ∀ i, X i) ≃ (B → ∀ i, X i) :=
    ⟨fun x => x ∘ e, fun x => x ∘ e.symm, fun x => by ext; simp, fun x => by ext; simp⟩
  let σL : (B' → L) ≃ (B → L) :=
    ⟨fun x => x ∘ e, fun x => x ∘ e.symm, fun x => by ext; simp, fun x => by ext; simp⟩
  have hsum : ∀ r : B' → ℕ, ∑ a, r (e a) = ∑ a, r a := fun r => Equiv.sum_comp e r
  have hP : ∀ r : B' → ℕ,
      (blockFilterProj C (r ∘ e)).submatrix σX σX = blockFilterProj (B := B') C r := by
    intro r
    change (Matrix.piKron _).submatrix (fun x : B' → ∀ i, X i => x ∘ e) (fun y => y ∘ e) = _
    rw [piKron_submatrix_comp_equiv e]
    simp [blockFilterProj]
  have hD : ∀ k : B' → D.dec.Index,
      ((D.blockDec B).op (k ∘ e)).submatrix σL σX = (D.blockDec B').op k := by
    intro k
    rw [D.blockDec_op]
    change (Matrix.piKron _).submatrix (fun x : B' → L => x ∘ e) (fun y => y ∘ e) = _
    rw [piKron_submatrix_comp_equiv e]
    simp [D.blockDec_op]
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · have h1 := mapsBlockFilter_iff_blockFilterProj.mp (h.gpp (r ∘ e) (by
      rw [Function.comp_def, hsum]; exact hr))
    have hc : (blockFilterProj (B := B) C fun _ => ∑ a, r a + s).submatrix σX σX =
        blockFilterProj (B := B') C fun _ => ∑ a, r a + s := hP fun _ => ∑ a, r a + s
    rw [mapsBlockFilter_iff_blockFilterProj, ← hP r, ← hc]
    change (_ * G.submatrix σX σX) * _ = G.submatrix σX σX * _
    simp only [Matrix.submatrix_mul_equiv]
    simp only [Function.comp_def, hsum] at h1
    exact congrArg (fun M => M.submatrix σX σX) h1
  · obtain ⟨A, hA⟩ := h.gcp (r ∘ e) (by rw [Function.comp_def, hsum]; exact hr)
    refine ⟨fun k j => A (k ∘ e) (j ∘ e), fun k => ?_⟩
    let σI : (B' → D.dec.Index) ≃ (B → D.dec.Index) :=
      ⟨fun x => x ∘ e, fun x => x ∘ e.symm, fun x => by ext; simp, fun x => by ext; simp⟩
    have hU : U.submatrix σL σL =
        U.submatrix (fun x : B' → L => x ∘ e) (fun x => x ∘ e) := rfl
    calc (D.blockDec B').op k * G.submatrix (fun x => x ∘ e) (fun x => x ∘ e) *
          blockFilterProj C r
        = ((D.blockDec B).op (k ∘ e) * G * blockFilterProj C (r ∘ e)).submatrix σL σX := by
          rw [← hD k, ← hP r, ← Matrix.submatrix_mul_equiv _ _ _ σX,
            ← Matrix.submatrix_mul_equiv _ _ _ σX]
          rfl
      _ = ∑ j, A (k ∘ e) j • (U * (D.blockDec B).op j * blockFilterProj C (r ∘ e)).submatrix
            σL σX := by
          rw [hA (k ∘ e)]
          ext x y
          simp [Matrix.sum_apply]
      _ = _ := by
          refine (Fintype.sum_equiv σI _ _ fun j => ?_).symm
          rw [← hD j, ← hP r, ← hU, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
          rfl

end Reindex

/-! ### Permutations of the bit strings -/


section BitPerm

variable {n : Type} [Fintype n] [DecidableEq n]

/-- The permutation matrix `|s⟩ ↦ |π s⟩` of a bijection of the bit strings. -/
def bitPermMat (π : (n → F2) ≃ (n → F2)) : Matrix (n → F2) (n → F2) ℂ :=
  Matrix.of fun t s => if t = π s then 1 else 0

/-- Conjugation by the permutation matrix of `π` relabels the entries along `π`. -/
theorem bitPermMat_conj_apply (π : (n → F2) ≃ (n → F2)) (A : Matrix (n → F2) (n → F2) ℂ)
    (t s : n → F2) :
    (bitPermMat π * A * (bitPermMat π)ᴴ) t s = A (π.symm t) (π.symm s) := by
  have h1 : ∀ u, (bitPermMat π * A) t u = A (π.symm t) u := fun u => by
    rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm t)]
    · simp [bitPermMat]
    · intro v _ hv
      have : t ≠ π v := fun h => hv (by rw [h, Equiv.symm_apply_apply])
      simp [bitPermMat, this]
    · simp
  rw [Matrix.mul_apply, Finset.sum_eq_single (π.symm s), h1]
  · simp [bitPermMat]
  · intro v _ hv
    have : s ≠ π v := fun h => hv (by rw [h, Equiv.symm_apply_apply])
    simp [bitPermMat, this]
  · simp

/-- The permutation matrix of a bijection of the bit strings is unitary. -/
theorem bitPermMat_mem_unitaryGroup (π : (n → F2) ≃ (n → F2)) :
    bitPermMat π ∈ Matrix.unitaryGroup (n → F2) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
  have h := bitPermMat_conj_apply π 1
  ext t s
  have h' := h t s
  rw [Matrix.mul_one] at h'
  rw [h']
  simp [Matrix.one_apply]

/-- **The permutation matrix of an additive bijection of the bit strings is a Clifford gate**: it
conjugates `i^k X^x Z^z` to `i^k X^(π x) Z^z'`, where `z' · s = z · π⁻¹ s`. -/
theorem bitPermMat_mem_clifford (π : (n → F2) ≃+ (n → F2)) :
    (⟨bitPermMat π.toEquiv, bitPermMat_mem_unitaryGroup _⟩ :
      Matrix.unitaryGroup (n → F2) ℂ) ∈ _root_.Clifford n := by
  refine Clifford.mem_iff.2 fun P => ?_
  let g := (π.symm.toAddMonoidHom).toZModLinearMap 2
  let z' : n → F2 := fun j => P.z ⬝ᵥ π.symm (Pi.single j 1)
  have hz : ∀ s, z' ⬝ᵥ s = P.z ⬝ᵥ π.symm s := fun s => by
    conv_rhs => rw [pi_eq_sum_univ s]
    change _ = P.z ⬝ᵥ g _
    simp only [map_sum, map_smul, dotProduct_sum, dotProduct_smul, smul_eq_mul]
    rw [dotProduct]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [mul_comm]
    congr 1
    change _ = P.z ⬝ᵥ π.symm _
    have : (fun j => if i = j then (1 : F2) else 0) = Pi.single i 1 := by
      funext j
      simp [Pi.single_apply, eq_comm]
    rw [this]
  refine ⟨⟨π P.x, z', P.phase⟩, ?_⟩
  ext t s
  refine (bitPermMat_conj_apply π.toEquiv _ t s).trans ?_
  rw [Pauli.toMatrix_apply, Pauli.toMatrix_apply]
  simp only [hz]
  refine if_congr ?_ rfl rfl
  change π.symm t = π.symm s + P.x ↔ _
  rw [AddEquiv.symm_apply_eq, map_add, AddEquiv.apply_symm_apply]

end BitPerm

namespace Stab

/-- An enumeration of the 15 blocks. -/
noncomputable def e15 : Fin 15 ≃ Q15 := (Fintype.equivFinOfCardEq (by decide)).symm

/-- A Clifford gate of the logical qubits of the 15 blocks, read on the blocks. -/
noncomputable def onBlocks (Cl : _root_.Clifford (Fin 15 × Fin 1)) :
    Matrix (Q15 → L1) (Q15 → L1) ℂ :=
  (((Cl : Matrix.unitaryGroup (Fin 15 × Fin 1 → F2) ℂ) :
      Matrix (Fin 15 × Fin 1 → F2) (Fin 15 × Fin 1 → F2) ℂ).submatrix
    (qubitBlocks (Fin 15) (Fin 1)).symm (qubitBlocks (Fin 15) (Fin 1)).symm).submatrix
      (fun x : Q15 → L1 => x ∘ e15) (fun x => x ∘ e15)

/-- **Every network of `CNOT`s on the 15 blocks is a Clifford gate** of their logical qubits. -/
theorem exists_netClifford {M Minv : Matrix Q15 Q15 F2} (h1 : Minv * M = 1)
    (h2 : M * Minv = 1) :
    ∃ Cl : _root_.Clifford (Fin 15 × Fin 1), onBlocks Cl = permMat M L1 := by
  let ψ : (Fin 15 × Fin 1 → F2) ≃ (Q15 → L1) :=
    (qubitBlocks (Fin 15) (Fin 1)).trans (e15.arrowCongr (Equiv.refl _))
  have hψ : ∀ s s', ψ (s + s') = ψ s + ψ s' := fun _ _ => rfl
  have hψs : ∀ x x', ψ.symm (x + x') = ψ.symm x + ψ.symm x' := fun _ _ => rfl
  let π : (Fin 15 × Fin 1 → F2) ≃+ (Fin 15 × Fin 1 → F2) :=
    { toFun := fun s => ψ.symm (blkLin M (ψ s))
      invFun := fun s => ψ.symm (blkLin Minv (ψ s))
      left_inv := fun s => by simp [blkLin_blkLin, h1, blkLin_one]
      right_inv := fun s => by simp [blkLin_blkLin, h2, blkLin_one]
      map_add' := fun s s' => by simp only [hψ, blkLin_add, hψs] }
  refine ⟨⟨⟨bitPermMat π.toEquiv, bitPermMat_mem_unitaryGroup _⟩, bitPermMat_mem_clifford π⟩, ?_⟩
  ext x y
  change (if ψ.symm x = ψ.symm (blkLin M (ψ (ψ.symm y))) then (1 : ℂ) else 0) = _
  rw [Equiv.apply_symm_apply, permMat_apply]
  exact if_congr ψ.symm.injective.eq_iff rfl rfl

/-- The `CNOT` between two blocks of one logical qubit each. -/
theorem crossCNOTBlocks_eq_blkCX :
    crossCNOTBlocks (0 : Fin 1) 0 = blkCX (0 : Fin 2) 1 L1 := by
  ext x y
  rw [crossCNOTBlocks, Matrix.submatrix_apply, Clifford.cnot, Matrix.of_apply, blkCX,
    Matrix.of_apply]
  refine if_congr ?_ rfl rfl
  rw [Equiv.symm_apply_eq, qubitBlocks_update, blkCXBits]
  congr! 2
  funext i
  fin_cases i
  simp [qubitBlocks]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι}
  {κ : Type} [Fintype κ] [DecidableEq κ] {κ₂ κ₁₅ : Type}

/-! ### The teleported network -/

/-- **A Kraus branch of a Clifford gate of the 15 blocks teleported through a prepared ancilla**
(Theorem 13.2 on the code of 15 blocks). -/
abbrev NetBranch (F₁₅ : (S.blockPower (Fin 15)).Frame (Fin 15 × Fin 1) κ₁₅)
    (z₁₅ : F₁₅.toLogicalFrame.ZeroState) (Cl : _root_.Clifford (Fin 15 × Fin 1)) (t : ℕ) :=
  Σ r : TeleRec (Fin 15 × ι), KBranch (shorCliff F₁₅ z₁₅ Cl t r.ρ r.ψ₀ r.mx r.mz)

/-- The Kraus operator of a branch of the teleported gate, on the 15 blocks. -/
noncomputable def netOp {F₁₅ : (S.blockPower (Fin 15)).Frame (Fin 15 × Fin 1) κ₁₅}
    {z₁₅ : F₁₅.toLogicalFrame.ZeroState} {Cl : _root_.Clifford (Fin 15 × Fin 1)} {t : ℕ}
    (b : NetBranch (ι := ι) F₁₅ z₁₅ Cl t) : Matrix (Q15 → ι → F2) (Q15 → ι → F2) ℂ :=
  (b.2.op.submatrix (qubitBlocks (Fin 15) ι).symm (qubitBlocks (Fin 15) ι).symm).submatrix
    (fun x : Q15 → ι → F2 => x ∘ e15) (fun x => x ∘ e15)

variable (F : S.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
  {t : ℕ} (hd : S.DistGE (2 * t + 1))

/-- **A teleported network is a fault-tolerant gate on the 15 blocks**, with the faulty
locations of its gadget as faults. -/
theorem netBranch_isFTBlockGate [Finite κ₁₅]
    (F₁₅ : (S.blockPower (Fin 15)).Frame (Fin 15 × Fin 1) κ₁₅)
    (z₁₅ : F₁₅.toLogicalFrame.ZeroState) (hMin₁₅ : F₁₅.IsMinWeight)
    (hF₁₅ : F₁₅.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 15))
    {M : Matrix Q15 Q15 F2} {Cl : _root_.Clifford (Fin 15 × Fin 1)}
    (hCl : onBlocks Cl = permMat M L1) (b : NetBranch (ι := ι) F₁₅ z₁₅ Cl t) :
    (F.toIdealDecoder z hMin hd).IsFTBlockGate (permMat M L1) (netOp b) b.2.Φ.card := by
  rw [← hCl]
  exact IsFTBlockGate.reindex e15 (shorTele_blocks_isFTBlockGate S hd 15 F z hMin F₁₅ z₁₅
    hMin₁₅ hF₁₅ Cl b.1.ρ b.1.ψ₀ b.1.mx b.1.mz (A := fun _ => Unit) (fun _ => b.2.isFault) _)

/-! ### A branch of one round -/

/-- **A Kraus branch of one round of Protocol 13.4 over a stabilizer code** (steps 2–7), from
gadgets with prepared ancillas. The Hadamard branches are used on the blocks of the information
set (step 3) and on the four blocks of the `X`-type generators (step 6); the phase branch of a
slot is used after the outcome `0`. -/
structure Branch (F : S.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)
    (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin 1) κ₂) (z₂ : F₂.toLogicalFrame.ZeroState)
    (F₁₅ : (S.blockPower (Fin 15)).Frame (Fin 15 × Fin 1) κ₁₅)
    (z₁₅ : F₁₅.toLogicalFrame.ZeroState) (ClP ClD : _root_.Clifford (Fin 15 × Fin 1))
    (t : ℕ) where
  /-- Step 3: the preparations of the logical `|0⟩`. -/
  zero : Q15 → ShorZeroBranch F z t
  /-- Step 3: the Hadamards. -/
  hadP : Q15 → ShorCliffBranch F z (StabProtocol.hadC 0) t
  /-- Step 3: the encoding network. -/
  netP : NetBranch (ι := ι) F₁₅ z₁₅ ClP t
  /-- Step 2: error correction of the magic states. -/
  ec : Q15 → ShorKnillBranch S t
  /-- Step 4: the `CNOT`s. -/
  cx : Q15 → ShorCXBranch F₂ z₂ 0 0 t
  /-- Step 4: the measurements of the magic blocks. -/
  meas : Q15 → StabProtocol.MeasBranch S
  /-- Step 4: the kept rows of the residuals of the measurements. -/
  ρ : Q15 → ι → F2
  /-- Steps 4–5: the phase corrections. -/
  sdg : Q15 → ShorCliffBranch F z CSS.sdgCliff t
  /-- Step 6: error correction. -/
  ecD : Q15 → ShorKnillBranch S t
  /-- Steps 6–7: the unencoding network. -/
  netD : NetBranch (ι := ι) F₁₅ z₁₅ ClD t
  /-- Step 6: the Hadamards. -/
  hadD : Q15 → ShorCliffBranch F z (StabProtocol.hadC 0) t
  /-- Step 6: the measurements. -/
  measD : Q15 → StabProtocol.MeasBranch S
  /-- Step 6: the kept rows of the residuals of the measurements. -/
  ρD : Q15 → ι → F2

variable {F z} {F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin 1) κ₂}
  {z₂ : F₂.toLogicalFrame.ZeroState}
  {F₁₅ : (S.blockPower (Fin 15)).Frame (Fin 15 × Fin 1) κ₁₅}
  {z₁₅ : F₁₅.toLogicalFrame.ZeroState} {ClP ClD : _root_.Clifford (Fin 15 × Fin 1)}
  (hP : onBlocks ClP = permMat Amat L1) (hD : onBlocks ClD = permMat Dmat L1)
  {f : F2} (hf : Pauli.toMatrix (F.zbar 0) = sgn f • Matrix.piKron (StabProtocol.zWj F 0))
  [Finite κ₂] (hMin₂ : F₂.IsMinWeight)
  (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2))
  [Finite κ₁₅] (hMin₁₅ : F₁₅.IsMinWeight)
  (hF₁₅ : F₁₅.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 15))

/-- The correction branch of slot `j`: the teleported inverse phase gate after the outcome `0`,
nothing after the outcome `1`. -/
noncomputable def Branch.corrOp (b : Branch F z F₂ z₂ F₁₅ z₁₅ ClP ClD t) (f : F2) (j : Q15) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  if (b.meas j).outcome t + f = 0 then (b.sdg j).2.op else 1

/-- The faults of the correction of slot `j`. -/
noncomputable def Branch.corrFaults (b : Branch F z F₂ z₂ F₁₅ z₁₅ ClP ClD t) (f : F2)
    (j : Q15) : ℕ :=
  if (b.meas j).outcome t + f = 0 then (b.sdg j).2.Φ.card else 0

omit [Finite κ₂] [Finite κ₁₅] in
/-- The correction of a slot is a fault-tolerant gadget of the phase correction. -/
theorem Branch.isFT_corr (b : Branch F z F₂ z₂ F₁₅ z₁₅ ClP ClD t) (f : F2) (j : Q15) :
    (F.toIdealDecoder z hMin hd).IsFTGate (phL (corrS ((b.meas j).outcome t + f) ^ 3))
      (b.corrOp f j) (b.corrFaults f j) := by
  unfold Branch.corrOp Branch.corrFaults
  rcases F2.eq_zero_or_eq_one ((b.meas j).outcome t + f) with h | h
  · simp only [h, ↓reduceIte, corrS]
    exact ShorCliffBranch.isFTGate F z hMin hd (b.sdg j)
  · simp only [h, one_ne_zero, ↓reduceIte, corrS, one_pow, phL_one]
    exact QCode.IdealDecoder.isFTGate_one _

include hf in
/-- The measurement of the logical `Z` as a measurement of a basis projector. -/
theorem measBranch_isFTMeas (m : StabProtocol.MeasBranch S) :
    (F.toIdealDecoder z hMin hd).IsFTMeas
      (Matrix.single (fun _ => m.outcome t + f) (fun _ => m.outcome t + f) 1)
      (m.op t (StabProtocol.zWj F 0)) (m.faults t) := by
  have hs : Matrix.single (fun _ : Fin 1 => m.outcome t + f) (fun _ => m.outcome t + f) (1 : ℂ) =
      logProj (Pauli.toMatrix (Pauli.Z (0 : Fin 1))) (m.outcome t + f) := by
    rw [StabProtocol.logProj_toMatrix_Z]
    ext x y
    simp only [Matrix.single, Matrix.of_apply, Matrix.diagonal_apply]
    by_cases h : x = y
    · subst h; simp [funext_iff, Fin.forall_fin_one, eq_comm]
    · simp only [h, ↓reduceIte, funext_iff, Fin.forall_fin_one]
      split_ifs with hx
      · exact absurd (funext fun i => by rw [Fin.fin_one_eq_zero i]; exact hx.1.symm.trans hx.2) h
      · rfl
  rw [hs, ← StabProtocol.logProj_sgn_smul]
  exact m.isFTMeas F z hMin hd (fun _ => StabProtocol.siteHerm_mul_self _ _)
    (StabProtocol.piKron_mul_encoderMatrix F.toLogicalFrame z 0 hf)

/-- The teleportation slot `j` of a branch. -/
noncomputable def Branch.slot (b : Branch F z F₂ z₂ F₁₅ z₁₅ ClP ClD t) (j : Q15) :
    (F.toIdealDecoder z hMin hd).TeleSlot (ι → F2) where
  U₂ := blkCX (0 : Fin 2) 1 L1
  gate := (b.cx j).2.op.submatrix (qubitBlocks (Fin 2) ι).symm (qubitBlocks (Fin 2) ι).symm
  sG := (b.cx j).2.Φ.card
  isFT_gate := by
    rw [← crossCNOTBlocks_eq_blkCX]
    exact ShorCXBranch.isFTBlockGate F z hMin hd F₂ z₂ hMin₂ hF₂ (b.cx j)
  l := fun _ => (b.meas j).outcome t + f
  meas := (b.meas j).op t (StabProtocol.zWj F 0)
  sM := (b.meas j).faults t
  isFT_meas := measBranch_isFTMeas hMin hd hf (b.meas j)
  ρ := b.ρ j
  Uc := phL (corrS ((b.meas j).outcome t + f) ^ 3)
  corr := b.corrOp f j
  sC := b.corrFaults f j
  isFT_corr := b.isFT_corr hMin hd f j

/-- A Hadamard branch on the blocks of a set, nothing elsewhere. -/
theorem hBranch_isFTGate (A : Finset Q15)
    (h : Q15 → ShorCliffBranch F z (StabProtocol.hadC 0) t) (a : Q15) :
    (F.toIdealDecoder z hMin hd).IsFTGate (if a ∈ A then hL else 1)
      (if a ∈ A then (h a).2.op else 1) (if a ∈ A then (h a).2.Φ.card else 0) := by
  split_ifs
  · exact ShorCliffBranch.isFTGate F z hMin hd (h a)
  · exact QCode.IdealDecoder.isFTGate_one _

/-- Step 3 of a branch. -/
noncomputable def Branch.plusPrep (b : Branch F z F₂ z₂ F₁₅ z₁₅ ClP ClD t) :
    PlusPrep (F.toIdealDecoder z hMin hd) where
  zero := fun a => (b.zero a).2.op
  sZero := fun a => (b.zero a).2.Φ.card
  isFT_zero := fun a => ShorZeroBranch.isFTPrep F z hMin hd (b.zero a)
  had := fun a => if a ∈ infoSet then (b.hadP a).2.op else 1
  sHad := fun a => if a ∈ infoSet then (b.hadP a).2.Φ.card else 0
  isFT_had := hBranch_isFTGate hMin hd infoSet b.hadP
  net := netOp b.netP
  sNet := b.netP.2.Φ.card
  isFT_net := netBranch_isFTBlockGate F z hMin hd F₁₅ z₁₅ hMin₁₅ hF₁₅ hP b.netP

/-- Steps 6–7 of a branch. -/
noncomputable def Branch.decode (b : Branch F z F₂ z₂ F₁₅ z₁₅ ClP ClD t) :
    Decode (F.toIdealDecoder z hMin hd) (ι → F2) where
  ec := fun a => (b.ecD a).2.op
  sEC := fun a => (b.ecD a).2.Φ.card
  isFT_ec := fun a => ShorKnillBranch.isFTEC F z hMin hd (b.ecD a)
  net := netOp b.netD
  sNet := b.netD.2.Φ.card
  isFT_net := netBranch_isFTBlockGate F z hMin hd F₁₅ z₁₅ hMin₁₅ hF₁₅ hD b.netD
  had := fun a => if a ∈ hSet then (b.hadD a).2.op else 1
  sHad := fun a => if a ∈ hSet then (b.hadD a).2.Φ.card else 0
  isFT_had := hBranch_isFTGate hMin hd hSet b.hadD
  out := fun a _ => (b.measD a).outcome t + f
  meas := fun a => (b.measD a).op t (StabProtocol.zWj F 0)
  sMeas := fun a => (b.measD a).faults t
  isFT_meas := fun a _ => measBranch_isFTMeas hMin hd hf (b.measD a)
  ρ := b.ρD

/-- **A branch of one round over a stabilizer code as a round of fault-tolerant gadgets.** -/
noncomputable def Branch.toRound (b : Branch F z F₂ z₂ F₁₅ z₁₅ ClP ClD t) :
    Round (F.toIdealDecoder z hMin hd) (ι → F2) where
  prep := b.plusPrep hMin hd hP hMin₁₅ hF₁₅
  ec := fun j => (b.ec j).2.op
  sEC := fun j => (b.ec j).2.Φ.card
  isFT_ec := fun j => ShorKnillBranch.isFTEC F z hMin hd (b.ec j)
  slot := b.slot hMin hd hf hMin₂ hF₂
  b := fun j => (b.meas j).outcome t + f
  slot_logical := fun _ => rfl
  dec := b.decode hMin hd hD hf hMin₁₅ hF₁₅

/-- **Protocol 13.4 for every stabilizer code with one logical qubit and every `t`**, from the
gadgets of Theorem 13.2 with prepared ancillas. For a frame of least weight and distance at least
`2 t + 1`, every Kraus branch of steps 2–7 with at most `t` faults in total, in which the four
`X`-type generators of the 15-qubit code are measured with trivial outcome, applied to magic states
of which at most two are bad after step 2, outputs a state that satisfies the Preparation
Propagation and Correctness Properties for `|T⟩`. -/
theorem Branch.isFTPrep (b : Branch F z F₂ z₂ F₁₅ z₁₅ ClP ClD t) (Ψin : (Q15 → ι → F2) → ℂ)
    {E : Finset Q15} (hE : E.card ≤ 2)
    (hV : ∀ k, ((F.toIdealDecoder z hMin hd).blockDec Q15).op k *ᵥ
      (Matrix.piKron (fun j => (b.ec j).2.op) *ᵥ Ψin) ∈ perfectOff magicL E)
    (hacc : ∀ a ∈ hSet, (b.measD a).outcome t + f = 0)
    (htot : (b.toRound hMin hd hP hD hf hMin₂ hF₂ hMin₁₅ hF₁₅).totalFaults ≤ t) :
    (F.toIdealDecoder z hMin hd).IsFTPrep magicL
      ((b.toRound hMin hd hP hD hf hMin₂ hF₂ hMin₁₅ hF₁₅).op *ᵥ Ψin)
      (b.toRound hMin hd hP hD hf hMin₂ hF₂ hMin₁₅ hF₁₅).outFaults :=
  (b.toRound hMin hd hP hD hf hMin₂ hF₂ hMin₁₅ hF₁₅).isFTPrep_of_total Ψin hE hV
    (fun a ha => funext fun _ => hacc a ha) htot

/-- **Protocol 13.4 is defined for every stabilizer code with one logical qubit**: for distance
at least `2 t + 1` there are a frame of least weight, the sign of its logical `Z`, frames of two
and of 15 blocks extending it, Clifford gates for the two networks, and a branch of the round
without faults, so `Branch.isFTPrep` is not vacuous. -/
theorem exists_branch (S : StabCode ι) (hk : S.numLogical = 1) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) :
    ∃ (F : S.Frame (Fin 1) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
      (f : F2) (hf : Pauli.toMatrix (F.zbar 0) = sgn f • Matrix.piKron (StabProtocol.zWj F 0))
      (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin 1) (Fin (S.blockPower (Fin 2)).rank))
      (z₂ : F₂.toLogicalFrame.ZeroState) (hMin₂ : F₂.IsMinWeight)
      (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2))
      (F₁₅ : (S.blockPower (Fin 15)).Frame (Fin 15 × Fin 1) (Fin (S.blockPower (Fin 15)).rank))
      (z₁₅ : F₁₅.toLogicalFrame.ZeroState) (hMin₁₅ : F₁₅.IsMinWeight)
      (hF₁₅ : F₁₅.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 15))
      (ClP ClD : _root_.Clifford (Fin 15 × Fin 1)) (hP : onBlocks ClP = permMat Amat L1)
      (hD : onBlocks ClD = permMat Dmat L1) (b : Branch F z F₂ z₂ F₁₅ z₁₅ ClP ClD t),
        (b.toRound hMin hd hP hD hf hMin₂ hF₂ hMin₁₅ hF₁₅).totalFaults = 0 := by
  obtain ⟨F, hMin⟩ := StabProtocol.exists_frame_fin S hk
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨f', hf'⟩ := StabProtocol.exists_zbar_eq F
  obtain ⟨F₂, hF₂, hMin₂⟩ := StabCode.Frame.exists_blockPower_frame F.toLogicalFrame (Fin 2)
  obtain ⟨z₂⟩ := StabCode.LogicalFrame.nonempty_zeroState F₂.toLogicalFrame
  obtain ⟨F₁₅, hF₁₅, hMin₁₅⟩ := StabCode.Frame.exists_blockPower_frame F.toLogicalFrame (Fin 15)
  obtain ⟨z₁₅⟩ := StabCode.LogicalFrame.nonempty_zeroState F₁₅.toLogicalFrame
  obtain ⟨ClP, hP⟩ := exists_netClifford Amat_mul_self Amat_mul_self
  obtain ⟨ClD, hD⟩ := exists_netClifford Dinv_mul_Dmat Dmat_mul_Dinv
  let kb : ShorKnillBranch S t := ⟨⟨0, 0, 0, 0⟩, ⟨∅, fun _ => 1,
    ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩
  let zb : ShorZeroBranch F z t := ⟨(0, 0), ⟨∅, fun _ => 1,
    ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩
  let hb : ShorCliffBranch F z (StabProtocol.hadC 0) t := ⟨⟨0, 0, 0, 0⟩, ⟨∅, fun _ => 1,
    ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩
  let sb : ShorCliffBranch F z CSS.sdgCliff t := ⟨⟨0, 0, 0, 0⟩, ⟨∅, fun _ => 1,
    ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩
  let cb : ShorCXBranch F₂ z₂ 0 0 t := ⟨⟨0, 0, 0, 0⟩, ⟨∅, fun _ => 1,
    ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩
  let nb : ∀ Cl, NetBranch (ι := ι) F₁₅ z₁₅ Cl t := fun _ => ⟨⟨0, 0, 0, 0⟩, ⟨∅, fun _ => 1,
    ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩
  let eb : StabProtocol.KnillBranch S := ⟨0, 0, ∅, fun _ => 1,
    ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩
  let mb : StabProtocol.MeasBranch S :=
    ⟨fun _ => ⟨PauliFrame.CatMeasCircuit.catVec ι, 0, catVec_mem_filterSpace,
      ∅, fun _ => 1, fun _ _ => rfl, ∅, fun _ => 1, fun _ _ => rfl, 0⟩, fun _ => eb⟩
  let b : Branch F z F₂ z₂ F₁₅ z₁₅ ClP ClD t := ⟨fun _ => zb, fun _ => hb, nb ClP,
    fun _ => kb, fun _ => cb, fun _ => mb, fun _ => 0, fun _ => sb, fun _ => kb, nb ClD,
    fun _ => hb, fun _ => mb, fun _ => 0⟩
  refine ⟨F, z, hMin, f' 0, hf' 0, F₂, z₂, hMin₂, hF₂, F₁₅, z₁₅, hMin₁₅, hF₁₅, ClP, ClD, hP, hD,
    b, ?_⟩
  simp [Round.totalFaults, Branch.toRound, Branch.plusPrep, Branch.decode, Branch.slot,
    PlusPrep.faults, Decode.faults, QCode.IdealDecoder.TeleSlot.faults, Branch.corrFaults, b,
    zb, kb, hb, sb, cb, nb, mb, eb, StabProtocol.MeasBranch.faults, StabProtocol.CatRound.faults]

end Stab

end Distill134
