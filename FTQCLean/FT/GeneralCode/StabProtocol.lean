/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.GeneralCode.CSSProtocol
import FTQCLean.FT.GeneralCode.CliffordTUniversalBlocks
import FTQCLean.FT.Lemma135General

/-!
# Theorem 13.3 for every stabilizer code

`FTQCLean.FT.GeneralCode.CSSProtocol` assembles a universal fault-tolerant protocol
(Definition 10.5, `QCode.FTProtocol`) for every CSS code with one logical qubit, using the
transversal `CNOT`. This file removes both restrictions: it assembles the protocol for **every
stabilizer code** (CSS or not) of distance at least `2 t + 1`, with **any number `k ≥ 1` of
logical qubits per block**, from noisy Hilbert-space gadgets with arbitrary CP faults.

## The model

* **Logical `Z̄` as a transversal operator.** Every Hermitian Pauli operator is `±` a tensor
  product of single-qubit Hermitian Pauli matrices `W_i = i^{x_i z_i} X^{x_i} Z^{z_i}`, `W_i² = 1`
  (`StabProtocol.piKron_siteHerm`, `StabProtocol.exists_toMatrix_eq_sgn_smul_piKron`). So for a
  frame of least weight, `Z̄_j = sgn (f j) · ⨂ W_i` and `⨂ W_i` acts on the encoder as the
  logical `sgn (f j) · Z_j`; Lemma 13.5 (`StabCode.Frame.catRounds_isFTMeas`) measures it with
  `2 t + 1` cat-state rounds interleaved with Knill EC, and the known sign `f j` flips the
  reported bit.
* **Preparation and measurement for `k` logical qubits.** The measurement of `Z̄_0, …, Z̄_{k-1}`
  in sequence (no EC needed between the steps) acts on corrupted encoders as the logical-basis
  projector, with an output error bounded by the input weight plus the faults
  (`QCode.IdealDecoder.seqProd_mul_enc`); this gives the MCP for the measurement in the logical
  basis (`seqProd_isFTMeas`) and, post-selected on the outcome `0` after Knill EC on an arbitrary
  input, a fault-tolerant preparation of `|0̄ ⋯ 0̄⟩` (`seqProd_isFTPrep`), as in the proof of
  Lemma 13.5 ("sequentially perform fault-tolerant cat state measurements of `U_i`. If any of the
  eigenvalues is wrong, discard the state").
* **Gates.** `H_j` and `CNOT_{j j'}` inside a block by Clifford teleportation (Theorem 13.2,
  `teleCircuit_clifford_isFTGate`); `T_j` by magic-state injection
  (`magicCircuit_tGate_isFTGate`); the `CNOT` between logical qubits of two blocks by Clifford
  teleportation on the code of two blocks, read per block through
  `PauliFrame.ECCircuit.teleCircuit_crossCNOT_isFTBlockGate`
  (`FTQCLean.FT.GeneralCode.BlockBridge`); storage as the transversal identity; Knill EC.
* **Universality.** `QCode.isUniversal_blocks`
  (`FTQCLean.FT.GeneralCode.CliffordTUniversalBlocks`).

The gadgets shared with the CSS protocol are in `FTQCLean.FT.GeneralCode.StabGadgets`.

## Main results

* `QCode.IdealDecoder.seqProd_isFTMeas`, `QCode.IdealDecoder.seqProd_isFTPrep`: sequential
  measurements of several logical operators (Lemma 13.5 for several `U_i`).
* `StabProtocol.SeqBranch.isFTMeas`, `StabProtocol.PrepBranch.isFTPrep`: the measurement in the
  logical basis and the preparation of `|0̄ ⋯ 0̄⟩` for `k` logical qubits.
* `StabProtocol.protocol`, `StabProtocol.exists_protocol`, `StabProtocol.nonempty_ftProtocol`:
  **Theorem 13.3 for every stabilizer code with `k ≥ 1` logical qubits per block**.
* `StabProtocol.nonempty_branches`: every gadget has a branch.
* `StabProtocol.nonempty_ftProtocol_fiveQubit`, `StabProtocol.nonempty_ftProtocol_fiveQubit_pair`:
  the hypotheses hold with `t = 1` for the (non-CSS) five-qubit code (`k = 1`) and for two blocks
  of it (a `[[10, 2, 3]]` non-CSS code, `k = 2`).

## Restrictions

* The ancillas of the teleported Cliffords, of the magic-state injection and of the Knill EC
  gadgets are ideal encoded states followed by a fault location on each qubit (as in the
  Hilbert-space gadget files this file builds on); the cat states of the Lemma 13.5 rounds are
  any states passing the `s`-filter of the cat code. Lemma 13.5 for the magic states themselves
  (non-Pauli Clifford eigenstates) is not used: `T` is injected from an ideal encoded magic state.
* The preparation is post-selected (the first form of Lemma 13.5), not the deterministic form.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Theorem 13.3, Lemma 13.5,
  Theorem 13.2, Figure 13.5, Definition 10.5, Definitions 10.13–10.18, Section 12.1.
-/

open Finset Matrix QCode CliffordCat
open PauliFrame (majority)
open PauliFrame.CatMeasCircuit (repProd)

namespace StabProtocol

open PauliFrame PauliFrame.ECCircuit SteaneMagicT

/-! ### Hermitian Pauli operators as transversal operators -/

section Transversal

/-- The single-qubit Hermitian Pauli matrix `i^{ab} X^a Z^b` (`I`, `X`, `Z` or `Y`). -/
noncomputable def siteHerm (a b : F2) : Matrix F2 F2 ℂ :=
  Matrix.of fun t s => if t = s + a then
    Pauli.phaseChar (if a = 1 ∧ b = 1 then 1 else 0) * Pauli.phaseChar (F2.toPhase (b * s))
  else 0

theorem siteHerm_mul_self (a b : F2) : siteHerm a b * siteHerm a b = 1 := by
  ext t s
  rw [Matrix.mul_apply, show (Finset.univ : Finset F2) = {0, 1} by decide,
    Finset.sum_pair (by decide)]
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one t with rfl | rfl <;>
    rcases F2.eq_zero_or_eq_one s with rfl | rfl <;> simp [siteHerm, F2.add_self]

variable {ι : Type} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- The phase character maps sums to products. -/
theorem phaseChar_sum (u : Finset ι) (f : ι → ZMod 4) :
    Pauli.phaseChar (∑ i ∈ u, f i) = ∏ i ∈ u, Pauli.phaseChar (f i) := by
  classical
  induction u using Finset.induction_on with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

/-- **A Hermitian Pauli operator without sign is transversal**: `herm v` is the tensor product
of the single-qubit Hermitian Pauli matrices `i^{x_i z_i} X^{x_i} Z^{z_i}`. -/
theorem piKron_siteHerm (v : Symp ι F2) :
    Matrix.piKron (fun i => siteHerm (Symp.x v i) (Symp.z v i)) =
      Pauli.toMatrix (Pauli.herm v) := by
  ext t s
  rw [Matrix.piKron_apply, GenPauli.toMatrix_apply]
  simp only [siteHerm, Matrix.of_apply]
  rw [Finset.prod_ite_zero]
  split_ifs with h1 h2 h2
  · rw [Finset.prod_mul_distrib, ← phaseChar_sum, ← phaseChar_sum, ← map_sum]
    congr 2
    · rw [Finset.sum_boole, Pauli.herm_phase, Pauli.numY]
      rfl
  · exact absurd (funext fun i => h1 i (Finset.mem_univ i)) h2
  · exact absurd (fun i _ => by rw [h2]; rfl) h1
  · rfl

/-- **Every Hermitian Pauli operator is a transversal operator up to sign**: `P = ± ⨂ W_i` with
`W_i` single-qubit Hermitian Pauli matrices, `W_i² = 1`. -/
theorem exists_toMatrix_eq_sgn_smul_piKron {P : Pauli ι} (hP : P.IsHermitian) :
    ∃ f : F2, Pauli.toMatrix P = sgn f •
      Matrix.piKron (fun i => siteHerm (Symp.x P.toSymp i) (Symp.z P.toSymp i)) := by
  rw [piKron_siteHerm]
  rcases Pauli.isHermitian_iff_eq_herm.1 hP with h | h
  · refine ⟨0, ?_⟩
    conv_lhs => rw [h]
    rw [sgn_zero, one_smul]
  · refine ⟨1, ?_⟩
    conv_lhs => rw [h]
    rw [Pauli.toMatrix_neg, sgn_one, neg_one_smul]

/-- Measuring `-Ū` gives the outcomes of `Ū` flipped. -/
theorem logProj_sgn_smul {L : Type} [DecidableEq L] (U : Matrix L L ℂ) (f b : F2) :
    logProj (sgn f • U) b = logProj U (b + f) := by
  rw [logProj, logProj, smul_smul, ← sgn_add]

end Transversal

end StabProtocol

/-! ### Measuring several logical operators in sequence -/

namespace QCode.IdealDecoder

section Chain

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]
  (D : IdealDecoder C t L)

/-- The product `M_{n-1} ⋯ M_0` of the first `n` operators of a sequence. -/
def seqProd {n' : Type} [Fintype n'] [DecidableEq n'] (M : ℕ → Matrix n' n' ℂ) :
    ℕ → Matrix n' n' ℂ
  | 0 => 1
  | n + 1 => M n * seqProd M n

/-- **Sequential measurements on corrupted encoders.** Let `M j` be gadget branches with `s j`
faults which act on corrupted encoders as `M j E enc = G enc P j`, with an error `G` on at most
`r + s j` sites whenever `E` is an error on at most `r` sites and `r + s j ≤ t`. Then, for an
error `E` on at most `r` sites with `r + ∑_{j < n} s j ≤ t`, `M_{n-1} ⋯ M_0 E enc =
G enc P_{n-1} ⋯ P_0` with an error `G` on at most `r + ∑_{j < n} s j` sites. -/
theorem seqProd_mul_enc {M : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {P : ℕ → Matrix L L ℂ}
    {s : ℕ → ℕ} {n : ℕ}
    (hM : ∀ j < n, ∀ r, r + s j ≤ t → ∀ E ∈ siteErrors X r,
      ∃ G ∈ siteErrors X (r + s j), M j * E * D.enc.toMatrix = G * D.enc.toMatrix * P j)
    {r : ℕ} (hr : r + ∑ j ∈ range n, s j ≤ t) {E : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hE : E ∈ siteErrors X r) :
    ∃ G ∈ siteErrors X (r + ∑ j ∈ range n, s j),
      seqProd M n * E * D.enc.toMatrix = G * D.enc.toMatrix * seqProd P n := by
  induction n with
  | zero => exact ⟨E, by simpa using hE, by simp [seqProd]⟩
  | succ n ih =>
    rw [Finset.sum_range_succ] at hr
    obtain ⟨G, hG, hY⟩ := ih (fun j hj => hM j (by omega)) (by omega)
    obtain ⟨G', hG', hY'⟩ := hM n (by omega) _ (by omega) G hG
    refine ⟨G', by rwa [Finset.sum_range_succ, ← add_assoc], ?_⟩
    calc seqProd M (n + 1) * E * D.enc.toMatrix
        = M n * (seqProd M n * E * D.enc.toMatrix) := by
          simp only [seqProd, Matrix.mul_assoc]
      _ = M n * G * D.enc.toMatrix * seqProd P n := by
          rw [hY]
          simp only [Matrix.mul_assoc]
      _ = _ := by
          rw [hY']
          simp only [seqProd, Matrix.mul_assoc]

/-- **The MCP for sequential measurements**: if `P_{n-1} ⋯ P_0` is idempotent, the product of the
branches satisfies the MCP for it, with the total number of faults. -/
theorem seqProd_isFTMeas [Nonempty L] {M : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ}
    {P : ℕ → Matrix L L ℂ} {s : ℕ → ℕ} {n : ℕ}
    (hM : ∀ j < n, ∀ r, r + s j ≤ t → ∀ E ∈ siteErrors X r,
      ∃ G ∈ siteErrors X (r + s j), M j * E * D.enc.toMatrix = G * D.enc.toMatrix * P j)
    (hP : seqProd P n * seqProd P n = seqProd P n) :
    D.IsFTMeas (seqProd P n) (seqProd M n) (∑ j ∈ range n, s j) := by
  intro r hr
  refine D.measCorrect_of_forall (by omega) fun E hE => ?_
  obtain ⟨G, -, hY⟩ := D.seqProd_mul_enc hM hr hE
  rw [hY, Matrix.mul_assoc, hP]

/-- **Preparation by sequential measurements, post-selected** (Lemma 13.5 for several logical
operators). Apply an EC branch `B₀` with `f₀` faults to any input `ψ`, then the branches `M j`;
if `P_{n-1} ⋯ P_0` maps every logical state into `ℂ v`, the output is a fault-tolerant
preparation of `v` (Definitions 10.13–10.14) with the total number of faults. -/
theorem seqProd_isFTPrep {M : ℕ → Matrix (∀ i, X i) (∀ i, X i) ℂ} {P : ℕ → Matrix L L ℂ}
    {s : ℕ → ℕ} {n : ℕ}
    (hM : ∀ j < n, ∀ r, r + s j ≤ t → ∀ E ∈ siteErrors X r,
      ∃ G ∈ siteErrors X (r + s j), M j * E * D.enc.toMatrix = G * D.enc.toMatrix * P j)
    {B₀ : Matrix (∀ i, X i) (∀ i, X i) ℂ} {f₀ : ℕ} (hB₀ : D.IsFTEC B₀ f₀) {v : L → ℂ}
    (hv : ∀ y, ∃ a : ℂ, seqProd P n *ᵥ y = a • v) (ψ : (∀ i, X i) → ℂ) :
    D.IsFTPrep v (seqProd M n *ᵥ (B₀ *ᵥ ψ)) (f₀ + ∑ j ∈ range n, s j) := by
  exact isFTPrep_of_forall_mul_enc (fun hs _ hE => D.seqProd_mul_enc hM hs hE) hv hB₀ ψ

end Chain

end QCode.IdealDecoder

/-! ### Blocks of several logical qubits -/

namespace StabProtocol

open PauliFrame PauliFrame.ECCircuit QCode.IdealDecoder

section Logical

variable {ι lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]

/-- **Every logical `Z̄_j` of a stabilizer code is transversal up to sign**: if
`Z̄_j = sgn f · ⨂ W_i`, then `⨂ W_i` acts on the encoder as `sgn f · Z_j`. -/
theorem piKron_mul_encoderMatrix {S : StabCode ι} (L : S.LogicalFrame lam) (z : L.ZeroState)
    (j : lam) {W : ι → Matrix F2 F2 ℂ} {f : F2}
    (hf : Pauli.toMatrix (L.zbar j) = sgn f • Matrix.piKron W) :
    Matrix.piKron W * L.encoderMatrix z =
      L.encoderMatrix z * (sgn f • Pauli.toMatrix (Pauli.Z j)) := by
  have h := L.toMatrix_toHom_mul_encoderMatrix z (Pauli.Z j)
  rw [StabCode.LogicalFrame.toHom_Z, hf, Matrix.smul_mul] at h
  rw [Matrix.mul_smul, ← h, smul_smul, sgn_mul_self, one_smul]

/-- The ideal measurement of `Z_j` with outcome `c` projects onto the logical basis states with
bit `j` equal to `c`. -/
theorem logProj_toMatrix_Z (j : lam) (c : F2) :
    logProj (Pauli.toMatrix (Pauli.Z j : Pauli lam)) c =
      Matrix.diagonal fun x => if x j = c then 1 else 0 := by
  ext x y
  rw [logProj, Matrix.smul_apply, Matrix.add_apply, Matrix.smul_apply, Pauli.toMatrix_Z_apply,
    Matrix.one_apply, Matrix.diagonal_apply]
  by_cases hxy : x = y
  · subst hxy
    rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one (x j) with h | h <;>
      simp [h, sgn_one, show (1 : F2).val = 1 from rfl] <;> norm_num
  · simp [hxy]

variable {k : ℕ} [NeZero k]

/-- The logical qubit measured at step `m` of the sequential measurement: `m mod k`. -/
def qIdx (k : ℕ) [NeZero k] (m : ℕ) : Fin k := ⟨m % k, Nat.mod_lt _ (NeZero.pos k)⟩

theorem qIdx_val (i : Fin k) : qIdx k i.val = i :=
  Fin.ext (Nat.mod_eq_of_lt i.isLt)

/-- **The ideal sequential measurement of `Z_0, …, Z_{n-1}`** projects onto the logical basis
states with the first `n` bits equal to the outcomes. -/
theorem seqProd_logProj (o : ℕ → F2) (n : ℕ) :
    seqProd (fun m => logProj (Pauli.toMatrix (Pauli.Z (qIdx k m) : Pauli (Fin k))) (o m)) n =
      Matrix.diagonal fun x => if ∀ m < n, x (qIdx k m) = o m then 1 else 0 := by
  induction n with
  | zero => simp [seqProd]
  | succ n ih =>
    rw [seqProd, ih, logProj_toMatrix_Z, Matrix.diagonal_mul_diagonal]
    congr 1
    funext x
    have hiff : (∀ m < n + 1, x (qIdx k m) = o m) ↔
        x (qIdx k n) = o n ∧ ∀ m < n, x (qIdx k m) = o m := by
      constructor
      · intro h
        exact ⟨h n (by omega), fun m hm => h m (by omega)⟩
      · rintro ⟨h1, h2⟩ m hm
        rcases Nat.lt_succ_iff_lt_or_eq.1 hm with hm | rfl
        · exact h2 m hm
        · exact h1
    simp only [hiff]
    by_cases h1 : x (qIdx k n) = o n <;> by_cases h2 : ∀ m < n, x (qIdx k m) = o m <;>
      simp [h1, h2]

/-- The ideal sequential measurement of all the `Z_j` is the measurement in the logical basis. -/
theorem seqProd_logProj_eq_single (o : ℕ → F2) :
    seqProd (fun m => logProj (Pauli.toMatrix (Pauli.Z (qIdx k m) : Pauli (Fin k))) (o m)) k =
      Matrix.single (fun i : Fin k => o i.val) (fun i => o i.val) 1 := by
  rw [seqProd_logProj]
  have hiff : ∀ x : Fin k → F2,
      (∀ m < k, x (qIdx k m) = o m) ↔ x = fun i : Fin k => o i.val := by
    intro x
    constructor
    · intro h
      funext i
      have := h i.val i.isLt
      rwa [qIdx_val] at this
    · rintro rfl m hm
      change o (m % k) = o m
      rw [Nat.mod_eq_of_lt hm]
  ext x y
  rw [Matrix.diagonal_apply, Matrix.single_apply]
  simp only [hiff x]
  by_cases hxy : x = y
  · subst hxy
    by_cases hx : x = fun i : Fin k => o i.val
    · simp [hx]
    · simp [hx, Ne.symm hx]
  · simp only [hxy, ite_false]
    by_cases hx : (fun i : Fin k => o i.val) = x
    · subst hx
      simp [hxy]
    · simp [hx]

end Logical

/-! ### The gadgets for `k` logical qubits per block -/

section Gadgets

variable {ι : Type} [Fintype ι] [DecidableEq ι] {S : StabCode ι} {k : ℕ}

/-- **A Kraus branch of the sequential measurement of `Z̄_0, …, Z̄_{k-1}`** (Lemma 13.5 for each
logical qubit in turn): the branch `b m` of the step `m` measures the transversal operator of
`Z̄_m`. -/
abbrev SeqBranch (S : StabCode ι) := ℕ → MeasBranch S

/-- The Kraus operator of a sequential measurement branch: the `k` steps in sequence, step `m`
measuring `⨂ W m`. -/
noncomputable def SeqBranch.op (k t : ℕ) (W : ℕ → ι → Matrix F2 F2 ℂ) (b : SeqBranch S) :
    Matrix (ι → F2) (ι → F2) ℂ :=
  seqProd (fun m => (b m).op t (W m)) k

/-- The outcome of a sequential measurement branch: the bit of each step, flipped by the known sign
`f j` of `Z̄_j = sgn (f j) · ⨂ W`. -/
noncomputable def SeqBranch.outcome (t : ℕ) (f : Fin k → F2) (b : SeqBranch S) : Fin k → F2 :=
  fun j => (b j.val).outcome t + f j

/-- The number of faults of a sequential measurement branch. -/
def SeqBranch.faults (k t : ℕ) (b : SeqBranch S) : ℕ :=
  ∑ m ∈ range k, (b m).faults t

/-- **A Kraus branch of the preparation of `|0̄ ⋯ 0̄⟩`**: Knill EC on an arbitrary input and a
sequential measurement branch, post-selected on the outcome `0`. -/
structure PrepBranch (S : StabCode ι) (k t : ℕ) (f : Fin k → F2) where
  /-- The input. -/
  ψ : (ι → F2) → ℂ
  /-- The first EC branch. -/
  ec₀ : KnillBranch S
  /-- The measurement branch. -/
  meas : SeqBranch S
  outcome_eq : SeqBranch.outcome t f meas = 0

variable {κ : Type} [Fintype κ] [DecidableEq κ]

variable {κ' : Type}

/-- The Clifford-teleportation circuit of the logical `CNOT` from the logical qubit `j` of block
`0` to the logical qubit `j'` of block `1` (Figure 13.5). -/
noncomputable abbrev cxCircuit (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ')
    (z₂ : F₂.toLogicalFrame.ZeroState) (j j' : Fin k) (mx mz : Fin 2 × ι → F2) :=
  teleCircuit (Subtype.val : (S.blockPower (Fin 2)).hat → Symp (Fin 2 × ι) F2)
    (minWeightSympDecoder Subtype.val) (cliffordAction F₂.toLogicalFrame (crossCNOT j j'))
    (idealPrep (cliffordAncState (S.blockPower (Fin 2)) (encodedGate F₂ z₂
      (Clifford.cnot ((0 : Fin 2), j) ((1 : Fin 2), j'))))) mx mz

/-- A Kraus branch of the teleported `CNOT` gadget between two blocks. -/
structure CXBranch (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ')
    (z₂ : F₂.toLogicalFrame.ZeroState) (j j' : Fin k) where
  /-- The records. -/
  mx : Fin 2 × ι → F2
  /-- The records. -/
  mz : Fin 2 × ι → F2
  /-- The fault path. -/
  Φ : Finset (KnillLoc (Fin 2 × ι) (Fin 2 × (Fin 2 × ι)))
  /-- The fault operators. -/
  N : KnillLoc (Fin 2 × ι) (Fin 2 × (Fin 2 × ι)) →
    Matrix (Fin 3 × (Fin 2 × ι) → F2) (Fin 3 × (Fin 2 × ι) → F2) ℂ
  isFault : (cxCircuit F₂ z₂ j j' mx mz).IsFaultFamily Φ N

/-- The Kraus operator of a `CNOT` branch, read on the two blocks. -/
noncomputable def CXBranch.op {F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ'}
    {z₂ : F₂.toLogicalFrame.ZeroState} {j j' : Fin k} (b : CXBranch F₂ z₂ j j') :
    Matrix (Fin 2 → ι → F2) (Fin 2 → ι → F2) ℂ :=
  ((cxCircuit F₂ z₂ j j' b.mx b.mz).krausOp (A := fun _ => Unit) (fun l _ => b.N l)
    fun _ => ()).submatrix (qubitBlocks (Fin 2) ι).symm (qubitBlocks (Fin 2) ι).symm

/-- The logical `CNOT_{j j'}` (`j ≠ j'`) inside a block as a Clifford operator. -/
noncomputable def cnotC (p : {p : Fin k × Fin k // p.1 ≠ p.2}) : _root_.Clifford (Fin k) :=
  ⟨⟨Clifford.cnot p.val.1 p.val.2, Clifford.cnot_mem_unitaryGroup p.property⟩,
    GateTeleportation.cnot_mem_clifford p.property⟩

/-! ### Fault tolerance of the gadgets -/

variable (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
  (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1))

/-- The single-qubit factors of the logical `Z̄_j` of a frame. -/
noncomputable def zWj (j : Fin k) : ι → Matrix F2 F2 ℂ :=
  fun i => siteHerm (Symp.x (F.zbar j).toSymp i) (Symp.z (F.zbar j).toSymp i)

omit [Fintype κ] [DecidableEq κ] in
/-- Every logical `Z̄_j` of a frame is `±` the transversal operator `zWj`. -/
theorem exists_zbar_eq :
    ∃ f : Fin k → F2, ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j) := by
  choose f hf using fun j =>
    exists_toMatrix_eq_sgn_smul_piKron (F.toLogicalFrame.isHermitian_zbar j)
  exact ⟨f, hf⟩

variable [NeZero k] {f : Fin k → F2}
  (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))

/-- The transversal operators measured at the steps of the sequential measurement. -/
noncomputable def zWs (m : ℕ) : ι → Matrix F2 F2 ℂ := zWj F (qIdx k m)

include hf in
/-- **Each step of the sequential measurement acts on corrupted encoders** as the ideal
measurement of `Z̄_{m mod k}`, with the output error bounded by the input weight plus the faults
of the step. -/
theorem MeasBranch.op_mul_enc (b : MeasBranch S) (m : ℕ) (r : ℕ)
    (hr : r + b.faults t ≤ t) (E : Matrix (ι → F2) (ι → F2) ℂ)
    (hE : E ∈ siteErrors (fun _ : ι => F2) r) :
    ∃ G ∈ siteErrors (fun _ : ι => F2) (r + b.faults t),
      b.op t (zWs F m) * E * (F.toIdealDecoder z hMin hd).enc.toMatrix =
        G * (F.toIdealDecoder z hMin hd).enc.toMatrix *
          logProj (Pauli.toMatrix (Pauli.Z (qIdx k m) : Pauli (Fin k)))
            (b.outcome t + f (qIdx k m)) := by
  have hU := F.piKron_isLogicalInvolution z hMin hd (W := zWj F (qIdx k m))
    (fun _ => siteHerm_mul_self _ _)
    (piKron_mul_encoderMatrix F.toLogicalFrame z (qIdx k m) (hf (qIdx k m)))
  obtain ⟨G, hG, hY⟩ := hU.repProd_mul_enc_le (sA := fun i => (b.rounds i).faults)
    (sB := fun j => (b.ecs j).Φ.card) (oA := fun i => (b.rounds i).bit)
    (fun i _ => round_isCliffRound (fun _ => siteHerm_mul_self _ _) (b.rounds i).m
      (b.rounds i).hγ (b.rounds i).hG (b.rounds i).hM)
    (fun j _ => (b.ecs j).isFTEC F z hMin hd) hr hE
  refine ⟨G, hG, ?_⟩
  rw [MeasBranch.outcome, ← logProj_sgn_smul]
  exact hY

omit [Fintype κ] [DecidableEq κ] in
theorem SeqBranch.single_outcome (b : SeqBranch S) :
    Matrix.single (fun i : Fin k => (b i.val).outcome t + f (qIdx k i.val))
        (fun i : Fin k => (b i.val).outcome t + f (qIdx k i.val)) (1 : ℂ) =
      Matrix.single (SeqBranch.outcome t f b) (SeqBranch.outcome t f b) 1 := by
  have h : (fun i : Fin k => (b i.val).outcome t + f (qIdx k i.val)) =
      SeqBranch.outcome t f b := by
    funext i
    rw [qIdx_val]
    rfl
  rw [h]

include hf in
/-- **Lemma 13.5 for all the logical `Z̄_j` of a stabilizer code, in sequence**: every Kraus
operator of the sequential measurement satisfies the MCP for the measurement in the logical
basis, with the total number of faults. -/
theorem SeqBranch.isFTMeas (b : SeqBranch S) :
    (F.toIdealDecoder z hMin hd).IsFTMeas
      (Matrix.single (SeqBranch.outcome t f b) (SeqBranch.outcome t f b) 1)
      (SeqBranch.op k t (zWs F) b) (SeqBranch.faults k t b) := by
  have h := (F.toIdealDecoder z hMin hd).seqProd_isFTMeas (M := fun m => (b m).op t (zWs F m))
    (P := fun m => logProj (Pauli.toMatrix (Pauli.Z (qIdx k m) : Pauli (Fin k)))
      ((b m).outcome t + f (qIdx k m))) (s := fun m => (b m).faults t) (n := k)
    (fun m _ r hr E hE => (b m).op_mul_enc F z hMin hd hf m r hr E hE)
    (by rw [seqProd_logProj_eq_single (fun m => (b m).outcome t + f (qIdx k m)),
      Matrix.single_mul_single_same, mul_one])
  rwa [seqProd_logProj_eq_single (fun m => (b m).outcome t + f (qIdx k m)),
    SeqBranch.single_outcome] at h

include hf in
/-- **Lemma 13.5 (preparation form) for `|0̄ ⋯ 0̄⟩` of a stabilizer code with `k` logical
qubits**: Knill EC on an arbitrary input followed by the sequential measurement of all the
`Z̄_j`, kept when every outcome is `0`, is a fault-tolerant preparation. -/
theorem PrepBranch.isFTPrep (b : PrepBranch S k t f) :
    (F.toIdealDecoder z hMin hd).IsFTPrep (Pi.single 0 1)
      (SeqBranch.op k t (zWs F) b.meas *ᵥ (b.ec₀.op *ᵥ b.ψ))
      (b.ec₀.Φ.card + SeqBranch.faults k t b.meas) := by
  refine (F.toIdealDecoder z hMin hd).seqProd_isFTPrep
    (M := fun m => (b.meas m).op t (zWs F m))
    (P := fun m => logProj (Pauli.toMatrix (Pauli.Z (qIdx k m) : Pauli (Fin k)))
      ((b.meas m).outcome t + f (qIdx k m))) (s := fun m => (b.meas m).faults t) (n := k)
    (fun m _ r hr E hE => (b.meas m).op_mul_enc F z hMin hd hf m r hr E hE)
    (b.ec₀.isFTEC F z hMin hd) (fun y => ⟨y 0, ?_⟩) b.ψ
  rw [seqProd_logProj_eq_single (fun m => (b.meas m).outcome t + f (qIdx k m)),
    SeqBranch.single_outcome, b.outcome_eq]
  exact CSSProtocol.single_mulVec_eq _ y

omit [NeZero k] in
/-- **The teleported `CNOT` from the logical qubit `j` of one block to the logical qubit `j'` of
another is a fault-tolerant two-block gate** (Figure 13.5, Definitions 10.10–10.11 per block). -/
theorem CXBranch.isFTBlockGate [Finite κ'] (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ')
    (z₂ : F₂.toLogicalFrame.ZeroState) (hMin₂ : F₂.IsMinWeight)
    (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2)) {j j' : Fin k}
    (b : CXBranch F₂ z₂ j j') :
    (F.toIdealDecoder z hMin hd).IsFTBlockGate (B := Fin 2) (crossCNOTBlocks j j') b.op
      b.Φ.card :=
  teleCircuit_crossCNOT_isFTBlockGate S hd F z hMin F₂ z₂ hMin₂ hF₂ j j' b.mx b.mz
    (A := fun _ => Unit) (fun _ => b.isFault) _

/-! ### The protocol for `k` logical qubits per block -/

/-- **Theorem 13.3 for a stabilizer code with `k ≥ 1` logical qubits per block**
(Definition 10.5): a universal fault-tolerant protocol from noisy Hilbert-space gadgets with
arbitrary faults. Preparation of `|0̄ ⋯ 0̄⟩` and measurement in the logical basis by the
sequential Lemma 13.5 measurement of `Z̄_0, …, Z̄_{k-1}`; the logical `H_j` and `CNOT_{j j'}`
inside a block by Clifford teleportation; `T_j` by magic-state injection; the `CNOT` between
logical qubits of two blocks by Clifford teleportation on the code of two blocks; Knill EC. -/
noncomputable def protocol [Finite κ'] (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1)) {f : Fin k → F2}
    (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
    (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ') (z₂ : F₂.toLogicalFrame.ZeroState)
    (hMin₂ : F₂.IsMinWeight) (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2)) :
    FTProtocol S.codeSpace t (Fin k → F2) where
  dec := F.toIdealDecoder z hMin hd
  prepState := Pi.single 0 1
  prepState_ne_zero h := by
    have h0 := congrFun h 0
    simp at h0
  prep := ⟨PrepBranch S k t f, fun b => SeqBranch.op k t (zWs F) b.meas *ᵥ (b.ec₀.op *ᵥ b.ψ),
    fun b => b.ec₀.Φ.card + SeqBranch.faults k t b.meas⟩
  prep_ft b := b.isFTPrep F z hMin hd hf
  Outcome := Fin k → F2
  measProj o := Matrix.single o o 1
  measProj_isHermitian o := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_single, star_one]
  measProj_mul_self o := by rw [Matrix.single_mul_single_same, mul_one]
  sum_measProj := QCode.sum_single_self
  Residual := ι → F2
  meas := ⟨SeqBranch S, SeqBranch.outcome t f, SeqBranch.op k t (zWs F), SeqBranch.faults k t⟩
  meas_ft b := SeqBranch.isFTMeas F z hMin hd hf b
  Gate₁ := Fin k ⊕ Fin k ⊕ {p : Fin k × Fin k // p.1 ≠ p.2}
  gate₁Logical := blockGate₁
  gate₁ g := match g with
    | Sum.inl j => ⟨CliffBranch F z (hadC j), CliffBranch.op, fun b => b.Φ.card⟩
    | Sum.inr (Sum.inl j) => ⟨TBranch F z j, TBranch.op, fun b => b.Φ.card⟩
    | Sum.inr (Sum.inr p) => ⟨CliffBranch F z (cnotC p), CliffBranch.op, fun b => b.Φ.card⟩
  gate₁_ft g b := match g, b with
    | Sum.inl _, b => b.isFTGate F z hMin hd
    | Sum.inr (Sum.inl _), b => b.isFTGate F z hMin hd
    | Sum.inr (Sum.inr _), b => b.isFTGate F z hMin hd
  Gate := Fin k × Fin k
  arity _ := 2
  gateLogical g := crossCNOTBlocks g.1 g.2
  gate g := ⟨CXBranch F₂ z₂ g.1 g.2, CXBranch.op, fun b => b.Φ.card⟩
  gate_ft _ b := CXBranch.isFTBlockGate F z hMin hd F₂ z₂ hMin₂ hF₂ b
  universal := isUniversal_blocks
  storage := ⟨ErrBranch ι, fun b => b.E * FT.transversal1 (fun _ => 1),
    ErrBranch.s⟩
  storage_ft b := F.transversal1_isFTGate z hMin hd (fun _ => SteaneFTProtocol.one_unitary)
    (by rw [FT.transversal1, Matrix.piKron_one, Matrix.one_mul, Matrix.mul_one]) b.hE
  ec := ⟨KnillBranch S, KnillBranch.op, fun b => b.Φ.card⟩
  ec_ft b := b.isFTEC F z hMin hd
  switch := none

end Gadgets

/-! ### Existence and non-vacuity for `k` logical qubits per block -/

section Existence

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- **Every gadget of the protocol for `k ≥ 1` logical qubits has a branch**: the fault-free
branches (empty fault paths, the ideal cat state; for the preparation, cat readout records of
parity `f j` at the step of `Z̄_j`, so that every outcome is `0`). None of the fault-tolerance
properties of `protocol` holds vacuously. -/
theorem nonempty_branches (S : StabCode ι) {k : ℕ} [NeZero k] {κ κ' : Type}
    (F : S.Frame (Fin k) κ) (z : F.toLogicalFrame.ZeroState)
    (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) κ') (z₂ : F₂.toLogicalFrame.ZeroState)
    (t : ℕ) (f : Fin k → F2) (C : _root_.Clifford (Fin k)) (j j' : Fin k) :
    Nonempty (PrepBranch S k t f) ∧ Nonempty (SeqBranch S) ∧ Nonempty (KnillBranch S) ∧
      Nonempty (CliffBranch F z C) ∧ Nonempty (TBranch F z j) ∧
        Nonempty (CXBranch F₂ z₂ j j') ∧ Nonempty (ErrBranch ι) := by
  obtain ⟨kb⟩ := nonempty_knillBranch S
  have hι : 0 < Fintype.card ι := by
    have h := F.toLogicalFrame.card_eq
    have hk := NeZero.pos k
    rw [Fintype.card_fin, StabCode.numLogical] at h
    omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.1 hι
  let mb : SeqBranch S :=
    fun m => ⟨fun _ => .ideal (Pi.single i₀ (f (qIdx k m))), fun _ => kb⟩
  have hmb : SeqBranch.outcome t f mb = 0 := by
    funext i
    rw [SeqBranch.outcome, (mb i.val).outcome_eq_of_bit (c := f (qIdx k i.val))
      (fun _ => by simp [mb, CatRound.ideal, CatRound.bit]) t, qIdx_val, F2.add_self]
    rfl
  exact ⟨⟨⟨0, kb, mb, hmb⟩⟩, ⟨mb⟩, ⟨kb⟩, nonempty_cliffBranch F z C, nonempty_tBranch F z j,
    ⟨⟨0, 0, ∅, fun _ => 1, ⟨fun l hl => absurd hl (Finset.notMem_empty l),
      fun _ _ => Submodule.mem_span_singleton_self 1⟩⟩⟩, nonempty_errBranch⟩

omit [DecidableEq ι] in
/-- **Every stabilizer code with `k` logical qubits has a frame of least weight** with the
logical qubits `Fin k`. -/
theorem exists_frame_fin (S : StabCode ι) {k : ℕ} (hk : S.numLogical = k) :
    ∃ F : S.Frame (Fin k) (Fin S.rank), F.IsMinWeight := by
  obtain ⟨L⟩ := S.exists_logicalFrame
  rw [hk] at L
  obtain ⟨M, hM⟩ := StabCode.exists_isBasis S
  obtain ⟨F, -, -, hmin⟩ := StabCode.exists_frame hM L
  exact ⟨F, hmin⟩

/-- **Theorem 13.3 for every stabilizer code with `k ≥ 1` logical qubits** (Definition 10.5):
for a code of distance at least `2 t + 1`, a frame of least weight, the signs of its `Z̄_j`, a
frame of least weight of two blocks extending it and encoded zero states exist, so the noisy
protocol `protocol` is defined. -/
theorem exists_protocol (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) :
    ∃ (F : S.Frame (Fin k) (Fin S.rank)) (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight)
      (f : Fin k → F2) (hf : ∀ j, Pauli.toMatrix (F.zbar j) = sgn (f j) • Matrix.piKron (zWj F j))
      (F₂ : (S.blockPower (Fin 2)).Frame (Fin 2 × Fin k) (Fin (S.blockPower (Fin 2)).rank))
      (z₂ : F₂.toLogicalFrame.ZeroState) (hMin₂ : F₂.IsMinWeight)
      (hF₂ : F₂.toLogicalFrame = F.toLogicalFrame.blockPower (Fin 2)),
        (protocol F z hMin hd hf F₂ z₂ hMin₂ hF₂).gateLogical =
          fun g => crossCNOTBlocks g.1 g.2 := by
  obtain ⟨F, hMin⟩ := exists_frame_fin S hk
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  obtain ⟨f, hf⟩ := exists_zbar_eq F
  obtain ⟨F₂, hF₂, hMin₂⟩ := StabCode.Frame.exists_blockPower_frame F.toLogicalFrame (Fin 2)
  obtain ⟨z₂⟩ := StabCode.LogicalFrame.nonempty_zeroState F₂.toLogicalFrame
  exact ⟨F, z, hMin, f, hf, F₂, z₂, hMin₂, hF₂, rfl⟩

/-- **Theorem 13.3 for every stabilizer code with `k ≥ 1` logical qubits**: a universal
fault-tolerant protocol from noisy gadgets exists. -/
theorem nonempty_ftProtocol (S : StabCode ι) {k : ℕ} [NeZero k] (hk : S.numLogical = k) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) : Nonempty (FTProtocol S.codeSpace t (Fin k → F2)) := by
  obtain ⟨F, z, hMin, f, hf, F₂, z₂, hMin₂, hF₂, -⟩ := exists_protocol S hk hd
  exact ⟨protocol F z hMin hd hf F₂ z₂ hMin₂ hF₂⟩

/-- **The hypotheses are satisfiable beyond CSS codes**: the five-qubit code `[[5, 1, 3]]`
(stabilizer `XZZXI` and its cyclic shifts) has one logical qubit and distance `3`, so
`nonempty_ftProtocol` applies with `k = 1` and `t = 1`. -/
theorem nonempty_ftProtocol_fiveQubit :
    Nonempty (FTProtocol FiveQubit513.cyclic.codeSpace 1 (Fin 1 → F2)) :=
  nonempty_ftProtocol FiveQubit513.cyclic FiveQubit513.numLogical_cyclic
    FiveQubit513.distGE_cyclic

/-- **The hypotheses are satisfiable with two logical qubits and a non-CSS code**: two blocks of
the five-qubit code form a `[[10, 2, 3]]` stabilizer code, so `nonempty_ftProtocol` applies with
`k = 2` and `t = 1`. -/
theorem nonempty_ftProtocol_fiveQubit_pair :
    Nonempty (FTProtocol (FiveQubit513.cyclic.blockPower (Fin 2)).codeSpace 1 (Fin 2 → F2)) :=
  nonempty_ftProtocol _
    (by rw [StabCode.numLogical_blockPower, FiveQubit513.numLogical_cyclic]; rfl)
    (distGE_blockPower FiveQubit513.distGE_cyclic 2)

end Existence

end StabProtocol
