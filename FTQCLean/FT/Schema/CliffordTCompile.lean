/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Schema.CliffordTGadget

/-!
# Compiling a logical Clifford+T circuit to a logical Clifford circuit

Gottesman (arXiv:1310.2984, Section 6, l.441–449 and l.573–583) completes a universal gate set by
the `π/8` gate, performed with a magic state, Clifford gates, measurements and a Pauli
correction depending on the measured bits. This file compiles a logical Clifford+T circuit on `Bd`
blocks into a logical Clifford circuit on `Bd + 2 * tCount Ct` blocks, one pair of ancilla blocks
per `T` gate, with an adaptive read-out rule and a Pauli-frame post-processing.

* `CliffordWord.CTStep`, `CliffordWord.ctWord`, `CliffordWord.ctLaw`: a step of a logical
  Clifford+T circuit, the unitary of a circuit, and its output law on the input `inputVec inp`.
* `CliffordWord.ctCliff q₀ Ct`: the compiled logical Clifford circuit. The first `T` gate of `Ct`
  uses the last pair of ancilla blocks, the rest of the circuit the blocks before them.
* `CliffordWord.ctState q₀ Ct σ`: the compiled input, `σ` on the data blocks and the magic input
  `CliffordWord.magicVec q₀` on every pair of ancilla blocks.
* `CliffordWord.ctBas q₀ bas Ct f`, `CliffordWord.ctRank Ct`: the adaptive read-out rule from a
  Pauli frame `f`, causal for the rank (`CliffordWord.causalBlocks_ctBas`).
* `CliffordWord.ctPost q₀ bas Ct f`: the Pauli-frame post-processing of the outcomes.

## Main statements

* `CliffordWord.pushforward_ctPost`: for every Pauli frame and every input matrix, the compiled
  circuit read out adaptively and post-processed has the law of the Clifford+T circuit.
* `CliffordWord.pushforward_ctCompile`: the compile theorem on the input `inputVec inp`.
-/

open Finset Matrix CSSTower CSSInput PhaseTeleport
open MagicRealize (rf rf_zero rf_one)

namespace CliffordWord

section Compile

variable {Bd : ℕ} {K : Type} [Fintype K] [DecidableEq K]

/-- **A step of a logical Clifford+T circuit** on `Bd` blocks of logical qubits `K`: a step of a
logical Clifford circuit, or the `π/8` gate `T` on one logical qubit (Gottesman
arXiv:1310.2984, Section 6, l.447–449). -/
inductive CTStep (Bd : ℕ) (K : Type) where
  /-- A Clifford step. -/
  | cliff (s : CliffStep Bd K)
  /-- The `T` gate on the logical qubit `q`. -/
  | t (q : Fin Bd × K)

/-- The unitary of a step of a logical Clifford+T circuit. -/
noncomputable def CTStep.mat : CTStep Bd K → Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ
  | .cliff s => cliffWord [s]
  | .t q => Clifford.tGate q

/-- **The unitary of a logical Clifford+T circuit**: the product of the unitaries of its steps,
the first step rightmost. -/
noncomputable def ctWord : List (CTStep Bd K) → Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ
  | [] => 1
  | s :: C => ctWord C * s.mat

/-- **The output law of a logical Clifford+T circuit on an input matrix** `σ`: the Born law
`PhaseTeleport.mixedBorn` of `U σ U†`, `U = ctWord C`, every block `i` read in the logical `Z`
basis (`bas i = false`) or the logical `X` basis (`bas i = true`). -/
noncomputable def ctLawOn (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    (bas : Fin Bd → Bool) (C : List (CTStep Bd K)) : (Fin Bd → (K → F2) × (K → F2)) → ℝ :=
  mixedBorn (ctWord C * σ * (ctWord C)ᴴ) bas

/-- **The output law of a logical Clifford+T circuit** (Gottesman arXiv:1310.2984, Section 6,
l.441–449): its law on the input state `inputVec inp`, the product of `|0⟩` and `|+⟩` states. -/
noncomputable def ctLaw (inp : Fin Bd → K → Bool) (bas : Fin Bd → Bool)
    (C : List (CTStep Bd K)) : (Fin Bd → (K → F2) × (K → F2)) → ℝ :=
  ctLawOn (vecMulVec (inputVec inp) (star (inputVec inp))) bas C

/-- The number of `T` gates of a logical Clifford+T circuit. -/
def tCount : List (CTStep Bd K) → ℕ
  | [] => 0
  | .cliff _ :: C => tCount C
  | .t _ :: C => tCount C + 1

omit [Fintype K] [DecidableEq K] in
/-- A logical Clifford+T circuit has at most as many `T` gates as steps. -/
theorem tCount_le_length (C : List (CTStep Bd K)) : tCount C ≤ C.length := by
  induction C with
  | nil => exact le_rfl
  | cons s C ih => cases s <;> simp only [tCount, List.length_cons] <;> omega

/-- **The data qubits in the compiled register** of `Bd + 2 * tCount C` blocks: the register of
the circuit `C` with the two ancilla blocks of its first `T` gate appended last. -/
def embQ : (C : List (CTStep Bd K)) → Fin Bd × K → Fin (Bd + 2 * tCount C) × K
  | [], p => p
  | .cliff _ :: C, p => embQ C p
  | .t _ :: C, p => (Fin.castAdd 2 (embQ C p).1, (embQ C p).2)

/-- A Clifford step on the data blocks as a step of the compiled register. -/
def embStep : (C : List (CTStep Bd K)) → CliffStep Bd K → CliffStep (Bd + 2 * tCount C) K
  | [], s => s
  | .cliff _ :: C, s => embStep C s
  | .t _ :: C, s => (embStep C s).liftSpare

/-- **The compiled logical Clifford circuit** of a Clifford+T circuit (Gottesman
arXiv:1310.2984, Section 6, l.447–449 and l.573–583): each Clifford step acts on the data blocks,
each `T` gate is replaced by its gadget `tGadget` on two fresh ancilla blocks with designated
qubit `q₀`. -/
def ctCliff (q₀ : K) : (C : List (CTStep Bd K)) → List (CliffStep (Bd + 2 * tCount C) K)
  | [] => []
  | .cliff s :: C => embStep C s :: ctCliff q₀ C
  | .t q :: C => tGadget (embQ C q) q₀ ++ (ctCliff q₀ C).map CliffStep.liftSpare

/-- **The compiled input state**: the input matrix `σ` of the data blocks, with the magic input
`magicVec q₀` on the two ancilla blocks of every `T` gate. -/
noncomputable def ctState (q₀ : K) : (C : List (CTStep Bd K)) →
    Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ →
      Matrix (Fin (Bd + 2 * tCount C) × K → F2) (Fin (Bd + 2 * tCount C) × K → F2) ℂ
  | [], σ => σ
  | .cliff _ :: C, σ => ctState q₀ C σ
  | .t _ :: C, σ => regTensor (ctState q₀ C σ) (vecMulVec (magicVec q₀) (star (magicVec q₀)))

/-- A matrix of the data blocks as a matrix of the compiled register, the identity on the
ancilla blocks. -/
noncomputable def ctLift : (C : List (CTStep Bd K)) →
    Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ →
      Matrix (Fin (Bd + 2 * tCount C) × K → F2) (Fin (Bd + 2 * tCount C) × K → F2) ℂ
  | [], A => A
  | .cliff _ :: C, A => ctLift C A
  | .t _ :: C, A => regTensor (ctLift C A) 1

/-- **The Pauli frame after a `T` gadget** on the data qubit `q`, the ancilla blocks read
`y`: the `Z` frame of `q` changes by the correction `gadCorr q₀ c y`, `c` the `X` frame of `q`. -/
def tFrame (q₀ : K) (q : Fin Bd × K) (f : Symp (Fin Bd × K) F2) (y : Fin 2 → (K → F2) × (K → F2)) :
    Symp (Fin Bd × K) F2 :=
  Symp.mk (Symp.x f) (Function.update (Symp.z f) q (Symp.z f q + gadCorr q₀ (Symp.x f q) y))

/-- **The adaptive read-out rule of the compiled register**, from the Pauli frame `f` of the data
blocks (Gottesman arXiv:1310.2984, Section 6, l.441 and l.573–583): the ancilla blocks of each
`T` gate are read by `gadRule` from the `X` frame of its data qubit, and the frame is updated
along the circuit; the data blocks are read in the bases `bas`. -/
def ctBas (q₀ : K) (bas : Fin Bd → Bool) : (C : List (CTStep Bd K)) → Symp (Fin Bd × K) F2 →
    (Fin (Bd + 2 * tCount C) → (K → F2) × (K → F2)) → Fin (Bd + 2 * tCount C) → Bool
  | [], _, _ => bas
  | .cliff s :: C, f, y => ctBas q₀ bas C (CliffordCircuit.frameLin [s.gate] f) y
  | .t q :: C, f, y => Fin.addCases (m := Bd + 2 * tCount C) (n := 2)
      (ctBas q₀ bas C (tFrame q₀ q f fun j => y (Fin.natAdd (Bd + 2 * tCount C) j))
        fun i => y (Fin.castAdd 2 i))
      (gadRule q₀ (Symp.x f q) fun j => y (Fin.natAdd (Bd + 2 * tCount C) j))

/-- **The Pauli-frame post-processing of the compiled register**, from the Pauli frame `f`: the
outcome of the data blocks corrected by the read-out of the final frame. -/
def ctPost (q₀ : K) (bas : Fin Bd → Bool) : (C : List (CTStep Bd K)) →
    Symp (Fin Bd × K) F2 → (Fin (Bd + 2 * tCount C) → (K → F2) × (K → F2)) →
      Fin Bd → (K → F2) × (K → F2)
  | [], f, y => fun i => y i + readOut bas (FTQCLean.Tower.blockFrame f) i
  | .cliff s :: C, f, y => ctPost q₀ bas C (CliffordCircuit.frameLin [s.gate] f) y
  | .t q :: C, f, y => ctPost q₀ bas C (tFrame q₀ q f fun j => y (Fin.natAdd (Bd + 2 * tCount C) j))
      fun i => y (Fin.castAdd 2 i)

/-- **The rank of the blocks of the compiled register**: the ancilla blocks of the first `T` gate
have ranks `0` and `1`, the blocks of the rest of the circuit their ranks plus `2`. -/
def ctRank : (C : List (CTStep Bd K)) → Fin (Bd + 2 * tCount C) → ℕ
  | [] => fun _ => 0
  | .cliff _ :: C => ctRank C
  | .t _ :: C => Fin.addCases (m := Bd + 2 * tCount C) (n := 2) (fun i => ctRank C i + 2)
      fun j => j.val

/-! ### Linear algebra of the compiled register -/

theorem ctWord_cons (s : CTStep Bd K) (C : List (CTStep Bd K)) :
    ctWord (s :: C) = ctWord C * s.mat :=
  rfl

theorem cliffWord_cons (s : CliffStep Bd K) (C : List (CliffStep Bd K)) :
    cliffWord (s :: C) = cliffWord C * cliffWord [s] :=
  cliffWord_append [s] C

omit [Fintype K] [DecidableEq K] in
theorem regTensor_smul (c : ℂ) (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    (τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ) :
    regTensor (c • σ) τ = c • regTensor σ τ := by
  ext u v
  rw [regTensor_apply, Matrix.smul_apply, Matrix.smul_apply, regTensor_apply, smul_eq_mul,
    smul_eq_mul, mul_assoc]

omit [DecidableEq K] in
theorem regTensor_diagonal_one (h : (Fin Bd × K → F2) → ℂ) :
    regTensor (diagonal h) 1 = diagonal fun u => h fun p => u (Fin.castAdd 2 p.1, p.2) := by
  ext u v
  rw [regTensor_apply, diagonal_apply, diagonal_apply, Matrix.one_apply]
  by_cases huv : u = v
  · subst huv
    simp
  · rw [ite_eq_right huv]
    split_ifs with h1 h2
    · exact absurd (by rw [← spareJoin_restrict u, ← spareJoin_restrict v, h1, h2]) huv
    all_goals simp

theorem regTensor_one_conj (X Y Z : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    (τ : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ) :
    regTensor X 1 * regTensor Y τ * (regTensor Z 1)ᴴ = regTensor (X * Y * Zᴴ) τ := by
  rw [conjTranspose_regTensor, regTensor_mul, regTensor_mul, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one]

/-- **A lifted conjugation of the compiled state** is the compiled state of the conjugated
matrix. -/
theorem ctLift_mul_ctState (q₀ : K) (C : List (CTStep Bd K))
    (A σ B : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ) :
    ctLift C A * ctState q₀ C σ * (ctLift C B)ᴴ = ctState q₀ C (A * σ * Bᴴ) := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | cliff s => exact ih
    | t q => exact (regTensor_one_conj _ _ _ _).trans (congrArg (regTensor · _) ih)

theorem ctState_smul (q₀ : K) (C : List (CTStep Bd K)) (c : ℂ)
    (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ) :
    ctState q₀ C (c • σ) = c • ctState q₀ C σ := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | cliff s => exact ih
    | t q => exact (congrArg (regTensor · _) ih).trans (regTensor_smul _ _ _)

/-- A Clifford step on the data blocks is the lift of its unitary to the compiled register. -/
theorem cliffWord_embStep (C : List (CTStep Bd K)) (s : CliffStep Bd K) :
    cliffWord [embStep C s] = ctLift C (cliffWord [s]) := by
  induction C with
  | nil => rfl
  | cons s' C ih =>
    cases s' with
    | cliff s' => exact ih
    | t q => exact (cliffWord_map_liftSpare [embStep C s]).trans (congrArg (regTensor · 1) ih)

omit [DecidableEq K] in
/-- A diagonal gate controlled by a data qubit is the lift of the diagonal gate of the data
blocks. -/
theorem diagonal_embQ (C : List (CTStep Bd K)) (q : Fin Bd × K) (g : F2 → ℂ) :
    diagonal (fun a => g (a (embQ C q))) = ctLift C (diagonal fun d => g (d q)) := by
  induction C with
  | nil => rfl
  | cons s C ih =>
    cases s with
    | cliff s => exact ih
    | t q' =>
      have h := regTensor_diagonal_one (Bd := Bd + 2 * tCount C) fun d => g (d (embQ C q))
      exact h.symm.trans
        (congrArg (fun X => regTensor X (1 : Matrix (Fin 2 × K → F2) (Fin 2 × K → F2) ℂ)) ih)

theorem mixedBorn_smul_ofReal {B : ℕ} (r : ℝ) (ρ : Matrix (Fin B × K → F2) (Fin B × K → F2) ℂ)
    (bas : Fin B → Bool) (y : Fin B → (K → F2) × (K → F2)) :
    mixedBorn ((r : ℂ) • ρ) bas y = r * mixedBorn ρ bas y := by
  unfold mixedBorn
  split_ifs
  · rw [smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.re_ofReal_mul]
  · rw [mul_zero]

/-- **Conjugating a conjugation by an intertwiner**: if `U P = c (P' V)`, then
`U (P σ P†) U† = |c|² P' (V σ V†) P'†`. -/
theorem mul_conj_eq_smul {n : Type} [Fintype n] {U P P' V : Matrix n n ℂ} {c : ℂ}
    (h : U * P = c • (P' * V)) (σ : Matrix n n ℂ) :
    U * (P * σ * Pᴴ) * Uᴴ = (c * star c) • (P' * (V * σ * Vᴴ) * P'ᴴ) := by
  calc U * (P * σ * Pᴴ) * Uᴴ = (U * P) * σ * (U * P)ᴴ := by
        simp only [conjTranspose_mul, Matrix.mul_assoc]
    _ = _ := by
        rw [h]
        simp only [conjTranspose_smul, conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, Matrix.mul_assoc, mul_comm (star c)]

theorem sum_append_two {M : ℕ} {α R : Type} [Fintype α] [AddCommMonoid R]
    (F : (Fin (M + 2) → α) → R) :
    ∑ y, F y = ∑ y₂ : Fin 2 → α, ∑ y₁ : Fin M → α, F (Fin.append y₁ y₂) := by
  rw [← (Fin.appendEquiv M 2).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  rfl

/-! ### The compile theorem -/

omit [Fintype K] [DecidableEq K] in
theorem outcome_add_self {B : ℕ} (R : Fin B → (K → F2) × (K → F2)) : R + R = 0 := by
  funext i
  ext k <;> simp [CharTwo.add_self_eq_zero]

/-- **The law of the data blocks with no `T` gate**: post-processing by the read-out of the
frame `f` turns the Born law of `P σ P†`, `P = X^a Z^b` for the frame `f = (a | b)`, into the
Born law of `σ`. -/
theorem pushforward_frame (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
    (bas : Fin Bd → Bool) (f : Symp (Fin Bd × K) F2) (yd : Fin Bd → (K → F2) × (K → F2)) :
    ComposableFT.pushforward (fun y => y + readOut bas (FTQCLean.Tower.blockFrame f))
      (adaptBorn (cliffWord ([] : List (CliffStep Bd K)) *
        (pmat (Symp.x f) (Symp.z f) * σ * (pmat (Symp.x f) (Symp.z f))ᴴ) *
          (cliffWord ([] : List (CliffStep Bd K)))ᴴ) fun _ => bas) yd =
      mixedBorn (1 * σ * 1ᴴ) bas yd := by
  have h1 : cliffWord ([] : List (CliffStep Bd K)) = 1 := rfl
  have hR := outcome_add_self (readOut bas (FTQCLean.Tower.blockFrame f))
  unfold ComposableFT.pushforward
  rw [h1, conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one,
    Finset.sum_eq_single_of_mem (yd + readOut bas (FTQCLean.Tower.blockFrame f))]
  · rw [adaptBorn_const, mixedBorn_pmat_conj, add_assoc, hR, add_zero]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [add_assoc, hR, add_zero]
  · intro y hy hne
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy
    exact absurd (by rw [← hy, add_assoc, hR, add_zero]) hne

/-- **The compile theorem with a Pauli frame** (Gottesman arXiv:1310.2984, Section 6,
l.441–449 and l.573–583): for every Pauli frame `f` of the data blocks and every input matrix
`σ`, the compiled circuit on the compiled input state of `P σ P†`, `P` the Pauli operator of
`f`, read out adaptively by `ctBas` and post-processed by `ctPost`, has the law of the
Clifford+T circuit on `σ`. -/
theorem pushforward_ctPost (q₀ : K) (bas : Fin Bd → Bool) (C : List (CTStep Bd K)) :
    ∀ (f : Symp (Fin Bd × K) F2) (σ : Matrix (Fin Bd × K → F2) (Fin Bd × K → F2) ℂ)
      (yd : Fin Bd → (K → F2) × (K → F2)),
      ComposableFT.pushforward (β := Fin Bd → (K → F2) × (K → F2)) (ctPost q₀ bas C f)
        (adaptBorn (cliffWord (ctCliff q₀ C) *
          ctState q₀ C (pmat (Symp.x f) (Symp.z f) * σ * (pmat (Symp.x f) (Symp.z f))ᴴ) *
            (cliffWord (ctCliff q₀ C))ᴴ) (ctBas q₀ bas C f)) yd =
        mixedBorn (ctWord C * σ * (ctWord C)ᴴ) bas yd := by
  induction C with
  | nil => exact fun f σ yd => pushforward_frame σ bas f yd
  | cons s C ih =>
    cases s with
    | cliff s =>
      intro f σ yd
      obtain ⟨c, hc, hU⟩ := cliffWord_mul_pmat [s] f
      have hcc : c * star c = 1 := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hc]
        simp
      have e : cliffWord (embStep C s :: ctCliff q₀ C) *
          ctState q₀ C (pmat (Symp.x f) (Symp.z f) * σ * (pmat (Symp.x f) (Symp.z f))ᴴ) *
            (cliffWord (embStep C s :: ctCliff q₀ C))ᴴ =
          cliffWord (ctCliff q₀ C) * ctState q₀ C
            (pmat (Symp.x (CliffordCircuit.frameLin [s.gate] f))
              (Symp.z (CliffordCircuit.frameLin [s.gate] f)) *
              (cliffWord [s] * σ * (cliffWord [s])ᴴ) *
              (pmat (Symp.x (CliffordCircuit.frameLin [s.gate] f))
                (Symp.z (CliffordCircuit.frameLin [s.gate] f)))ᴴ) *
            (cliffWord (ctCliff q₀ C))ᴴ := by
        rw [cliffWord_cons, cliffWord_embStep, CSSTower.conj_mul, ctLift_mul_ctState,
          mul_conj_eq_smul hU, hcc, one_smul]
        rfl
      have h := ih (CliffordCircuit.frameLin [s.gate] f) (cliffWord [s] * σ * (cliffWord [s])ᴴ) yd
      rw [← e] at h
      refine h.trans ?_
      rw [ctWord_cons, CTStep.mat, CSSTower.conj_mul]
    | t q =>
      intro f σ yd
      have hκ : ∀ z : ℂ, z * star (rf (Real.pi / 8) 0) * star (z * star (rf (Real.pi / 8) 0))
          = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
        rw [star_mul', star_star]
        have h0 := star_rf_mul_self (Real.pi / 8) 0
        calc z * star (rf (Real.pi / 8) 0) * (star z * rf (Real.pi / 8) 0) =
            z * star z * (star (rf (Real.pi / 8) 0) * rf (Real.pi / 8) 0) := by ring
          _ = _ := by
            rw [h0, mul_one, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hX : ∀ y₂ : Fin 2 → (K → F2) × (K → F2),
          spareCond (mixedVec (gadRule q₀ (Symp.x f q) y₂) y₂)
            (cliffWord (tGadget (embQ C q) q₀ ++ (ctCliff q₀ C).map CliffStep.liftSpare) *
              regTensor (ctState q₀ C
                (pmat (Symp.x f) (Symp.z f) * σ * (pmat (Symp.x f) (Symp.z f))ᴴ))
                (vecMulVec (magicVec q₀) (star (magicVec q₀))) *
              (cliffWord (tGadget (embQ C q) q₀ ++ (ctCliff q₀ C).map CliffStep.liftSpare))ᴴ) =
          ((‖gadAmp q₀ (mixedVec (gadRule q₀ (Symp.x f q) y₂) y₂) (Symp.x f q)‖ ^ 2 : ℝ) : ℂ) •
            (cliffWord (ctCliff q₀ C) * ctState q₀ C
              (pmat (Symp.x (tFrame q₀ q f y₂)) (Symp.z (tFrame q₀ q f y₂)) *
                (Clifford.tGate q * σ * (Clifford.tGate q)ᴴ) *
                (pmat (Symp.x (tFrame q₀ q f y₂)) (Symp.z (tFrame q₀ q f y₂)))ᴴ) *
              (cliffWord (ctCliff q₀ C))ᴴ) := fun y₂ => by
        rw [spareCond_tGadget, diagonal_embQ C q (gadAmp q₀ (mixedVec (gadRule q₀ (Symp.x f q) y₂)
          y₂)), ctLift_mul_ctState, mul_conj_eq_smul (diagonal_mul_pmat _ q (Symp.x f) (Symp.z f)
          _ (gadAmp_gadRule_succ q₀ (Symp.x f q) y₂)), hκ, ctState_smul, CSSTower.conj_smul]
        rfl
      have key : ComposableFT.pushforward (β := Fin Bd → (K → F2) × (K → F2))
          (fun y : Fin (Bd + 2 * tCount C + 2) → (K → F2) × (K → F2) =>
            ctPost q₀ bas C (tFrame q₀ q f fun j => y (Fin.natAdd (Bd + 2 * tCount C) j))
              fun i => y (Fin.castAdd 2 i))
          (adaptBorn
            (cliffWord (tGadget (embQ C q) q₀ ++ (ctCliff q₀ C).map CliffStep.liftSpare) *
              regTensor (ctState q₀ C
                (pmat (Symp.x f) (Symp.z f) * σ * (pmat (Symp.x f) (Symp.z f))ᴴ))
                (vecMulVec (magicVec q₀) (star (magicVec q₀))) *
              (cliffWord (tGadget (embQ C q) q₀ ++ (ctCliff q₀ C).map CliffStep.liftSpare))ᴴ)
            fun y => Fin.addCases (m := Bd + 2 * tCount C) (n := 2)
              (ctBas q₀ bas C (tFrame q₀ q f fun j => y (Fin.natAdd (Bd + 2 * tCount C) j))
                fun i => y (Fin.castAdd 2 i))
              (gadRule q₀ (Symp.x f q) fun j => y (Fin.natAdd (Bd + 2 * tCount C) j))) yd =
          mixedBorn (ctWord C * (Clifford.tGate q * σ * (Clifford.tGate q)ᴴ) * (ctWord C)ᴴ)
            bas yd := by
        unfold ComposableFT.pushforward
        rw [Finset.sum_filter, sum_append_two]
        simp only [Fin.append_left, Fin.append_right, adaptBorn]
        rw [← one_mul (mixedBorn _ bas yd), ← sum_norm_gadAmp q₀ (Symp.x f q), Finset.sum_mul]
        refine Finset.sum_congr rfl fun y₂ _ => ?_
        have h := ih (tFrame q₀ q f y₂) (Clifford.tGate q * σ * (Clifford.tGate q)ᴴ) yd
        unfold ComposableFT.pushforward at h
        rw [Finset.sum_filter] at h
        by_cases hsel : ∀ j, LogicalCSS.selPair (gadRule q₀ (Symp.x f q) y₂ j) (y₂ j) = y₂ j
        · rw [ite_eq_left hsel, ← h, Finset.mul_sum]
          refine Finset.sum_congr rfl fun y₁ _ => ?_
          rw [mul_ite, mul_zero]
          refine if_congr Iff.rfl ?_ rfl
          rw [mixedBorn_spare]
          simp only [Fin.addCases_left, Fin.addCases_right, Fin.append_left, Fin.append_right]
          rw [ite_eq_left hsel, hX, mixedBorn_smul_ofReal, adaptBorn]
        · rw [ite_eq_right hsel, zero_mul]
          refine Finset.sum_eq_zero fun y₁ _ => ite_eq_right_iff.2 fun _ => ?_
          rw [mixedBorn_spare]
          simp only [Fin.addCases_right, Fin.append_right]
          exact ite_eq_right hsel
      refine key.trans ?_
      rw [ctWord_cons, CTStep.mat, CSSTower.conj_mul]

/-- **The compiled read-out rule is causal**: the basis of every block of the compiled register
depends only on the outcomes of the blocks of smaller rank `ctRank C`. -/
theorem causalBlocks_ctBas (q₀ : K) (bas : Fin Bd → Bool) (C : List (CTStep Bd K)) :
    ∀ f : Symp (Fin Bd × K) F2, CausalBlocks (ctBas q₀ bas C f) (ctRank C) := by
  induction C with
  | nil => exact fun _ => ⟨fun _ _ _ _ => rfl⟩
  | cons s C ih =>
    cases s with
    | cliff s => exact fun f => ih _
    | t q =>
      intro f
      have key : ∀ (y y' : Fin (Bd + 2 * tCount C + 2) → (K → F2) × (K → F2))
          (i : Fin (Bd + 2 * tCount C + 2)),
          (∀ j, Fin.addCases (m := Bd + 2 * tCount C) (n := 2) (motive := fun _ => ℕ)
              (fun i => ctRank C i + 2) (fun j => j.val) j <
            Fin.addCases (m := Bd + 2 * tCount C) (n := 2) (motive := fun _ => ℕ)
              (fun i => ctRank C i + 2) (fun j => j.val) i → y j = y' j) →
          Fin.addCases (m := Bd + 2 * tCount C) (n := 2) (motive := fun _ => Bool)
              (ctBas q₀ bas C (tFrame q₀ q f fun j => y (Fin.natAdd (Bd + 2 * tCount C) j))
                fun i => y (Fin.castAdd 2 i))
              (gadRule q₀ (Symp.x f q) fun j => y (Fin.natAdd (Bd + 2 * tCount C) j)) i =
            Fin.addCases (m := Bd + 2 * tCount C) (n := 2) (motive := fun _ => Bool)
              (ctBas q₀ bas C (tFrame q₀ q f fun j => y' (Fin.natAdd (Bd + 2 * tCount C) j))
                fun i => y' (Fin.castAdd 2 i))
              (gadRule q₀ (Symp.x f q) fun j => y' (Fin.natAdd (Bd + 2 * tCount C) j)) i := by
        intro y y' i h
        obtain ⟨i₁, rfl⟩ | ⟨j, rfl⟩ := exists_castAdd_or_natAdd i
        · simp only [Fin.addCases_left]
          have hy : (fun j => y (Fin.natAdd (Bd + 2 * tCount C) j)) =
              fun j => y' (Fin.natAdd (Bd + 2 * tCount C) j) :=
            funext fun j => h _ (by
              rw [Fin.addCases_right, Fin.addCases_left]
              have := j.isLt
              omega)
          rw [hy]
          exact (ih _).causal _ _ i₁ fun j₁ hj => h _ (by
            rw [Fin.addCases_left, Fin.addCases_left]
            omega)
        · simp only [Fin.addCases_right]
          exact (causalBlocks_gadRule q₀ (Symp.x f q)).causal _ _ j fun j' hj => h _ (by
            rw [Fin.addCases_right, Fin.addCases_right]
            exact hj)
      exact ⟨key⟩

/-- **The Clifford+T compile theorem** (Gottesman arXiv:1310.2984, Section 6, l.441–449 and
l.573–583: the `π/8` gate by a magic state, with the correction chosen from the measured bits):
the compiled logical Clifford circuit `ctCliff q₀ Ct` on the data blocks and two ancilla blocks per
`T` gate, applied to the input state `|in⟩⟨in|` with the magic input on the ancilla blocks
(`ctState`), read out adaptively by the causal rule `ctBas q₀ bas Ct 0` and post-processed by
the Pauli frame `ctPost q₀ bas Ct 0`, has the law of the Clifford+T circuit `Ct`. -/
theorem pushforward_ctCompile (q₀ : K) (inp : Fin Bd → K → Bool) (bas : Fin Bd → Bool)
    (Ct : List (CTStep Bd K)) :
    ComposableFT.pushforward (ctPost q₀ bas Ct 0)
      (adaptBorn (cliffWord (ctCliff q₀ Ct) *
        ctState q₀ Ct (vecMulVec (inputVec inp) (star (inputVec inp))) *
          (cliffWord (ctCliff q₀ Ct))ᴴ) (ctBas q₀ bas Ct 0)) = ctLaw inp bas Ct := by
  funext yd
  have h := pushforward_ctPost q₀ bas Ct 0 (vecMulVec (inputVec inp) (star (inputVec inp))) yd
  simp only [map_zero, CSSTower.pmat_zero_zero, conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
      at h
  exact h

end Compile

end CliffordWord
