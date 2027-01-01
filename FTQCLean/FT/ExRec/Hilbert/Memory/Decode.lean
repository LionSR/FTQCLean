/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Hilbert.Memory.Sim
import FTQCLean.FT.ExRec.Hilbert.Memory.Fibre
import FTQCLean.FT.ExRec.Hilbert.Steane.Readout
import FTQCLean.FT.ExRec.StabBlockCode

/-!
# The \*-decoder of a compiled circuit with a noiseless classical memory

`FTQCLean.FT.ExRec.Hilbert.Memory.Fibre` shows that every realization of the compiled circuit
`QSpec.compile A` evolves, on the decoded memory, by one memory-controlled instrument per location
of `A` (`QSpec.rectK`, the rectangles of Procedure 14.1). This file decodes the register: the
block of qubits `(q, x)`, `x : MQ`, with the environments of its qubits, is mapped by a unitary
\*-decoder to the logical qubit of `q` times a syndrome register (the syndrome of the Steane code
on the seven data qubits, the workspace of the EC gadgets and verified preparations, and the
environments), and the rectangles become decoded rectangles (`CMCircuit.DecRect` of
`FTQCLean.FT.ExRec.Hilbert.Memory.Sim`) of the circuit `A`.

## Main definitions

* `sCodeF`: the Steane code of the compilation (`DepthOne.sCode`, frame `DepthOne.sFrame`) with
  the logical qubit as `F2`; `cB Eb e₀` the same code with the workspace and the environments of
  a block in the syndrome register (`BlockCode.envExt`); `Sb Eb` its syndrome register.
* `blkM`: the register of the compiled circuit, block by block; `Wd`: **the \*-decoder of the
  compiled circuit** (the product decoder of `cB` over the blocks, `BlockCode.gDec`).
* `QSpec.decRect` (**the decoded rectangles**): `Wd (rectOp cut j d p) Wd†`, labelled by the
  decoded outcome `rectOut`.
* `QSpec.env0`, `QSpec.rho0`: the decoded initial state (the input of `A`, zero syndromes, the
  workspace in `|0⟩`, the environments as in the realization).

## Main results

* `QSpec.pathOp_tp`: the paths of a list of locations form a trace-preserving family.
* `isSupportedOn_blkM`, `isBlockLocal_Wd_conj`: an operator acting on the qubits of the blocks
  `S` and their environments is, after the decoder, block-local on `S` (so the decoded rectangles
  are block-local, `QSpec.isBlockLocal_rectOp`).
* `QSpec.encode_rho0` (**the encoded input**): `Wd† rho0 Wd` is the initial state of every
  realization of the compiled circuit.
* `QSpec.state_decRect` (**the decoded rectangles are the rectangles in decoded coordinates**).
* `QSpec.sum_Wd_conj` (**the decoded readout**): summed over the syndrome registers, the decoded
  logical readout is the readout of the data qubits followed by the Hamming decoder
  (`Stab.sum_gDec_conj_apply`).
* `QSpec.out_eq_decRect` (**Lemma 14.5 in the memory model, the decoded classical part**): the
  outcome distribution of every realization of the compiled circuit is that of the decoded
  rectangles of `A`, from the decoded initial state, read out on the logical register.

The filter invariant, the remaining hypothesis (`QSpec.RectsOK`, the correctness of the good
rectangles) and the assembly into `HilbertMB.CMLevelV` and the multi-level threshold are in
`FTQCLean.FT.ExRec.Hilbert.Memory.LevelEC`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definition 10.1 (item 5), Definitions 10.2, 10.3, 10.6, 14.2–14.6,
Section 14.4.2 (the \*-decoder), Procedure 14.1, Lemma 14.5, Section 12.3.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection

/-! ### The Steane code with a classical logical register -/

/-- The syndromes of the Steane code. -/
abbrev κS : Type := Fin Steane713.code.rank

/-- The logical qubit as `F2`. -/
def eF : F2 ≃ (Fin 1 → F2) :=
  (Equiv.funUnique (Fin 1) F2).symm

/-- **The Steane code of the compilation with the logical qubit as `F2`.** -/
noncomputable def sCodeF : BlockCode (Fin 7 → F2) F2 (κS → F2) :=
  DepthOne.sCode.relabel (Equiv.refl _) eF (Equiv.refl _)

/-- The \*-decoder of the Steane code with the logical qubit as `F2`. -/
theorem sCodeF_D : sCodeF.D = DepthOne.sCode.D.submatrix (Equiv.prodCongr eF (Equiv.refl _)) id :=
  rfl

/-- The filters of the Steane code with the logical qubit as `F2`. -/
theorem sCodeF_filt (r : ℕ) : sCodeF.filt r = DepthOne.sCode.filt r :=
  rfl

/-- The syndrome of a state without errors. -/
theorem sCodeF_zero : sCodeF.zero = DepthOne.sCode.zero :=
  rfl

/-- The syndrome register of a block: the syndrome, the workspace and the environments. -/
abbrev Sb (Eb : Type) : Type := (κS → F2) × EM Eb

/-- **The code of a block of the compiled circuit**: the Steane code on the data qubits, the
workspace and the environments of the qubits of the block in the syndrome register. -/
noncomputable abbrev cB (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb) :
    BlockCode ((Fin 7 → F2) × EM Eb) F2 (Sb Eb) :=
  sCodeF.envExt (EM Eb) e₀

/-! ### The register of the compiled circuit, block by block -/

section Blocks

variable (Q : Type) (Eb : Type)

/-- **The register of the compiled circuit, block by block**: the block `q` is its seven data
qubits and the syndrome register of the memory gadget (the workspace and the environments of
its qubits), `eqM`. -/
def blkM : (Q → (Fin 7 → F2) × EM Eb) ≃ (Q × MQ → F2) × (Q × MQ → Eb) :=
  (Equiv.piCongrRight fun _ : Q => eqM (MQ → Eb)).trans
    ((Equiv.arrowProdEquivProdArrow Q (fun _ => MQ → F2) (fun _ => MQ → Eb)).trans
      (Equiv.prodCongr (Equiv.curry Q MQ F2).symm (Equiv.curry Q MQ Eb).symm))

variable {Q Eb}

theorem blkM_apply (y : Q → (Fin 7 → F2) × EM Eb) :
    blkM Q Eb y = (fun x => (eqM (MQ → Eb) (y x.1)).1 x.2,
      fun x => (eqM (MQ → Eb) (y x.1)).2 x.2) :=
  rfl

variable [Fintype Q] [DecidableEq Q] [Fintype Eb] [DecidableEq Eb]

omit [Fintype Eb] [DecidableEq Eb] in
/-- **An operator acting on the qubits of the blocks `S` and their environments acts, block by
block, on the blocks `S`.** -/
theorem isSupportedOn_blkM {N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ} {S : Finset Q}
    (h : IsBlockLocal N (univ.filter fun x : Q × MQ => x.1 ∈ S)) :
    Matrix.IsSupportedOn (X := fun _ : Q => (Fin 7 → F2) × EM Eb)
      (N.submatrix (blkM Q Eb) (blkM Q Eb)) S := by
  set T := univ.filter fun x : Q × MQ => x.1 ∈ S
  let φ : (Q → (Fin 7 → F2) × EM Eb) → (Q × MQ → F2 × Eb) := fun y x =>
    ((eqM (MQ → Eb) (y x.1)).1 x.2, (eqM (MQ → Eb) (y x.1)).2 x.2)
  have hφ : ∀ y y', N.submatrix (blkM Q Eb) (blkM Q Eb) y y' = regroupOp N (φ y) (φ y') :=
    fun _ _ => rfl
  have hmemT : ∀ x : Q × MQ, x ∈ T ↔ x.1 ∈ S := fun x => by simp [T]
  have hne : ∀ y y' : Q → (Fin 7 → F2) × EM Eb, ∀ q, y q ≠ y' q → ∃ x : MQ,
      φ y (q, x) ≠ φ y' (q, x) := by
    intro y y' q hq
    by_contra hc
    push Not at hc
    apply hq
    apply (eqM (MQ → Eb)).injective
    refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
    · exact congrArg Prod.fst (hc x)
    · exact congrArg Prod.snd (hc x)
  refine ⟨fun y y' ⟨q, hq, hqq⟩ => ?_, fun y y' z z' h1 h2 h3 h4 => ?_⟩
  · obtain ⟨x, hx⟩ := hne y y' q hqq
    rw [hφ]
    exact h.1 _ _ ⟨(q, x), fun hm => hq ((hmemT _).1 hm), hx⟩
  · rw [hφ, hφ]
    refine h.2 _ _ _ _ (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · simp only [φ, h1 x.1 ((hmemT x).1 hx)]
    · simp only [φ, h2 x.1 ((hmemT x).1 hx)]
    · simp only [φ, h3 x.1 fun hm => hx ((hmemT x).2 hm)]
    · simp only [φ, h4 x.1 fun hm => hx ((hmemT x).2 hm)]

end Blocks

/-! ### The \*-decoder of the compiled circuit -/

section Decoder

set_option synthInstance.maxSize 256

variable (Q : Type) [Fintype Q] [DecidableEq Q] {Eb : Type} [Fintype Eb] [DecidableEq Eb]
  (e₀ : EM Eb)

/-- **The \*-decoder of the compiled circuit** (Gottesman, Section 14.4.2): the product over the
blocks of the decoder of `cB`, from the register of the compiled circuit to the logical register
`Q → F2` times the syndrome registers. -/
noncomputable def Wd : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ :=
  ((cB Eb e₀).gDec Q).submatrix id (blkM Q Eb).symm

theorem Wd_isometry : (Wd Q e₀)ᴴ * Wd Q e₀ = 1 := by
  rw [Wd, conjTranspose_submatrix, ← Equiv.coe_refl, submatrix_mul_equiv,
    (cB Eb e₀).gDec_isometry, submatrix_one_equiv]

theorem Wd_unitary : Wd Q e₀ * (Wd Q e₀)ᴴ = 1 := by
  rw [Wd, conjTranspose_submatrix, submatrix_mul_equiv, (cB Eb e₀).gDec_unitary, submatrix_id_id]

variable {Q}

theorem Wd_conj (N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) :
    Wd Q e₀ * N * (Wd Q e₀)ᴴ =
      (cB Eb e₀).gDec Q * N.submatrix (blkM Q Eb) (blkM Q Eb) * ((cB Eb e₀).gDec Q)ᴴ := by
  have hN : N = (N.submatrix (blkM Q Eb) (blkM Q Eb)).submatrix (blkM Q Eb).symm
      (blkM Q Eb).symm := by
    simp [submatrix_submatrix]
  conv_lhs => rw [hN]
  rw [Wd, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_id_id]

/-- Conjugation by the decoder is multiplicative. -/
theorem Wd_conj_mul (N N' : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ) :
    Wd Q e₀ * (N * N') * (Wd Q e₀)ᴴ = (Wd Q e₀ * N * (Wd Q e₀)ᴴ) * (Wd Q e₀ * N' * (Wd Q e₀)ᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Wd Q e₀)ᴴ (Wd Q e₀), Wd_isometry, Matrix.one_mul]

/-- **An operator acting on the qubits of the blocks `S` and their environments is, in decoded
coordinates, block-local on `S`.** -/
theorem isBlockLocal_Wd_conj {N : Matrix ((Q × MQ → F2) × (Q × MQ → Eb))
    ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ} {S : Finset Q}
    (h : IsBlockLocal N (univ.filter fun x : Q × MQ => x.1 ∈ S)) :
    IsBlockLocal (Wd Q e₀ * N * (Wd Q e₀)ᴴ) S := by
  rw [Wd_conj]
  exact isBlockLocal_gDec_conj (cB Eb e₀) (isSupportedOn_blkM h)

end Decoder

/-! ### Paths of a realization are trace preserving -/

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} {A : QSpec Q n Out}
  {R : Type} [Fintype R] [DecidableEq R] {F : Finset (Fin (n + 2))}

/-- **The paths through a list of locations form a trace-preserving family**, from every
memory. -/
theorem pathOp_tp (r : A.circuit.ViewRealization R F) :
    ∀ (ys : List (Fin (n + 2))) (m : Q → F2),
      ∑ p, (A.pathOp r ys m p)ᴴ * A.pathOp r ys m p = 1
  | [], _ => by
    change ∑ _p : Unit, (1 : Matrix ((Q → F2) × R) ((Q → F2) × R) ℂ)ᴴ * 1 = 1
    simp
  | y :: ys, m => by
    change ∑ p : r.I y × A.PathIdx r ys, (A.pathOp r ys (A.vnxt r y m p.1) p.2 *
        r.op y ((A.kind y).op.gate m) p.1)ᴴ * (A.pathOp r ys (A.vnxt r y m p.1) p.2 *
        r.op y ((A.kind y).op.gate m) p.1) = 1
    rw [Fintype.sum_prod_type]
    have h : ∀ k, ∑ p : A.PathIdx r ys, (A.pathOp r ys (A.vnxt r y m k) p *
        r.op y ((A.kind y).op.gate m) k)ᴴ * (A.pathOp r ys (A.vnxt r y m k) p *
        r.op y ((A.kind y).op.gate m) k) =
        (r.op y ((A.kind y).op.gate m) k)ᴴ * r.op y ((A.kind y).op.gate m) k := by
      intro k
      have h1 := pathOp_tp r ys (A.vnxt r y m k)
      calc _ = (r.op y ((A.kind y).op.gate m) k)ᴴ * (∑ p, (A.pathOp r ys (A.vnxt r y m k) p)ᴴ *
            A.pathOp r ys (A.vnxt r y m k) p) * r.op y ((A.kind y).op.gate m) k := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
            refine Finset.sum_congr rfl fun p _ => ?_
            rw [conjTranspose_mul]
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [h1, Matrix.mul_one]
    simp only [h]
    exact r.tp y m

end QSpec

/-! ### Conjugation of memory-controlled instruments -/

theorem conj_conjTranspose_mul_conj {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y]
    {W : Matrix Y X ℂ} (hW : Wᴴ * W = 1) (N : Matrix X X ℂ) :
    (W * N * Wᴴ)ᴴ * (W * N * Wᴴ) = W * (Nᴴ * N) * Wᴴ := by
  rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul]

/-- **A memory-controlled instrument conjugated by an isometry acts on the conjugated states.** -/
theorem step_uni_conj {X Y M I : Type} [Fintype X] [DecidableEq X] [Fintype Y] [Fintype M]
    [DecidableEq M]
    [Fintype I] {W : Matrix Y X ℂ} (hW : Wᴴ * W = 1) (op : M → I → Matrix X X ℂ)
    (nxt : M → I → M) (ρ : M → Matrix X X ℂ) :
    (CKFam.uni I (fun m p => W * op m p * Wᴴ) nxt).step (fun m => W * ρ m * Wᴴ) =
      fun m' => W * (CKFam.uni I op nxt).step ρ m' * Wᴴ := by
  funext m'
  simp only [CKFam.step, CKFam.uni, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun p _ => ?_
  by_cases h : nxt m p = m'
  · simp only [h, ite_true]
    rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Wᴴ W, hW, Matrix.one_mul, ← Matrix.mul_assoc Wᴴ W, hW,
      Matrix.one_mul]
  · simp only [h, ite_false, Matrix.mul_zero, Matrix.zero_mul]

/-- Summing over the fibres of a map. -/
theorem sum_filter_fiber {α β γ : Type} [Fintype α] [Fintype β] [DecidableEq β] [DecidableEq γ]
    (dec : α → β) (rd : β → γ) (o : γ) (g : α → ℂ) :
    ∑ a with rd (dec a) = o, g a = ∑ b with rd b = o, ∑ a with dec a = b, g a := by
  rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun a => rd (dec a) = o)
    (t := univ.filter fun b => rd b = o) (g := dec)
    (fun a ha => mem_filter.2 ⟨mem_univ _, (mem_filter.1 ha).2⟩)]
  refine Finset.sum_congr rfl fun b hb => ?_
  rw [Finset.filter_filter]
  refine Finset.sum_congr (Finset.ext fun a => ?_) fun _ _ => rfl
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · exact fun h => h.2
  · intro h
    refine ⟨?_, h⟩
    rw [h]
    exact (mem_filter.1 hb).2

/-! ### The readout of the Steane code with the logical qubit as `F2` -/

section Readout

variable {Q : Type} [Fintype Q] [DecidableEq Q]

omit [DecidableEq Q] in
theorem sCodeF_gDec : sCodeF.gDec Q =
    (DepthOne.sCode.gDec Q).submatrix (fun p : (Q → F2) × (Q → κS → F2) =>
      ((fun q => eF (p.1 q)), p.2)) id :=
  rfl

omit [DecidableEq Q] in
theorem mul_mul_conjTranspose_submatrix {α β γ : Type} [Fintype β] (M : Matrix α β ℂ)
    (W : Matrix β β ℂ) (f : γ → α) (a b : γ) :
    (M.submatrix f id * W * (M.submatrix f id)ᴴ) a b = (M * W * Mᴴ) (f a) (f b) := by
  simp only [Matrix.mul_apply, submatrix_apply, conjTranspose_apply, id]

/-- **The decoded readout of the Steane blocks**: summed over the syndromes, the logical
readout `x` of the decoded state is the physical readout of the words whose Hamming decodings
are `x`. -/
theorem sum_sCodeF_conj (x : Q → F2) (W : Matrix (Q → Fin 7 → F2) (Q → Fin 7 → F2) ℂ) :
    ∑ s : Q → κS → F2, (sCodeF.gDec Q * W * (sCodeF.gDec Q)ᴴ) (x, s) (x, s) =
      ∑ y with ∀ q, decodeBit (y q) = x q, W y y := by
  have h := Stab.sum_gDec_conj_apply DepthOne.sFrame_zbar DepthOne.sFrame_xbar DepthOne.sFrame_dec
    DepthOne.sZero (fun q => eF (x q)) W
  have he : ∀ s : Q → κS → F2, (sCodeF.gDec Q * W * (sCodeF.gDec Q)ᴴ) (x, s) (x, s) =
      (DepthOne.sCode.gDec Q * W * (DepthOne.sCode.gDec Q)ᴴ) (fun q => eF (x q), s)
        (fun q => eF (x q), s) := by
    intro s
    rw [sCodeF_gDec]
    exact mul_mul_conjTranspose_submatrix _ _ _ _ _
  simp only [he]
  exact h

end Readout

/-! ### The decoded rectangles of a realization of the compiled circuit -/

namespace QSpec

set_option synthInstance.maxSize 256

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)
  {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : EM Eb) {F' : Finset (Fin (A.nc + 2))}
  (r : A.compile.circuit.ViewLocalRealization A.compile.blk Eb F')
  (cut : Fin (n + 2) → Q → Prop) [∀ j q, Decidable (cut j q)]

/-- **The decoded rectangles** of a realization of the compiled circuit for the truncation
`cut`: the Kraus operators of the paths of the rectangle of `j` (`rectOp`, run from a raw memory
with the decoded memory `d`), in decoded coordinates, each reporting the decoded outcome of its
path. A `CMCircuit.DecRect` of the circuit `A`. -/
noncomputable def decRect : A.circuit.DecRect A.blk (Sb Eb) where
  P j := A.compile.PathIdx r.toViewRealization (A.rectL cut j)
  instDecEqP _ := Classical.decEq _
  op j d p := Wd Q e₀ * A.rectOp cut r.toViewRealization j d p * (Wd Q e₀)ᴴ
  lab j p := A.rectOut cut r.toViewRealization j p
  tp j d := by
    simp only [conj_conjTranspose_mul_conj (Wd_isometry Q e₀)]
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    rw [show ∑ p, (A.rectOp cut r.toViewRealization j d p)ᴴ *
        A.rectOp cut r.toViewRealization j d p = 1 from
      pathOp_tp r.toViewRealization (A.rectL cut j) (canon d)]
    rw [Matrix.mul_one, Wd_unitary]
  congr j d d' h := funext fun p => by rw [A.rectOp_congr cut r.toViewRealization j h]
  loc_local j d p := isBlockLocal_Wd_conj e₀ (A.isBlockLocal_rectOp cut r j d p)

theorem decRect_op (j : Fin (n + 2)) (d : Q → F2) (p : (A.decRect e₀ r cut).P j) :
    (A.decRect e₀ r cut).op j d p =
      Wd Q e₀ * A.rectOp cut r.toViewRealization j d p * (Wd Q e₀)ᴴ :=
  rfl

/-! ### The decoded initial state -/

section Init

/-- The workspace of a block: the two ancilla blocks and the verification copies. -/
abbrev WSM : Type := (Fin 7 → F2) × (Fin 7 → F2) × (Fin 2 × Fin 2 × Fin 7 → F2)

variable (Q Eb) in
/-- The workspaces and environments of the blocks, as the workspace bits of the blocks and the
environments of the qubits. -/
def wsEnvM : (Q → EM Eb) ≃ (Q → WSM) × (Q × MQ → Eb) :=
  (Equiv.arrowProdEquivProdArrow Q (fun _ => WSM) (fun _ => MQ → Eb)).trans
    (Equiv.prodCongr (Equiv.refl _) (Equiv.curry Q MQ Eb).symm)

variable {Q' : Type} {Eb' : Type}

/-- **The decoded initial state of the workspaces and environments**: the workspaces in `|0⟩`, the
environments in the state `env`. -/
noncomputable def envInit [Fintype Q'] [DecidableEq Q'] [Fintype Eb']
    (env : Matrix (Q' × MQ → Eb') (Q' × MQ → Eb') ℂ) :
    Matrix (Q' → EM Eb') (Q' → EM Eb') ℂ :=
  (vecMulVec (Pi.single (0 : Q' → WSM) 1) (star (Pi.single (0 : Q' → WSM) 1)) ⊗ₖ env).submatrix
    (wsEnvM Q' Eb') (wsEnvM Q' Eb')

/-- **The decoded initial state of the syndrome registers**: zero syndromes, the workspaces in
`|0⟩`, the environments in the state `env`. -/
noncomputable def env0 [Fintype Q'] [DecidableEq Q'] [Fintype Eb']
    (env : Matrix (Q' × MQ → Eb') (Q' × MQ → Eb') ℂ) :
    Matrix (Q' → Sb Eb') (Q' → Sb Eb') ℂ :=
  (sCodeF.synZeroG Q' ⊗ₖ envInit env).submatrix (BlockCode.pairEquiv Q' (κS → F2) (EM Eb'))
    (BlockCode.pairEquiv Q' (κS → F2) (EM Eb'))

theorem env0_psd [Fintype Q'] [DecidableEq Q'] [Fintype Eb']
    {env : Matrix (Q' × MQ → Eb') (Q' × MQ → Eb') ℂ} (h : env.PosSemidef) :
    (env0 env).PosSemidef :=
  ((posSemidef_vecMulVec_self_star _).kronecker
    (((posSemidef_vecMulVec_self_star _).kronecker h).submatrix _)).submatrix _

theorem env0_trace [Fintype Q'] [DecidableEq Q'] [Fintype Eb']
    {env : Matrix (Q' × MQ → Eb') (Q' × MQ → Eb') ℂ} (h : env.trace = 1) :
    (env0 env).trace = 1 := by
  rw [env0, DepthOne.trace_submatrix_equiv, trace_kronecker, synZeroG_trace, envInit,
    DepthOne.trace_submatrix_equiv, trace_kronecker, h, one_mul, mul_one]
  simp [Matrix.trace, vecMulVec_apply, Pi.single_apply]

/-- **The decoder of the Steane blocks with the logical qubits as `F2` encodes the input with
zero syndromes as `DepthOne.encIn`.** -/
theorem gDec_mulVec_encIn [Fintype Q'] [DecidableEq Q'] (ψ : (Q' → F2) → ℂ) :
    (sCodeF.gDec Q')ᴴ *ᵥ (fun p => ψ p.1 * DepthOne.synZ Q' p.2) = DepthOne.encIn (in1 ψ) := by
  funext y
  simp only [DepthOne.encIn, mulVec, dotProduct, conjTranspose_apply, Fintype.sum_prod_type]
  rw [← (e1 (Q := Q')).symm.sum_comp]
  rfl

theorem blkM_fst_dq (y : Q' → (Fin 7 → F2) × EM Eb') (q : Q') (i : Fin 7) :
    (blkM Q' Eb' y).1 (q, dq i) = (y q).1 i :=
  rfl

theorem wsZero_blkM (y : Q' → (Fin 7 → F2) × EM Eb') :
    WsZero (blkM Q' Eb' y).1 ↔ (wsEnvM Q' Eb' fun q => (y q).2).1 = 0 := by
  constructor
  · intro h
    funext q
    have h1 : ∀ c : Fin 3, c ≠ 0 → ∀ i, (blkM Q' Eb' y).1 (q, .inl (c, i)) = 0 := fun c hc i =>
      h q _ fun i' h' => hc (by simp only [dq, Sum.inl.injEq, Prod.mk.injEq] at h'; exact h'.1)
    have h2 : ∀ p, (blkM Q' Eb' y).1 (q, .inr p) = 0 := fun p => h q _ fun i h' => by
      simp [dq] at h'
    refine Prod.ext (funext fun i => h1 1 (by decide) i) (Prod.ext (funext fun i => h1 2
      (by decide) i) (funext fun p => h2 p))
  · intro h q x hx
    have hq := congrFun h q
    rcases x with ⟨c, i⟩ | p
    · have hc : c ≠ 0 := fun hc => hx i (by rw [hc]; rfl)
      change SteaneCh.gl (y q).1 (y q).2.1.1 (y q).2.1.2.1 (c, i) = 0
      have ha : (y q).2.1.1 = 0 := congrArg Prod.fst hq
      have hb : (y q).2.1.2.1 = 0 := congrArg (fun z => z.2.1) hq
      fin_cases c
      · exact absurd rfl hc
      · simp [SteaneCh.gl, ha]
      · simp [SteaneCh.gl, hb]
    · change (y q).2.1.2.2 p = 0
      rw [show (y q).2.1.2.2 = 0 from congrArg (fun z => z.2.2) hq]
      rfl

end Init

/-! ### The decoded initial state of a realization -/

/-- **The decoded initial state**: the input of `A` on the logical register, zero syndromes,
the workspaces in `|0⟩`, the environments in the initial state of the realization. -/
noncomputable def rho0 : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ :=
  A.circuit.inState ⊗ₖ env0 r.env

omit [Fintype Eb] [DecidableEq Eb] in
theorem Wd_conjTranspose_conj (X : Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ)
    [Fintype Eb] [DecidableEq Eb] :
    (Wd Q e₀)ᴴ * X * Wd Q e₀ = (((cB Eb e₀).gDec Q)ᴴ * X * (cB Eb e₀).gDec Q).submatrix
      (blkM Q Eb).symm (blkM Q Eb).symm := by
  ext a b
  simp only [Matrix.mul_apply, submatrix_apply, Wd, conjTranspose_apply, id]

/-- **The encoded input** (Definition 10.6): the decoded initial state, encoded by the
\*-decoder, is the initial state of the realization of the compiled circuit (the input of `A`
in Steane blocks with zero syndromes, the workspaces in `|0⟩`). -/
theorem encode_rho0 :
    (Wd Q e₀)ᴴ * A.rho0 r * Wd Q e₀ = r.toViewRealization.toRealization.initState := by
  rw [Wd_conjTranspose_conj]
  suffices h : ((cB Eb e₀).gDec Q)ᴴ * A.rho0 r * (cB Eb e₀).gDec Q =
      r.toViewRealization.toRealization.initState.submatrix (blkM Q Eb) (blkM Q Eb) by
    rw [h, submatrix_submatrix]
    simp
  have h1 : A.rho0 r = (vecMulVec (fun p : (Q → F2) × (Q → κS → F2) =>
      A.input p.1 * DepthOne.synZ Q p.2) (star fun p : (Q → F2) × (Q → κS → F2) =>
        A.input p.1 * DepthOne.synZ Q p.2) ⊗ₖ envInit r.env).submatrix
      (eD Q (EM Eb) F2 (κS → F2)) (eD Q (EM Eb) F2 (κS → F2)) := by
    ext ⟨x, q⟩ ⟨x', q'⟩
    simp only [rho0, env0, synZeroG, kroneckerMap_apply, submatrix_apply, vecMulVec_apply,
      Pi.star_apply, star_mul', DepthOne.synZ, CMCircuit.inState]
    have e1 : eD Q (EM Eb) F2 (κS → F2) (x, q) = ((x, (BlockCode.pairEquiv Q _ _ q).1),
      (BlockCode.pairEquiv Q _ _ q).2) := rfl
    have e2 : eD Q (EM Eb) F2 (κS → F2) (x', q') = ((x', (BlockCode.pairEquiv Q _ _ q').1),
      (BlockCode.pairEquiv Q _ _ q').2) :=
      rfl
    rw [e1, e2]
    change A.input x * star (A.input x') * _ = _
    simp only [sCodeF_zero]
    ring
  have h2 : (sCodeF.gDec Q)ᴴ * vecMulVec (fun p : (Q → F2) × (Q → κS → F2) =>
      A.input p.1 * DepthOne.synZ Q p.2) (star fun p : (Q → F2) × (Q → κS → F2) =>
        A.input p.1 * DepthOne.synZ Q p.2) * sCodeF.gDec Q =
      vecMulVec (DepthOne.encIn (in1 A.input)) (star (DepthOne.encIn (in1 A.input))) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, ← gDec_mulVec_encIn, Matrix.star_mulVec,
      conjTranspose_conjTranspose]
  rw [h1, conjTranspose_gDec_envExt_mul, h2]
  ext y y'
  change DepthOne.encIn (in1 A.input) (fun q => (y q).1) *
      star (DepthOne.encIn (in1 A.input) (fun q => (y' q).1)) *
      envInit r.env (fun q => (y q).2) (fun q => (y' q).2) =
    encInput A.input (blkM Q Eb y).1 * star (encInput A.input (blkM Q Eb y').1) *
      r.env (blkM Q Eb y).2 (blkM Q Eb y').2
  simp only [envInit, submatrix_apply, kroneckerMap_apply, vecMulVec_apply, Pi.star_apply,
    Pi.single_apply, encInput, wsZero_blkM, blkM_fst_dq]
  change _ * _ * (_ * r.env (blkM Q Eb y).2 (blkM Q Eb y').2) = _
  split_ifs <;> simp

/-! ### The rectangles in decoded coordinates -/

/-- The rectangle `t` of the realization, extended by the identity. -/
noncomputable def rawLocN (t : ℕ) : CKFam ((Q × MQ → F2) × (Q × MQ → Eb)) (Q → F2) :=
  if h : t < n + 2 then A.rectK cut r.toViewRealization ⟨t, h⟩ else CKFam.one

/-- **The state of the rectangles** of the realization after the first `t` of them, summed over
the raw memories with the same decoded memory. -/
noncomputable def rawState (t : ℕ) :
    (Q → F2) → Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ :=
  (CKFam.chain (A.rawLocN r cut) 0 t).step (Pi.single 0 r.toViewRealization.toRealization.initState)

theorem rawState_succ (t : ℕ) :
    A.rawState r cut (t + 1) = (A.rawLocN r cut t).step (A.rawState r cut t) := by
  rw [rawState, CKFam.chain, CKFam.step_comp, zero_add]
  rfl

theorem rawState_final : A.rawState r cut (n + 2) =
    listComp (fun j => (A.rectK cut r.toViewRealization j).step) (List.finRange (n + 2))
      (Pi.single 0 r.toViewRealization.toRealization.initState) := by
  rw [rawState, CKFam.step_chain_eq_listComp, ← List.range_eq_range',
    ← List.map_coe_finRange_eq_range, listComp_map]
  congr 1
  funext j
  simp only [Function.comp, rawLocN, dite_eq_left j.isLt]

/-- **The decoded rectangles are the rectangles in decoded coordinates**: after every number of
locations, the state of the decoded rectangles from the decoded initial state is the state of
the rectangles conjugated by the \*-decoder. -/
theorem state_decRect : ∀ t, (A.decRect e₀ r cut).state (A.rho0 r) t =
    fun d => Wd Q e₀ * A.rawState r cut t d * (Wd Q e₀)ᴴ
  | 0 => by
    rw [CMCircuit.DecRect.state_zero]
    have h0 : A.rawState r cut 0 = Pi.single 0 r.toViewRealization.toRealization.initState :=
      CKFam.step_one _
    rw [h0]
    funext d
    change (Pi.single (0 : Q → F2) (A.rho0 r) : (Q → F2) →
      Matrix ((Q → F2) × (Q → Sb Eb)) ((Q → F2) × (Q → Sb Eb)) ℂ) d = _
    by_cases hd : d = 0
    · subst hd
      rw [Pi.single_eq_same, Pi.single_eq_same, ← A.encode_rho0 e₀ r]
      simp only [← Matrix.mul_assoc, Wd_unitary, Matrix.one_mul]
      rw [Matrix.mul_assoc, Wd_unitary, Matrix.mul_one]
    · rw [Pi.single_eq_of_ne hd, Pi.single_eq_of_ne hd, Matrix.mul_zero, Matrix.zero_mul]
  | t + 1 => by
    rw [CMCircuit.DecRect.state_succ, state_decRect t, rawState_succ]
    by_cases ht : t < n + 2
    · rw [CMCircuit.DecRect.locN_of_lt _ ht]
      have hl : A.rawLocN r cut t = A.rectK cut r.toViewRealization ⟨t, ht⟩ := by
        rw [rawLocN, dite_eq_left ht]
      rw [hl]
      exact step_uni_conj (Wd_isometry Q e₀) _ _ _
    · rw [CMCircuit.DecRect.locN_of_ge _ ht]
      have hl : A.rawLocN r cut t = CKFam.one := by
        rw [rawLocN, dite_eq_right ht]
      rw [hl]
      simp only [CKFam.step_one]

/-! ### The decoded readout -/

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The decoded readout** (Gottesman, Section 12.3: the transversal readout and the Hamming
decoder): summed over the syndrome registers, the decoded logical readout `x` of a state of the
compiled circuit is its physical readout summed over the words of the data qubits whose Hamming
decodings are `x` and over the workspaces and environments. -/
theorem sum_Wd_conj [Fintype Eb] [DecidableEq Eb]
    (ρ : Matrix ((Q × MQ → F2) × (Q × MQ → Eb)) ((Q × MQ → F2) × (Q × MQ → Eb)) ℂ)
    (x : Q → F2) :
    ∑ s, (Wd Q e₀ * ρ * (Wd Q e₀)ᴴ) (x, s) (x, s) =
      ∑ σ with (fun q => decodeBit fun i => σ (q, dq i)) = x, ∑ e, ρ (σ, e) (σ, e) := by
  set N := (ρ.submatrix (blkM Q Eb) (blkM Q Eb)).submatrix (BlockCode.pairEquiv Q (Fin 7 → F2) (EM
    Eb)).symm
    (BlockCode.pairEquiv Q (Fin 7 → F2) (EM Eb)).symm with hN
  set G := sCodeF.gDec Q
  have hA : ∀ s : Q → Sb Eb, (Wd Q e₀ * ρ * (Wd Q e₀)ᴴ) (x, s) (x, s) =
      (G * esl (BlockCode.pairEquiv Q (κS → F2) (EM Eb) s).2 (BlockCode.pairEquiv Q (κS → F2) (EM
        Eb) s).2 N * Gᴴ)
        (x, (BlockCode.pairEquiv Q (κS → F2) (EM Eb) s).1) (x, (BlockCode.pairEquiv Q (κS → F2) (EM
          Eb) s).1) := by
    intro s
    rw [Wd_conj, conj_gDec_envExt, submatrix_apply, ← esl_kron_one_mul, ← esl_mul_kron_one]
    rfl
  have hdec : ∀ y : Q → (Fin 7 → F2) × EM Eb,
      ((fun q => decodeBit fun i => (blkM Q Eb y).1 (q, dq i)) = x ↔
        ∀ q, decodeBit (y q).1 = x q) := fun y => funext_iff
  calc ∑ s, (Wd Q e₀ * ρ * (Wd Q e₀)ᴴ) (x, s) (x, s)
      = ∑ s : Q → Sb Eb, (G * esl (BlockCode.pairEquiv Q (κS → F2) (EM Eb) s).2
        (BlockCode.pairEquiv Q (κS → F2) (EM Eb) s).2 N *
          Gᴴ) (x, (BlockCode.pairEquiv Q (κS → F2) (EM Eb) s).1) (x, (BlockCode.pairEquiv Q (κS →
            F2) (EM Eb) s).1) :=
        Finset.sum_congr rfl fun s _ => hA s
    _ = ∑ p : (Q → κS → F2) × (Q → EM Eb), (G * esl p.2 p.2 N * Gᴴ) (x, p.1) (x, p.1) :=
        (BlockCode.pairEquiv Q (κS → F2) (EM Eb)).sum_comp
          (fun p : (Q → κS → F2) × (Q → EM Eb) => (G * esl p.2 p.2 N * Gᴴ) (x, p.1) (x, p.1))
    _ = ∑ b : Q → EM Eb, ∑ a : Q → κS → F2, (G * esl b b N * Gᴴ) (x, a) (x, a) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
    _ = ∑ b : Q → EM Eb, ∑ y with ∀ q, decodeBit (y q) = x q, N (y, b) (y, b) := by
        simp only [G, sum_sCodeF_conj]
        rfl
    _ = ∑ p : (Q → Fin 7 → F2) × (Q → EM Eb), if ∀ q, decodeBit (p.1 q) = x q then
          N p p else 0 := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        simp only [Finset.sum_filter]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs <;> simp
    _ = ∑ y : Q → (Fin 7 → F2) × EM Eb, if ∀ q, decodeBit (y q).1 = x q then
          ρ (blkM Q Eb y) (blkM Q Eb y) else 0 :=
        ((BlockCode.pairEquiv Q (Fin 7 → F2) (EM Eb)).sum_comp (fun p : (Q → Fin 7 → F2) × (Q → EM
          Eb) =>
          if ∀ q, decodeBit (p.1 q) = x q then N p p else 0)).symm
    _ = ∑ p : (Q × MQ → F2) × (Q × MQ → Eb), if (fun q => decodeBit fun i => p.1 (q, dq i)) = x
          then ρ p p else 0 := by
        rw [← (blkM Q Eb).sum_comp]
        exact Finset.sum_congr rfl fun y _ => by simp only [hdec]
    _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_filter]
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> simp

/-- **Lemma 14.5 in the memory model, the decoded classical part**: the outcome distribution of
every realization of the compiled circuit with block-local faults seeing the selected gate is
that of the decoded rectangles of `A` (for any truncation), from the decoded initial state, read
out on the logical register. -/
theorem out_eq_decRect [DecidableEq Out] (o : Out) :
    r.toViewRealization.out o = ∑ d, ∑ x with A.circuit.read d x = o, ∑ s,
      ((A.decRect e₀ r cut).state (A.rho0 r) (n + 2) d (x, s) (x, s)).re := by
  rw [A.out_eq_rect cut r o, ← A.rawState_final r cut, A.state_decRect e₀ r cut]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp only [← Complex.re_sum, sum_Wd_conj e₀]
  let g : (Q × MQ → F2) → ℂ := fun σ => ∑ e, A.rawState r cut (n + 2) d (σ, e) (σ, e)
  let dec : (Q × MQ → F2) → Q → F2 := fun σ q => decodeBit fun i => σ (q, dq i)
  change (∑ σ with A.read d (dec σ) = o, g σ).re =
    (∑ x with A.read d x = o, ∑ σ with dec σ = x, g σ).re
  rw [sum_filter_fiber dec (A.read d) o g]

end QSpec

end MemTower

end HilbertMB
