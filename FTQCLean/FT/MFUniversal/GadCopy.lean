/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MFUniversal.GadSpec
import FTQCLean.FT.MFUniversal.GadECQ
import FTQCLean.FT.MFUniversal.GadECB
import FTQCLean.FT.ExRec.HilbertMemoryVPrepOutput
import FTQCLean.FT.ExRec.Examples
import FTQCLean.FT.MFUniversal.GadPrep
/-!
# The copy gadget is correct (Section 15.3.1, Figure 15.4)

The gadget of the copy of a qubit onto a fresh bit: a verified `|0̄⟩`, the transversal `CNOT`
from the data, the copies of the ancilla into seven private records, and the Hamming decoding
of each record. With at most one fault every record but one decodes to the logical value, the
data block is within one error, and the block of the bit within one error of the repeated
value.

## Main statements

* `MFGad.gadOK_copy`.

## Proof outline

The environment slices of a run are combinations of products of allowed operators
(`esl_chain_mem_aSet`), and each product is followed through the gadget in three stages. The
verified preparation leaves the ancilla block within one error of `|0̄⟩` (`vstage`); the
transversal `CNOT` keeps the logical value of the data and copies it onto the ancilla
(`cstage`); the records and their Hamming decodings add the decoded ancilla to every bit of the
classical block, all but one with one fault (`tstage`). The decoded entries of the gadget are
read off the rows of the decoders of the two codes (`fDec_conj_gOp_apply`), whose filters are
diagonal in decoded coordinates (`one_kronecker_fFilt_eq_diag`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.10, 10.11,
10.17, 10.18.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

open PauliFrame.TInjection Hamming743

section Steane

/-- The `X` part of a stabilizer of the Steane code is a codeword of the Hamming code. -/
theorem isSx_x_of_mem_code {P : Pauli (Fin 7)} (hP : P ∈ Steane713.code) : IsSx P.x :=
  LinearCode.mem_ofGenerator.1 (PauliFrame.SteaneFrame.mem_V.1 (StabCode.toSymp_mem_hat hP)).1

/-- Multiplying a code state of the Steane code by a function invariant under the Hamming
codewords keeps it in the code space. -/
theorem mul_mem_codeSpace {p : (Fin 7 → F2) → ℂ} (hp : ∀ v, IsSx v → ∀ d, p (d + v) = p d)
    {ψ : (Fin 7 → F2) → ℂ} (hψ : ψ ∈ Steane713.code.codeSpace) :
    p * ψ ∈ Steane713.code.codeSpace := by
  rw [StabCode.mem_codeSpace] at hψ ⊢
  intro P hP
  funext t
  have h := congrFun (hψ P hP) t
  rw [PauliFrame.ECCircuit.toMatrix_mulVec_apply] at h ⊢
  rw [Pi.mul_apply, Pi.mul_apply, hp _ (isSx_x_of_mem_code hP), ← h]
  ring

/-- Multiplying a vector within `r` errors of the Steane code by a function invariant under
the Hamming codewords keeps it within `r` errors. -/
theorem mul_mem_errorSpace {p : (Fin 7 → F2) → ℂ} (hp : ∀ v, IsSx v → ∀ d, p (d + v) = p d)
    {r : ℕ} {f : (Fin 7 → F2) → ℂ} (hf : f ∈ Steane713.code.errorSpace r) :
    p * f ∈ Steane713.code.errorSpace r := by
  suffices h : Steane713.code.errorSpace r ≤
      (Steane713.code.errorSpace r).comap (LinearMap.mulLeft ℂ p) from h hf
  refine Submodule.span_le.2 ?_
  rintro _ ⟨E, hE, ψ, hψ, rfl⟩
  have hp' : ∀ v, IsSx v → ∀ d, p (d + v + E.x) = p (d + E.x) := fun v hv d => by
    rw [add_right_comm]
    exact hp v hv _
  refine Submodule.subset_span ⟨E, hE, _, mul_mem_codeSpace (p := fun d => p (d + E.x)) hp' hψ,
    ?_⟩
  funext t
  simp only [LinearMap.mulLeft_apply, Pi.mul_apply, PauliFrame.ECCircuit.toMatrix_mulVec_apply]
  rw [add_assoc, Stab.f2_vec_add_self, add_zero]
  ring

/-- A vector within zero errors of the Steane code is a code state. -/
theorem mem_codeSpace_of_mem_errorSpace_zero {f : (Fin 7 → F2) → ℂ}
    (hf : f ∈ Steane713.code.errorSpace 0) : f ∈ Steane713.code.codeSpace := by
  refine Submodule.span_le.2 ?_ hf
  rintro _ ⟨E, hE, ψ, hψ, rfl⟩
  have hx : E.x = 0 :=
    hammingNorm_eq_zero.1 (Nat.le_zero.1 ((Stab.hammingNorm_le_weight_x E).trans hE))
  have hz : E.z = 0 :=
    hammingNorm_eq_zero.1 (Nat.le_zero.1 ((Stab.hammingNorm_le_weight_z E).trans hE))
  have : Pauli.toMatrix E *ᵥ ψ = (Pauli.phaseChar E.phase) • ψ := by
    funext t
    simp [PauliFrame.ECCircuit.toMatrix_mulVec_apply, hx, hz, PauliFrame.ECCircuit.sgn]
  rw [SetLike.mem_coe, this]
  exact Submodule.smul_mem _ _ hψ

/-- The span of the code states of the Steane code acted on at the qubit `k`. -/
noncomputable def ekSpace (k : Fin 7) : Submodule ℂ ((Fin 7 → F2) → ℂ) :=
  Submodule.span ℂ {f | ∃ e χ, χ ∈ Steane713.code.codeSpace ∧ f = actQ k e χ}

/-- A code state acted on at one qubit is within one error of the Steane code. -/
theorem ekSpace_le (k : Fin 7) : ekSpace k ≤ Steane713.code.errorSpace 1 := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨e, χ, hχ, rfl⟩
  rw [SetLike.mem_coe, StabCode.errorSpace_eq_filterSpace, ← MemTower.place1_mulVec]
  exact QCode.mulVec_mem_filterSpace
    ((BlockCode.isSupportedOn_place1 k e).mem_siteErrors (by simp)) hχ

/-- Two actions at the same qubit compose to the action of the product. -/
theorem actQ_actQ (k : Fin 7) (D e : Matrix F2 F2 ℂ) (χ : (Fin 7 → F2) → ℂ) :
    actQ k D (actQ k e χ) = actQ k (D * e) χ := by
  funext d
  simp only [actQ, Function.update_self, Function.update_idem, Finset.mul_sum, Matrix.mul_apply,
    Finset.sum_mul, mul_assoc]
  exact Finset.sum_comm

/-- The span of the code states acted on at the qubit `k` is stable under a further action at
`k`. -/
theorem actQ_mem_ekSpace (k : Fin 7) (D : Matrix F2 F2 ℂ) {f : (Fin 7 → F2) → ℂ}
    (hf : f ∈ ekSpace k) : actQ k D f ∈ ekSpace k := by
  suffices h : ekSpace k ≤ (ekSpace k).comap (Matrix.mulVecLin (BlockCode.place1 k D)) by
    have := h hf
    rwa [Submodule.mem_comap, Matrix.mulVecLin_apply, MemTower.place1_mulVec] at this
  refine Submodule.span_le.2 ?_
  rintro _ ⟨e, χ, hχ, rfl⟩
  rw [SetLike.mem_coe, Submodule.mem_comap, Matrix.mulVecLin_apply, MemTower.place1_mulVec,
    actQ_actQ]
  exact Submodule.subset_span ⟨D * e, χ, hχ, rfl⟩

end Steane

section Slices

variable {W : Type} [DecidableEq W]

/-- The qubit `i` of the block `κ` of the register of a block. -/
def bW (κ : Fin 3) (i : Fin 7) : ECQ2 := Sum.inl (Sum.inl (κ, i))

/-- The data qubit `i` is the qubit `i` of the block `0`. -/
theorem dW_eq_bW (i : Fin 7) : dW i = bW 0 i := rfl

/-- The ancilla qubit `i` is the qubit `i` of the block `1`. -/
theorem aW_eq_bW (i : Fin 7) : aW i = bW 1 i := rfl

/-- Qubits of the blocks of a register are equal exactly when the blocks and indices are. -/
theorem bW_inj {κ κ' : Fin 3} {i i' : Fin 7} : bW κ i = bW κ' i' ↔ κ = κ' ∧ i = i' := by
  simp [bW]

/-- The index of a qubit of the block `κ` of the register of a block. -/
def wOf (κ : Fin 3) : ECQ2 → Option (Fin 7)
  | Sum.inl (Sum.inl p) => if p.1 = κ then some p.2 else none
  | _ => none

/-- The index of the qubit `i` of the block `κ` is `i`. -/
theorem wOf_bW (κ : Fin 3) (i : Fin 7) : wOf κ (bW κ i) = some i := by simp [wOf, bW]

/-- A wire with index `i` in the block `κ` is the qubit `i` of that block. -/
theorem eq_bW_of_wOf {κ : Fin 3} {w : ECQ2} {i : Fin 7} (h : wOf κ w = some i) : w = bW κ i := by
  rcases w with (⟨c, j⟩ | w) | w
  · by_cases hc : c = κ
    · subst hc
      simp only [wOf, ↓reduceIte, Option.some.injEq] at h
      rw [h]
      rfl
    · simp [wOf, hc] at h
  · simp [wOf] at h
  · simp [wOf] at h

/-- The word of the block `κ` of the wires of the block `b` of a configuration. -/
def wordW (b : W) (κ : Fin 3) (x : W × ECQ2 → F2) : Fin 7 → F2 := fun i => x (b, bW κ i)

/-- The configuration `x` with the word `d` on the block `κ` of the wires of the block `q`. -/
def setW (q : W) (κ : Fin 3) (d : Fin 7 → F2) (x : W × ECQ2 → F2) : W × ECQ2 → F2 :=
  fun w => if w.1 = q then (wOf κ w.2).elim (x w) d else x w

/-- Setting the word of a block gives its letters on the qubits of that block. -/
theorem setW_bW (q : W) (κ : Fin 3) (d : Fin 7 → F2) (x : W × ECQ2 → F2) (i : Fin 7) :
    setW q κ d x (q, bW κ i) = d i := by
  simp [setW, wOf_bW]

/-- Setting the word of a block leaves the other wires unchanged. -/
theorem setW_of_ne {q : W} {κ : Fin 3} {w : W × ECQ2} (hw : ∀ i, w ≠ (q, bW κ i))
    (d : Fin 7 → F2) (x : W × ECQ2 → F2) : setW q κ d x w = x w := by
  unfold setW
  split_ifs with h
  · cases ho : wOf κ w.2 with
    | none => rfl
    | some i => exact absurd (Prod.ext h (eq_bW_of_wOf ho)) (hw i)
  · rfl

/-- The word of a block after setting it is the word that was set. -/
theorem wordW_setW (q : W) (κ : Fin 3) (d : Fin 7 → F2) (x : W × ECQ2 → F2) :
    wordW q κ (setW q κ d x) = d :=
  funext fun i => setW_bW q κ d x i

/-- Setting the word of a block to its own word changes nothing. -/
theorem setW_wordW (q : W) (κ : Fin 3) (x : W × ECQ2 → F2) : setW q κ (wordW q κ x) x = x := by
  funext w
  by_cases hw : ∃ i, w = (q, bW κ i)
  · obtain ⟨i, rfl⟩ := hw
    rw [setW_bW]
    rfl
  · push Not at hw
    exact setW_of_ne hw _ _

/-- Setting the word of a block twice keeps only the second setting. -/
theorem setW_setW (q : W) (κ : Fin 3) (d d' : Fin 7 → F2) (x : W × ECQ2 → F2) :
    setW q κ d (setW q κ d' x) = setW q κ d x := by
  funext w
  by_cases hw : ∃ i, w = (q, bW κ i)
  · obtain ⟨i, rfl⟩ := hw
    rw [setW_bW, setW_bW]
  · push Not at hw
    rw [setW_of_ne hw, setW_of_ne hw, setW_of_ne hw]

/-- The data word of the block `b` of a configuration. -/
abbrev datW (b : W) (x : W × ECQ2 → F2) : Fin 7 → F2 := wordW b 0 x

/-- The configuration `x` with the data word `d` on the block `q`. -/
abbrev setD (q : W) (d : Fin 7 → F2) (x : W × ECQ2 → F2) : W × ECQ2 → F2 := setW q 0 d x

/-- Setting the data word gives its letters on the data qubits. -/
theorem setD_dW (q : W) (d : Fin 7 → F2) (x : W × ECQ2 → F2) (i : Fin 7) :
    setD q d x (q, dW i) = d i :=
  setW_bW q 0 d x i

/-- Setting the data word leaves the other wires unchanged. -/
theorem setD_of_ne {q : W} {w : W × ECQ2} (hw : ∀ i, w ≠ (q, dW i)) (d : Fin 7 → F2)
    (x : W × ECQ2 → F2) : setD q d x w = x w :=
  setW_of_ne hw d x

/-- The data word after setting it is the word that was set. -/
theorem datW_setD (q : W) (d : Fin 7 → F2) (x : W × ECQ2 → F2) : datW q (setD q d x) = d :=
  wordW_setW q 0 d x

/-- Setting the data word to its own data word changes nothing. -/
theorem setD_datW (q : W) (x : W × ECQ2 → F2) : setD q (datW q x) x = x :=
  setW_wordW q 0 x

/-- Setting the data word twice keeps only the second setting. -/
theorem setD_setD (q : W) (d d' : Fin 7 → F2) (x : W × ECQ2 → F2) :
    setD q d (setD q d' x) = setD q d x :=
  setW_setW q 0 d d' x

/-- **A sum over the configurations as a sum over the data words of the block `q`.** -/
theorem sum_eq_sum_setD [Fintype W] (q : W) (f : (W × ECQ2 → F2) → ℂ) :
    ∑ y, f y = ∑ x ∈ univ.filter (fun x => datW q x = 0), ∑ d, f (setD q d x) := by
  rw [← Finset.sum_product' (univ.filter fun x => datW q x = 0) (univ : Finset (Fin 7 → F2))
    (fun x d => f (setD q d x))]
  symm
  refine Finset.sum_nbij' (fun p => setD q p.2 p.1) (fun y => (setD q 0 y, datW q y))
    (fun _ _ => Finset.mem_univ _) (fun y _ => ?_) (fun p hp => ?_) (fun y _ => ?_)
    (fun _ _ => rfl)
  · simp [datW_setD]
  · obtain ⟨hp1, -⟩ := Finset.mem_product.1 hp
    have h0 : datW q p.1 = 0 := (Finset.mem_filter.1 hp1).2
    simp only [setD_setD, datW_setD]
    rw [← h0, setD_datW]
  · simp only [setD_setD, setD_datW]

/-- The data words of the block `q` of the vectors of `P`, whatever the other wires. -/
def cyl [Fintype W] (q : W) (P : Submodule ℂ ((Fin 7 → F2) → ℂ)) :
    Submodule ℂ ((W × ECQ2 → F2) → ℂ) where
  carrier := {ψ | ∀ x, (fun d => ψ (setD q d x)) ∈ P}
  add_mem' ha hb x := P.add_mem (ha x) (hb x)
  zero_mem' _ := P.zero_mem
  smul_mem' c _ hv x := P.smul_mem c (hv x)

/-- The slice of an operator between two configurations of the wires other than the data wires
of the block `q`. -/
def dsl [Fintype W] (q : W) (z' x : W × ECQ2 → F2) (M : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ) :
    Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  Matrix.of fun d' d => M (setD q d' z') (setD q d x)

/-- A matrix applied to a vector, evaluated at a configuration with data word `d'`, as a
sum over the configurations with data word zero. -/
theorem mulVec_setD [Fintype W] (q : W) (M : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ)
    (ψ : (W × ECQ2 → F2) → ℂ) (z' : W × ECQ2 → F2) (d' : Fin 7 → F2) :
    (M *ᵥ ψ) (setD q d' z') = ∑ x ∈ univ.filter (fun x => datW q x = 0),
      (dsl q z' x M *ᵥ fun d => ψ (setD q d x)) d' := by
  rw [Matrix.mulVec, dotProduct, sum_eq_sum_setD q]
  rfl

/-- **An operator whose slices map `P` into `P'` maps the cylinder of `P` into that of `P'`.** -/
theorem mulVec_mem_cyl [Fintype W] {q : W} {P P' : Submodule ℂ ((Fin 7 → F2) → ℂ)}
    {M : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ}
    (hM : ∀ z' x, ∀ f ∈ P, dsl q z' x M *ᵥ f ∈ P') {ψ : (W × ECQ2 → F2) → ℂ}
    (hψ : ψ ∈ cyl q P) : M *ᵥ ψ ∈ cyl q P' := by
  intro z'
  have h : (fun d' => (M *ᵥ ψ) (setD q d' z')) =
      ∑ x ∈ univ.filter (fun x => datW q x = 0), dsl q z' x M *ᵥ fun d => ψ (setD q d x) := by
    funext d'
    rw [mulVec_setD, Finset.sum_apply]
  rw [h]
  exact P'.sum_mem fun x _ => hM z' x _ (hψ x)

/-- A nonzero entry of `M ψ` comes from a nonzero entry of `M` and a nonzero entry of `ψ`. -/
theorem exists_of_mulVec_ne_zero {α : Type} [Fintype α] {M : Matrix α α ℂ} {ψ : α → ℂ} {x' : α}
    (h : (M *ᵥ ψ) x' ≠ 0) : ∃ x, M x' x ≠ 0 ∧ ψ x ≠ 0 := by
  obtain ⟨x, -, hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact ⟨x, left_ne_zero_of_mul hx, right_ne_zero_of_mul hx⟩

/-- **An operator acting on no data wire of the block `q` acts trivially on its data words.** -/
theorem dsl_eq_smul_one [Fintype W] {q : W} {M : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ}
    {T : Finset (W × ECQ2)} (hM : Matrix.IsSupportedOn (X := fun _ : W × ECQ2 => F2) M T)
    (hT : ∀ i, (q, dW i) ∉ T) (z' x : W × ECQ2 → F2) :
    dsl q z' x M = M (setD q 0 z') (setD q 0 x) • 1 := by
  ext d' d
  simp only [dsl, Matrix.of_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  by_cases hd : d' = d
  · subst hd
    rw [ite_eq_left rfl, mul_one]
    have hTd : ∀ v ∈ T, ∀ i, v ≠ (q, dW i) := fun v hv i h => hT i (h ▸ hv)
    refine hM.apply_eq (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
    · rw [setD_of_ne (hTd v hv), setD_of_ne (hTd v hv)]
    · rw [setD_of_ne (hTd v hv), setD_of_ne (hTd v hv)]
    · by_cases hvd : ∃ i, v = (q, dW i)
      · obtain ⟨i, rfl⟩ := hvd
        simp only [setD_dW]
      · push Not at hvd
        rw [setD_of_ne hvd, setD_of_ne hvd, setD_of_ne hvd, setD_of_ne hvd]
  · rw [ite_eq_right hd, mul_zero]
    obtain ⟨i, hi⟩ : ∃ i, d' i ≠ d i := by
      by_contra h
      push Not at h
      exact hd (funext h)
    exact hM.1 _ _ ⟨(q, dW i), hT i, by rwa [setD_dW, setD_dW]⟩

/-- **An operator acting on the data wire `k` alone among the data wires of the block `q`** acts
on its data words as an operator on the qubit `k`. -/
theorem dsl_eq_place1 [Fintype W] {q : W} {M : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ}
    {T : Finset (W × ECQ2)} (hM : Matrix.IsSupportedOn (X := fun _ : W × ECQ2 => F2) M T)
    {k : Fin 7} (hT : ∀ i, i ≠ k → (q, dW i) ∉ T) (z' x : W × ECQ2 → F2) :
    dsl q z' x M = BlockCode.place1 k (Matrix.of fun b' b =>
      M (setD q (Pi.single k b') z') (setD q (Pi.single k b) x)) := by
  ext d' d
  rw [CompiledEC.place1_apply]
  simp only [dsl, Matrix.of_apply]
  split_ifs with h
  · have hTd : ∀ v ∈ T, ∀ i, i ≠ k → v ≠ (q, dW i) := fun v hv i hi h' => hT i hi (h' ▸ hv)
    refine hM.apply_eq (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
    · by_cases hvd : ∃ i, v = (q, dW i)
      · obtain ⟨i, rfl⟩ := hvd
        by_cases hik : i = k
        · subst hik
          simp only [setD_dW, Pi.single_eq_same]
        · exact absurd rfl (hTd _ hv i hik)
      · push Not at hvd
        rw [setD_of_ne hvd, setD_of_ne hvd]
    · by_cases hvd : ∃ i, v = (q, dW i)
      · obtain ⟨i, rfl⟩ := hvd
        by_cases hik : i = k
        · subst hik
          simp only [setD_dW, Pi.single_eq_same]
        · exact absurd rfl (hTd _ hv i hik)
      · push Not at hvd
        rw [setD_of_ne hvd, setD_of_ne hvd]
    · by_cases hvd : ∃ i, v = (q, dW i)
      · obtain ⟨i, rfl⟩ := hvd
        simp only [setD_dW]
        by_cases hik : i = k
        · subst hik
          simp only [Pi.single_eq_same]
        · simp only [Pi.single_eq_of_ne hik, h i hik]
      · push Not at hvd
        rw [setD_of_ne hvd, setD_of_ne hvd, setD_of_ne hvd, setD_of_ne hvd]
  · push Not at h
    obtain ⟨i, hik, hi⟩ := h
    exact hM.1 _ _ ⟨(q, dW i), hT i hik, by rwa [setD_dW, setD_dW]⟩

/-- An operator acting on no data wire of the block `q` preserves every cylinder of its data
words. -/
theorem mulVec_mem_cyl_of_supp0 [Fintype W] {q : W} {P : Submodule ℂ ((Fin 7 → F2) → ℂ)}
    {M : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ} {T : Finset (W × ECQ2)}
    (hM : Matrix.IsSupportedOn (X := fun _ : W × ECQ2 => F2) M T) (hT : ∀ i, (q, dW i) ∉ T)
    {ψ : (W × ECQ2 → F2) → ℂ} (hψ : ψ ∈ cyl q P) : M *ᵥ ψ ∈ cyl q P :=
  mulVec_mem_cyl (fun z' x f hf => by
    rw [dsl_eq_smul_one hM hT, Matrix.smul_mulVec, Matrix.one_mulVec]
    exact P.smul_mem _ hf) hψ

/-- An operator acting on the data wire `k` alone among those of the block `q` maps the
cylinder of `P` into that of `P'` if the operators on the qubit `k` map `P` into `P'`. -/
theorem mulVec_mem_cyl_of_supp1 [Fintype W] {q : W} {P P' : Submodule ℂ ((Fin 7 → F2) → ℂ)}
    {M : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ} {T : Finset (W × ECQ2)}
    (hM : Matrix.IsSupportedOn (X := fun _ : W × ECQ2 => F2) M T) {k : Fin 7}
    (hT : ∀ i, i ≠ k → (q, dW i) ∉ T) (hP : ∀ e, ∀ f ∈ P, actQ k e f ∈ P')
    {ψ : (W × ECQ2 → F2) → ℂ} (hψ : ψ ∈ cyl q P) : M *ᵥ ψ ∈ cyl q P' :=
  mulVec_mem_cyl (fun z' x f hf => by
    rw [dsl_eq_place1 hM hT, MemTower.place1_mulVec]
    exact hP _ f hf) hψ

end Slices

section Steane2

/-- The functions vanishing outside the points satisfying `C`. -/
def suppSub {α : Type} (C : α → Prop) : Submodule ℂ (α → ℂ) where
  carrier := {f | ∀ x, f x ≠ 0 → C x}
  add_mem' {f g} hf hg x h := by
    by_cases hfx : f x = 0
    · exact hg x fun hg0 => h (by simp [hfx, hg0])
    · exact hf x hfx
  zero_mem' _ h := absurd rfl h
  smul_mem' c f hf x h := hf x (right_ne_zero_of_mul h)

/-- Membership in the functions vanishing outside `C`. -/
theorem mem_suppSub {α : Type} {C : α → Prop} {f : α → ℂ} :
    f ∈ suppSub C ↔ ∀ x, f x ≠ 0 → C x :=
  Iff.rfl

/-- A Hamming codeword of even parity is a codeword of the dual Hamming code. -/
theorem isSx_of_check_parity : ∀ m : Fin 7 → F2, checkMatrix *ᵥ m = 0 → parity m = 0 →
    IsSx m := by
  unfold IsSx
  decide +kernel

/-- A code state of the Steane code is invariant under translation by a codeword of the dual
Hamming code. -/
theorem codeSpace_add_isSx {ψ : (Fin 7 → F2) → ℂ} (hψ : ψ ∈ Steane713.code.codeSpace)
    (d : Fin 7 → F2) {v : Fin 7 → F2} (hv : IsSx v) : ψ (d + v) = ψ d := by
  have h := congrFun ((StabCode.mem_codeSpace.1 hψ) _
    (CSSCode.ofX_mem_toStabCode_iff.2 ((isSx_iff_mem v).1 hv))) d
  rw [PauliFrame.ECCircuit.toMatrix_mulVec_apply] at h
  simpa [Pauli.ofX] using h

/-- The `Z` part of a stabilizer of the Steane code is a codeword of the dual Hamming code. -/
theorem isSx_z_of_mem_code {P : Pauli (Fin 7)} (hP : P ∈ Steane713.code) : IsSx P.z :=
  LinearCode.mem_ofGenerator.1 (PauliFrame.SteaneFrame.mem_V.1 (StabCode.toSymp_mem_hat hP)).2

/-- The all-one word is a Hamming codeword. -/
theorem check_one : checkMatrix *ᵥ (fun _ : Fin 7 => (1 : F2)) = 0 := by decide

/-- Translating a code state of the Steane code by a repeated bit keeps it in the code space
(the logical `X`). -/
theorem add_const_mem_codeSpace {ψ : (Fin 7 → F2) → ℂ} (hψ : ψ ∈ Steane713.code.codeSpace)
    (l : F2) : (fun d => ψ (d + fun _ => l)) ∈ Steane713.code.codeSpace := by
  rw [StabCode.mem_codeSpace] at hψ ⊢
  intro P hP
  funext t
  have h := congrFun (hψ P hP) (t + fun _ => l)
  rw [PauliFrame.ECCircuit.toMatrix_mulVec_apply] at h ⊢
  have hz : P.z ⬝ᵥ (fun _ : Fin 7 => l) = 0 := by
    have hpar := (MemTower.isSx_check_parity (isSx_z_of_mem_code hP)).2
    rw [parity] at hpar
    simp only [dotProduct, ← Finset.sum_mul, hpar, zero_mul]
  rw [← h, show t + P.x + (fun _ => l) = t + (fun _ => l) + P.x by abel,
    show P.z ⬝ᵥ (t + (fun _ => l) + P.x) = P.z ⬝ᵥ (t + P.x) + P.z ⬝ᵥ (fun _ => l) by
      rw [add_right_comm, dotProduct_add], hz, add_zero]


/-- The parity of a repeated bit is that bit. -/
theorem parity_const : ∀ l : F2, parity (fun _ : Fin 7 => l) = l := by decide

/-- A repeated bit is a Hamming codeword. -/
theorem check_const (l : F2) : checkMatrix *ᵥ (fun _ : Fin 7 => l) = 0 := by
  have h : (fun _ : Fin 7 => l) = l • fun _ => (1 : F2) := by
    funext i
    simp
  rw [h, Matrix.mulVec_smul, check_one, smul_zero]

/-- A Hamming codeword of parity `l` plus the repeated bit `l` is a codeword of the dual Hamming
code. -/
theorem isSx_iff_add_const {d : Fin 7 → F2} {l : F2} (hc : checkMatrix *ᵥ d = 0)
    (hp : parity d = l) : IsSx (d + fun _ => l) := by
  refine isSx_of_check_parity _ ?_ ?_
  · rw [Matrix.mulVec_add, hc, check_const, add_zero]
  · have : parity (d + fun _ => l) = parity d + parity (fun _ : Fin 7 => l) := by
      simp only [parity, Pi.add_apply, Finset.sum_add_distrib]
    rw [this, hp, parity_const, CharTwo.add_self_eq_zero]

/-- **The code states decoding to `l` are the multiples of `|l̄⟩`**: their amplitudes are the
amplitude at the repeated word `l` on the coset of the dual Hamming code. -/
theorem codeSpace_eq {ψ : (Fin 7 → F2) → ℂ} (hψ : ψ ∈ Steane713.code.codeSpace) {l : F2}
    (hl : ∀ d, ψ d ≠ 0 → decodeBit d = l) (d : Fin 7 → F2) :
    ψ d = ψ (fun _ => l) * sxInd (d + fun _ => l) := by
  have hsh : (fun _ : Fin 7 => l) + (d + fun _ => l) = d := by
    rw [add_comm, add_assoc, Stab.f2_vec_add_self, add_zero]
  by_cases hs : IsSx (d + fun _ => l)
  · rw [sxInd, ite_eq_left hs, mul_one]
    conv_lhs => rw [← hsh]
    exact codeSpace_add_isSx hψ _ hs
  · rw [sxInd, ite_eq_right hs, mul_zero]
    by_contra h
    have hc : checkMatrix *ᵥ d = 0 := by
      by_contra hc
      exact h (codeword_eq_zero hψ hc)
    have hd := hl d h
    rw [decodeBit, ite_eq_left hc, add_zero] at hd
    exact hs (isSx_iff_add_const hc hd)

/-- A word differs from its update at one bit in at most one bit. -/
theorem hammingNorm_add_update_le (m : Fin 7 → F2) (p : Fin 7) (z : F2) :
    hammingNorm (m + Function.update m p z) ≤ 1 := by
  refine (Finset.card_le_card (t := {p}) fun i hi => ?_).trans (Finset.card_singleton p).le
  rw [Finset.mem_filter] at hi
  by_contra hip
  rw [Finset.mem_singleton] at hip
  exact hi.2 (by rw [Pi.add_apply, Function.update_of_ne hip, CharTwo.add_self_eq_zero])

/-- A Hamming codeword with one flipped bit decodes as the codeword. -/
theorem decodeBit_of_near {m e : Fin 7 → F2} {l : F2} (hc : checkMatrix *ᵥ m = 0)
    (hd : decodeBit m = l) (he : hammingNorm e ≤ 1) : decodeBit (m + e) = l := by
  rw [decodeBit_add hc he]
  rw [decodeBit, ite_eq_left hc, add_zero] at hd
  exact hd

/-- Changing one bit of a Hamming codeword does not change its decoded bit. -/
theorem decodeBit_update {m : Fin 7 → F2} {l : F2} (hc : checkMatrix *ᵥ m = 0)
    (hd : decodeBit m = l) (p : Fin 7) (z : F2) : decodeBit (Function.update m p z) = l := by
  have h := decodeBit_of_near hc hd (hammingNorm_add_update_le m p z)
  rwa [← add_assoc, Stab.f2_vec_add_self, zero_add] at h

/-- The indicator of a coset of the dual Hamming code is invariant under its codewords. -/
theorem sxInd_add_isSx (b : Fin 7 → F2) {v : Fin 7 → F2} (hv : IsSx v) (d : Fin 7 → F2) :
    sxInd (b + (d + v)) = sxInd (b + d) := by
  have h : IsSx (b + (d + v)) ↔ IsSx (b + d) := by
    constructor
    · intro h
      have := isSx_add h hv
      rwa [← add_assoc, add_assoc, Stab.f2_vec_add_self, add_zero] at this
    · intro h
      rw [← add_assoc]
      exact isSx_add h hv
  simp only [sxInd, h]

/-- The states within one error of `|0̄⟩` live on the words one bit away from the dual Hamming
code. -/
theorem sxV1_le_supp : sxV1 ≤ suppSub fun m => ∃ p z, IsSx (Function.update m p z) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨⟨p, e⟩, rfl⟩ m hm
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have h := right_ne_zero_of_mul hz
  rw [sxInd] at h
  exact ⟨p, z, by by_contra hc; exact h (ite_eq_right hc)⟩


/-- A diagonal operator on one qubit multiplies the amplitudes by a function of that qubit. -/
theorem actQ_diagonal (k : Fin 7) (m : F2 → ℂ) (φ : (Fin 7 → F2) → ℂ) :
    actQ k (Matrix.diagonal m) φ = fun d => m (d k) * φ d := by
  funext d
  simp [actQ, Matrix.diagonal_apply]

/-- Updating one bit of a sum. -/
theorem update_add_eq (a d : Fin 7 → F2) (p : Fin 7) (z : F2) :
    Function.update (a + d) p (z + d p) = Function.update a p z + d := by
  funext i
  by_cases hi : i = p
  · subst hi
    simp
  · simp [Function.update_of_ne hi]

/-- **A code state times a translated one-qubit error on `|0̄⟩`** lies in the code states with an
error on that qubit. -/
theorem mul_actQ_shift_mem {χ : (Fin 7 → F2) → ℂ} (hχ : χ ∈ Steane713.code.codeSpace)
    (a : Fin 7 → F2) (p : Fin 7) (e : Matrix F2 F2 ℂ) :
    (fun d => χ d * actQ p e sxInd (a + d)) ∈ ekSpace p := by
  have key : (fun d => χ d * actQ p e sxInd (a + d)) = ∑ z' : F2,
      actQ p (Matrix.diagonal fun x => e (a p + x) (z' + x))
        (fun d => χ d * sxInd (Function.update a p z' + d)) := by
    funext d
    rw [Finset.sum_apply]
    simp only [actQ_diagonal]
    simp only [actQ, Finset.mul_sum]
    rw [← Equiv.sum_comp (Equiv.addRight (d p))]
    refine Finset.sum_congr rfl fun z' _ => ?_
    simp only [Equiv.coe_addRight, Pi.add_apply, update_add_eq]
    ring
  rw [key]
  refine Submodule.sum_mem _ fun z' _ => actQ_mem_ekSpace p _ (Submodule.subset_span
    ⟨1, _, ?_, (actQ_one p _).symm⟩)
  have := mul_mem_codeSpace (p := fun d => sxInd (Function.update a p z' + d))
    (fun v hv d => sxInd_add_isSx _ hv d) hχ
  convert this using 1
  funext d
  simp [mul_comm]


/-- The words near the logical value `l` within `r` errors, on the support of a Steane state. -/
def nearSet (l : F2) (r : ℕ) (d : Fin 7 → F2) : Prop :=
  decodeBit d = l ∧ (r = 0 → checkMatrix *ᵥ d = 0)

/-- The states within `r` errors of the Steane code with the logical value `l` on their
support. -/
noncomputable def Pq (l : F2) (r : ℕ) : Submodule ℂ ((Fin 7 → F2) → ℂ) :=
  Steane713.code.errorSpace r ⊓ suppSub (nearSet l r)

/-- The states within `w` errors of the Steane code decoding to `l` on their support. -/
noncomputable def Pout (l : F2) (w : ℕ) : Submodule ℂ ((Fin 7 → F2) → ℂ) :=
  Steane713.code.errorSpace w ⊓ suppSub fun d => decodeBit d = l

/-- An operator on one qubit maps the code states decoding to `l` within one error of the code,
still decoding to `l`. -/
theorem actQ_mem_Pout {l : F2} {f : (Fin 7 → F2) → ℂ} (hf : f ∈ Pq l 0) (k : Fin 7)
    (e : Matrix F2 F2 ℂ) : actQ k e f ∈ Pout l 1 := by
  refine ⟨ekSpace_le k (Submodule.subset_span ⟨e, f, mem_codeSpace_of_mem_errorSpace_zero hf.1,
    rfl⟩), fun d hd => ?_⟩
  obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  obtain ⟨h1, h2⟩ := hf.2 _ (right_ne_zero_of_mul hz)
  have h := decodeBit_update (h2 rfl) h1 k (d k)
  rwa [Function.update_idem, Function.update_eq_self] at h

section CnStage

variable {W : Type} [DecidableEq W]

/-- Setting one block of wires leaves the wires of another block. -/
theorem setW_bW_ne {q : W} {κ κ' : Fin 3} (h : κ ≠ κ') (d : Fin 7 → F2) (x : W × ECQ2 → F2)
    (i : Fin 7) : setW q κ d x (q, bW κ' i) = x (q, bW κ' i) :=
  setW_of_ne (fun _ hj => h (bW_inj.1 (Prod.mk.inj hj).2).1.symm) d x

/-- Setting the wires of the block `q` leaves the wires of another block. -/
theorem setW_other {q c : W} (hc : c ≠ q) (κ : Fin 3) (d : Fin 7 → F2) (x : W × ECQ2 → F2)
    (w : ECQ2) : setW q κ d x (c, w) = x (c, w) :=
  setW_of_ne (fun _ hj => hc (Prod.mk.inj hj).1) d x

/-- Setting one block of wires leaves the word of another block. -/
theorem wordW_setW_ne {q : W} {κ κ' : Fin 3} (h : κ ≠ κ') (d : Fin 7 → F2)
    (x : W × ECQ2 → F2) : wordW q κ' (setW q κ d x) = wordW q κ' x :=
  funext fun i => setW_bW_ne h d x i

/-- Setting two different blocks of wires commutes. -/
theorem setW_comm {q : W} {κ κ' : Fin 3} (h : κ ≠ κ') (d d' : Fin 7 → F2) (x : W × ECQ2 → F2) :
    setW q κ d (setW q κ' d' x) = setW q κ' d' (setW q κ d x) := by
  funext w
  by_cases hw : ∃ i, w = (q, bW κ i)
  · obtain ⟨i, rfl⟩ := hw
    rw [setW_bW, setW_bW_ne (Ne.symm h), setW_bW]
  · push Not at hw
    by_cases hw' : ∃ i, w = (q, bW κ' i)
    · obtain ⟨i, rfl⟩ := hw'
      rw [setW_bW_ne h, setW_bW, setW_bW]
    · push Not at hw'
      rw [setW_of_ne hw, setW_of_ne hw', setW_of_ne hw', setW_of_ne hw]

/-- The vectors whose words on the block `κ` of the wires of the block `q` lie in `P`, whatever
the other wires. -/
def cylW [Fintype W] (q : W) (κ : Fin 3) (P : Submodule ℂ ((Fin 7 → F2) → ℂ)) :
    Submodule ℂ ((W × ECQ2 → F2) → ℂ) where
  carrier := {ψ | ∀ x, (fun d => ψ (setW q κ d x)) ∈ P}
  add_mem' ha hb x := P.add_mem (ha x) (hb x)
  zero_mem' _ := P.zero_mem
  smul_mem' c _ hv x := P.smul_mem c (hv x)

/-- The transversal `CNOT` from the data qubits to the ancilla qubits of the block `q`, on
configurations. -/
def cnAll (q : W) (x : W × ECQ2 → F2) : W × ECQ2 → F2 :=
  setW q 1 (wordW q 1 x + wordW q 0 x) x

/-- The transversal `CNOT` on a configuration with given data word. -/
theorem cnAll_setD (q : W) (d : Fin 7 → F2) (z : W × ECQ2 → F2) :
    cnAll q (setD q d z) = setW q 1 (wordW q 1 z + d) (setD q d z) := by
  rw [cnAll, wordW_setW_ne (by decide), wordW_setW]

/-- The transversal `CNOT` is an involution of configurations. -/
theorem cnAll_cnAll (q : W) (x : W × ECQ2 → F2) : cnAll q (cnAll q x) = x := by
  unfold cnAll
  rw [wordW_setW, wordW_setW_ne (by decide), setW_setW, add_assoc, Stab.f2_vec_add_self,
    add_zero, setW_wordW]

/-- The transversal `CNOT` of the block `q` leaves the words of the other blocks. -/
theorem wordW_cnAll_other {q c : W} (hc : c ≠ q) (κ : Fin 3) (x : W × ECQ2 → F2) :
    wordW c κ (cnAll q x) = wordW c κ x :=
  funext fun _ => setW_other hc 1 _ x _

/-- The transversal `CNOT` leaves the data word. -/
theorem wordW_cnAll_zero (q : W) (x : W × ECQ2 → F2) : wordW q 0 (cnAll q x) = wordW q 0 x :=
  wordW_setW_ne (by decide) _ x

/-- The permutation matrix of an involution acts on vectors by composition. -/
theorem permM_mulVec_of_invol {α : Type} [Fintype α] [DecidableEq α] {g : α → α}
    (hg : Function.Involutive g) (v : α → ℂ) :
    DepthOne.permM g *ᵥ v = fun x => v (g x) := by
  funext x
  simp only [Matrix.mulVec, dotProduct, DepthOne.permM_apply]
  rw [Finset.sum_eq_single (g x) (fun b _ hb => by
    rw [ite_eq_right fun h => hb (by rw [h, hg]), zero_mul]) (fun h => absurd (mem_univ _) h),
    ite_eq_left (hg x).symm, one_mul]


/-- A vector whose data slices vanish outside `C` vanishes where the data word is outside `C`. -/
theorem near_of_cyl [Fintype W] {q : W} {C : (Fin 7 → F2) → Prop}
    {P : Submodule ℂ ((Fin 7 → F2) → ℂ)} (hP : P ≤ suppSub C) {ψ : (W × ECQ2 → F2) → ℂ}
    (hψ : ψ ∈ cyl q P) {x : W × ECQ2 → F2} (h : ψ x ≠ 0) : C (datW q x) := by
  have := hP (hψ x) (datW q x)
  rw [setD_datW] at this
  exact this h

/-- The states of `Pq l r` vanish outside the words near `l`. -/
theorem Pq_le_supp (l : F2) (r : ℕ) : Pq l r ≤ suppSub (nearSet l r) := inf_le_right

/-- Multiplying by the indicator of a coset of the dual Hamming code preserves `Pq l r`. -/
theorem Pq_mul {l : F2} {r : ℕ} (b : Fin 7 → F2) {f : (Fin 7 → F2) → ℂ} (hf : f ∈ Pq l r) :
    (fun d => sxInd (b + d)) * f ∈ Pq l r :=
  ⟨mul_mem_errorSpace (fun _ hv d => sxInd_add_isSx b hv d) hf.1,
    fun d hd => hf.2 d (right_ne_zero_of_mul hd)⟩

/-- A vector whose ancilla slices are multiples of `|0̄⟩` is its ancilla-zero slice times
`|0̄⟩`. -/
theorem eq_mul_sxInd_of_mem_span [Fintype W] {q : W} {v : (W × ECQ2 → F2) → ℂ}
    (ha : v ∈ cylW q 1 (Submodule.span ℂ {sxInd})) (y : W × ECQ2 → F2) (a : Fin 7 → F2) :
    v (setW q 1 a y) = v (setW q 1 0 y) * sxInd a := by
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 (ha y)
  have h0 := congrFun hc 0
  have h1 := congrFun hc a
  simp only [Pi.smul_apply, smul_eq_mul] at h0 h1
  rw [sxInd, ite_eq_left isSx_zero, mul_one] at h0
  rw [← h1, ← h0]

/-- **The transversal `CNOT` after a fault-free verified ancilla**: the data words stay in `P`,
and the ancilla plus the data is a codeword of the dual Hamming code. -/
theorem cn_ideal_mem [Fintype W] {q : W} {P : Submodule ℂ ((Fin 7 → F2) → ℂ)}
    (hP : ∀ (b : Fin 7 → F2), ∀ f ∈ P, (fun d => sxInd (b + d)) * f ∈ P)
    {v : (W × ECQ2 → F2) → ℂ} (hv : v ∈ cyl q P) (ha : v ∈ cylW q 1 (Submodule.span ℂ {sxInd})) :
    (fun x => v (cnAll q x)) ∈ cyl q P ∧
      ∀ x, v (cnAll q x) ≠ 0 → IsSx (wordW q 1 x + wordW q 0 x) := by
  refine ⟨fun z => ?_, fun x hx => ?_⟩
  · have h : (fun d => v (cnAll q (setD q d z))) =
        (fun d => sxInd (wordW q 1 z + d)) * fun d => v (setD q d (setW q 1 0 z)) := by
      funext d
      rw [cnAll_setD, eq_mul_sxInd_of_mem_span ha, Pi.mul_apply, mul_comm]
      congr 2
      exact setW_comm (by decide) 0 d z
    rw [h]
    exact hP _ _ (hv _)
  · rw [cnAll, eq_mul_sxInd_of_mem_span ha] at hx
    have h := right_ne_zero_of_mul hx
    rw [sxInd] at h
    by_contra hc
    exact h (ite_eq_right hc)


/-- A word in a coset `l` of the dual Hamming code is a Hamming codeword decoding to `l`. -/
theorem decodeBit_of_isSx_add_const {d : Fin 7 → F2} {l : F2} (h : IsSx (d + fun _ => l)) :
    checkMatrix *ᵥ d = 0 ∧ decodeBit d = l := by
  obtain ⟨h1, h2⟩ := MemTower.isSx_check_parity h
  have hd : d = (d + fun _ => l) + fun _ => l := by
    rw [add_assoc, Stab.f2_vec_add_self, add_zero]
  have hc : checkMatrix *ᵥ d = 0 := by
    rw [hd, Matrix.mulVec_add, h1, check_const, add_zero]
  refine ⟨hc, ?_⟩
  have hp : parity d = parity (d + fun _ => l) + parity (fun _ : Fin 7 => l) := by
    conv_lhs => rw [hd]
    simp only [parity, Pi.add_apply, Finset.sum_add_distrib]
  rw [decodeBit, ite_eq_left hc, add_zero, hp, h2, zero_add, parity_const]

/-- Multiplying by a code state and shifting the argument, as a linear map. -/
noncomputable def shiftMul (χ : (Fin 7 → F2) → ℂ) (a : Fin 7 → F2) :
    ((Fin 7 → F2) → ℂ) →ₗ[ℂ] ((Fin 7 → F2) → ℂ) where
  toFun G d := χ d * G (a + d)
  map_add' G H := by
    funext d
    simp [mul_add]
  map_smul' c G := by
    funext d
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    ring

/-- **A translated state within one error of `|0̄⟩` times `|l̄⟩`** is within one error of the
code and decodes to `l`. -/
theorem shiftMul_mem {l : F2} (a : Fin 7 → F2) {G : (Fin 7 → F2) → ℂ} (hG : G ∈ sxV1) :
    shiftMul (fun d => sxInd (d + fun _ => l)) a G ∈ Pout l 1 := by
  have hχ := add_const_mem_codeSpace MemTower.sxInd_mem_codeSpace l
  refine ⟨?_, fun d hd => ?_⟩
  · have hle : sxV1 ≤ (Steane713.code.errorSpace 1).comap
        (shiftMul (fun d => sxInd (d + fun _ => l)) a) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨p, e⟩, rfl⟩
      exact ekSpace_le p (mul_actQ_shift_mem hχ a p e)
    exact hle hG
  · have h : sxInd (d + fun _ => l) ≠ 0 := left_ne_zero_of_mul hd
    unfold sxInd at h
    exact (decodeBit_of_isSx_add_const (by by_contra hc; exact h (ite_eq_right hc))).2

/-- An identity of bits. -/
theorem f2_add_eq_of_eq : ∀ a b c : F2, a + b = 0 → b = c → a = c := by decide

/-- The ancilla qubits of a block are distinct. -/
theorem aW_inj {i i' : Fin 7} : aW i = aW i' ↔ i = i' := by simp [aW_eq_bW, bW_inj]

/-- A data qubit is not an ancilla qubit. -/
theorem dW_ne_aW (i i' : Fin 7) : dW i ≠ aW i' := by simp [dW_eq_bW, aW_eq_bW, bW_inj]

/-- An ancilla qubit is not a data qubit. -/
theorem aW_ne_dW (i i' : Fin 7) : aW i ≠ dW i' := fun h => dW_ne_aW i' i h.symm

/-- An identity of bits. -/
theorem f2_add_cancel3 : ∀ a b c : F2, c + b + (a + b + c) = a := by decide

/-- **The transversal `CNOT` after a verified ancilla with one fault**: the data words of a code
state come out within one error of the code, and the ancilla decodes to the logical value. -/
theorem cn_faultV_mem [Fintype W] {q : W} {l : F2} {v : (W × ECQ2 → F2) → ℂ}
    (hv : v ∈ cyl q (Pq l 0)) (ha : v ∈ cylW q 1 sxV1) :
    (fun x => v (cnAll q x)) ∈ cyl q (Pout l 1) ∧
      ∀ x, v (cnAll q x) ≠ 0 → decodeBit (wordW q 1 x) = l := by
  have hfac : ∀ y d, v (setD q d y) = v (setD q (fun _ => l) y) * sxInd (d + fun _ => l) :=
    fun y d => codeSpace_eq (mem_codeSpace_of_mem_errorSpace_zero (hv y).1)
      (fun d h => ((hv y).2 d h).1) d
  have hslice : ∀ z d, v (cnAll q (setD q d z)) =
      shiftMul (fun d => sxInd (d + fun _ => l)) (wordW q 1 z)
        (fun a => v (setW q 1 a (setD q (fun _ => l) z))) d := by
    intro z d
    change _ = sxInd (d + fun _ => l) * v (setW q 1 (wordW q 1 z + d) (setD q (fun _ => l) z))
    rw [cnAll_setD, setW_comm (by decide), hfac, setW_comm (by decide), mul_comm]
  refine ⟨fun z => ?_, fun x hx => ?_⟩
  · rw [show (fun d => v (cnAll q (setD q d z))) = _ from funext (hslice z)]
    exact shiftMul_mem _ (ha _)
  · rw [← setD_datW q x, hslice] at hx
    have hG := sxV1_le_supp (ha (setD q (fun _ => l) x)) _ (right_ne_zero_of_mul hx)
    have hχ : sxInd (datW q x + fun _ => l) ≠ 0 := left_ne_zero_of_mul hx
    unfold sxInd at hχ
    obtain ⟨hc, hd⟩ := decodeBit_of_isSx_add_const (by by_contra h; exact hχ (ite_eq_right h))
    obtain ⟨p, z, hs⟩ := hG
    set s := Function.update (wordW q 1 x + datW q x) p z
    have hcs := MemTower.isSx_check_parity hs
    have h1 : checkMatrix *ᵥ (s + datW q x) = 0 := by
      rw [Matrix.mulVec_add, hcs.1, hc, add_zero]
    have h2 : decodeBit (s + datW q x) = l := by
      rw [decodeBit, ite_eq_left h1, add_zero]
      rw [decodeBit, ite_eq_left hc, add_zero] at hd
      simp only [parity, Pi.add_apply, Finset.sum_add_distrib] at hcs hd ⊢
      rw [hcs.2, zero_add, hd]
    have h3 := decodeBit_of_near h1 h2 (hammingNorm_add_update_le (wordW q 1 x + datW q x) p z)
    rwa [show s + datW q x + (wordW q 1 x + datW q x + s) = wordW q 1 x from
      funext fun i => f2_add_cancel3 _ _ _] at h3


/-- **The transversal `CNOT` with one faulty column after a fault-free verified ancilla**: the
faulty column acts on the data qubit `i₀` and the ancilla qubit `i₀` only. -/
theorem cn_faultCn_mem [Fintype W] {q : W} {l : F2} {i₀ : Fin 7}
    {Fm : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ}
    (hF : Matrix.IsSupportedOn (X := fun _ : W × ECQ2 => F2) Fm {(q, dW i₀), (q, aW i₀)})
    {v : (W × ECQ2 → F2) → ℂ} (hv : v ∈ cyl q (Pq l 0))
    (ha : v ∈ cylW q 1 (Submodule.span ℂ {sxInd})) :
    (Fm *ᵥ fun x => v (cnAll q x)) ∈ cyl q (Pout l 1) ∧
      ∀ x, (Fm *ᵥ fun x => v (cnAll q x)) x ≠ 0 → decodeBit (wordW q 1 x) = l := by
  obtain ⟨h1, h2⟩ := cn_ideal_mem (fun b f hf => Pq_mul b hf) hv ha
  refine ⟨mulVec_mem_cyl_of_supp1 hF (k := i₀) (fun i hi h => ?_)
    (fun e f hf => actQ_mem_Pout hf i₀ e) h1, fun x hx => ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and] at h
    rcases h with h | h
    · exact hi (dW_inj.1 h)
    · exact dW_ne_aW _ _ h
  · obtain ⟨y, hFy, hy⟩ := exists_of_mulVec_ne_zero hx
    have hs := h2 y hy
    obtain ⟨hd, hc⟩ := near_of_cyl (Pq_le_supp l 0) h1 hy
    have hc := hc rfl
    have hoff : ∀ w, w ∉ ({(q, dW i₀), (q, aW i₀)} : Finset (W × ECQ2)) → x w = y w := by
      intro w hw
      by_contra hne
      exact hFy (hF.1 x y ⟨w, hw, hne⟩)
    have hanc : wordW q 1 x = Function.update (wordW q 1 y) i₀ (wordW q 1 x i₀) := by
      funext i
      by_cases hi : i = i₀
      · subst hi
        rw [Function.update_self]
      · rw [Function.update_of_ne hi]
        refine hoff _ ?_
        simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq, true_and, not_or]
        exact ⟨fun h => aW_ne_dW _ _ h, fun h => hi (aW_inj.1 h)⟩
    have hcs := MemTower.isSx_check_parity hs
    have hca : checkMatrix *ᵥ wordW q 1 y = 0 := by
      have := hcs.1
      rwa [Matrix.mulVec_add, hc, add_zero] at this
    have hda : decodeBit (wordW q 1 y) = l := by
      rw [decodeBit, ite_eq_left hca, add_zero]
      rw [decodeBit, ite_eq_left hc, add_zero] at hd
      have := hcs.2
      simp only [parity, Pi.add_apply, Finset.sum_add_distrib] at this hd ⊢
      exact f2_add_eq_of_eq _ _ _ this hd
    rw [hanc]
    exact decodeBit_update hca hda i₀ _


/-- The `CNOT` of the column `i` from the data qubit to the ancilla qubit of the block `q`. -/
noncomputable def cnM [Fintype W] (q : W) (i : Fin 7) : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ :=
  DepthOne.permM (cnotMap (q, dW i) (q, aW i))

/-- The first `n` columns of the transversal `CNOT`, on configurations. -/
def cnN (q : W) (n : ℕ) (x : W × ECQ2 → F2) : W × ECQ2 → F2 :=
  setW q 1 (fun i => x (q, bW 1 i) + if i.val < n then x (q, bW 0 i) else 0) x

/-- One more column of the transversal `CNOT`. -/
theorem cnotMap_cnN (q : W) {n : ℕ} (hn : n < 7) (x : W × ECQ2 → F2) :
    cnotMap (q, dW ⟨n, hn⟩) (q, aW ⟨n, hn⟩) (cnN q n x) = cnN q (n + 1) x := by
  have hd : ∀ i m, cnN q m x (q, bW 0 i) = x (q, bW 0 i) := fun i m =>
    setW_bW_ne (by decide) _ x i
  funext w
  simp only [cnotMap, aW_eq_bW, dW_eq_bW]
  by_cases hw : ∃ i, w = (q, bW 1 i)
  · obtain ⟨i, rfl⟩ := hw
    by_cases hi : i = ⟨n, hn⟩
    · subst hi
      rw [Function.update_self, hd, cnN, cnN, setW_bW, setW_bW]
      simp
    · rw [Function.update_of_ne (fun h => hi (bW_inj.1 (Prod.mk.inj h).2).2), cnN, cnN,
        setW_bW, setW_bW]
      have : i.val < n ↔ i.val < n + 1 := by
        constructor
        · omega
        · intro h
          have : i.val ≠ n := fun h' => hi (Fin.ext h')
          omega
      simp only [this]
  · push Not at hw
    rw [Function.update_of_ne (hw _), cnN, cnN, setW_of_ne hw, setW_of_ne hw]

/-- No column of the transversal `CNOT` is the identity. -/
theorem cnN_zero (q : W) : cnN q 0 = id := by
  funext x
  simp only [cnN, Nat.not_lt_zero, ↓reduceIte, add_zero, id]
  exact setW_wordW q 1 x

/-- All seven columns form the transversal `CNOT`. -/
theorem cnN_seven (q : W) : cnN q 7 = cnAll q := by
  funext x
  simp only [cnN, Fin.is_lt, ↓reduceIte, cnAll]
  rfl

/-- The product of the first `n` columns of the transversal `CNOT`. -/
theorem prodUpTo_cnM [Fintype W] (q : W) : ∀ n ≤ 7,
    prodUpTo (fun t => if h : t < 7 then cnM q ⟨t, h⟩ else 1) n = DepthOne.permM (cnN q n)
  | 0, _ => by rw [prodUpTo_zero, cnN_zero, DepthOne.permM_id]
  | n + 1, hn => by
    rw [prodUpTo_succ, prodUpTo_cnM q n (by omega)]
    simp only [show n < 7 by omega, ↓reduceDIte]
    rw [cnM, permM_mul]
    congr 1
    funext x
    exact cnotMap_cnN q _ x

/-- The `CNOT` of a column acts on the data and ancilla qubits of that column. -/
theorem isSupportedOn_cnM [Fintype W] (q : W) (i : Fin 7) :
    Matrix.IsSupportedOn (X := fun _ : W × ECQ2 => F2) (cnM q i) {(q, dW i), (q, aW i)} := by
  unfold cnM
  exact isSupportedOn_cnotMap (by simp) (by simp)

/-- The `CNOT` of a column is an involution. -/
theorem cnM_mul_self [Fintype W] (q : W) (i : Fin 7) : cnM q i * cnM q i = 1 := by
  rw [cnM, permM_mul, (cnotMap_involutive (fun h => dW_ne_aW i i (Prod.mk.inj h).2)).comp_self,
    DepthOne.permM_id]

/-- **A factor commuting with all others moves to the front of an ordered product.** -/
theorem prodUpTo_eq_mul_update {X : Type} [Fintype X] [DecidableEq X]
    {Y : ℕ → Matrix X X ℂ} {k : ℕ} : ∀ {n : ℕ}, k < n → (∀ t < n, Commute (Y k) (Y t)) →
      prodUpTo Y n = Y k * prodUpTo (Function.update Y k 1) n
  | 0, hk, _ => absurd hk (Nat.not_lt_zero _)
  | n + 1, hk, hc => by
    rw [prodUpTo_succ, prodUpTo_succ]
    by_cases hkn : k = n
    · subst hkn
      rw [Function.update_self, Matrix.one_mul]
      congr 1
      exact prodUpTo_congr fun t ht => (Function.update_of_ne (Nat.ne_of_lt ht) _ _).symm
    · rw [prodUpTo_eq_mul_update (by omega) fun t ht => hc t (by omega),
        Function.update_of_ne (Ne.symm hkn), ← Matrix.mul_assoc, ← Matrix.mul_assoc,
        (hc n (by omega)).symm.eq]


/-- Different columns of the transversal `CNOT` act on disjoint wires. -/
theorem disjoint_cnSupp (q : W) {i t : Fin 7} (h : i ≠ t) :
    Disjoint ({(q, dW i), (q, aW i)} : Finset (W × ECQ2)) {(q, dW t), (q, aW t)} := by
  rw [Finset.disjoint_left]
  intro a ha hb
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
  rcases ha with rfl | rfl <;> rcases hb with h' | h' <;>
    simp_all [dW_inj, aW_inj, dW_ne_aW, aW_ne_dW]

/-- Operators on different columns of the transversal `CNOT` commute. -/
theorem commute_of_cnSupp [Fintype W] {q : W} {i t : Fin 7} (h : i ≠ t)
    {A B : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ}
    (hA : Matrix.IsSupportedOn (X := fun _ : W × ECQ2 => F2) A {(q, dW i), (q, aW i)})
    (hB : Matrix.IsSupportedOn (X := fun _ : W × ECQ2 => F2) B {(q, dW t), (q, aW t)}) :
    Commute A B :=
  ManyBody.commute_of_mem_supportedOperators_of_disjoint (X := fun _ : W × ECQ2 => F2)
    (ManyBody.mem_supportedOperators_iff.2 hA) (ManyBody.mem_supportedOperators_iff.2 hB)
    (disjoint_cnSupp q h)

/-- **The transversal `CNOT` without fault** is the permutation `cnAll` of configurations. -/
theorem prodUpTo_cn_ideal [Fintype W] {q : W} {Y : ℕ → Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ}
    (hY : ∀ t (ht : t < 7), Y t = cnM q ⟨t, ht⟩) :
    prodUpTo Y 7 = DepthOne.permM (cnAll q) := by
  rw [prodUpTo_congr (Y' := fun t => if h : t < 7 then cnM q ⟨t, h⟩ else 1) fun t ht => by
    simp only [ht, ↓reduceDIte]
    exact hY t ht, prodUpTo_cnM q 7 le_rfl, cnN_seven]

/-- **The transversal `CNOT` with one faulty column `i₀`**: the faulty operator, the inverse of
the `CNOT` of its column, and the transversal `CNOT`. -/
theorem prodUpTo_cn_fault [Fintype W] {q : W} {Y : ℕ → Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ}
    {i₀ : Fin 7} (hY : ∀ t (ht : t < 7), t ≠ i₀.val → Y t = cnM q ⟨t, ht⟩)
    (hF : Matrix.IsSupportedOn (X := fun _ : W × ECQ2 => F2) (Y i₀) {(q, dW i₀), (q, aW i₀)}) :
    prodUpTo Y 7 = Y i₀ * cnM q i₀ * DepthOne.permM (cnAll q) := by
  set Y' : ℕ → Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ :=
    fun t => if h : t < 7 then cnM q ⟨t, h⟩ else 1 with hY'
  have hY'i : Y' i₀ = cnM q i₀ := by simp [hY']
  have hsupp : ∀ t (ht : t < 7), Matrix.IsSupportedOn (X := fun _ : W × ECQ2 => F2)
      (Y' t) {(q, dW ⟨t, ht⟩), (q, aW ⟨t, ht⟩)} := fun t ht => by
    simp only [hY', ht, ↓reduceDIte]
    exact isSupportedOn_cnM q _
  have hc : prodUpTo (Function.update Y i₀ 1) 7 = prodUpTo (Function.update Y' i₀ 1) 7 := by
    refine prodUpTo_congr fun t ht => ?_
    by_cases hti : t = i₀.val
    · subst hti
      rw [Function.update_self, Function.update_self]
    · rw [Function.update_of_ne hti, Function.update_of_ne hti, hY t ht hti]
      simp only [hY', ht, ↓reduceDIte]
  have h1 : prodUpTo Y 7 = Y i₀ * prodUpTo (Function.update Y' i₀ 1) 7 := by
    rw [prodUpTo_eq_mul_update i₀.isLt fun t ht => ?_, hc]
    by_cases hti : t = i₀.val
    · subst hti
      exact Commute.refl _
    · rw [hY t ht hti]
      exact commute_of_cnSupp (fun h => hti (congrArg Fin.val h).symm) hF (isSupportedOn_cnM q _)
  have h2 : prodUpTo Y' 7 = Y' i₀ * prodUpTo (Function.update Y' i₀ 1) 7 := by
    refine prodUpTo_eq_mul_update i₀.isLt fun t ht => ?_
    by_cases hti : t = i₀.val
    · subst hti
      exact Commute.refl _
    · exact commute_of_cnSupp (fun h => hti (congrArg Fin.val h).symm) (hsupp i₀ i₀.isLt)
        (hsupp t ht)
  have h3 : prodUpTo Y' 7 = DepthOne.permM (cnAll q) := by
    rw [prodUpTo_cnM q 7 le_rfl, cnN_seven]
  rw [h1, Matrix.mul_assoc, ← h3, h2, hY'i, ← Matrix.mul_assoc (cnM q i₀), cnM_mul_self,
    Matrix.one_mul]

end CnStage

end Steane2

section VStage

variable {W : Type}

/-- The wires of the verified preparation placed on the first ancilla block of the block `q`. -/
def ιq (q : W) (a : ECQ) : W × ECQ2 := (q, ιV 0 a)

/-- The placement of the ancilla wires in the block `q` is injective. -/
theorem ιq_injective (q : W) : Function.Injective (ιq q) := fun _ _ h =>
  ιV_injective 0 (Prod.ext_iff.1 h).2

/-- The kept block of the placed verified preparation is the first ancilla block. -/
theorem ιq_inl_zero (q : W) (i : Fin 7) : ιq q (Sum.inl (0, i)) = (q, bW 1 i) := rfl

/-- The placed verified preparation does not touch the data wires. -/
theorem ιq_ne_dW (q w : W) (a : ECQ) (i : Fin 7) : ιq q a ≠ (w, bW 0 i) := by
  intro h
  have h2 := (Prod.ext_iff.1 h).2
  rcases a with ⟨c, j⟩ | r
  · by_cases hc : c = 0
    · subst hc
      simp [ιq, ιV, bW] at h2
    · simp [ιq, ιV, hc, bW] at h2
  · simp [ιq, ιV, bW] at h2

/-- The placed verified preparation acts on the block `q` only. -/
theorem ιq_fst (q : W) (a : ECQ) : (ιq q a).1 = q := rfl

variable [DecidableEq W]

/-- Changing the first ancilla block of `q` does not change the wires off the placed verified
preparation. -/
theorem offImg_setW_iff (q : W) (a : Fin 7 → F2) (x τ : W × ECQ2 → F2) :
    OffImg (ιq q) (setW q 1 a x) τ ↔ OffImg (ιq q) x τ := by
  unfold OffImg
  refine forall_congr' fun b => imp_congr_right fun hb => ?_
  rw [setW_of_ne fun i hi => hb (Sum.inl (0, i)) (by rw [hi]; rfl)]

/-- The placed verified preparation reads a configuration with the first ancilla block `a` of
`q` as the kept block `a`. -/
theorem setW_comp_ιq (q : W) (a : Fin 7 → F2) (x : W × ECQ2 → F2) :
    setW q 1 a x ∘ ιq q = Sum.elim (gl a (fun i => x (ιq q (Sum.inl (1, i))))
      (fun i => x (ιq q (Sum.inl (2, i))))) fun r => x (ιq q (Sum.inr r)) := by
  funext w
  rcases w with ⟨c, i⟩ | r
  · fin_cases c
    · exact setW_bW q 1 a x i
    · exact setW_of_ne (fun j hj => by simp [ιq, ιV, bW] at hj) a x
    · exact setW_of_ne (fun j hj => by simp [ιq, ιV, bW] at hj) a x
  · exact setW_of_ne (fun j hj => by simp [ιq, ιV, bW] at hj) a x

variable [Fintype W]

/-- **A placed operator of the verified preparation whose slices have their columns in `P`
leaves the first ancilla block of `q` in `P`**, whatever the input. -/
theorem liftI_mulVec_mem_cylW {q : W} {P : Submodule ℂ ((Fin 7 → F2) → ℂ)}
    {M : Matrix Reg Reg ℂ} (hM : M ∈ slSub P) (v : (W × ECQ2 → F2) → ℂ) :
    liftI (ιq q) M *ᵥ v ∈ cylW q 1 P := by
  intro x
  have hcol : ∀ τ, (fun a => liftI (ιq q) M (setW q 1 a x) τ) ∈ P := by
    intro τ
    by_cases h : OffImg (ιq q) x τ
    · have e : (fun a => liftI (ιq q) M (setW q 1 a x) τ) = fun a =>
          vsl (fun i => x (ιq q (Sum.inl (1, i)))) (fun i => x (ιq q (Sum.inl (2, i))))
            (b1 ((τ ∘ ιq q) ∘ Sum.inl)) (b2 ((τ ∘ ιq q) ∘ Sum.inl))
            (rslR (fun r => x (ιq q (Sum.inr r))) ((τ ∘ ιq q) ∘ Sum.inr) M) a
            (b0 ((τ ∘ ιq q) ∘ Sum.inl)) := by
        funext a
        rw [liftI, of_apply, ite_eq_left ((offImg_setW_iff q a x τ).2 h), setW_comp_ιq]
        simp only [vsl, rslR, of_apply, gl_b, Sum.elim_comp_inl_inr]
      rw [e]
      exact hM _ _ _ _ _ _ _
    · have e : (fun a => liftI (ιq q) M (setW q 1 a x) τ) = 0 := by
        funext a
        rw [liftI, of_apply, ite_eq_right (mt (offImg_setW_iff q a x τ).1 h)]
        rfl
      rw [e]
      exact P.zero_mem
  have e : (fun a => (liftI (ιq q) M *ᵥ v) (setW q 1 a x)) =
      ∑ τ, v τ • fun a => liftI (ιq q) M (setW q 1 a x) τ := by
    funext a
    simp only [mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  change (fun a => (liftI (ιq q) M *ᵥ v) (setW q 1 a x)) ∈ P
  rw [e]
  exact Submodule.sum_mem _ fun τ _ => P.smul_mem _ (hcol τ)

/-- **An operator acting on the wires `T` keeps the states vanishing outside `C`** when `C` does
not see the wires `T`. -/
theorem mulVec_mem_suppSub_of_supp {α : Type} [Fintype α] [DecidableEq α]
    {M : Matrix (α → F2) (α → F2) ℂ} {T : Finset α} (hM : M.IsSupportedOn T)
    {C : (α → F2) → Prop} (hC : ∀ y y', (∀ w ∉ T, y w = y' w) → C y → C y')
    {v : (α → F2) → ℂ} (hv : v ∈ suppSub C) : M *ᵥ v ∈ suppSub C := by
  intro y' hy'
  obtain ⟨y, hM', hvy⟩ := exists_of_mulVec_ne_zero hy'
  refine hC y y' (fun w hw => ?_) (hv y hvy)
  by_contra hne
  exact hM' (hM.1 y' y ⟨w, hw, Ne.symm hne⟩)

/-- **The operators allowed at the location `l` of the gadget of `k`** for the faulty locations
`F`: a product operator on its wires if `l ∈ F`, its Kraus operators otherwise. -/
noncomputable def aSet (k : WLoc W) (F : Finset ℕ) (l : ℕ) :
    Set (Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ) :=
  if l ∈ F then Set.range fun B : W × ECQ2 → Matrix F2 F2 ℂ =>
    piKron fun w => if w ∈ ((mfGad W).gad k l).supp then B w else 1
  else Set.range ((mfGad W).gad k l).fam.op

omit [Fintype W] [DecidableEq W] in
/-- The gadget of the copy is its verified preparation, its transversal `CNOT` and its
classical part. -/
theorem gadL_copy (q c : W) : gadL (WLoc.copy q c) =
    ((vList.map (WLoc.map ⟨ιV 0, ιV_injective 0⟩)).map
      (WLoc.map (Function.Embedding.sectR q ECQ2)) ++
    (List.finRange 7).map (fun i => WLoc.cnot (q, dW i) (q, aW i))) ++
    (((List.finRange 7).flatMap fun j => (List.finRange 7).flatMap fun i =>
      [WLoc.reset (c, rW 0 i j), WLoc.copy (q, aW i) (c, rW 0 i j)]) ++
    (List.finRange 7).map fun j =>
      (decG (dW j) fun i => rW 0 i j).map (Function.Embedding.sectR c ECQ2)) := by
  change copyG q c = _
  simp only [copyG, List.append_assoc]

omit [Fintype W] [DecidableEq W] in
/-- The locations of the gadget of `k` are those of its list, padded by idle locations. -/
theorem gad_eq_getD (k : WLoc W) (l : ℕ) :
    (mfGad W).gad k l = (gadL k).getD l (WLoc.idle ∅) := rfl

omit [Fintype W] [DecidableEq W] in
/-- **The verified preparation of the copy gadget.** -/
theorem gad_copy_V (q c : W) {l : ℕ} (hl : l < vList.length) :
    (mfGad W).gad (WLoc.copy q c) l =
      ((vList.getD l (WLoc.idle ∅)).map ⟨ιV 0, ιV_injective 0⟩).map
        (Function.Embedding.sectR q ECQ2) := by
  change (gadL (WLoc.copy q c)).getD l (WLoc.idle ∅) = _
  rw [gadL_copy, List.getD_append _ _ _ _ ?_, List.getD_append _ _ _ _ ?_, getD_map_wlocMap,
    getD_map_wlocMap]
  · simpa using hl
  · simp only [List.length_append, List.length_map]
    omega

omit [Fintype W] [DecidableEq W] in
/-- **The transversal `CNOT` of the copy gadget.** -/
theorem gad_copy_C (q c : W) {t : ℕ} (ht : t < 7) :
    (mfGad W).gad (WLoc.copy q c) (vList.length + t) =
      WLoc.cnot (q, dW ⟨t, ht⟩) (q, aW ⟨t, ht⟩) := by
  rw [gad_eq_getD]
  rw [gadL_copy, List.getD_append _ _ _ _ (by simp; omega),
    List.getD_append_right _ _ _ _ (by simp), List.getD_eq_getElem _ _ (by simp; omega)]
  simp

/-- The classical part of the copy gadget. -/
noncomputable def clL (q c : W) : List (WLoc (W × ECQ2)) :=
  ((List.finRange 7).flatMap fun j => (List.finRange 7).flatMap fun i =>
      [WLoc.reset (c, rW 0 i j), WLoc.copy (q, aW i) (c, rW 0 i j)]) ++
    (List.finRange 7).map fun j =>
      (decG (dW j) fun i => rW 0 i j).map (Function.Embedding.sectR c ECQ2)

omit [Fintype W] [DecidableEq W] in
/-- **The classical part of the copy gadget.** -/
theorem gad_copy_T (q c : W) (t : ℕ) :
    (mfGad W).gad (WLoc.copy q c) (vList.length + 7 + t) = (clL q c).getD t (WLoc.idle ∅) := by
  rw [gad_eq_getD, gadL_copy, List.getD_append_right _ _ _ _ ?_]
  · simp only [List.length_append, List.length_map, List.length_finRange,
      Nat.add_sub_cancel_left]
    rfl
  · simp only [List.length_append, List.length_map, List.length_finRange]
    omega

/-- **An allowed operator of the verified preparation of the copy gadget** is a placed allowed
operator of the verified preparation. -/
theorem exists_liftI_of_mem_aSet {q c : W} {F : Finset ℕ} {l : ℕ} (hl : l < vList.length)
    {M : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ} (hM : M ∈ aSet (WLoc.copy q c) F l) :
    ∃ M' ∈ vpSet F l, M = liftI (ιq q) M' := by
  by_cases hF : l ∈ F
  · rw [aSet, ite_eq_left hF, gad_copy_V q c hl, WLoc.supp_map, WLoc.supp_map,
      Finset.map_map] at hM
    obtain ⟨B, rfl⟩ := hM
    refine ⟨_, ?_, liftI_piKron_ite (ιq_injective q) _ B⟩
    rw [vpSet, ite_eq_left hF]
    exact ⟨fun a => B (ιq q a), rfl⟩
  · rw [aSet, ite_eq_right hF, gad_copy_V q c hl] at hM
    obtain ⟨b, rfl⟩ := hM
    obtain ⟨a, ha⟩ := WLoc.exists_liftI_op (Function.Embedding.sectR q ECQ2) _ b
    obtain ⟨a', ha'⟩ := WLoc.exists_liftI_op ⟨ιV 0, ιV_injective 0⟩ _ a
    refine ⟨(vList.getD l (WLoc.idle ∅)).fam.op a', ?_, ?_⟩
    · rw [vpSet, ite_eq_right hF]
      exact ⟨a', rfl⟩
    · rw [← ha, ← ha', MemEC.liftI_liftI (Function.Embedding.sectR q ECQ2).injective]
      rfl

/-- **The verified preparation of the copy gadget**, for every product of allowed operators:
it acts on the first ancilla block of `q` and the verification wires of `q`, and leaves the
first ancilla block within one error of `|0̄⟩`, and in `|0̄⟩` without fault. -/
theorem vstage {q c : W} {F : Finset ℕ} (hF : F.card ≤ 1)
    {Y : ℕ → Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ}
    (hY : ∀ l < vList.length, Y l ∈ aSet (WLoc.copy q c) F l) :
    (prodUpTo Y vList.length).IsSupportedOn (univ.map ⟨ιq q, ιq_injective q⟩) ∧
      (∀ v, prodUpTo Y vList.length *ᵥ v ∈ cylW q 1 sxV1) ∧
      ((∀ l < vList.length, l ∉ F) →
        ∀ v, prodUpTo Y vList.length *ᵥ v ∈ cylW q 1 (Submodule.span ℂ {sxInd})) := by
  set F' := F.filter (· < vList.length)
  have hF' : F'.card ≤ 1 := (Finset.card_filter_le _ _).trans hF
  have h : ∀ l, l < vList.length → ∃ M' ∈ vpSet F' l, Y l = liftI (ιq q) M' := by
    intro l hl
    have e : vpSet F' l = vpSet F l := by simp [vpSet, F', hl]
    rw [e]
    exact exists_liftI_of_mem_aSet hl (hY l hl)
  choose! Z hZ hYZ using h
  have hP : prodUpTo Y vList.length = liftI (ιq q) (prodUpTo Z vList.length) := by
    rw [prodUpTo_congr hYZ, MemEC.prodUpTo_liftI' (ιq_injective q)]
  have hmem := vList_mem_slSub hF' (Submodule.subset_span ⟨Z, hZ, rfl⟩)
  refine ⟨?_, fun v => ?_, fun h0 v => ?_⟩
  · rw [hP]
    exact isSupportedOn_liftI (ιq_injective q) (Matrix.isSupportedOn_univ _)
  · rw [hP]
    exact liftI_mulVec_mem_cylW hmem.1 v
  · rw [hP]
    refine liftI_mulVec_mem_cylW (hmem.2 ?_) v
    exact Finset.filter_eq_empty_iff.2 fun l hl hlt => h0 l hlt hl

end VStage

section T2

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **A transition of the classical copy** of the bit `a` onto the bit `b`. -/
theorem eq_update_of_copy {a b : W} {x : (WLoc.copy a b).fam.idx} {y y' : W → F2}
    (h : (WLoc.copy a b).fam.op x y' y ≠ 0) : y' = Function.update y b (y b + y a) :=
  eq_of_permM_ne_zero (labFam_op_ne_zero h).2

/-- **A transition of a placed location** is a transition of the location on the placed wires,
the other wires unchanged. -/
theorem of_map_op_ne_zero {V : Type} [Fintype V] [DecidableEq V] (ι : V ↪ W) (k : WLoc V)
    {b : (k.map ι).fam.idx} {y y' : W → F2} (h : (k.map ι).fam.op b y' y ≠ 0) :
    OffImg ι y' y ∧ ∃ a, k.fam.op a (y' ∘ ι) (y ∘ ι) ≠ 0 := by
  obtain ⟨a, ha⟩ := WLoc.exists_liftI_op ι k b
  rw [← ha] at h
  simp only [liftI, Matrix.of_apply] at h
  split_ifs at h with hO
  · exact ⟨hO, a, h⟩
  · exact absurd rfl h

/-- **A transition of the Hamming decoding** of the record `T` added to the bit `d`. -/
theorem eq_update_of_decG {d : W} {T : Fin 7 → W} (hT : ∀ i, T i ≠ d)
    {x : (decG d T).fam.idx} {y y' : W → F2} (h : (decG d T).fam.op x y' y ≠ 0) :
    y' = Function.update y d (y d + decodeBit fun i => y (T i)) := by
  rw [eq_bgMap_of_bgate h, bgMap_addAt (by simp)]
  simp [Function.update_of_ne (hT _), labOf]

/-- The record `j` of the block `c`. -/
def recW (c : W) (j : Fin 7) (y : W × ECQ2 → F2) : Fin 7 → F2 := fun i => y (c, rW 0 i j)

/-- The Hamming decoding of the record `j` of the block `c`, added to its data bit `j`. -/
noncomputable def dgL (c : W) (j : Fin 7) : WLoc (W × ECQ2) :=
  (decG (dW j) fun i => rW 0 i j).map (Function.Embedding.sectR c ECQ2)

/-- An ancilla qubit is never a record bit. -/
theorem aW_ne_rW (i i' j : Fin 7) (κ : Fin 2) : aW i ≠ rW κ i' j := by simp [aW, rW]

/-- **A transition of the decoding of the record `j`** adds its decoded bit to the data bit
`j`. -/
theorem eq_update_of_dgL {c : W} {j : Fin 7} {x : (dgL c j).fam.idx} {y y' : W × ECQ2 → F2}
    (h : (dgL c j).fam.op x y' y ≠ 0) :
    y' = Function.update y (c, dW j) (y (c, dW j) + decodeBit (recW c j y)) := by
  obtain ⟨hO, a, ha⟩ := of_map_op_ne_zero _ _ h
  have e := eq_update_of_decG (fun i => rW_ne_dW 0 i j j) ha
  funext w
  obtain ⟨w1, w2⟩ := w
  by_cases hw : w1 = c
  · subst hw
    have h2 := congrFun e w2
    simp only [Function.comp_apply, Function.Embedding.sectR_apply] at h2
    rw [h2]
    by_cases hw2 : w2 = dW j
    · subst hw2
      simp only [Function.update_self]
      rfl
    · rw [Function.update_of_ne hw2, Function.update_of_ne (by simp [hw2])]
      rfl
  · rw [hO (w1, w2) fun a h' => hw (congrArg Prod.fst h').symm,
      Function.update_of_ne (fun h' => hw (congrArg Prod.fst h'))]

omit [Fintype W] in
/-- The decoding of the record `j` of `c` acts only on the data bit `j` and the record `j`. -/
theorem supp_dgL (c : W) (j : Fin 7) {w : W × ECQ2} (hw : w ∈ (dgL c j).supp) :
    w = (c, dW j) ∨ ∃ i, w = (c, rW 0 i j) := by
  rw [dgL, WLoc.supp_map] at hw
  obtain ⟨x, hx, rfl⟩ := Finset.mem_map.1 hw
  simp only [decG, WLoc.supp, Finset.mem_insert, Finset.mem_image, Finset.mem_univ,
    true_and] at hx
  rcases hx with rfl | ⟨i, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨i, rfl⟩

/-- The reset of the bit `i` of the record `j` of `c` and the copy of the ancilla bit `i` of
`q` onto it. -/
def pairL (q c : W) (i j : Fin 7) : List (WLoc (W × ECQ2)) :=
  [WLoc.reset (c, rW 0 i j), WLoc.copy (q, aW i) (c, rW 0 i j)]

/-- The record `j` of `c`: the copies of the ancilla of `q`. -/
def recL (q c : W) (j : Fin 7) : List (WLoc (W × ECQ2)) :=
  (List.finRange 7).flatMap fun i => pairL q c i j

/-- **A run without fault of a pair** copies the ancilla bit `i` into the record bit. -/
theorem sem_pairL_zero {q c : W} {i j : Fin 7} {y y' : W × ECQ2 → F2}
    (h : Sem (pairL q c i j) 0 y y') : y' = Function.update y (c, rW 0 i j) (y (q, aW i)) := by
  rw [pairL, sem_cons_zero] at h
  obtain ⟨z, ⟨a, ha⟩, h⟩ := h
  rw [sem_cons_zero] at h
  obtain ⟨z', ⟨b, hb⟩, h⟩ := h
  have h' : y' = z' := h
  have hne : (q, aW i) ≠ (c, rW 0 i j) := fun e => aW_ne_rW i i j 0 (congrArg Prod.snd e)
  rw [h', eq_update_of_copy hb, eq_update_of_reset ha, Function.update_self,
    Function.update_of_ne hne, zero_add, Function.update_idem]

/-- A run of a pair changes only the ancilla bit `i` and the record bit. -/
theorem sem_pairL_frame {q c : W} {i j : Fin 7} {b : ℕ} {y y' : W × ECQ2 → F2}
    (h : Sem (pairL q c i j) b y y') {w : W × ECQ2} (hw1 : w ≠ (q, aW i))
    (hw2 : w ≠ (c, rW 0 i j)) : y' w = y w :=
  sem_frame h w fun k hk => by
    simp only [pairL, List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with rfl | rfl <;> simp [WLoc.supp, hw1, hw2]

/-- A run of a record changes only the ancilla bits and the record. -/
theorem sem_recL_frame {q c : W} {j : Fin 7} {b : ℕ} {y y' : W × ECQ2 → F2}
    (h : Sem (recL q c j) b y y') {w : W × ECQ2} (hw1 : ∀ i, w ≠ (q, aW i))
    (hw2 : ∀ i, w ≠ (c, rW 0 i j)) : y' w = y w :=
  sem_frame h w fun k hk => by
    simp only [recL, pairL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hk
    obtain ⟨i, rfl | rfl⟩ := hk <;> simp [WLoc.supp, hw1, hw2]

/-- The invariant of a run without fault of a record: the ancilla is `A` and the first `n`
record bits are copied. -/
def recI (q c : W) (j : Fin 7) (A : Fin 7 → F2) (n : ℕ) (y : W × ECQ2 → F2) : Prop :=
  wordW q 1 y = A ∧ ∀ i : Fin 7, i.val < n → y (c, rW 0 i j) = A i

/-- The invariant of a run with one fault of a record: the ancilla and the first `n` record
bits agree with `A` outside the bit `i₀`. -/
def recJ (q c : W) (j : Fin 7) (A : Fin 7 → F2) (n : ℕ) (y : W × ECQ2 → F2) : Prop :=
  ∃ i₀ : Fin 7, (∀ i, i ≠ i₀ → wordW q 1 y i = A i) ∧
    ∀ i : Fin 7, i.val < n → i ≠ i₀ → y (c, rW 0 i j) = A i

/-- Record bits of one kind are equal exactly when their indices are. -/
theorem rW_inj' {i i' j j' : Fin 7} {κ : Fin 2} : rW κ i j = rW κ i' j' ↔ i = i' ∧ j = j' := by
  simp [rW]

/-- A run without fault of the pair `i` keeps the invariant without fault one bit further. -/
theorem hoare_pair0 (q c : W) (j : Fin 7) (A : Fin 7 → F2) (i : Fin 7) :
    Hoare (recI q c j A i) (pairL q c i j) 0 (recI q c j A (i + 1)) := by
  rintro y y' ⟨hA, hr⟩ hs
  rw [sem_pairL_zero hs]
  refine ⟨?_, fun i' hi' => ?_⟩
  · funext i'
    simp only [wordW]
    rw [Function.update_of_ne (fun e => aW_ne_rW i' i j 0 (congrArg Prod.snd e))]
    exact congrFun hA i'
  · by_cases hii : i' = i
    · subst hii
      rw [Function.update_self]
      exact congrFun hA i'
    · rw [Function.update_of_ne (fun e => hii (rW_inj'.1 (congrArg Prod.snd e)).1)]
      exact hr i' (by have := Fin.val_ne_of_ne hii; omega)

/-- A run without fault of the pair `i` keeps the invariant with one fault one bit further. -/
theorem hoare_pairJ0 (q c : W) (j : Fin 7) (A : Fin 7 → F2) (i : Fin 7) :
    Hoare (recJ q c j A i) (pairL q c i j) 0 (recJ q c j A (i + 1)) := by
  rintro y y' ⟨i₀, hA, hr⟩ hs
  rw [sem_pairL_zero hs]
  refine ⟨i₀, fun i' hi' => ?_, fun i' hi' hi₀ => ?_⟩
  · simp only [wordW]
    rw [Function.update_of_ne (fun e => aW_ne_rW i' i j 0 (congrArg Prod.snd e))]
    exact hA i' hi'
  · by_cases hii : i' = i
    · subst hii
      rw [Function.update_self]
      exact hA i' hi₀
    · rw [Function.update_of_ne (fun e => hii (rW_inj'.1 (congrArg Prod.snd e)).1)]
      exact hr i' (by have := Fin.val_ne_of_ne hii; omega) hi₀

/-- A run with one fault of the pair `i` passes from the invariant without fault to the
invariant with one fault, one bit further. -/
theorem hoare_pair1 (q c : W) (j : Fin 7) (A : Fin 7 → F2) (i : Fin 7) :
    Hoare (recI q c j A i) (pairL q c i j) 1 (recJ q c j A (i + 1)) := by
  rintro y y' ⟨hA, hr⟩ hs
  refine ⟨i, fun i' hi' => ?_, fun i' hi' hii => ?_⟩
  · simp only [wordW]
    rw [sem_pairL_frame hs (fun e => hi' (aW_inj.1 (congrArg Prod.snd e)))
      (fun e => aW_ne_rW i' i j 0 (congrArg Prod.snd e))]
    exact congrFun hA i'
  · rw [sem_pairL_frame hs (fun e => aW_ne_rW i i' j 0 (congrArg Prod.snd e).symm)
      (fun e => hii (rW_inj'.1 (congrArg Prod.snd e)).1)]
    exact hr i' (by have := Fin.val_ne_of_ne hii; omega)

/-- **A run without fault of the record `j`** copies the ancilla into the record. -/
theorem sem_recL_zero {q c : W} {j : Fin 7} {y y' : W × ECQ2 → F2}
    (h : Sem (recL q c j) 0 y y') : wordW q 1 y' = wordW q 1 y ∧ recW c j y' = wordW q 1 y := by
  have hH := hoare_flatMap0 (I := recI q c j (wordW q 1 y)) (fun i => pairL q c i j)
    (hoare_pair0 q c j _)
  obtain ⟨h1, h2⟩ := hH y y' ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩ h
  exact ⟨h1, funext fun i => h2 i i.isLt⟩

/-- **A run with one fault of the record `j`**: the ancilla and the record agree with the
ancilla outside one bit. -/
theorem sem_recL_one {q c : W} {j : Fin 7} {y y' : W × ECQ2 → F2}
    (h : Sem (recL q c j) 1 y y') : ∃ i₀ : Fin 7, (∀ i, i ≠ i₀ → wordW q 1 y' i = wordW q 1 y i) ∧
      ∀ i, i ≠ i₀ → recW c j y' i = wordW q 1 y i := by
  have hH := hoare_flatMap1 (C := recI q c j (wordW q 1 y)) (D := recJ q c j (wordW q 1 y))
    (fun y₀ hy => ⟨0, fun i _ => congrFun hy.1 i, fun i hi => absurd hi (Nat.not_lt_zero _)⟩)
    (fun i => pairL q c i j) (hoare_pair0 q c j _) (hoare_pairJ0 q c j _) (hoare_pair1 q c j _)
  obtain ⟨i₀, h1, h2⟩ := hH y y' ⟨rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩ h
  exact ⟨i₀, h1, fun i hi => h2 i i.isLt hi⟩

/-- The records of `c`: the copies of the ancilla of `q` into the seven records. -/
def rlL (q c : W) : List (WLoc (W × ECQ2)) := (List.finRange 7).flatMap fun j => recL q c j

/-- The decodings of the seven records of `c`. -/
noncomputable def dlL (c : W) : List (WLoc (W × ECQ2)) := (List.finRange 7).map (dgL c)

/-- A run of the records changes only the ancilla bits and the record bits. -/
theorem sem_rlL_frame {q c : W} {b : ℕ} {y y' : W × ECQ2 → F2}
    (h : Sem (rlL q c) b y y') {w : W × ECQ2} (hw1 : ∀ i, w ≠ (q, aW i))
    (hw2 : ∀ i j, w ≠ (c, rW 0 i j)) : y' w = y w :=
  sem_frame h w fun k hk => by
    simp only [rlL, recL, pairL, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hk
    obtain ⟨j, i, rfl | rfl⟩ := hk <;> simp [WLoc.supp, hw1, hw2]

/-- A run of the record `j` leaves the other records unchanged. -/
theorem recW_of_sem_recL {q c : W} {j j' : Fin 7} (hj : j' ≠ j) {b : ℕ} {y y' : W × ECQ2 → F2}
    (h : Sem (recL q c j) b y y') : recW c j' y' = recW c j' y :=
  funext fun i => sem_recL_frame h (fun i' e => aW_ne_rW i' i j' 0 (congrArg Prod.snd e).symm)
    fun _ e => hj (rW_inj'.1 (congrArg Prod.snd e)).2

/-- The invariant of a run without fault of the records: the ancilla is `A` and the first `n`
records are copies of it. -/
def rlI (q c : W) (A : Fin 7 → F2) (n : ℕ) (y : W × ECQ2 → F2) : Prop :=
  wordW q 1 y = A ∧ ∀ j : Fin 7, j.val < n → recW c j y = A

/-- The invariant of a run with one fault of the records: the ancilla and the first `n`
records agree with `A` outside the bit `i₀`. -/
def rlJ (q c : W) (A : Fin 7 → F2) (n : ℕ) (y : W × ECQ2 → F2) : Prop :=
  ∃ i₀ : Fin 7, (∀ i, i ≠ i₀ → wordW q 1 y i = A i) ∧
    ∀ j : Fin 7, j.val < n → ∀ i, i ≠ i₀ → recW c j y i = A i

/-- A run without fault of the record `j` keeps the invariant without fault one record
further. -/
theorem hoare_rec0 (q c : W) (A : Fin 7 → F2) (j : Fin 7) :
    Hoare (rlI q c A j) (recL q c j) 0 (rlI q c A (j + 1)) := by
  rintro y y' ⟨hA, hr⟩ hs
  obtain ⟨h1, h2⟩ := sem_recL_zero hs
  refine ⟨h1.trans hA, fun j' hj' => ?_⟩
  by_cases hjj : j' = j
  · subst hjj
    exact h2.trans hA
  · rw [recW_of_sem_recL hjj hs]
    exact hr j' (by have := Fin.val_ne_of_ne hjj; omega)

/-- A run without fault of the record `j` keeps the invariant with one fault one record
further. -/
theorem hoare_recJ0 (q c : W) (A : Fin 7 → F2) (j : Fin 7) :
    Hoare (rlJ q c A j) (recL q c j) 0 (rlJ q c A (j + 1)) := by
  rintro y y' ⟨i₀, hA, hr⟩ hs
  obtain ⟨h1, h2⟩ := sem_recL_zero hs
  refine ⟨i₀, fun i hi => h1 ▸ hA i hi, fun j' hj' i hi => ?_⟩
  by_cases hjj : j' = j
  · subst hjj
    rw [h2]
    exact hA i hi
  · rw [recW_of_sem_recL hjj hs]
    exact hr j' (by have := Fin.val_ne_of_ne hjj; omega) i hi

/-- A run with one fault of the record `j` passes from the invariant without fault to the
invariant with one fault, one record further. -/
theorem hoare_rec1 (q c : W) (A : Fin 7 → F2) (j : Fin 7) :
    Hoare (rlI q c A j) (recL q c j) 1 (rlJ q c A (j + 1)) := by
  rintro y y' ⟨hA, hr⟩ hs
  obtain ⟨i₀, h1, h2⟩ := sem_recL_one hs
  refine ⟨i₀, fun i hi => (h1 i hi).trans (congrFun hA i), fun j' hj' i hi => ?_⟩
  by_cases hjj : j' = j
  · subst hjj
    exact (h2 i hi).trans (congrFun hA i)
  · rw [recW_of_sem_recL hjj hs]
    exact congrFun (hr j' (by have := Fin.val_ne_of_ne hjj; omega)) i

/-- **A run without fault of the records** copies the ancilla into every record. -/
theorem sem_rlL_zero {q c : W} {y y' : W × ECQ2 → F2} (h : Sem (rlL q c) 0 y y') :
    ∀ j, recW c j y' = wordW q 1 y := by
  have hH := hoare_flatMap0 (I := rlI q c (wordW q 1 y)) (fun j => recL q c j)
    (hoare_rec0 q c _)
  obtain ⟨-, h2⟩ := hH y y' ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ h
  exact fun j => h2 j j.isLt

/-- **A run with one fault of the records**: every record agrees with the ancilla outside one
common bit. -/
theorem sem_rlL_one {q c : W} {y y' : W × ECQ2 → F2} (h : Sem (rlL q c) 1 y y') :
    ∃ i₀ : Fin 7, ∀ j i, i ≠ i₀ → recW c j y' i = wordW q 1 y i := by
  have hH := hoare_flatMap1 (C := rlI q c (wordW q 1 y)) (D := rlJ q c (wordW q 1 y))
    (fun y₀ hy => ⟨0, fun i _ => congrFun hy.1 i, fun j hj => absurd hj (Nat.not_lt_zero _)⟩)
    (fun j => recL q c j) (hoare_rec0 q c _) (hoare_recJ0 q c _) (hoare_rec1 q c _)
  obtain ⟨i₀, -, h2⟩ := hH y y' ⟨rfl, fun j hj => absurd hj (Nat.not_lt_zero _)⟩ h
  exact ⟨i₀, fun j => h2 j j.isLt⟩

/-- A run without fault of the decoding of the record `j`. -/
theorem sem_dgL_zero {c : W} {j : Fin 7} {y y' : W × ECQ2 → F2} (h : Sem [dgL c j] 0 y y') :
    y' = Function.update y (c, dW j) (y (c, dW j) + decodeBit (recW c j y)) := by
  rw [sem_cons_zero] at h
  obtain ⟨z, ⟨a, ha⟩, h⟩ := h
  have h' : y' = z := h
  rw [h', eq_update_of_dgL ha]

/-- A run of the decoding of the record `j` changes only its data bit and its record. -/
theorem sem_dgL_frame {c : W} {j : Fin 7} {b : ℕ} {y y' : W × ECQ2 → F2}
    (h : Sem [dgL c j] b y y') {w : W × ECQ2} (hw1 : w ≠ (c, dW j))
    (hw2 : ∀ i, w ≠ (c, rW 0 i j)) : y' w = y w :=
  sem_frame h w fun k hk hw => by
    rw [List.mem_singleton] at hk
    subst hk
    rcases supp_dgL c j hw with h1 | ⟨i, h2⟩
    · exact hw1 h1
    · exact hw2 i h2

/-- The invariant of a run without fault of the decodings: the records from `n` on decode to
`l`, and `l` is added to the first `n` data bits. -/
def dlI (c : W) (D0 : Fin 7 → F2) (l : F2) (n : ℕ) (y : W × ECQ2 → F2) : Prop :=
  (∀ j : Fin 7, n ≤ j.val → decodeBit (recW c j y) = l) ∧
    ∀ j : Fin 7, datW c y j = D0 j + if j.val < n then l else 0

/-- The invariant of a run with one fault of the decodings: the same outside the data bit
`j₀`. -/
def dlJ (c : W) (D0 : Fin 7 → F2) (l : F2) (n : ℕ) (y : W × ECQ2 → F2) : Prop :=
  ∃ j₀ : Fin 7, (∀ j : Fin 7, n ≤ j.val → decodeBit (recW c j y) = l) ∧
    ∀ j : Fin 7, j ≠ j₀ → datW c y j = D0 j + if j.val < n then l else 0

omit [Fintype W] in
/-- Changing a data bit of `c` leaves its records unchanged. -/
theorem recW_update_dW (c : W) (j j' : Fin 7) (v : F2) (y : W × ECQ2 → F2) :
    recW c j' (Function.update y (c, dW j) v) = recW c j' y :=
  funext fun i => Function.update_of_ne (fun e => rW_ne_dW 0 i j' j (congrArg Prod.snd e)) _ _

omit [Fintype W] in
/-- Changing the data bit `j` of `c` changes only the letter `j` of its data word. -/
theorem datW_update_dW (c : W) (j j' : Fin 7) (v : F2) (y : W × ECQ2 → F2) :
    datW c (Function.update y (c, dW j) v) j' = if j' = j then v else datW c y j' := by
  simp only [wordW, ← dW_eq_bW]
  by_cases h : j' = j
  · subst h
    rw [Function.update_self, ite_eq_left rfl]
  · rw [Function.update_of_ne (fun e => h (dW_inj.1 (congrArg Prod.snd e))), ite_eq_right h]

/-- For `j' ≠ j`, the condition `j' < j + 1` is the condition `j' < j`. -/
theorem ite_lt_succ_eq {j j' : Fin 7} (h : j' ≠ j) (l : F2) :
    (if j'.val < j.val + 1 then l else 0) = if j'.val < j.val then l else 0 := by
  have : j'.val < j.val + 1 ↔ j'.val < j.val := by have := Fin.val_ne_of_ne h; omega
  simp only [this]

/-- A run without fault of the decoding `j` keeps the invariant without fault one data bit
further. -/
theorem hoare_dg0 (c : W) (D0 : Fin 7 → F2) (l : F2) (j : Fin 7) :
    Hoare (dlI c D0 l j) [dgL c j] 0 (dlI c D0 l (j + 1)) := by
  rintro y y' ⟨hr, hd⟩ hs
  rw [sem_dgL_zero hs]
  refine ⟨fun j' hj' => ?_, fun j' => ?_⟩
  · rw [recW_update_dW]
    exact hr j' (by omega)
  · rw [datW_update_dW]
    by_cases h : j' = j
    · subst h
      rw [ite_eq_left rfl, hr j' le_rfl]
      have h1 := hd j'
      simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.lt_add_one] at h1 ⊢
      change y (c, dW j') + l = D0 j' + l
      rw [← h1]
      rfl
    · rw [ite_eq_right h, hd j', ite_lt_succ_eq h]

/-- A run without fault of the decoding `j` keeps the invariant with one fault one data bit
further. -/
theorem hoare_dgJ0 (c : W) (D0 : Fin 7 → F2) (l : F2) (j : Fin 7) :
    Hoare (dlJ c D0 l j) [dgL c j] 0 (dlJ c D0 l (j + 1)) := by
  rintro y y' ⟨j₀, hr, hd⟩ hs
  rw [sem_dgL_zero hs]
  refine ⟨j₀, fun j' hj' => ?_, fun j' hj₀ => ?_⟩
  · rw [recW_update_dW]
    exact hr j' (by omega)
  · rw [datW_update_dW]
    by_cases h : j' = j
    · subst h
      rw [ite_eq_left rfl, hr j' le_rfl]
      have h1 := hd j' hj₀
      simp only [lt_self_iff_false, ↓reduceIte, add_zero, Nat.lt_add_one] at h1 ⊢
      change y (c, dW j') + l = D0 j' + l
      rw [← h1]
      rfl
    · rw [ite_eq_right h, hd j' hj₀, ite_lt_succ_eq h]

/-- A run with one fault of the decoding `j` passes from the invariant without fault to the
invariant with one fault, one data bit further. -/
theorem hoare_dg1 (c : W) (D0 : Fin 7 → F2) (l : F2) (j : Fin 7) :
    Hoare (dlI c D0 l j) [dgL c j] 1 (dlJ c D0 l (j + 1)) := by
  rintro y y' ⟨hr, hd⟩ hs
  refine ⟨j, fun j' hj' => ?_, fun j' hj => ?_⟩
  · have hjj : j' ≠ j := fun e => by subst e; omega
    have e : recW c j' y' = recW c j' y := funext fun i =>
      sem_dgL_frame hs (fun e => rW_ne_dW 0 i j' j (congrArg Prod.snd e))
        fun i' e => hjj (rW_inj'.1 (congrArg Prod.snd e)).2
    rw [e]
    exact hr j' (by omega)
  · have e : datW c y' j' = datW c y j' :=
      sem_dgL_frame hs (fun e => hj (dW_inj.1 (congrArg Prod.snd e)))
        fun i e => dW_ne_rW j' 0 i j (congrArg Prod.snd e)
    rw [e, hd j', ite_lt_succ_eq hj]

/-- **A run without fault of the decodings** adds `l` to every data bit, if every record
decodes to `l`. -/
theorem sem_dlL_zero {c : W} {l : F2} {y y' : W × ECQ2 → F2} (h : Sem (dlL c) 0 y y')
    (hr : ∀ j, decodeBit (recW c j y) = l) : ∀ j, datW c y' j = datW c y j + l := by
  rw [dlL, List.map_eq_flatMap] at h
  have hH := hoare_flatMap0 (I := dlI c (datW c y) l) (fun j => [dgL c j]) (hoare_dg0 c _ l)
  obtain ⟨-, h2⟩ := hH y y' ⟨fun j _ => hr j, fun j => by simp⟩ h
  exact fun j => by simpa using h2 j

/-- **A run with one fault of the decodings** adds `l` to every data bit but one, if every
record decodes to `l`. -/
theorem sem_dlL_one {c : W} {l : F2} {y y' : W × ECQ2 → F2} (h : Sem (dlL c) 1 y y')
    (hr : ∀ j, decodeBit (recW c j y) = l) :
    ∃ j₀ : Fin 7, ∀ j, j ≠ j₀ → datW c y' j = datW c y j + l := by
  rw [dlL, List.map_eq_flatMap] at h
  have hH := hoare_flatMap1 (C := dlI c (datW c y) l) (D := dlJ c (datW c y) l)
    (fun y₀ hy => ⟨0, hy.1, fun j _ => hy.2 j⟩) (fun j => [dgL c j]) (hoare_dg0 c _ l)
    (hoare_dgJ0 c _ l) (hoare_dg1 c _ l)
  obtain ⟨j₀, -, h2⟩ := hH y y' ⟨fun j _ => hr j, fun j => by simp⟩ h
  exact ⟨j₀, fun j hj => by simpa using h2 j hj⟩

/-- A run of the records leaves the data bits of `c` unchanged. -/
theorem datW_of_sem_rlL {q c : W} {b : ℕ} {y y' : W × ECQ2 → F2} (h : Sem (rlL q c) b y y') :
    datW c y' = datW c y :=
  funext fun j => sem_rlL_frame h (fun i e => dW_ne_aW j i (congrArg Prod.snd e))
    fun i j' e => dW_ne_rW j 0 i j' (congrArg Prod.snd e)

/-- **A run without fault of the classical part of the copy gadget** adds the decoded ancilla
to every data bit of `c`. -/
theorem sem_cl_zero {q c : W} {y y' : W × ECQ2 → F2} (h : Sem (rlL q c ++ dlL c) 0 y y') :
    ∀ j, datW c y' j = datW c y j + decodeBit (wordW q 1 y) := by
  obtain ⟨b₁, b₂, hb, z, h₁, h₂⟩ := sem_append h
  obtain ⟨rfl, rfl⟩ : b₁ = 0 ∧ b₂ = 0 := by omega
  have hz := datW_of_sem_rlL h₁
  have hr := sem_rlL_zero h₁
  intro j
  rw [sem_dlL_zero h₂ (fun j => by rw [hr j]) j, hz]

/-- **A run with one fault of the classical part of the copy gadget** adds the decoded ancilla
to every data bit of `c` but one, if the ancilla is a Hamming codeword. -/
theorem sem_cl_one {q c : W} {y y' : W × ECQ2 → F2} (h : Sem (rlL q c ++ dlL c) 1 y y')
    (hc : checkMatrix *ᵥ wordW q 1 y = 0) :
    ∃ j₀ : Fin 7, ∀ j, j ≠ j₀ → datW c y' j = datW c y j + decodeBit (wordW q 1 y) := by
  obtain ⟨b₁, b₂, hb, z, h₁, h₂⟩ := sem_append h
  have hz := datW_of_sem_rlL h₁
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show b₁ ≤ 1 by omega) with rfl | rfl
  · have hr := sem_rlL_zero h₁
    obtain ⟨j₀, hj₀⟩ := sem_dlL_one (sem_mono (by omega) h₂) (fun j => by rw [hr j])
    exact ⟨j₀, fun j hj => by rw [hj₀ j hj, hz]⟩
  · obtain rfl : b₂ = 0 := by omega
    obtain ⟨i₀, hi₀⟩ := sem_rlL_one h₁
    have hr : ∀ j, decodeBit (recW c j z) = decodeBit (wordW q 1 y) := by
      intro j
      have e : recW c j z = Function.update (wordW q 1 y) i₀ (recW c j z i₀) := by
        funext i
        by_cases hi : i = i₀
        · subst hi
          rw [Function.update_self]
        · rw [Function.update_of_ne hi, hi₀ j i hi]
      rw [e]
      exact decodeBit_update hc rfl _ _
    exact ⟨0, fun j _ => by rw [sem_dlL_zero h₂ hr j, hz]⟩

end T2

section Key

/-- Adding a codeword of the dual Hamming code does not change the decoded bit. -/
theorem decodeBit_add_isSx (m : Fin 7 → F2) {v : Fin 7 → F2} (hv : IsSx v) :
    decodeBit (m + v) = decodeBit m := by
  obtain ⟨hc, hp⟩ := MemTower.isSx_check_parity hv
  have hp' : parity (m + v) = parity m := by
    have h0 : ∑ i, v i = 0 := hp
    simp only [parity, Pi.add_apply, Finset.sum_add_distrib, h0, add_zero]
  rw [decodeBit, decodeBit, Matrix.mulVec_add, hc, add_zero, hp']

/-- The words of seven bits of majority `l` within `r` of the repeated bit. -/
def RepOK (l : F2) (r : ℕ) (d : Fin 7 → F2) : Prop := maj7 d = l ∧ repWt (syn7 d) ≤ r

/-- The representation property is monotone in the bound on the syndrome weight. -/
theorem RepOK.mono {l : F2} {r r' : ℕ} {d : Fin 7 → F2} (h : RepOK l r d) (hr : r ≤ r') :
    RepOK l r' d :=
  ⟨h.1, h.2.trans hr⟩

/-- Adding a repeated bit does not change the syndrome of the repetition code. -/
theorem syn7_add_const (d : Fin 7 → F2) (l : F2) : syn7 (d + fun _ => l) = syn7 d := by
  funext i
  simp only [syn7, Pi.add_apply]
  rw [add_add_add_comm, CharTwo.add_self_eq_zero, add_zero]

/-- Adding a repeated bit adds it to the majority. -/
theorem maj7_add_const (d : Fin 7 → F2) (l : F2) : maj7 (d + fun _ => l) = maj7 d + l := by
  have hl : l = 0 ∨ l = 1 := by revert l; decide
  rcases hl with rfl | rfl
  · change maj7 (d + 0) = maj7 d + 0
    rw [add_zero, add_zero]
  · have key : ∀ a b : F2, a ≠ b → a = b + 1 := by decide
    exact key _ _ (maj7_add_one_ne d)

/-- Adding a constant word to a representative adds that constant to the represented bit. -/
theorem RepOK.add_const {l : F2} {r : ℕ} {d : Fin 7 → F2} (h : RepOK l r d) (l' : F2) :
    RepOK (l + l') r (d + fun _ => l') :=
  ⟨by rw [maj7_add_const, h.1], by rw [syn7_add_const]; exact h.2⟩

/-- A word equal to `l` outside one bit is within one of the repeated bit `l`. -/
theorem repOK_of_ne {l : F2} {d : Fin 7 → F2} {j₀ : Fin 7} (h : ∀ j, j ≠ j₀ → d j = l) :
    RepOK l 1 d :=
  ⟨maj7_eq_of_ne h, repWt_syn7_le_one h⟩

/-- A word within zero of the repeated bit `l` is the repeated bit. -/
theorem RepOK.eq_const {l : F2} {d : Fin 7 → F2} (h : RepOK l 0 d) (j : Fin 7) : d j = l := by
  have h0 := eq_of_repWt_syn7 h.2
  have h1 := h.1
  rw [show d = fun _ => d 0 from funext h0, maj7_const] at h1
  rw [h0 j, h1]

/-- The functions vanishing outside `C` vanish outside a weaker condition. -/
theorem suppSub_mono {α : Type} {C C' : α → Prop} (h : ∀ x, C x → C' x) :
    suppSub C ≤ suppSub C' :=
  fun _ hf x hx => h x (hf x hx)

/-- The number of the indices below `m + 1` satisfying `p`. -/
theorem card_filter_range_succ (p : ℕ → Prop) [DecidablePred p] (m : ℕ) :
    ((range (m + 1)).filter p).card = ((range m).filter p).card + if p m then 1 else 0 := by
  rw [Finset.range_add_one, Finset.filter_insert]
  by_cases h : p m
  · rw [ite_eq_left h, ite_eq_left h, Finset.card_insert_of_notMem (by simp)]
  · rw [ite_eq_right h, ite_eq_right h, add_zero]

/-- **A nonzero entry of a product of allowed operators is a run of the locations**, with at
most as many faults as faulty locations: an operator at a faulty location acts on its wires,
the others are Kraus operators of the ideal channels. -/
theorem sem_of_prodUpTo {V : Type} [Fintype V] [DecidableEq V] (Ls : List (WLoc V))
    (p : ℕ → Prop) [DecidablePred p] (Y : ℕ → Matrix (V → F2) (V → F2) ℂ)
    (hY : ∀ l (hl : l < Ls.length),
      (p l → Matrix.IsSupportedOn (X := fun _ : V => F2) (Y l) Ls[l].supp) ∧
        (¬ p l → Y l ∈ Set.range Ls[l].fam.op)) :
    ∀ m ≤ Ls.length, ∀ y y' : V → F2, prodUpTo Y m y' y ≠ 0 →
      Sem (Ls.take m) ((range m).filter p).card y y'
  | 0, _, y, y', h => by
    change (1 : Matrix (V → F2) (V → F2) ℂ) y' y ≠ 0 at h
    rw [List.take_zero]
    by_contra hne
    exact h (Matrix.one_apply_ne hne)
  | m + 1, hm, y, y', h => by
    rw [prodUpTo_succ, Matrix.mul_apply] at h
    obtain ⟨z, -, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    have ih := sem_of_prodUpTo Ls p Y hY m (by omega) y z (right_ne_zero_of_mul hz)
    rw [List.take_add_one, List.getElem?_eq_getElem (by omega), Option.toList_some,
      card_filter_range_succ]
    by_cases hp : p m
    · rw [ite_eq_left hp]
      refine sem_append_fault ih fun w hw => ?_
      by_contra hne
      exact left_ne_zero_of_mul hz (((hY m (by omega)).1 hp).1 y' z ⟨w, hw, hne⟩)
    · rw [ite_eq_right hp, add_zero]
      obtain ⟨a, ha⟩ := (hY m (by omega)).2 hp
      exact sem_append_ideal ih ⟨a, by rw [ha]; exact left_ne_zero_of_mul hz⟩

variable {W : Type} [Fintype W] [DecidableEq W]

/-- An allowed operator is a product operator on the wires of a faulty location, a Kraus
operator of the ideal channel of the other locations. -/
theorem aSet_mem {k : WLoc W} {F : Finset ℕ} {l : ℕ}
    {M : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ} (hM : M ∈ aSet k F l) :
    (l ∈ F → Matrix.IsSupportedOn (X := fun _ : W × ECQ2 => F2) M ((mfGad W).gad k l).supp) ∧
      (l ∉ F → M ∈ Set.range ((mfGad W).gad k l).fam.op) := by
  refine ⟨fun hF => ?_, fun hF => ?_⟩
  · rw [aSet, ite_eq_left hF] at hM
    obtain ⟨B, rfl⟩ := hM
    exact Matrix.isSupportedOn_piKron_ite _ B
  · rwa [aSet, ite_eq_right hF] at hM

/-- The Kraus operator of a `CNOT`. -/
theorem cnot_op (a b : W × ECQ2) (x : (WLoc.cnot a b).fam.idx) :
    (WLoc.cnot a b).fam.op x = DepthOne.permM (cnotMap a b) := by
  revert x
  change ∀ x : Lab (∅ : Finset (W × ECQ2)), DepthOne.permM (cnotMap a b) * projOn ∅ x = _
  intro x
  rw [projOn_empty, Matrix.mul_one]

/-- The wires of the block `q`. -/
def blk (q : W) : Finset (W × ECQ2) := univ.filter fun w => w.1 = q

omit [Fintype W] [DecidableEq W] in
/-- The data word of `c` is a function of the wires outside `T` if `T` has no data wire of
`c`. -/
theorem datW_eq_of_eqOn {c : W} {T : Finset (W × ECQ2)} (hT : ∀ j, (c, dW j) ∉ T)
    {y y' : W × ECQ2 → F2} (h : ∀ w ∉ T, y w = y' w) : datW c y = datW c y' :=
  funext fun j => h _ (hT j)

/-- The transversal `CNOT` of the copy gadget acts on the block `q`. -/
theorem cstage_supp {q c : W} {F : Finset ℕ} {Y : ℕ → Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ}
    (hY : ∀ t < 7, Y (vList.length + t) ∈ aSet (WLoc.copy q c) F (vList.length + t)) :
    Matrix.IsSupportedOn (X := fun _ : W × ECQ2 => F2)
      (prodUpTo (fun t => Y (vList.length + t)) 7) (blk q) :=
  MFSteane.isSupportedOn_prodUpTo fun t ht => by
    obtain ⟨h1, h2⟩ := aSet_mem (hY t ht)
    rw [gad_copy_C q c ht] at h1 h2
    have hsub : (WLoc.cnot (q, dW ⟨t, ht⟩) (q, aW ⟨t, ht⟩)).supp ⊆ blk q := by
      intro w hw
      simp only [WLoc.supp, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl <;> simp [blk]
    by_cases hF : vList.length + t ∈ F
    · exact (h1 hF).mono hsub
    · obtain ⟨a, ha⟩ := h2 hF
      rw [← ha]
      exact (WLoc.fam_local _ a).mono hsub

/-- **The transversal `CNOT` of the copy gadget**, after the verified preparation: the data
block keeps its logical value within `w` errors, and the ancilla decodes to it (and is a
Hamming codeword if nothing failed and the data had no error). -/
theorem cstage {q c : W} {F : Finset ℕ} (hF : F.card ≤ 1)
    {Y : ℕ → Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ}
    (hY : ∀ t < 7, Y (vList.length + t) ∈ aSet (WLoc.copy q c) F (vList.length + t))
    {lq : F2} {rq w : ℕ} (hw : rq ≤ w)
    (hw1 : (∃ l ∈ F, l < vList.length + 7) → rq = 0 ∧ 1 ≤ w)
    {v : (W × ECQ2 → F2) → ℂ} (hv : v ∈ cyl q (Pq lq rq)) (ha : v ∈ cylW q 1 sxV1)
    (ha0 : (∀ l ∈ F, vList.length ≤ l) → v ∈ cylW q 1 (Submodule.span ℂ {sxInd})) :
    prodUpTo (fun t => Y (vList.length + t)) 7 *ᵥ v ∈ cyl q (Pout lq w) ∧
      prodUpTo (fun t => Y (vList.length + t)) 7 *ᵥ v ∈ suppSub fun x =>
        decodeBit (wordW q 1 x) = lq ∧
          ((∀ l ∈ F, vList.length + 7 ≤ l) → rq = 0 → checkMatrix *ᵥ wordW q 1 x = 0) := by
  set V := vList.length
  have hid : ∀ t (ht : t < 7), V + t ∉ F → Y (V + t) = cnM q ⟨t, ht⟩ := by
    intro t ht hF'
    have h := (aSet_mem (hY t ht)).2 hF'
    rw [gad_copy_C q c ht] at h
    obtain ⟨a, ha⟩ := h
    rw [← ha, cnot_op]
    rfl
  have hinv : Function.Involutive (cnAll q) := cnAll_cnAll q
  by_cases hB : ∃ l ∈ F, l < V + 7
  · obtain ⟨rfl, hw'⟩ := hw1 hB
    obtain ⟨l₀, hl₀, hl₀V⟩ := hB
    have hone : ∀ l ∈ F, l = l₀ := fun l hl => Finset.card_le_one.1 hF l hl l₀ hl₀
    have hmono : Pout lq 1 ≤ Pout lq w :=
      inf_le_inf_right _ (Steane713.code.errorSpace_mono hw')
    by_cases hV : l₀ < V
    · have hP : prodUpTo (fun t => Y (V + t)) 7 = DepthOne.permM (cnAll q) :=
        prodUpTo_cn_ideal fun t ht => hid t ht fun h => by have := hone _ h; omega
      rw [hP, permM_mulVec_of_invol hinv]
      obtain ⟨h1, h2⟩ := cn_faultV_mem hv ha
      exact ⟨fun z => hmono (h1 z), fun x hx => ⟨h2 x hx, fun h0 _ => by
        have := h0 l₀ hl₀; omega⟩⟩
    · have ht : l₀ - V < 7 := by omega
      have hl₀' : V + (l₀ - V) ∈ F := by rwa [Nat.add_sub_cancel' (by omega)]
      have hFt := (aSet_mem (hY _ ht)).1 hl₀'
      rw [gad_copy_C q c ht] at hFt
      have hP := prodUpTo_cn_fault (Y := fun t => Y (V + t)) (i₀ := ⟨l₀ - V, ht⟩)
        (fun t' ht' hne => hid t' ht' fun h => hne (by have := hone _ h; simp; omega)) hFt
      rw [hP, ← Matrix.mulVec_mulVec, permM_mulVec_of_invol hinv]
      obtain ⟨h1, h2⟩ := cn_faultCn_mem (hFt.mul (isSupportedOn_cnM q _)) hv
        (ha0 fun l hl => by have := hone l hl; omega)
      exact ⟨fun z => hmono (h1 z), fun x hx => ⟨h2 x hx, fun h0 _ => by
        have := h0 l₀ hl₀; omega⟩⟩
  · have hP : prodUpTo (fun t => Y (V + t)) 7 = DepthOne.permM (cnAll q) :=
      prodUpTo_cn_ideal fun t ht => hid t ht fun h => hB ⟨_, h, by omega⟩
    rw [hP, permM_mulVec_of_invol hinv]
    obtain ⟨h1, h2⟩ := cn_ideal_mem (fun b f hf => Pq_mul b hf) hv
      (ha0 fun l hl => by by_contra h; exact hB ⟨l, hl, by omega⟩)
    refine ⟨fun z => inf_le_inf (Steane713.code.errorSpace_mono hw)
      (suppSub_mono fun d hd => hd.1) (h1 z), fun x hx => ?_⟩
    have hn := near_of_cyl (Pq_le_supp lq rq) h1 hx
    have hs := h2 x hx
    have e : wordW q 1 x = wordW q 0 x + (wordW q 1 x + wordW q 0 x) := by
      rw [add_comm (wordW q 1 x), ← add_assoc, Stab.f2_vec_add_self, zero_add]
    refine ⟨by rw [e, decodeBit_add_isSx _ hs]; exact hn.1, fun _ hr0 => ?_⟩
    rw [e, Matrix.mulVec_add, (MemTower.isSx_check_parity hs).1, add_zero]
    exact hn.2 hr0

omit [Fintype W] in
/-- The classical part of the copy gadget acts on no data wire of `q`. -/
theorem clL_supp {q c : W} (hqc : q ≠ c) {k : WLoc (W × ECQ2)} (hk : k ∈ clL q c)
    {w : W × ECQ2} (hw : w ∈ k.supp) (i : Fin 7) : w ≠ (q, dW i) := by
  rintro rfl
  simp only [clL, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and,
    List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hk
  rcases hk with ⟨j, i', rfl | rfl⟩ | ⟨j, rfl⟩
  · simp [WLoc.supp, rW, dW] at hw
  · simp [WLoc.supp, rW, dW, aW] at hw
  · rcases supp_dgL c j hw with h | ⟨i', h⟩
    · exact hqc (congrArg Prod.fst h)
    · exact rW_ne_dW 0 i' j i (congrArg Prod.snd h).symm

omit [Fintype W] [DecidableEq W] in
/-- The classical part of the copy gadget has `105` locations. -/
theorem length_clL (q c : W) : (clL q c).length = 105 := by
  simp [clL, List.length_flatMap]

/-- The classical part of the copy gadget and the idle location after it. -/
noncomputable def tL (q c : W) : List (WLoc (W × ECQ2)) := clL q c ++ [WLoc.idle ∅]

omit [Fintype W] [DecidableEq W] in
/-- The classical part of the copy gadget with the final idle location has `106` locations. -/
theorem length_tL (q c : W) : (tL q c).length = 106 := by
  simp [tL, length_clL]

omit [Fintype W] [DecidableEq W] in
/-- The locations of the classical part are the locations of the copy gadget after the
verified preparation and the transversal controlled-not. -/
theorem tL_getElem (q c : W) {t : ℕ} (ht : t < (tL q c).length) :
    (tL q c)[t] = (mfGad W).gad (WLoc.copy q c) (vList.length + 7 + t) := by
  rw [gad_copy_T]
  by_cases h : t < (clL q c).length
  · rw [List.getD_eq_getElem _ _ h]
    exact List.getElem_append_left h
  · rw [List.getD_eq_default _ _ (by omega)]
    rw [length_tL] at ht
    rw [length_clL] at h
    simp only [tL, List.getElem_append_right (by rw [length_clL]; omega : (clL q c).length ≤ t),
      List.getElem_singleton]

/-- **The classical part of the copy gadget**: every data bit of `c` gets the decoded ancilla,
all but one with one fault. -/
theorem tstage {q c : W} {F : Finset ℕ} (hF : F.card ≤ 1)
    {Y : ℕ → Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ}
    (hY : ∀ t < 106, Y t ∈ aSet (WLoc.copy q c) F (vList.length + 7 + t))
    {lq lc : F2} {rc w : ℕ} (hw : rc ≤ w) {v : (W × ECQ2 → F2) → ℂ}
    (hv : v ∈ suppSub fun x => RepOK lc rc (datW c x) ∧ decodeBit (wordW q 1 x) = lq ∧
      ((∃ t < 106, vList.length + 7 + t ∈ F) →
        rc = 0 ∧ 1 ≤ w ∧ checkMatrix *ᵥ wordW q 1 x = 0)) :
    prodUpTo Y 106 *ᵥ v ∈ suppSub fun y => RepOK (lc + lq) w (datW c y) := by
  intro y' hy'
  obtain ⟨y, hY', hvy⟩ := exists_of_mulVec_ne_zero hy'
  obtain ⟨hrep, hdec, hT⟩ := hv y hvy
  have hs := sem_of_prodUpTo (tL q c) (fun t => vList.length + 7 + t ∈ F) Y
    (fun t ht => by
      rw [tL_getElem]
      exact aSet_mem (hY t (by rwa [length_tL] at ht))) 106 (length_tL q c).ge y y' hY'
  rw [List.take_of_length_le (length_tL q c).le, tL] at hs
  obtain ⟨b₁, b₂, hb, z, h₁, h₂⟩ := sem_append hs
  have hz : y' = z := funext fun w => sem_frame h₂ w fun k hk => by
    rw [List.mem_singleton.1 hk]
    exact Finset.notMem_empty w
  subst hz
  have hcard : ((range 106).filter fun t => vList.length + 7 + t ∈ F).card ≤ 1 :=
    (Finset.card_le_card_of_injOn (fun t => vList.length + 7 + t)
      (fun t ht => (Finset.mem_filter.1 ht).2) fun a _ b _ h => by simpa using h).trans hF
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (show b₁ ≤ 1 by omega) with rfl | rfl
  · have h0 := sem_cl_zero (show Sem (rlL q c ++ dlL c) 0 y y' from h₁)
    have e : datW c y' = datW c y + fun _ => lq := funext fun j => by rw [h0 j, hdec]; rfl
    rw [e]
    exact (hrep.add_const lq).mono hw
  · have hpos : 0 < ((range 106).filter fun t => vList.length + 7 + t ∈ F).card := by omega
    obtain ⟨t, ht⟩ := Finset.card_pos.1 hpos
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.1 ht
    obtain ⟨rfl, hw1, hc⟩ := hT ⟨t, Finset.mem_range.1 ht1, ht2⟩
    obtain ⟨j₀, hj₀⟩ := sem_cl_one (show Sem (rlL q c ++ dlL c) 1 y y' from h₁) hc
    refine (repOK_of_ne (j₀ := j₀) fun j hj => ?_).mono hw1
    rw [hj₀ j hj, hrep.eq_const j, hdec]

/-- The wires other than the data wires of the block `q`. -/
def nq (q : W) : Finset (W × ECQ2) := univ.filter fun w => ∀ i, w ≠ (q, dW i)

/-- The classical part of the copy gadget does not act on the data wires of `q`. -/
theorem tL_supp {q c : W} (hqc : q ≠ c) {t : ℕ} (ht : t < (tL q c).length) :
    (tL q c)[t].supp ⊆ nq q := by
  intro w hw
  rw [nq, Finset.mem_filter]
  refine ⟨Finset.mem_univ w, ?_⟩
  rcases List.mem_append.1 (List.getElem_mem ht) with hk | hk
  · exact clL_supp hqc hk hw
  · rw [List.mem_singleton.1 hk] at hw
    exact absurd hw (Finset.notMem_empty w)

/-- An allowed operator acts on the wires of its location. -/
theorem aSet_supp {k : WLoc W} {F : Finset ℕ} {l : ℕ}
    {M : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ} (hM : M ∈ aSet k F l) :
    Matrix.IsSupportedOn (X := fun _ : W × ECQ2 => F2) M ((mfGad W).gad k l).supp := by
  by_cases hF : l ∈ F
  · exact (aSet_mem hM).1 hF
  · obtain ⟨a, rfl⟩ := (aSet_mem hM).2 hF
    exact WLoc.fam_local _ a

/-- **The copy gadget on allowed operators**: with at most one error or fault in total, a state
of the Steane block `q` within `rq` errors of the logical value `lq` and a classical block `c`
within `rc` of `lc` give a state of `q` within the total of `lq` and a block `c` within the total
of `lc + lq`. -/
theorem prodUpTo_copy_mulVec_mem {q c : W} (hqc : q ≠ c) {F : Finset ℕ} {lq lc : F2}
    {rq rc : ℕ} (hs : rq + rc + F.card ≤ 1) {Y : ℕ → Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ}
    (hY : ∀ l < vList.length + 113, Y l ∈ aSet (WLoc.copy q c) F l)
    {v : (W × ECQ2 → F2) → ℂ} (hvq : v ∈ cyl q (Pq lq rq))
    (hvc : v ∈ suppSub fun x => RepOK lc rc (datW c x)) :
    prodUpTo Y (vList.length + 113) *ᵥ v ∈ cyl q (Pout lq (rq + rc + F.card)) ⊓
      suppSub fun y => RepOK (lc + lq) (rq + rc + F.card) (datW c y) := by
  set V := vList.length with hV
  have hF : F.card ≤ 1 := by omega
  have hFw : ∀ l ∈ F, rq = 0 ∧ rc = 0 ∧ 1 ≤ rq + rc + F.card := fun l hl => by
    have := Finset.card_pos.2 ⟨l, hl⟩
    omega
  rw [show V + 113 = V + 7 + 106 by omega, prodUpTo_add, prodUpTo_add,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  obtain ⟨hVs, hVa, hVa0⟩ := vstage hF (Y := Y) fun l hl => hY l (by omega)
  have hTV : ∀ i, (q, dW i) ∉ univ.map ⟨ιq q, ιq_injective q⟩ := fun i h => by
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
    exact ιq_ne_dW q q a i ha
  have hTVc : ∀ j, (c, dW j) ∉ univ.map ⟨ιq q, ιq_injective q⟩ := fun j h => by
    obtain ⟨a, -, ha⟩ := Finset.mem_map.1 h
    exact ιq_ne_dW q c a j ha
  have hv1q := mulVec_mem_cyl_of_supp0 hVs hTV hvq
  have hv1c := mulVec_mem_suppSub_of_supp hVs
    (fun y y' h hy => by rwa [← datW_eq_of_eqOn hTVc h]) hvc
  have hYC : ∀ t < 7, Y (V + t) ∈ aSet (WLoc.copy q c) F (V + t) := fun t ht => hY _ (by omega)
  obtain ⟨hv2q, hv2a⟩ := cstage hF hYC (w := rq + rc + F.card) (by omega)
    (fun ⟨l, hl, _⟩ => ⟨(hFw l hl).1, (hFw l hl).2.2⟩) hv1q (hVa v)
    (fun h => hVa0 (fun l hl hlF => by have := h l hlF; omega) v)
  have hTC : ∀ j, (c, dW j) ∉ blk q := fun j h => by
    simp only [blk, Finset.mem_filter] at h
    exact hqc h.2.symm
  have hv2c := mulVec_mem_suppSub_of_supp (cstage_supp hYC)
    (fun y y' h hy => by rwa [← datW_eq_of_eqOn hTC h]) hv1c
  have hYT : ∀ t < 106, Y (V + 7 + t) ∈ aSet (WLoc.copy q c) F (V + 7 + t) :=
    fun t ht => hY _ (by omega)
  refine ⟨?_, tstage hF hYT (rc := rc) (w := rq + rc + F.card) (by omega) fun x hx => ?_⟩
  · refine mulVec_mem_cyl_of_supp0 (T := nq q) (MFSteane.isSupportedOn_prodUpTo fun t ht => ?_)
      (fun i h => (Finset.mem_filter.1 h).2 i rfl) hv2q
    have h := aSet_supp (hYT t ht)
    rw [← tL_getElem q c (by rw [length_tL]; exact ht)] at h
    exact h.mono (tL_supp hqc _)
  · obtain ⟨h1, h2⟩ := hv2a x hx
    refine ⟨hv2c x hx, h1, fun ⟨t, _, ht⟩ =>
      ⟨(hFw _ ht).2.1, (hFw _ ht).2.2, h2 (fun l hl => ?_) (hFw _ ht).1⟩⟩
    have := Finset.card_le_one.1 hF l hl _ ht
    omega

/-- **The copy gadget on combinations of allowed operators.** -/
theorem mulVec_mem_of_mem_span_copy {q c : W} (hqc : q ≠ c) {F : Finset ℕ} {lq lc : F2}
    {rq rc : ℕ} (hs : rq + rc + F.card ≤ 1) {N : Matrix (W × ECQ2 → F2) (W × ECQ2 → F2) ℂ}
    (hN : N ∈ Submodule.span ℂ (prodSet (aSet (WLoc.copy q c) F) (vList.length + 113)))
    {v : (W × ECQ2 → F2) → ℂ} (hvq : v ∈ cyl q (Pq lq rq))
    (hvc : v ∈ suppSub fun x => RepOK lc rc (datW c x)) :
    N *ᵥ v ∈ cyl q (Pout lq (rq + rc + F.card)) ⊓
      suppSub fun y => RepOK (lc + lq) (rq + rc + F.card) (datW c y) := by
  induction hN using Submodule.span_induction with
  | mem N hN =>
    obtain ⟨Y, hY, hNY⟩ := hN
    rw [hNY]
    exact prodUpTo_copy_mulVec_mem hqc hs hY hvq hvc
  | zero => rw [Matrix.zero_mulVec]; exact Submodule.zero_mem _
  | add N N' _ _ h h' => rw [Matrix.add_mulVec]; exact Submodule.add_mem _ h h'
  | smul a N _ h => rw [Matrix.smul_mulVec]; exact Submodule.smul_mem _ a h

/-- **The environment slices of the chain of a gadget** are combinations of products of
allowed operators. -/
theorem esl_chain_mem_aSet (k : WLoc W) {Eb : Type} [Fintype Eb] [DecidableEq Eb]
    (f : ℕ → KFam ((W × ECQ2 → F2) × (W × ECQ2 → Eb))) (a0 : ℕ) (F : Finset ℕ)
    (hloc : ∀ l ≤ (mfGad W).M, ∀ x,
      IsBlockLocal ((f (a0 + l)).op x) ((mfGad W).gad k l).supp)
    (hid : ∀ l ≤ (mfGad W).M, l ∉ F → KFam.CohIdealOn ((mfGad W).gad k l).fam (f (a0 + l)))
    (p : (KFam.chain f a0 ((mfGad W).M + 1)).idx) (e e' : W × ECQ2 → Eb) :
    EnvSlice.esl e e' ((KFam.chain f a0 ((mfGad W).M + 1)).op p) ∈
      Submodule.span ℂ (prodSet (aSet k F) ((mfGad W).M + 1)) := by
  refine esl_chain_mem f a0 (aSet k F) ((mfGad W).M + 1) (fun l hl x e1 e2 => ?_) _ le_rfl p e e'
  by_cases hF : l ∈ F
  · rw [aSet, ite_eq_left hF, ← supportedOperators_eq_span_piKron]
    exact DepthOne.isSupportedOn_esl (hloc l (by omega) x) e1 e2
  · obtain ⟨A, hA⟩ := hid l (by omega) hF x
    rw [aSet, ite_eq_right hF, hA, esl_sum]
    refine Submodule.sum_mem _ fun a _ => ?_
    rw [EnvSlice.esl_kron]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)

end Key

section Decoded

/-- The syndromes of the Steane code of the errors of weight at most `m`. -/
def sPass (m : ℕ) (s : MemTower.κS → F2) : Prop :=
  ∃ E : Pauli (Fin 7), E.weight ≤ m ∧ Pauli.syndrome DepthOne.sFrame.gen E = s

open Classical in
/-- The filters of the Steane code are diagonal in decoded coordinates. -/
theorem one_kronecker_sCodeF_filt_eq_sPass (m : ℕ) :
    (1 : Matrix F2 F2 ℂ) ⊗ₖ MemTower.sCodeF.filt m =
      diagonal fun x => if sPass m x.2 then 1 else 0 := by
  ext ⟨l, σ⟩ ⟨l', σ'⟩
  simp [MemTower.sCodeF, Stab.blockCode, Pauli.syndromeFilter, Matrix.one_apply, diagonal_apply,
    sPass]
  split_ifs <;> simp_all

/-- The decoded state of a vector within `m` errors of the Steane code vanishes at the
syndromes of no error of weight at most `m`. -/
theorem sum_sCodeF_D_mul_eq_zero {m : ℕ} {f : (Fin 7 → F2) → ℂ}
    (hf : f ∈ Steane713.code.errorSpace m) (l : F2) {s : MemTower.κS → F2} (hs : ¬ sPass m s) :
    ∑ d, MemTower.sCodeF.D (l, s) d * f d = 0 := by
  classical
  have h1 : MemTower.sCodeF.D *ᵥ f =
      ((1 : Matrix F2 F2 ℂ) ⊗ₖ MemTower.sCodeF.filt m) *ᵥ (MemTower.sCodeF.D *ᵥ f) := by
    conv_lhs => rw [← (Submodule.projMatrix_mulVec_eq_self_iff _).2 hf, ← MemTower.phiF_eq,
      ← MemTower.sCodeF_conj_filt]
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ← Matrix.mul_assoc, MemTower.sCodeF.D_unitary,
      Matrix.one_mul, ← Matrix.mulVec_mulVec]
  have h2 := congrFun h1 (l, s)
  rw [one_kronecker_sCodeF_filt_eq_sPass, mulVec_diagonal] at h2
  simp only [hs, ↓reduceIte, zero_mul] at h2
  exact h2

/-- A decoded basis state of the Steane code passing the filter `m` is within `m` errors. -/
theorem star_sCodeF_D_mem {m : ℕ} (l : F2) {s : MemTower.κS → F2} (hs : sPass m s) :
    (fun d => star (MemTower.sCodeF.D (l, s) d)) ∈ Steane713.code.errorSpace m := by
  classical
  have hcol : (fun d => star (MemTower.sCodeF.D (l, s) d)) =
      MemTower.sCodeF.Dᴴ *ᵥ Pi.single (l, s) 1 := by
    funext d
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, conjTranspose_apply]
  have hP : ((1 : Matrix F2 F2 ℂ) ⊗ₖ MemTower.sCodeF.filt m) *ᵥ Pi.single (l, s) 1 =
      Pi.single (l, s) 1 := by
    funext x
    rw [one_kronecker_sCodeF_filt_eq_sPass, mulVec_diagonal]
    by_cases hx : x = (l, s)
    · subst hx
      simp [hs]
    · simp [hx]
  rw [← Submodule.projMatrix_mulVec_eq_self_iff, ← MemTower.phiF_eq, ← MemTower.sCodeF_conj_filt,
    hcol, Matrix.mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc, MemTower.sCodeF.D_unitary,
    Matrix.mul_one, ← Matrix.mulVec_mulVec, hP]

/-- A nonzero entry of the decoder of the Steane code decodes to its logical value. -/
theorem decodeBit_of_sCodeF_D_ne_zero {l : F2} {s : MemTower.κS → F2} {d : Fin 7 → F2}
    (h : MemTower.sCodeF.D (l, s) d ≠ 0) : decodeBit d = l := by
  by_contra hne
  apply h
  change star (DepthOne.sFrame.embed DepthOne.sZero d (MemTower.eF l, s)) = 0
  rw [star_eq_zero]
  exact Stab.embed_apply_eq_zero DepthOne.sFrame_zbar DepthOne.sFrame_xbar DepthOne.sFrame_dec
    DepthOne.sZero s hne

/-- **A decoded basis state of the Steane code passing the filter `r`** is within `r` errors,
decodes to its logical value, and is a code state if `r = 0`. -/
theorem star_sCodeF_D_mem_Pq {r : ℕ} (l : F2) {s : MemTower.κS → F2} (hs : sPass r s) :
    (fun d => star (MemTower.sCodeF.D (l, s) d)) ∈ Pq l r := by
  have hmem := star_sCodeF_D_mem l hs
  refine ⟨hmem, fun d hd => ⟨decodeBit_of_sCodeF_D_ne_zero (s := s) fun h0 => hd (by simp [h0]),
    fun hr => ?_⟩⟩
  subst hr
  by_contra hc
  exact hd (codeword_eq_zero (mem_codeSpace_of_mem_errorSpace_zero hmem) hc)

/-- The workspace of a block does not see its data wires. -/
theorem wkEquiv_symm_snd_eq {σ σ' : Reg2} (h : ∀ b, (∀ i, b ≠ dW i) → σ b = σ' b) :
    (wkEquiv.symm σ).2 = (wkEquiv.symm σ').2 := by
  have hb : ∀ κ : Fin 3, κ ≠ 0 → ∀ i,
      σ (Sum.inl (Sum.inl (κ, i))) = σ' (Sum.inl (Sum.inl (κ, i))) :=
    fun κ hκ i => h _ fun j hj => hκ (by
      simp only [dW, Sum.inl.injEq, Prod.mk.injEq] at hj
      exact hj.1)
  have h1 : b1 (σ ∘ Sum.inl ∘ Sum.inl) = b1 (σ' ∘ Sum.inl ∘ Sum.inl) :=
    funext fun i => hb 1 (by decide) i
  have h2 : b2 (σ ∘ Sum.inl ∘ Sum.inl) = b2 (σ' ∘ Sum.inl ∘ Sum.inl) :=
    funext fun i => hb 2 (by decide) i
  have h3 : σ ∘ Sum.inl ∘ Sum.inr = σ' ∘ Sum.inl ∘ Sum.inr :=
    funext fun ρ => h _ fun i => by simp [dW]
  have h4 : σ ∘ Sum.inr = σ' ∘ Sum.inr := funext fun x => h _ fun i => by simp [dW]
  simp only [wkEquiv, Equiv.coe_fn_symm_mk]
  rw [h1, h2, h3, h4]

variable {W : Type} [Fintype W] [DecidableEq W] {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- The decoded registers of the blocks with their environments. -/
abbrev DU (W Eb : Type) : Type := (W → F2) × (W → MRb × (ECQ2 → Eb))

/-- The row of the decoder of the blocks at the decoded register `u`, without the
environments. -/
noncomputable def dRow (bit : W → Bool) (u : DU W Eb) (y : W × ECQ2 → F2) : ℂ :=
  ∏ b, (mfCodeOf (bit b)).D (u.1 b, (u.2 b).1) fun x => y (b, x)

/-- The environments of the decoded register `u`. -/
def envOf (u : DU W Eb) : W × ECQ2 → Eb := fun p => (u.2 p.1).2 p.2

omit [DecidableEq W] in
/-- The decoder of the blocks with their environments: the decoder of the blocks without the
environments, and the identity on the environments. -/
theorem fDec_grp (bit : W → Bool) (e : W × ECQ2 → Eb) (u : DU W Eb) (y : W × ECQ2 → F2)
    (ε : W × ECQ2 → Eb) :
    BlockCode.fDec (mfCode.codeE bit e) u (CompiledEC.grp W ECQ2 Eb (y, ε)) =
      dRow bit u y * if envOf u = ε then 1 else 0 := by
  have e1 : BlockCode.fDec (mfCode.codeE bit e) u (CompiledEC.grp W ECQ2 Eb (y, ε)) =
      ∏ b, ((mfCodeOf (bit b)).D (u.1 b, (u.2 b).1) (fun x => y (b, x)) *
        (1 : Matrix (ECQ2 → Eb) (ECQ2 → Eb) ℂ) (u.2 b).2 (fun x => ε (b, x))) := rfl
  have hiff : (∀ b, (u.2 b).2 = fun x => ε (b, x)) ↔ envOf u = ε :=
    ⟨fun h => funext fun p => congrFun (h p.1) p.2, fun h b => h ▸ rfl⟩
  rw [e1, Finset.prod_mul_distrib]
  simp only [Matrix.one_apply, Fintype.prod_boole, hiff]
  rfl

/-- **The decoded entries of a gadget**: the row of the decoder of the output against the
environment slice of the operator applied to the conjugate row of the decoder of the input. -/
theorem fDec_conj_gOp_apply (bit : W → Bool) (e : W × ECQ2 → Eb)
    (Ch : Matrix ((W × ECQ2 → F2) × (W × ECQ2 → Eb)) ((W × ECQ2 → F2) × (W × ECQ2 → Eb)) ℂ)
    (u' u : DU W Eb) :
    (BlockCode.fDec (mfCode.codeE bit e) * CompiledEC.gOp Ch *
        (BlockCode.fDec (mfCode.codeE bit e))ᴴ) u' u =
      ∑ y, dRow bit u' y *
        (EnvSlice.esl (envOf u') (envOf u) Ch *ᵥ fun y' => star (dRow bit u y')) y := by
  set G := CompiledEC.grp W ECQ2 Eb
  set R : Matrix (DU W Eb) ((W × ECQ2 → F2) × (W × ECQ2 → Eb)) ℂ :=
    Matrix.of fun u p => dRow bit u p.1 * if envOf u = p.2 then 1 else 0
  have hR : BlockCode.fDec (mfCode.codeE bit e) = R.submatrix id G.symm := by
    ext u z
    have h := fDec_grp bit e u (G.symm z).1 (G.symm z).2
    rw [show ((G.symm z).1, (G.symm z).2) = G.symm z from rfl, Equiv.apply_symm_apply] at h
    rw [h]
    rfl
  rw [hR, CompiledEC.gOp, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv,
    submatrix_id_id]
  have hs : ∀ (P : Prop) [Decidable P] (a : ℂ),
      star (if P then a else 0) = if P then star a else 0 :=
    fun P _ a => by split_ifs <;> simp
  simp only [Matrix.mul_apply, conjTranspose_apply, Fintype.sum_prod_type, R, of_apply, mul_ite,
    ite_mul, mul_one, mul_zero, zero_mul, hs, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
    EnvSlice.esl, Matrix.mulVec, dotProduct, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

omit [DecidableEq W] [Fintype Eb] [DecidableEq Eb] in
/-- A nonzero row of the decoder of the blocks has a nonzero entry of the code of the data wires
of every block. -/
theorem dRow_ne_zero {bit : W → Bool} {u : DU W Eb} {y : W × ECQ2 → F2}
    (h : dRow bit u y ≠ 0) (b : W) :
    (if bit b then repCode else MemTower.sCodeF).D (u.1 b, (u.2 b).1.1) (datW b y) ≠ 0 := by
  have h1 := Finset.prod_ne_zero_iff.1 h b (Finset.mem_univ b)
  have e : (mfCodeOf (bit b)).D (u.1 b, (u.2 b).1) (fun x => y (b, x)) =
      (if bit b then repCode else MemTower.sCodeF).D (u.1 b, (u.2 b).1.1) (datW b y) *
        (1 : Matrix Wk Wk ℂ) (u.2 b).1.2 (wkEquiv.symm fun x => y (b, x)).2 := rfl
  exact left_ne_zero_of_mul (e ▸ h1)

/-- The decoder of the repetition code relabels the words. -/
theorem repCode_D_eq_ite (x : F2 × (MemTower.κS → F2)) (d : Fin 7 → F2) :
    repCode.D x d = if d = repEq.symm x then 1 else 0 := by
  change (1 : Matrix (F2 × (MemTower.κS → F2)) (F2 × (MemTower.κS → F2)) ℂ) x (repEq d) = _
  rw [Matrix.one_apply]
  exact if_congr (by rw [Equiv.eq_symm_apply]; exact eq_comm) rfl rfl

omit [DecidableEq W] [Fintype Eb] [DecidableEq Eb] in
/-- A nonzero row of the decoder decodes a block of a bit into the majority and the syndrome of
its data word. -/
theorem rep_of_dRow {bit : W → Bool} {c : W} (hc : bit c = true) {u : DU W Eb}
    {y : W × ECQ2 → F2} (h : dRow bit u y ≠ 0) :
    u.1 c = maj7 (datW c y) ∧ synE.symm (u.2 c).1.1 = syn7 (datW c y) := by
  have h1 := dRow_ne_zero h c
  simp only [hc, ↓reduceIte, repCode_D_eq_ite] at h1
  have hd : datW c y = repEq.symm (u.1 c, (u.2 c).1.1) := by
    by_contra hne
    exact h1 (ite_eq_right hne)
  have he := congrArg repEq hd
  rw [Equiv.apply_symm_apply] at he
  have he' : repEq (datW c y) = (maj7 (datW c y), synE (syn7 (datW c y))) := rfl
  rw [he'] at he
  obtain ⟨h1, h2⟩ := Prod.mk.inj he
  exact ⟨h1.symm, by rw [← h2, Equiv.symm_apply_apply]⟩

omit [DecidableEq W] [Fintype Eb] [DecidableEq Eb] in
/-- A nonzero row of the decoder decodes a block of a qubit into the decoded bit of its data
word. -/
theorem decodeBit_of_dRow {bit : W → Bool} {q : W} (hq : bit q = false) {u : DU W Eb}
    {y : W × ECQ2 → F2} (h : dRow bit u y ≠ 0) : decodeBit (datW q y) = u.1 q := by
  have h1 := dRow_ne_zero h q
  simp only [hq, Bool.false_eq_true, ↓reduceIte] at h1
  exact decodeBit_of_sCodeF_D_ne_zero h1

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The row of the decoder along the data word of a block of a qubit** is the row of the
decoder of the Steane code times a scalar. -/
theorem dRow_setD {bit : W → Bool} {q : W} (hq : bit q = false) (u : DU W Eb)
    (x : W × ECQ2 → F2) : ∃ K : ℂ, ∀ d,
      dRow bit u (setD q d x) = MemTower.sCodeF.D (u.1 q, (u.2 q).1.1) d * K := by
  refine ⟨(1 : Matrix Wk Wk ℂ) (u.2 q).1.2 (wkEquiv.symm fun x' => x (q, x')).2 *
    ∏ b ∈ {q}ᶜ, (mfCodeOf (bit b)).D (u.1 b, (u.2 b).1) fun x' => x (b, x'), fun d => ?_⟩
  rw [dRow, Fintype.prod_eq_mul_prod_compl q, ← mul_assoc]
  have hrest : ∀ b ∈ ({q}ᶜ : Finset W),
      (mfCodeOf (bit b)).D (u.1 b, (u.2 b).1) (fun x' => setD q d x (b, x')) =
        (mfCodeOf (bit b)).D (u.1 b, (u.2 b).1) fun x' => x (b, x') := by
    intro b hb
    have hbq : b ≠ q := by simpa using hb
    congr 1
    funext x'
    exact setD_of_ne (fun i h => hbq (congrArg Prod.fst h)) d x
  rw [Finset.prod_congr rfl hrest]
  have hq' : (mfCodeOf (bit q)).D (u.1 q, (u.2 q).1) (fun x' => setD q d x (q, x')) =
      MemTower.sCodeF.D (u.1 q, (u.2 q).1.1) (fun i => setD q d x (q, dW i)) *
        (1 : Matrix Wk Wk ℂ) (u.2 q).1.2 (wkEquiv.symm fun x' => setD q d x (q, x')).2 := by
    rw [hq]
    rfl
  have hd : (fun i => setD q d x (q, dW i)) = d := funext (setD_dW q d x)
  have hw : (wkEquiv.symm fun x' => setD q d x (q, x')).2 = (wkEquiv.symm fun x' => x (q, x')).2 :=
    wkEquiv_symm_snd_eq fun b hb => setD_of_ne (fun i h => hb i (congrArg Prod.snd h)) d x
  rw [hq', hd, hw]

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The conjugate row of the decoder at a register passing the filters** is a state of the
block `q` within `rq` errors of its logical value and of the block `c` within `rc` of its
bit. -/
theorem star_dRow_mem {bit : W → Bool} {q c : W} (hq : bit q = false) (hc : bit c = true)
    {u : DU W Eb} {rq rc : ℕ} (hpq : sPass rq (u.2 q).1.1)
    (hpc : repWt (synE.symm (u.2 c).1.1) ≤ rc) :
    (fun y => star (dRow bit u y)) ∈
      cyl q (Pq (u.1 q) rq) ⊓ suppSub fun x => RepOK (u.1 c) rc (datW c x) := by
  refine ⟨fun x => ?_, fun y hy => ?_⟩
  · obtain ⟨K, hK⟩ := dRow_setD hq u x
    have e : (fun d => star (dRow bit u (setD q d x))) =
        star K • fun d => star (MemTower.sCodeF.D (u.1 q, (u.2 q).1.1) d) := by
      funext d
      rw [hK, star_mul', Pi.smul_apply, smul_eq_mul, mul_comm]
    change (fun d => star (dRow bit u (setD q d x))) ∈ _
    rw [e]
    exact Submodule.smul_mem _ _ (star_sCodeF_D_mem_Pq _ hpq)
  · have h0 : dRow bit u y ≠ 0 := fun h0 => hy (by simp [h0])
    obtain ⟨h1, h2⟩ := rep_of_dRow hc h0
    exact ⟨h1.symm, by rw [← h2]; exact hpc⟩

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The rows of the decoder at the registers that are not the copy of the input are
orthogonal to the outputs of the copy gadget.** -/
theorem sum_dRow_mul_eq_zero {bit : W → Bool} {q c : W} (hq : bit q = false)
    (hc : bit c = true) {lq lc : F2} {w : ℕ} {ψ : (W × ECQ2 → F2) → ℂ}
    (hψ : ψ ∈ cyl q (Pout lq w) ⊓ suppSub fun y => RepOK (lc + lq) w (datW c y))
    {u : DU W Eb} (hu : ¬ (u.1 q = lq ∧ sPass w (u.2 q).1.1 ∧ u.1 c = lc + lq ∧
      repWt (synE.symm (u.2 c).1.1) ≤ w)) :
    ∑ y, dRow bit u y * ψ y = 0 := by
  obtain ⟨hψq, hψc⟩ := hψ
  by_cases hs : sPass w (u.2 q).1.1
  · refine Finset.sum_eq_zero fun y _ => ?_
    by_contra h0
    have hd := left_ne_zero_of_mul h0
    obtain ⟨hc1, hc2⟩ := rep_of_dRow hc hd
    obtain ⟨hr1, hr2⟩ := hψc y (right_ne_zero_of_mul h0)
    have hq2 : decodeBit (datW q y) = lq :=
      (hψq y).2 (datW q y) (by
        change ψ (setD q (datW q y) y) ≠ 0
        rw [setD_datW]
        exact right_ne_zero_of_mul h0)
    exact hu ⟨(decodeBit_of_dRow hq hd).symm.trans hq2, hs, hc1.trans hr1, hc2 ▸ hr2⟩
  · rw [sum_eq_sum_setD q]
    refine Finset.sum_eq_zero fun x _ => ?_
    obtain ⟨K, hK⟩ := dRow_setD hq u x
    have e : ∑ d, dRow bit u (setD q d x) * ψ (setD q d x) =
        K * ∑ d, MemTower.sCodeF.D (u.1 q, (u.2 q).1.1) d * ψ (setD q d x) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun d _ => by rw [hK]; ring
    rw [e, sum_sCodeF_D_mul_eq_zero (hψq x).1 _ hs, mul_zero]

open Classical in
/-- **The filter of a block of a qubit with environments** keeps the syndromes of the errors of
weight at most `m`. -/
theorem one_kronecker_filt_ecQ (e₀ : ECQ2 → Eb) (m : ℕ) :
    (1 : Matrix F2 F2 ℂ) ⊗ₖ ((mfCode.code false).envExt (ECQ2 → Eb) e₀).filt m =
      diagonal fun x => if sPass m x.2.1.1 then 1 else 0 := by
  ext ⟨l, ⟨⟨σ, w⟩, e⟩⟩ ⟨l', ⟨⟨σ', w'⟩, e'⟩⟩
  simp [BlockCode.envExt, mfCode, mfCodeOf, BlockCode.onReg, MemTower.sCodeF, Stab.blockCode,
    Pauli.syndromeFilter, Matrix.one_apply, diagonal_apply, sPass]
  split_ifs <;> simp_all

omit [Fintype W] in
/-- The locations of the gadget of a location act on the blocks of its wires. -/
theorem supp_gad_subset (k : WLoc W) (l : ℕ) :
    ((mfGad W).gad k l).supp ⊆ k.supp ×ˢ univ := by
  change ((gadL k).getD l (WLoc.idle ∅)).supp ⊆ _
  rcases getD_mem_or (gadL k) l (WLoc.idle ∅) with h | h
  · exact supp_subset_of_mem_gadL h
  · rw [h]
    exact Finset.empty_subset _

/-- **The gadget of a location acts, grouped by block, on the blocks of the location.** -/
theorem isSupportedOn_gOp_chain_gad (k : WLoc W)
    (f : ℕ → KFam ((W × ECQ2 → F2) × (W × ECQ2 → Eb))) (a0 N : ℕ)
    (hloc : ∀ l ≤ N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) ((mfGad W).gad k l).supp)
    (p : (KFam.chain f a0 (N + 1)).idx) :
    Matrix.IsSupportedOn (X := fun _ : W => (ECQ2 → F2) × (ECQ2 → Eb))
      (CompiledEC.gOp ((KFam.chain f a0 (N + 1)).op p)) k.supp :=
  CompiledEC.isSupportedOn_gOp (T := k.supp ×ˢ univ)
    (DepthOne.isBlockLocal_chain f a0 (N + 1)
      (fun i hi x => Matrix.IsSupportedOn.mono (hloc i (by omega) x) (supp_gad_subset k i))
      _ le_rfl p)
    fun x hx => (Finset.mem_product.1 hx).1

/-- **The filters of several blocks, each diagonal in decoded coordinates, are diagonal.** -/
theorem one_kronecker_fFilt_eq_diag {B Y Lb Rb : Type} [Fintype B] [DecidableEq B]
    [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
    (Q : B → BlockCode Y Lb Rb) (S : Finset B) (P : B → ℕ → Lb × Rb → Prop)
    [∀ b m x, Decidable (P b m x)]
    (hP : ∀ b ∈ S, ∀ m, (1 : Matrix Lb Lb ℂ) ⊗ₖ (Q b).filt m =
      diagonal fun x => if P b m x then 1 else 0) (r : B → ℕ) :
    (1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ BlockCode.fFilt Q S r =
      diagonal fun u => if ∀ b ∈ S, P b (r b) (u.1 b, u.2 b) then 1 else 0 := by
  rw [BlockCode.one_kronecker_fFilt]
  have hd : ∀ b, (1 : Matrix Lb Lb ℂ) ⊗ₖ (if b ∈ S then (Q b).filt (r b) else 1) =
      diagonal fun x => if b ∈ S → P b (r b) x then 1 else 0 := by
    intro b
    by_cases hb : b ∈ S
    · simp only [hb, ↓reduceIte, true_imp_iff]
      exact hP b hb (r b)
    · simp only [hb, ↓reduceIte, false_imp_iff, one_kronecker_one, diagonal_one]
  simp only [hd]
  ext u u'
  simp only [submatrix_apply, piKron_apply, diagonal_apply]
  by_cases huu : u = u'
  · subst huu
    simp only [↓reduceIte]
    rw [Fintype.prod_boole]
    simp only [Equiv.arrowProdEquivProdArrow, Equiv.coe_fn_symm_mk]
  · rw [ite_eq_right huu]
    have : ∃ b, (Equiv.arrowProdEquivProdArrow B (fun _ => Lb) (fun _ => Rb)).symm u b ≠
        (Equiv.arrowProdEquivProdArrow B (fun _ => Lb) (fun _ => Rb)).symm u' b := by
      by_contra hc
      push Not at hc
      exact huu ((Equiv.arrowProdEquivProdArrow B _ _).symm.injective (funext hc))
    obtain ⟨b, hb⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ b) (ite_eq_right hb)

/-- **An operator on blocks that moves the logical values by `π`, acting on the blocks of `T`,
is a sum over the values of `T` of the gate `π` reading them, times operators on the
syndromes.** -/
theorem exists_eq_sum_permM_projOn_of_isBlockLocal {R : Type} {T : Finset W}
    {π : (W → F2) → W → F2} (hπoff : ∀ x w, w ∉ T → π x w = x w)
    (hπon : ∀ x x', (∀ w ∈ T, x w = x' w) → ∀ w ∈ T, π x w = π x' w)
    {M : Matrix ((W → F2) × (W → R)) ((W → F2) × (W → R)) ℂ} (hM : IsBlockLocal M T)
    (hz : ∀ u' u, u'.1 ≠ π u.1 → M u' u = 0) :
    ∃ A : Lab T → Matrix (W → R) (W → R) ℂ,
      M = ∑ s, (DepthOne.permM π * projOn T s) ⊗ₖ A s := by
  refine ⟨fun s => Matrix.of fun ρ' ρ => M (π s.val, ρ') (s.val, ρ), ?_⟩
  ext ⟨x', ρ'⟩ ⟨x, ρ⟩
  rw [Matrix.sum_apply]
  simp only [kroneckerMap_apply, of_apply, projOn, mul_diagonal, DepthOne.permM_apply]
  rw [Finset.sum_eq_single (labOf T x) (fun s _ hs => by rw [ite_eq_right (Ne.symm hs)]; simp)
    (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl, mul_one]
  by_cases hx : x' = π x
  · subst hx
    rw [ite_eq_left rfl, one_mul]
    set x₀ := (labOf T x).val
    have hx₀ : ∀ w ∈ T, x w = x₀ w := fun w hw => (ite_eq_left hw).symm
    exact hM.apply_eq (σ := fun w => (π x w, ρ' w)) (τ := fun w => (x w, ρ w))
      (σ' := fun w => (π x₀ w, ρ' w)) (τ' := fun w => (x₀ w, ρ w))
      (fun v hv => by rw [hπon x x₀ hx₀ v hv]) (fun v hv => by rw [hx₀ v hv])
      fun v hv => by rw [hπoff x v hv, hπoff x₀ v hv]; simp
  · rw [ite_eq_right hx, zero_mul]
    exact hz (x', ρ') (x, ρ) hx

omit [Fintype W] [DecidableEq W] in
/-- The code of a block with environments. -/
theorem codeE_eq {bit : W → Bool} (e : W × ECQ2 → Eb) {w : W} {b : Bool} (h : bit w = b) :
    mfCode.codeE bit e w = (mfCode.code b).envExt (ECQ2 → Eb) fun x => e (w, x) := by
  simp only [WCode.codeE, h]

/-- The filter predicate of the blocks of the copy gadget. -/
def cpPass (q : W) (b : W) (m : ℕ) (x : F2 × (MRb × (ECQ2 → Eb))) : Prop :=
  (b = q → sPass m x.2.1.1) ∧ (b ≠ q → repWt (synE.symm x.2.1.1) ≤ m)

end Decoded

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **The measurement-free copy of a qubit onto a bit is correct with at most one fault**
(Gottesman, Section 15.3.1, Figure 15.4). -/
theorem gadOK_copy {bit : W → Bool} (q c : W) (h : (WLoc.copy q c).Ok bit) :
    GadOK bit (WLoc.copy q c) := by
  intro Eb _ _ e f a0 F hloc hid p
  have : ∀ b m x, Decidable (cpPass (Eb := Eb) q b m x) := fun _ _ _ => Classical.dec _
  let : DecidableEq ((W → F2) × (W → MRb × (ECQ2 → Eb))) := instDecidableEqProd
  obtain ⟨hq, hc⟩ : bit q = false ∧ bit c = true := h
  have hqc : q ≠ c := fun h' => by rw [h', hc] at hq; exact Bool.noConfusion hq
  set Q := mfCode.codeE bit e
  set Ch := (KFam.chain f a0 ((mfGad W).M + 1)).op p
  set X := BlockCode.fDec Q * CompiledEC.gOp Ch * (BlockCode.fDec Q)ᴴ with hXdef
  have hsupp : Matrix.IsSupportedOn (X := fun _ : W => (ECQ2 → F2) × (ECQ2 → Eb))
      (CompiledEC.gOp Ch) {q, c} :=
    isSupportedOn_gOp_chain_gad (WLoc.copy q c) f a0 _ hloc p
  have hX : IsBlockLocal X {q, c} := BlockCode.isBlockLocal_fDec_conj Q hsupp
  have hM : (mfGad W).M + 1 = vList.length + 113 := by
    change vList.length + 112 + 1 = vList.length + 113
    omega
  have hent : ∀ r : W → ℕ, r q + r c + F.card ≤ 1 → ∀ u' u : DU W Eb,
      sPass (r q) (u.2 q).1.1 → repWt (synE.symm (u.2 c).1.1) ≤ r c → X u' u ≠ 0 →
      u'.1 q = u.1 q ∧ sPass (r q + r c + F.card) (u'.2 q).1.1 ∧ u'.1 c = u.1 c + u.1 q ∧
        repWt (synE.symm (u'.2 c).1.1) ≤ r q + r c + F.card := by
    intro r hr u' u hpq hpc hX0
    by_contra hbad
    apply hX0
    rw [hXdef, fDec_conj_gOp_apply]
    have hN := esl_chain_mem_aSet (WLoc.copy q c) f a0 F hloc hid p (envOf u') (envOf u)
    rw [show Submodule.span ℂ (prodSet (aSet (WLoc.copy q c) F) ((mfGad W).M + 1)) =
      Submodule.span ℂ (prodSet (aSet (WLoc.copy q c) F) (vList.length + 113)) by rw [hM]] at hN
    have hφ := star_dRow_mem (Eb := Eb) hq hc hpq hpc
    exact sum_dRow_mul_eq_zero hq hc (mulVec_mem_of_mem_span_copy hqc hr hN hφ.1 hφ.2) hbad
  have hfilt := one_kronecker_fFilt_eq_diag Q {q, c} (cpPass q) (fun b hb m => by
    rcases Finset.mem_insert.1 hb with h | h
    · classical
      rw [h, show Q q = _ from codeE_eq e hq, one_kronecker_filt_ecQ]
      congr 1
      funext x
      exact if_congr (by simp [cpPass]) rfl rfl
    · rw [Finset.mem_singleton.1 h, show Q c = _ from codeE_eq e hc, one_kronecker_filt_ecB]
      congr 1
      funext x
      exact if_congr (by simp [cpPass, hqc.symm]) rfl rfl)
  have hpass : ∀ r : W → ℕ, ∀ u : DU W Eb,
      (∀ b ∈ ({q, c} : Finset W), cpPass q b (r b) (u.1 b, u.2 b)) →
        sPass (r q) (u.2 q).1.1 ∧ repWt (synE.symm (u.2 c).1.1) ≤ r c := fun r u hu =>
    ⟨(hu q (by simp)).1 rfl, (hu c (by simp)).2 hqc.symm⟩
  refine ⟨hsupp, fun r hr => ?_, fun r hr => ?_⟩
  · have hr' : r q + r c + F.card ≤ 1 := by
      have h' : ∑ b ∈ ({q, c} : Finset W), r b + F.card ≤ 1 := hr
      rwa [Finset.sum_pair hqc] at h'
    change ((1 : Matrix (W → F2) (W → F2) ℂ) ⊗ₖ
      BlockCode.fFilt Q {q, c} fun _ => ∑ b ∈ ({q, c} : Finset W), r b + F.card) * X *
        ((1 : Matrix (W → F2) (W → F2) ℂ) ⊗ₖ BlockCode.fFilt Q {q, c} r) =
      X * ((1 : Matrix (W → F2) (W → F2) ℂ) ⊗ₖ BlockCode.fFilt Q {q, c} r)
    rw [hfilt, hfilt, Finset.sum_pair hqc]
    ext u' u
    rw [mul_diagonal, diagonal_mul, mul_diagonal]
    by_cases h0 : X u' u = 0
    · simp [h0]
    by_cases hu : ∀ b ∈ ({q, c} : Finset W), cpPass q b (r b) (u.1 b, u.2 b)
    · obtain ⟨-, h2, -, h4⟩ := hent r hr' u' u (hpass r u hu).1 (hpass r u hu).2 h0
      rw [ite_eq_left (fun b hb => ?_), one_mul]
      rcases Finset.mem_insert.1 hb with h | h
      · rw [h]
        exact ⟨fun _ => h2, fun hne => absurd rfl hne⟩
      · rw [Finset.mem_singleton.1 h]
        exact ⟨fun hcq => absurd hcq hqc.symm, fun _ => h4⟩
    · rw [ite_eq_right hu, mul_zero, mul_zero]
  · have hr' : r q + r c + F.card ≤ 1 := by
      have h' : ∑ b ∈ ({q, c} : Finset W), r b + F.card ≤ 1 := hr
      rwa [Finset.sum_pair hqc] at h'
    change ∃ A : Lab ({q, c} : Finset W) → Matrix (W → MRb × (ECQ2 → Eb))
        (W → MRb × (ECQ2 → Eb)) ℂ,
      X * ((1 : Matrix (W → F2) (W → F2) ℂ) ⊗ₖ BlockCode.fFilt Q {q, c} r) =
        ∑ s, (DepthOne.permM (cnotMap q c) * projOn {q, c} s) ⊗ₖ A s
    have hMl : IsBlockLocal
        (X * ((1 : Matrix (W → F2) (W → F2) ℂ) ⊗ₖ BlockCode.fFilt Q {q, c} r)) {q, c} :=
      hX.mul (isBlockLocal_kronecker (Matrix.isSupportedOn_one _)
        (BlockCode.fFilt_supp Q _ r))
    refine exists_eq_sum_permM_projOn_of_isBlockLocal (π := cnotMap q c)
      (fun x w hw => ?_) (fun x x' hxx w hw => ?_) hMl fun u' u hne => ?_
    · exact Function.update_of_ne (fun h => hw (by simp [h])) _ _
    · rcases Finset.mem_insert.1 hw with h | h
      · rw [h, cnotMap, cnotMap, Function.update_of_ne hqc, Function.update_of_ne hqc]
        exact hxx q (by simp)
      · rw [Finset.mem_singleton.1 h, cnotMap, cnotMap, Function.update_self,
          Function.update_self, hxx c (by simp), hxx q (by simp)]
    · rw [hfilt, mul_diagonal]
      by_contra h0
      have hX0 := left_ne_zero_of_mul h0
      have hu : ∀ b ∈ ({q, c} : Finset W), cpPass q b (r b) (u.1 b, u.2 b) := by
        by_contra hcon
        exact right_ne_zero_of_mul h0 (ite_eq_right hcon)
      obtain ⟨h1, -, h3, -⟩ := hent r hr' u' u (hpass r u hu).1 (hpass r u hu).2 hX0
      refine hne (funext fun w => ?_)
      by_cases hwc : w = c
      · rw [hwc, h3, cnotMap, Function.update_self]
      by_cases hwq : w = q
      · rw [hwq, h1, cnotMap, Function.update_of_ne hqc]
      have hw : w ∉ ({q, c} : Finset W) := by simp [hwq, hwc]
      rw [cnotMap, Function.update_of_ne hwc]
      by_contra hne'
      exact hX0 (hX.1 (fun b => (u'.1 b, u'.2 b)) (fun b => (u.1 b, u.2 b))
        ⟨w, hw, fun e => hne' (congrArg Prod.fst e)⟩)

end MFGad

end HilbertMB
