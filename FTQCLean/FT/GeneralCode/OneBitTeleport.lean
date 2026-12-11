/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HilbertCliffordMeasurement

/-!
# Composing fault-tolerant gadgets: one-bit teleportation through a prepared ancilla

The proof of Theorem 13.3 builds the non-Clifford gate from three fault-tolerant gadgets: a
fault-tolerant preparation of an ancilla (Lemma 13.5), a logical measurement and a Clifford
correction, and then says that "putting together three fault-tolerant gadgets once again implies
that the full gadget satisfies the GPP and the GCP". This file proves that composition step for
the general definitions of Section 10.2 (`QCode.IdealDecoder`), for any code, with every component
an arbitrary branch satisfying the fault-tolerance properties (no circuit structure, no Pauli
branches): a preparation branch (PPP, PCP), a two-block gate branch (multi-block GPP, GCP), a
measurement branch with a rank-one logical projector (MCP), and a gate branch for the correction
(GPP, GCP).

## The calculus of corrupted encoders

The key tool is the reconstruction of filtered states from the ideal decoder
(`QCode.IdealDecoder.exists_reconstruct`). It turns each property into an operator identity on
corrupted encoders `E enc`, `E` an error on few sites:

* `QCode.IdealDecoder.IsFTPrep.exists_eq`: a prepared state is `G enc v`;
* `QCode.IdealDecoder.IsFTGate.exists_mul_enc`: `op E enc = G enc U`;
* `QCode.IdealDecoder.IsFTBlockGate.exists_mul_blockEnc`: `op E (⨂ enc) = W (⨂ enc) U` with `W` a
  sum of products of errors on the blocks (through `exists_block_reconstruct`);
* `QCode.IdealDecoder.IsFTMeas.mul_enc_mul_proj`: `K E enc Pl = K E enc`;

and conversely `QCode.IdealDecoder.isFTGate_of_forall_mul_enc` recovers GPP and GCP from the
operator identity.

## Main results

* `QCode.IdealDecoder.IsFTGate.isFTPrep_mulVec`: a gate branch after a preparation branch is a
  preparation branch of the transformed state (faults add up).
* `QCode.IdealDecoder.oneBitTeleport_isFTGate` (**one-bit gate teleportation from fault-tolerant
  gadgets**): data on block `0`, a prepared ancilla `φ` (PPP/PCP for `m`) on block `1`, a two-block
  gate branch for `U₂`, a measurement branch `K` of block `1` for the projector `|l⟩⟨l|`, one row
  `ρ` of its residual, and a correction gate branch for `U_c`; if the logical circuit
  `U_c (I ⊗ ⟨l|) U₂ (· ⊗ m)` is `c V`, the composite branch satisfies GPP and GCP for `V` with the
  sum of the faults.

## Model

The two blocks are `Fin 2 → ∀ i, X i`. Inserting the ancilla next to the data is `injectTwo φ`
(`x ↦ x ⊗ φ`); reading block `1` with the covector `κ` is `contractTwo κ` (`I ⊗ ⟨κ|`). The
measurement branch `K : Matrix O (∀ i, X i) ℂ` has an arbitrary residual system `O`, and the
Kraus operators of the composite channel are indexed by its basis `ρ`.

## References

* Gottesman, *Surviving as a Quantum Computer in a Classical World*, Definitions 10.10–10.15,
  Protocol 13.1, Theorem 13.3 and its proof, Figure 13.6 (one-bit teleportation).
-/

open Finset Matrix

namespace QCode

/-! ### Two blocks: inserting and reading a block -/

section TwoBlocks

variable {Y Z : Type*}

/-- **Reading block `1` with a covector**: the operator `I ⊗ ⟨κ|` from two blocks to one. -/
def contractTwo [DecidableEq Y] (κ : Y → ℂ) : Matrix Y (Fin 2 → Y) ℂ :=
  Matrix.of fun x σ => if σ 0 = x then κ (σ 1) else 0

/-- **Inserting a state on block `1`**: the operator `x ↦ x ⊗ φ` from one block to two. -/
def injectTwo [DecidableEq Y] (φ : Y → ℂ) : Matrix (Fin 2 → Y) Y ℂ :=
  Matrix.of fun σ x => if σ 0 = x then φ (σ 1) else 0

theorem contractTwo_smul [DecidableEq Y] (a : ℂ) (κ : Y → ℂ) :
    contractTwo (a • κ) = a • contractTwo κ := by
  ext x σ
  simp only [contractTwo, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- The sums over two blocks as double sums. -/
theorem sum_fin_two_fun [Fintype Y] (f : (Fin 2 → Y) → ℂ) :
    ∑ σ, f σ = ∑ a, ∑ b, f ![a, b] := by
  rw [← (piFinTwoEquiv fun _ => Y).symm.sum_comp, Fintype.sum_prod_type]
  rfl

/-- **Reading block `1` of a product operator**: `(I ⊗ ⟨κ|) (A₀ ⊗ A₁) = A₀ (I ⊗ ⟨κ A₁|)`. -/
theorem contractTwo_mul_piKron [DecidableEq Y] [Fintype Y] [Fintype Z] [DecidableEq Z]
    (κ : Y → ℂ)
    (A : Fin 2 → Matrix Y Z ℂ) :
    contractTwo κ * Matrix.piKronecker A = A 0 * contractTwo (κ ᵥ* A 1) := by
  classical
  ext x τ
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin_two_fun]
  simp only [contractTwo, Matrix.of_apply, Matrix.piKronecker_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single (τ 0)]
    · simp only [↓reduceIte, vecMul, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    · intro b _ hb
      simp [Ne.symm hb]
    · simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by simp [ha]
  · simp

/-- **Inserting a prepared state**: `(B m) ⊗ ·` after `A` is `(A ⊗ B)` after `m ⊗ ·`. -/
theorem injectTwo_mulVec_mul [DecidableEq Y] [Fintype Y] [Fintype Z] [DecidableEq Z]
    (B : Matrix Y Z ℂ) (m : Z → ℂ) (A : Matrix Y Z ℂ) :
    injectTwo (B *ᵥ m) * A = Matrix.piKronecker ![A, B] * injectTwo m := by
  classical
  ext σ y
  rw [Matrix.mul_apply, Matrix.mul_apply, sum_fin_two_fun]
  simp only [injectTwo, Matrix.of_apply, Matrix.piKronecker_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [Finset.sum_eq_single (σ 0)]
  · rw [Finset.sum_eq_single y]
    · simp only [↓reduceIte, Matrix.mulVec, dotProduct, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    · intro a _ ha
      exact Finset.sum_eq_zero fun b _ => by simp [ha]
    · simp
  · intro a _ ha
    simp [Ne.symm ha]
  · simp

theorem piKron_fin_two_mul {W : Type*} [Fintype Z] (A B : Matrix Y Z ℂ)
    (C : Matrix Z W ℂ) :
    Matrix.piKronecker ![A, B] * Matrix.piKronecker (fun _ : Fin 2 => C) =
      Matrix.piKronecker ![A * C, B * C] := by
  rw [Matrix.piKronecker_mul]
  congr 1
  funext a
  fin_cases a <;> rfl

end TwoBlocks

/-! ### The calculus of corrupted encoders -/

section Calculus

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]

namespace IdealDecoder

variable (D : IdealDecoder C t L)

/-- A corrupted encoder maps into the filter of its error. -/
theorem mul_enc_mulVec_mem {r : ℕ} {E : Matrix (∀ i, X i) (∀ i, X i) ℂ}
    (hE : E ∈ ManyBody.weightAtMostOperators X r) (x : L → ℂ) :
    (E * D.enc.toMatrix) *ᵥ x ∈ filterSpace C r := by
  rw [← Matrix.mulVec_mulVec]
  exact mulVec_mem_filterSpace hE (D.enc.mulVec_mem x)

/-- **GPP and GCP from the corrupted encoders**: if for every error `E` on `w` sites with
`w + s ≤ t` the operator `op E enc` is a corrupted encoder `G enc U` with `G` on at most `w + s`
sites, then `op` is a gate branch for `U` with `s` faults. -/
theorem isFTGate_of_forall_mul_enc [Nonempty L] {U : Matrix L L ℂ}
    {op : Matrix (∀ i, X i) (∀ i, X i) ℂ} {s : ℕ}
    (h : ∀ w, w + s ≤ t → ∀ E ∈ ManyBody.weightAtMostOperators X w, ∃ G ∈
        ManyBody.weightAtMostOperators X (w + s),
      op * E * D.enc.toMatrix = G * D.enc.toMatrix * U) :
    D.IsFTGate U op s := by
  refine ⟨fun w hw ψ hψ => ?_, fun w hw => D.decodeCorrect_of_forall (by omega)
    fun E hE k => ?_⟩
  · rw [filterSpace_eq_errorRange D.enc] at hψ
    induction hψ using Submodule.span_induction with
    | mem φ hφ =>
      obtain ⟨E, hE, x, rfl⟩ := hφ
      obtain ⟨G, hG, hGE⟩ := h w hw E hE
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hGE, ← Matrix.mulVec_mulVec]
      exact D.mul_enc_mulVec_mem hG _
    | zero => simp
    | add v₁ v₂ _ _ h₁ h₂ =>
      rw [Matrix.mulVec_add]
      exact add_mem h₁ h₂
    | smul a v _ hv =>
      rw [Matrix.mulVec_smul]
      exact Submodule.smul_mem _ a hv
  · obtain ⟨G, hG, hGE⟩ := h w hw E hE
    obtain ⟨a, ha⟩ := D.exists_scalar_of_le hw hG k
    refine ⟨a, ?_⟩
    have h1 : D.dec.op k * (op * E * D.enc.toMatrix) = a • U := by
      rw [hGE, ← Matrix.mul_assoc, ← Matrix.mul_assoc, ha, Matrix.smul_mul, Matrix.one_mul]
    simpa only [Matrix.mul_assoc] using h1

/-- **A prepared state is a corrupted encoded state**: a preparation branch for `v` with `s ≤ t`
faults is `G enc v` for an error `G` on at most `s` sites. -/
theorem IsFTPrep.exists_eq [Nonempty L] {v : L → ℂ} {ψ : (∀ i, X i) → ℂ} {s : ℕ}
    (h : D.IsFTPrep v ψ s) (hs : s ≤ t) :
    ∃ G ∈ ManyBody.weightAtMostOperators X s, ψ = (G * D.enc.toMatrix) *ᵥ v := by
  obtain ⟨Y, hY, hrec⟩ := D.exists_reconstruct hs
  choose E hE hEY using hY
  choose c hc using h.pcp hs
  refine ⟨∑ k, c k • E k, Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hE k), ?_⟩
  conv_lhs => rw [hrec ψ (h.ppp hs)]
  rw [Matrix.sum_mul, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hc k, Matrix.mulVec_smul, hEY k, Matrix.smul_mul, Matrix.smul_mulVec]

/-- **A gate branch on a corrupted encoder is a corrupted encoder**: for a gate branch with `s`
faults for `U` and an error `E` on `w` sites with `w + s ≤ t`, `op E enc = G enc U` with `G` on at
most `w + s` sites. -/
theorem IsFTGate.exists_mul_enc [Nonempty L] {U : Matrix L L ℂ}
    {op : Matrix (∀ i, X i) (∀ i, X i) ℂ} {s : ℕ} (h : D.IsFTGate U op s) {w : ℕ}
    (hw : w + s ≤ t) {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈ ManyBody.weightAtMostOperators X
        w) :
    ∃ G ∈ ManyBody.weightAtMostOperators X (w + s), op * E * D.enc.toMatrix = G * D.enc.toMatrix *
        U := by
  obtain ⟨Y, hY, hrec⟩ := D.exists_reconstruct hw
  choose F hF hFY using hY
  obtain ⟨A, hA⟩ := h.gcp w hw
  have hfix : filterProj C w * (E * D.enc.toMatrix) = E * D.enc.toMatrix := by
    refine PauliFrame.matrix_eq_of_forall_mulVec fun v => ?_
    rw [← Matrix.mulVec_mulVec, filterProj_mulVec_eq_self_iff.mpr (D.mul_enc_mulVec_mem hE v)]
  choose a ha using fun j => D.exists_scalar_of_le (by omega) hE j
  have hdec : ∀ k, D.dec.op k * (op * E * D.enc.toMatrix) = (∑ j, A k j * a j) • U := by
    intro k
    calc D.dec.op k * (op * E * D.enc.toMatrix)
        = D.dec.op k * op * filterProj C w * (E * D.enc.toMatrix) := by
          rw [Matrix.mul_assoc (D.dec.op k * op), hfix]
          simp only [Matrix.mul_assoc]
      _ = ∑ j, A k j • (U * (D.dec.op j * E * D.enc.toMatrix)) := by
          rw [hA k, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.smul_mul, Matrix.mul_assoc, hfix]
      _ = (∑ j, A k j * a j) • U := by
          simp only [ha, Matrix.mul_smul, Matrix.mul_one, smul_smul, Finset.sum_smul]
  refine ⟨∑ k, (∑ j, A k j * a j) • F k,
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (hF k), ?_⟩
  refine PauliFrame.matrix_eq_of_forall_mulVec fun x => ?_
  have hmem : (op * E * D.enc.toMatrix) *ᵥ x ∈ filterSpace C (w + s) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    exact h.gpp w hw _ (D.mul_enc_mulVec_mem hE x)
  rw [hrec _ hmem, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show D.dec.op k *ᵥ ((op * E * D.enc.toMatrix) *ᵥ x) = (∑ j, A k j * a j) • (U *ᵥ x) by
      rw [Matrix.mulVec_mulVec, hdec, Matrix.smul_mulVec],
    hFY, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mulVec]

/-- **A gate branch after a preparation branch is a preparation branch** of the transformed
state, with the faults of both. -/
theorem IsFTGate.isFTPrep_mulVec [Nonempty L] {U : Matrix L L ℂ}
    {op : Matrix (∀ i, X i) (∀ i, X i) ℂ} {s : ℕ} (h : D.IsFTGate U op s) {v : L → ℂ}
    {ψ : (∀ i, X i) → ℂ} {sP : ℕ} (hP : D.IsFTPrep v ψ sP) :
    D.IsFTPrep (U *ᵥ v) (op *ᵥ ψ) (sP + s) := by
  have key : sP + s ≤ t → ∃ G ∈ ManyBody.weightAtMostOperators X (sP + s),
      op *ᵥ ψ = (G * D.enc.toMatrix) *ᵥ (U *ᵥ v) := by
    intro hs
    obtain ⟨G, hG, rfl⟩ := hP.exists_eq D (by omega)
    obtain ⟨G', hG', hGG⟩ := h.exists_mul_enc D hs hG
    refine ⟨G', hG', ?_⟩
    rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hGG, Matrix.mulVec_mulVec]
  refine ⟨fun hs => ?_, fun hs k => ?_⟩
  · obtain ⟨G, hG, hGψ⟩ := key hs
    rw [hGψ]
    exact D.mul_enc_mulVec_mem hG _
  · obtain ⟨G, hG, hGψ⟩ := key hs
    obtain ⟨a, ha⟩ := D.exists_scalar_of_le hs hG k
    refine ⟨a, ?_⟩
    rw [hGψ, Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ha, Matrix.smul_mulVec,
      Matrix.one_mulVec]

/-- **The MCP on corrupted encoders**: a measurement branch for the projector `Pl` with `s`
faults only sees the range of `Pl` on every corrupted encoder `E enc` with `E` on `f` sites,
`f + s ≤ t`. -/
theorem IsFTMeas.mul_enc_mul_proj [Nonempty L] {Pl : Matrix L L ℂ} (hPl : Pl * Pl = Pl)
    {O : Type*} {K : Matrix O (∀ i, X i) ℂ} {s : ℕ} (hK : D.IsFTMeas Pl K s) {f : ℕ}
    (hf : f + s ≤ t) {E : Matrix (∀ i, X i) (∀ i, X i) ℂ} (hE : E ∈ ManyBody.weightAtMostOperators X
        f) :
    K * E * D.enc.toMatrix * Pl = K * E * D.enc.toMatrix := by
  refine PauliFrame.matrix_eq_of_forall_mulVec fun x => ?_
  have hzero : K *ᵥ ((E * D.enc.toMatrix) *ᵥ (x - Pl *ᵥ x)) = 0 := by
    refine hK f hf _ (D.mul_enc_mulVec_mem hE _) fun k => ?_
    obtain ⟨a, ha⟩ := D.exists_scalar_of_le (by omega) hE k
    have h1 : D.dec.op k *ᵥ ((E * D.enc.toMatrix) *ᵥ (x - Pl *ᵥ x)) = a • (x - Pl *ᵥ x) := by
      rw [Matrix.mulVec_mulVec, ← Matrix.mul_assoc, ha, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [h1, Matrix.mulVec_smul, Matrix.mulVec_sub, Matrix.mulVec_mulVec, hPl, sub_self,
      smul_zero]
  rw [Matrix.mulVec_sub, Matrix.mulVec_sub, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
    sub_eq_zero] at hzero
  simp only [← Matrix.mulVec_mulVec] at hzero ⊢
  exact hzero.symm

end IdealDecoder

end Calculus

/-! ### Several blocks -/

section Blocks

variable {B : Type} [Fintype B] [DecidableEq B] {ι : Type} [Fintype ι] [DecidableEq ι]
  {X : ι → Type} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ}
  {L : Type} [Fintype L] [DecidableEq L]

namespace IdealDecoder

variable (D : IdealDecoder C t L)

/-- **The decoders on the blocks determine the filtered states of the blocks** (the multi-block
form of `exists_reconstruct`): for filters `r a ≤ t` there are corrupted encoders `Y a k` of the
blocks such that every state passing the filters is
`Ψ = ∑ k, (⨂ a, Y a (k a)) (⨂ a, D_{k a}) Ψ`. -/
theorem exists_block_reconstruct [Nonempty L] {r : B → ℕ} (hr : ∀ a, r a ≤ t) :
    ∃ Y : B → D.dec.Index → Matrix (∀ i, X i) L ℂ,
      (∀ a k, ∃ E ∈ ManyBody.weightAtMostOperators X (r a), Y a k = E * D.enc.toMatrix) ∧
        ∀ Ψ ∈ blockFilterSpace C r, Ψ = ∑ k : B → D.dec.Index,
          Matrix.piKronecker (fun a => Y a (k a)) *ᵥ ((D.blockDec B).op k *ᵥ Ψ) := by
  choose Y hY hrec using fun a => D.exists_reconstruct (hr a)
  refine ⟨Y, hY, fun Ψ hΨ => ?_⟩
  induction hΨ using Submodule.span_induction with
  | mem φ hφ =>
    obtain ⟨φ, hφ, rfl⟩ := hφ
    have hprod : ∀ k : B → D.dec.Index, Matrix.piKronecker (fun a => Y a (k a)) *ᵥ
        ((D.blockDec B).op k *ᵥ blockVec φ) =
          blockVec fun a => Y a (k a) *ᵥ (D.dec.op (k a) *ᵥ φ a) := by
      intro k
      rw [blockDec_op, piKron_mulVec_blockVec, piKron_mulVec_blockVec]
    simp only [hprod]
    have hsum := (blockVecML B (∀ i, X i)).map_sum
      (fun a (j : D.dec.Index) => Y a j *ᵥ (D.dec.op j *ᵥ φ a))
    simp only [blockVecML_apply] at hsum
    rw [← hsum]
    congr 1
    funext a
    exact hrec a (φ a) (hφ a)
  | zero => simp
  | add v w _ _ hv hw =>
    conv_lhs => rw [hv, hw]
    simp only [Matrix.mulVec_add, Finset.sum_add_distrib]
  | smul a v _ hv =>
    conv_lhs => rw [hv]
    simp only [Matrix.mulVec_smul, Finset.smul_sum]

/-- **A multi-block gate branch on corrupted encoders of the blocks is a corrupted encoder of
the blocks**: for a branch with `s` faults for `U` and an error `E` on at most `w a` sites of each
block `a`, `∑ w + s ≤ t`, `op E (⨂ enc) = W (⨂ enc) U` with `W` acting on at most `∑ w + s` sites
of every block. -/
theorem IsFTBlockGate.exists_mul_blockEnc [Nonempty L] {U : Matrix (B → L) (B → L) ℂ}
    {op : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ} {s : ℕ} (h : D.IsFTBlockGate U op s)
    {w : B → ℕ} (hw : ∑ a, w a + s ≤ t) {E : Matrix (B → ∀ i, X i) (B → ∀ i, X i) ℂ}
    (hE : E ∈ blockErrors X w) :
    ∃ W ∈ blockErrors X (fun _ : B => ∑ a, w a + s),
      op * E * blockEnc D.enc B = W * blockEnc D.enc B * U := by
  have hwa : ∀ a, w a ≤ t := fun a =>
    le_trans (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)) (by omega)
  obtain ⟨Y, hY, hrec⟩ := D.exists_block_reconstruct (B := B)
    (r := fun _ => ∑ a, w a + s) (fun _ => hw)
  choose F hF hFY using hY
  obtain ⟨A, hA⟩ := h.gcp w hw
  have hfix : blockFilterProj C w * (E * blockEnc D.enc B) = E * blockEnc D.enc B := by
    refine PauliFrame.matrix_eq_of_forall_mulVec fun v => ?_
    rw [← Matrix.mulVec_mulVec, blockFilterProj_mulVec_of_mem]
    rw [blockFilterSpace_eq_errorRange D.enc, ← Matrix.mulVec_mulVec]
    exact mulVec_mem_errorRange hE v
  choose a ha using fun j => D.blockDec_exists_scalar hwa hE j
  have hdec : ∀ k : B → D.dec.Index, (D.blockDec B).op k * (op * E * blockEnc D.enc B) =
      (∑ j, A k j * a j) • U := by
    intro k
    calc (D.blockDec B).op k * (op * E * blockEnc D.enc B)
        = (D.blockDec B).op k * op * blockFilterProj C w * (E * blockEnc D.enc B) := by
          rw [Matrix.mul_assoc ((D.blockDec B).op k * op), hfix]
          simp only [Matrix.mul_assoc]
      _ = ∑ j, A k j • (U * ((D.blockDec B).op j * E * blockEnc D.enc B)) := by
          rw [hA k, Matrix.sum_mul]
          refine Finset.sum_congr rfl fun j _ => ?_
          simp only [Matrix.smul_mul, Matrix.mul_assoc, hfix]
      _ = (∑ j, A k j * a j) • U := by
          simp only [ha, Matrix.mul_smul, Matrix.mul_one, smul_smul, Finset.sum_smul]
  refine ⟨∑ k : B → D.dec.Index, (∑ j, A k j * a j) • Matrix.piKronecker (fun b => F b (k b)),
    Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _
      (piKron_mem_blockErrors fun b => hF b (k b)), ?_⟩
  refine PauliFrame.matrix_eq_of_forall_mulVec fun x => ?_
  have hmem : (op * E * blockEnc D.enc B) *ᵥ x ∈ blockFilterSpace C (fun _ => ∑ a, w a + s) := by
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec]
    refine h.gpp w hw _ ?_
    rw [blockFilterSpace_eq_errorRange D.enc, ← Matrix.mulVec_mulVec]
    exact mulVec_mem_errorRange hE x
  have hY' : ∀ k : B → D.dec.Index, Matrix.piKronecker (fun b => Y b (k b)) =
      Matrix.piKronecker (fun b => F b (k b)) * blockEnc D.enc B := by
    intro k
    rw [blockEnc, Matrix.piKronecker_mul]
    congr 1
    funext b
    exact hFY b (k b)
  rw [hrec _ hmem, Matrix.sum_mul, Matrix.sum_mul, Matrix.sum_mulVec]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [show (D.blockDec B).op k *ᵥ ((op * E * blockEnc D.enc B) *ᵥ x) =
      (∑ j, A k j * a j) • (U *ᵥ x) by rw [Matrix.mulVec_mulVec, hdec, Matrix.smul_mulVec],
    hY', Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.smul_mulVec]

end IdealDecoder

end Blocks

/-! ### One-bit teleportation from fault-tolerant gadgets -/

section Teleport

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type} [∀ i, Fintype (X i)]
  [∀ i, DecidableEq (X i)] {C : QCode (∀ i, X i)} {t : ℕ} {L : Type} [Fintype L] [DecidableEq L]

namespace IdealDecoder

variable (D : IdealDecoder C t L)

/-- **Reading a measured block of a corrupted encoder of two blocks.** Let `K` be a measurement
branch with `s` faults for the rank-one projector `|l⟩⟨l|` and `ρ` a row of its residual. For
every `W` acting on at most `f` sites of each of two blocks, `f + s ≤ t`, reading block `1` with
`⟨ρ| K` after `W (enc ⊗ enc)` is `F enc (I ⊗ ⟨l|)` with `F` on at most `f` sites of block `0`. -/
theorem IsFTMeas.contractTwo_mul_blockEnc [Nonempty L] {l : L} {O : Type*}
    {K : Matrix O (∀ i, X i) ℂ} {s : ℕ} (hK : D.IsFTMeas (Matrix.single l l 1) K s) (ρ : O)
    {f : ℕ} (hf : f + s ≤ t) {W : Matrix (Fin 2 → ∀ i, X i) (Fin 2 → ∀ i, X i) ℂ}
    (hW : W ∈ blockErrors X (fun _ : Fin 2 => f)) :
    ∃ F ∈ ManyBody.weightAtMostOperators X f, contractTwo (K ρ) * W * blockEnc D.enc (Fin 2) =
      F * D.enc.toMatrix * contractTwo (Pi.single l 1) := by
  have hPl : (Matrix.single l l (1 : ℂ)) * Matrix.single l l 1 = Matrix.single l l 1 := by
    rw [Matrix.single_mul_single_same, mul_one]
  induction hW using Submodule.span_induction with
  | mem M hM =>
    obtain ⟨E, hE, rfl⟩ := hM
    have h1 := hK.mul_enc_mul_proj D hPl hf (hE 1)
    have hrow : K ρ ᵥ* (E 1 * D.enc.toMatrix) =
        (K * E 1 * D.enc.toMatrix) ρ l • (Pi.single l 1 : L → ℂ) := by
      funext y
      have e1 : (K ρ ᵥ* (E 1 * D.enc.toMatrix)) y =
          (K * E 1 * D.enc.toMatrix * Matrix.single l l (1 : ℂ)) ρ y := by
        rw [h1, Matrix.mul_assoc K, Matrix.mul_apply]
        rfl
      rw [e1, Matrix.mul_apply, Finset.sum_eq_single l]
      · by_cases hy : y = l
        · subst hy
          simp
        · simp [hy, Ne.symm hy]
      · intro b _ hb
        simp [Ne.symm hb]
      · simp
    refine ⟨(K * E 1 * D.enc.toMatrix) ρ l • E 0, Submodule.smul_mem _ _ (hE 0), ?_⟩
    rw [blockEnc, Matrix.mul_assoc, Matrix.piKronecker_mul, contractTwo_mul_piKron, hrow,
      contractTwo_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]
  | zero => exact ⟨0, zero_mem _, by simp⟩
  | add M N _ _ hM hN =>
    obtain ⟨F, hF, hMF⟩ := hM
    obtain ⟨F', hF', hNF⟩ := hN
    exact ⟨F + F', add_mem hF hF', by rw [Matrix.mul_add, Matrix.add_mul, hMF, hNF,
      Matrix.add_mul, Matrix.add_mul]⟩
  | smul c M _ hM =>
    obtain ⟨F, hF, hMF⟩ := hM
    exact ⟨c • F, Submodule.smul_mem _ c hF, by rw [Matrix.mul_smul, Matrix.smul_mul, hMF,
      Matrix.smul_mul, Matrix.smul_mul]⟩

/-- **One-bit gate teleportation from fault-tolerant gadgets** (the composition step of the proof
of Theorem 13.3, with the one-bit teleportation of Figure 13.6). The data is on block `0`.

* `φ`: a preparation branch with `sP` faults for the logical ancilla `m` (PPP, PCP), inserted on
  block `1`;
* `Gop`: a two-block gate branch with `sG` faults for `U₂` (multi-block GPP, GCP);
* `K`: a measurement branch of block `1` with `sM` faults for the projector `|l⟩⟨l|` (MCP), of
  which the row `ρ` of the residual is kept;
* `Cop`: a gate branch with `sC` faults for the correction `U_c` (GPP, GCP).

If the ideal logical circuit `U_c (I ⊗ ⟨l|) U₂ (· ⊗ m)` is `c V`, the composite branch
`Cop (I ⊗ ⟨ρ| K) Gop (· ⊗ φ)` satisfies GPP and GCP for `V` with `sP + sG + sM + sC` faults. -/
theorem oneBitTeleport_isFTGate [Nonempty L] {m : L → ℂ} {φ : (∀ i, X i) → ℂ} {sP : ℕ}
    (hP : D.IsFTPrep m φ sP) {U₂ : Matrix (Fin 2 → L) (Fin 2 → L) ℂ}
    {Gop : Matrix (Fin 2 → ∀ i, X i) (Fin 2 → ∀ i, X i) ℂ} {sG : ℕ}
    (hG : D.IsFTBlockGate U₂ Gop sG) {l : L} {O : Type*} {K : Matrix O (∀ i, X i) ℂ} {sM : ℕ}
    (hK : D.IsFTMeas (Matrix.single l l 1) K sM) (ρ : O) {Uc : Matrix L L ℂ}
    {Cop : Matrix (∀ i, X i) (∀ i, X i) ℂ} {sC : ℕ} (hC : D.IsFTGate Uc Cop sC)
    {V : Matrix L L ℂ} {c : ℂ}
    (hlog : Uc * contractTwo (Pi.single l 1) * U₂ * injectTwo m = c • V) :
    D.IsFTGate V (Cop * contractTwo (K ρ) * Gop * injectTwo φ) (sP + sG + sM + sC) := by
  refine D.isFTGate_of_forall_mul_enc fun w hw E hE => ?_
  obtain ⟨GP, hGP, rfl⟩ := hP.exists_eq D (by omega)
  -- the ancilla next to the data
  have hinj : injectTwo ((GP * D.enc.toMatrix) *ᵥ m) * (E * D.enc.toMatrix) =
      Matrix.piKronecker ![E, GP] * blockEnc D.enc (Fin 2) * injectTwo m := by
    rw [injectTwo_mulVec_mul, blockEnc, piKron_fin_two_mul]
  -- the two-block gate
  have hsum : ∑ a, (![w, sP] : Fin 2 → ℕ) a = w + sP := by simp [Fin.sum_univ_two]
  have hEb : Matrix.piKronecker ![E, GP] ∈ blockErrors X (![w, sP] : Fin 2 → ℕ) :=
    piKron_mem_blockErrors fun a => by fin_cases a <;> assumption
  obtain ⟨W, hW, hGW⟩ := hG.exists_mul_blockEnc D (by rw [hsum]; omega) hEb
  rw [hsum] at hW
  -- the measurement of block `1`
  obtain ⟨F, hF, hKF⟩ := hK.contractTwo_mul_blockEnc D ρ (f := w + sP + sG) (by omega) hW
  -- the correction
  obtain ⟨F', hF', hCF⟩ := hC.exists_mul_enc D (w := w + sP + sG) (by omega) hF
  refine ⟨c • F', Submodule.smul_mem _ _ (ManyBody.weightAtMostOperators_mono (by omega) hF'), ?_⟩
  set e : L → ℂ := Pi.single l 1
  calc Cop * contractTwo (K ρ) * Gop * injectTwo ((GP * D.enc.toMatrix) *ᵥ m) * E *
        D.enc.toMatrix
      = Cop * contractTwo (K ρ) * Gop *
          (injectTwo ((GP * D.enc.toMatrix) *ᵥ m) * (E * D.enc.toMatrix)) := by
        simp only [Matrix.mul_assoc]
    _ = Cop * contractTwo (K ρ) * (Gop * Matrix.piKronecker ![E, GP] * blockEnc D.enc (Fin 2)) *
          injectTwo m := by
        rw [hinj]
        simp only [Matrix.mul_assoc]
    _ = Cop * (contractTwo (K ρ) * W * blockEnc D.enc (Fin 2)) * U₂ * injectTwo m := by
        rw [hGW]
        simp only [Matrix.mul_assoc]
    _ = Cop * F * D.enc.toMatrix * (contractTwo e * U₂ * injectTwo m) := by
        rw [hKF]
        simp only [Matrix.mul_assoc]
    _ = F' * D.enc.toMatrix * (Uc * contractTwo e * U₂ * injectTwo m) := by
        rw [hCF]
        simp only [Matrix.mul_assoc]
    _ = c • F' * D.enc.toMatrix * V := by
        rw [hlog, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul]

end IdealDecoder

end Teleport

end QCode
