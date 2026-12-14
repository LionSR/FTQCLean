/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertBenign
import FTQCLean.FT.ExRec.HilbertSteaneMB

/-!
# Lemma 14.5 with a persistent environment shared by all blocks

`FTQCLean.FT.ExRec.HilbertMultiBlock` proves Lemma 14.5, Theorems 14.2 and 14.6 for multi-block
circuits with one persistent environment **per block**, and `FTQCLean.FT.ExRec.HilbertBlockCode`
and `FTQCLean.FT.ExRec.HilbertSteaneMB` discharge the correctness hypothesis for codes with no
environment at all. This file treats a single persistent environment `E` **shared by all blocks**
(Gottesman, Section 10.1.3 and Theorem 10.3: the adversary interacts the faulty locations with a
persistent ancilla), for the gate gadgets, the preparation and the measurement.

## The model

* **The environment as an extra block.** `HilbertMB.Layout.withEnv` adds to a layout a block
  `none` (the environment) acted on by **every** location, with an environment link from every
  location to the next. The physical register is `∀ o : Option B, EnvReg B E Y o`: the code blocks
  (`some b ↦ Y`) and the environment (`none ↦ E`). A gadget may act jointly on its blocks and on
  the shared environment; an EC gadget acts on its block only; the EC gadget of an environment
  link is the identity.
* **The simulation by a code with a shared environment** (`HilbertMB.BlockCode.mbSimEnv`). The
  \*-decoder is the product of the decoders of the blocks times the identity on `E`; the decoded
  register is the logical register `B → Lb` times the syndromes and the environment
  `(B → Rb) × E`. A gadget of a location is any trace-preserving map whose Kraus operators have
  all their **environment slices** `⟨e| K |e'⟩` (operators on the blocks,
  `HilbertMB.EnvSlice.psl`) satisfying the multi-block GPP and GCP with the number of faulty
  locations (the persistent-environment form of Theorem 10.3: the slices are combinations of
  gadget branches with faults at the faulty locations).

## Main statements

* `HilbertMB.Layout.withEnv`, `HilbertMB.Layout.withEnv_fed`: the layout with the shared
  environment.
* `HilbertMB.BlockCode.mbSimEnv_correct` (**Theorem 14.1 with a shared persistent environment**:
  the good exRecs, at most `t` faults, are correct for \*-decoding, the operator `A` acting on the
  syndromes and the shared environment).
* `HilbertMB.BlockCode.mbSimEnv_simReal_out` (**Lemma 14.5 with a shared persistent
  environment**), `mbSimEnv_out_eq_ideal` (Theorem 14.2), `mbSimEnv_levelReduces`
  (Theorem 14.6, eq. (14.49)), `mbSimEnv_statDist_le` (eq. (14.59)).
* `HilbertMB.BlockCode.mbSimEnv_admGad_of_sum`: gadgets whose Kraus operators are `∑ i, Gᵢ ⊗ Wᵢ`
  (gadget branches `Gᵢ` times arbitrary environment operators `Wᵢ`) are admissible (with
  `HilbertMB.BlockCode.IsGaMB.add`, `isGaMB_sum`: Theorem 10.1 for the decoded multi-block
  properties).
* `HilbertMB.BlockCode.mbSimEnvOf`, `mbSimEnv_nonempty`: realizations exist; every realization of
  the simulation without environment, with arbitrary channels on the environment at the gadgets,
  gives one.
* `HilbertMB.Stab.steaneMBEnv_universal` (**the concrete Steane instance**: Lemma 14.5,
  Theorem 14.2 and Theorem 14.6 with a shared persistent environment for universal multi-qubit
  Clifford+`T` circuits, `t = 1`).

## Restriction, and why it is needed

* **The EC gadgets do not touch the shared environment** (they may carry arbitrary CP faults on
  their block). This is the hypothesis under which the reordering of `FT(C)` into the pieces of
  Procedure 14.1 (`HilbertMB.MBSim.Realization.ftState_eq`) is valid: the EC gadget of a link
  whose consumer is bad runs, in `FT(C)`, right after the producer, but belongs to the piece of
  the consumer, and it must be moved past the locations of other blocks scheduled in between.
  When that EC gadget and those locations all act on one shared environment they need not
  commute.
* With EC gadgets acting on a shared environment and the noisy locations of `C` confined to their
  blocks (Section 14.4.3), Lemma 14.5 can fail (informal argument, not formalized): an EC
  gadget with many faults on a link from a good location `u` to a bad location `v` can copy the
  logical value of its block `b` into the environment; a bad location `w` on another block `c`,
  between `u` and `v` in time, can read it and flip the logical value of `c`. If `b` is half of
  a Bell pair with a third block `d` that is
  never acted on badly, the output of `FT(C)` correlates `c` with `d`; in any simulation by `C`
  with block-local noisy locations, `c` is acted on only at `w`, before any location acts on `b`
  non-ideally, so by locality the readouts of `c` and `d` stay uncorrelated. The noisy locations of
  `HilbertStrip.StripCircuit.Realization` may act on the whole logical register, but a simulation
  then has to move the action of the EC gadget to `w`, which acts on other blocks. The shared
  environment of the EC gadgets is therefore not covered; the per-block environments of
  `HilbertMB.MBSim` remain available for them.
* The environment links add two EC gadgets (identities, with locations that count as faults
  when faulty) to every exRec: `A = 2 (|B| + 1) |Le| + |Lg|`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 10.1.3 (persistent environment, Figure 10.3, Theorem 10.3),
Section 14.3.3 (p. 252), Definition 14.8 (eq. (14.21): `ℰ` includes "an interaction with a
persistent memory held by the adversary"), Section 14.4.3, Lemma 14.5, Theorems 14.1, 14.2, 14.6.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

/-! ### The registers of the blocks and of the shared environment -/

/-- The register of the block `some b` (`Y`) and of the shared environment `none` (`E`). -/
def EnvReg (B E Y : Type) : Option B → Type
  | none => E
  | some _ => Y

instance EnvReg.instFintype {B E Y : Type} [Fintype E] [Fintype Y] :
    ∀ o, Fintype (EnvReg B E Y o)
  | none => inferInstanceAs (Fintype E)
  | some _ => inferInstanceAs (Fintype Y)

instance EnvReg.instDecidableEq {B E Y : Type} [DecidableEq E] [DecidableEq Y] :
    ∀ o, DecidableEq (EnvReg B E Y o)
  | none => inferInstanceAs (DecidableEq E)
  | some _ => inferInstanceAs (DecidableEq Y)

/-- The physical register as the blocks times the environment. -/
def physEquiv (B E Y : Type) : (∀ o, EnvReg B E Y o) ≃ (B → Y) × E where
  toFun x := (fun b => x (some b), x none)
  invFun p o := match o with
    | none => p.2
    | some b => p.1 b
  left_inv x := by
    funext o
    cases o <;> rfl
  right_inv _ := rfl

namespace EnvSlice

variable {B E Y : Type}

/-! ### Environment slices -/

/-- The slice `⟨e| N |e'⟩` of an operator on a register times `E`. -/
def esl {α β : Type} (e e' : E) (N : Matrix (α × E) (β × E) ℂ) : Matrix α β ℂ :=
  fun x y => N (x, e) (y, e')

theorem esl_ext {α β : Type} {N N' : Matrix (α × E) (β × E) ℂ}
    (h : ∀ e e', esl e e' N = esl e e' N') : N = N' := by
  ext ⟨x, e⟩ ⟨y, e'⟩
  exact congrFun (congrFun (h e e') x) y

theorem esl_kron_one_mul [Fintype E] [DecidableEq E] {α β γ : Type} [Fintype α] (e e' : E)
    (G : Matrix β α ℂ) (N : Matrix (α × E) (γ × E) ℂ) :
    esl e e' ((G ⊗ₖ (1 : Matrix E E ℂ)) * N) = G * esl e e' N := by
  ext x y
  simp only [esl, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    ↓reduceIte]

theorem esl_mul_kron_one [Fintype E] [DecidableEq E] {α β γ : Type} [Fintype α] (e e' : E)
    (N : Matrix (γ × E) (α × E) ℂ) (G : Matrix α β ℂ) :
    esl e e' (N * (G ⊗ₖ (1 : Matrix E E ℂ))) = esl e e' N * G := by
  ext x y
  simp only [esl, Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, Matrix.one_apply,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem esl_kron (e e' : E) {α β : Type} (G : Matrix α β ℂ) (W : Matrix E E ℂ) :
    esl e e' (G ⊗ₖ W) = W e e' • G := by
  ext x y
  simp only [esl, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, mul_comm]

/-- The register of the blocks and the environment, as a pair. -/
def toPair (M : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ) :
    Matrix ((B → Y) × E) ((B → Y) × E) ℂ :=
  M.submatrix (physEquiv B E Y).symm (physEquiv B E Y).symm

/-- An operator on the blocks times the environment, on the physical register. -/
def ofPair (N : Matrix ((B → Y) × E) ((B → Y) × E) ℂ) :
    Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ :=
  N.submatrix (physEquiv B E Y) (physEquiv B E Y)

theorem ofPair_toPair (M : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ) :
    ofPair (toPair M) = M := by
  simp [ofPair, toPair]

theorem toPair_ofPair (N : Matrix ((B → Y) × E) ((B → Y) × E) ℂ) :
    toPair (ofPair N) = N := by
  simp [ofPair, toPair]

theorem ofPair_conjTranspose (N : Matrix ((B → Y) × E) ((B → Y) × E) ℂ) :
    (ofPair N)ᴴ = ofPair Nᴴ :=
  conjTranspose_submatrix _ _ _

/-- **The environment slice of an operator on the physical register**: `⟨e| M |e'⟩`, an operator
on the blocks. -/
def psl (e e' : E) (M : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ) :
    Matrix (B → Y) (B → Y) ℂ :=
  esl e e' (toPair M)

theorem apply_eq_psl (M : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ)
    (x y : ∀ o, EnvReg B E Y o) :
    M x y = psl (B := B) (E := E) (Y := Y) (x none) (y none) M (fun b => x (some b))
      (fun b => y (some b)) := by
  conv_lhs => rw [← ofPair_toPair M]
  rfl

theorem psl_ext {M M' : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ}
    (h : ∀ e e', psl e e' M = psl e e' M') : M = M' := by
  rw [← ofPair_toPair M, ← ofPair_toPair M']
  exact congrArg ofPair (esl_ext h)

section Mul

variable [Fintype B] [DecidableEq B] [Fintype E] [Fintype Y]

theorem ofPair_mul (N N' : Matrix ((B → Y) × E) ((B → Y) × E) ℂ) :
    ofPair N * ofPair N' = ofPair (N * N') :=
  submatrix_mul_equiv _ _ _ _ _

theorem toPair_mul (M M' : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ) :
    toPair (M * M') = toPair M * toPair M' :=
  (submatrix_mul_equiv _ _ _ _ _).symm

omit [Fintype B] [DecidableEq B] [Fintype E] [Fintype Y] in
theorem ofPair_sum {ι : Type} (s : Finset ι) (N : ι → Matrix ((B → Y) × E) ((B → Y) × E) ℂ) :
    ofPair (∑ i ∈ s, N i) = ∑ i ∈ s, ofPair (N i) := by
  ext x y
  simp [ofPair, Matrix.sum_apply]

variable [DecidableEq E] [DecidableEq Y]

omit [DecidableEq B] [Fintype E] [Fintype Y] in
theorem ofPair_one : ofPair (1 : Matrix ((B → Y) × E) ((B → Y) × E) ℂ) = 1 :=
  submatrix_one_equiv _

/-- An operator on the blocks, the identity on the environment. -/
def liftE (N : Matrix (B → Y) (B → Y) ℂ) : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ :=
  ofPair (N ⊗ₖ (1 : Matrix E E ℂ))

/-- An operator on the environment, the identity on the blocks. -/
def envOp (W : Matrix E E ℂ) : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ :=
  ofPair ((1 : Matrix (B → Y) (B → Y) ℂ) ⊗ₖ W)

omit [DecidableEq Y] in
theorem liftE_mul (N N' : Matrix (B → Y) (B → Y) ℂ) :
    liftE (E := E) N * liftE N' = liftE (N * N') := by
  rw [liftE, liftE, liftE, ofPair_mul, ← mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq B] [Fintype E] [Fintype Y] in
theorem liftE_one : liftE (E := E) (1 : Matrix (B → Y) (B → Y) ℂ) = 1 := by
  rw [liftE, one_kronecker_one, ofPair_one]

omit [Fintype B] [DecidableEq B] [Fintype E] [Fintype Y] [DecidableEq Y] in
theorem liftE_conjTranspose (N : Matrix (B → Y) (B → Y) ℂ) :
    (liftE (E := E) N)ᴴ = liftE Nᴴ := by
  rw [liftE, liftE, ofPair_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

omit [DecidableEq B] [DecidableEq Y] [Fintype B] [Fintype E] [Fintype Y] in
theorem liftE_sum {ι : Type} (s : Finset ι) (N : ι → Matrix (B → Y) (B → Y) ℂ) :
    liftE (E := E) (∑ i ∈ s, N i) = ∑ i ∈ s, liftE (N i) := by
  ext x y
  simp [liftE, ofPair, Matrix.sum_apply, kroneckerMap_apply, Finset.sum_mul]

omit [DecidableEq E] in
theorem envOp_mul (W W' : Matrix E E ℂ) :
    envOp (B := B) (Y := Y) W * envOp W' = envOp (W * W') := by
  rw [envOp, envOp, envOp, ofPair_mul, ← mul_kronecker_mul, Matrix.one_mul]

omit [DecidableEq B] [Fintype E] [Fintype Y] in
theorem envOp_one : envOp (B := B) (Y := Y) (1 : Matrix E E ℂ) = 1 := by
  rw [envOp, one_kronecker_one, ofPair_one]

omit [DecidableEq B] [Fintype E] [Fintype Y] [DecidableEq E] in
theorem envOp_conjTranspose (W : Matrix E E ℂ) :
    (envOp (B := B) (Y := Y) W)ᴴ = envOp Wᴴ := by
  rw [envOp, envOp, ofPair_conjTranspose, conjTranspose_kronecker, conjTranspose_one]

omit [DecidableEq B] [DecidableEq E] [Fintype E] [Fintype Y] in
theorem envOp_sum {ι : Type} (s : Finset ι) (W : ι → Matrix E E ℂ) :
    envOp (B := B) (Y := Y) (∑ i ∈ s, W i) = ∑ i ∈ s, envOp (W i) := by
  ext x y
  simp [envOp, ofPair, Matrix.sum_apply, kroneckerMap_apply, Finset.mul_sum]

omit [DecidableEq Y] in
theorem psl_liftE_mul (e e' : E) (N : Matrix (B → Y) (B → Y) ℂ)
    (M : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ) :
    psl e e' (liftE N * M) = N * psl e e' M := by
  rw [psl, toPair_mul, liftE, toPair_ofPair]
  exact esl_kron_one_mul e e' N _

theorem psl_liftE_mul_envOp (e e' : E) (N : Matrix (B → Y) (B → Y) ℂ) (W : Matrix E E ℂ) :
    psl e e' (liftE N * envOp W) = W e e' • N := by
  rw [liftE, envOp, ofPair_mul, ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul, psl,
    toPair_ofPair, esl_kron]

end Mul

/-! ### Supports of operators on the blocks and the environment -/

/-- The blocks part of a basis state of the physical register. -/
def blkPart (x : ∀ o, EnvReg B E Y o) : B → Y := fun b => x (some b)

/-- The environment part of a basis state of the physical register. -/
def envPart (x : ∀ o, EnvReg B E Y o) : E := x none

theorem apply_eq_psl' (M : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ)
    (x y : ∀ o, EnvReg B E Y o) :
    M x y = psl (envPart x) (envPart y) M (blkPart x) (blkPart y) :=
  apply_eq_psl M x y

theorem some_mem_envBlk [DecidableEq B] {S : Finset B} {b : B} :
    some b ∈ insert none (S.map Function.Embedding.some) ↔ b ∈ S := by
  simp

theorem liftE_apply [DecidableEq E] (N : Matrix (B → Y) (B → Y) ℂ) (x y : ∀ o, EnvReg B E Y o) :
    liftE (E := E) N x y =
      N (blkPart x) (blkPart y) * if envPart x = envPart y then 1 else 0 := by
  change N (blkPart x) (blkPart y) * (1 : Matrix E E ℂ) (envPart x) (envPart y) = _
  rw [Matrix.one_apply]

/-- An operator on the blocks of `S`, the identity on the environment, acts on the blocks
`some '' S` only. -/
theorem isSupportedOn_liftE [DecidableEq E] {N : Matrix (B → Y) (B → Y) ℂ} {S : Finset B}
    (hN : ManyBody.IsSupportedOn (X := fun _ : B => Y) N S) :
    ManyBody.IsSupportedOn (X := EnvReg B E Y) (liftE N) (S.map Function.Embedding.some) := by
  have hnone : (none : Option B) ∉ S.map Function.Embedding.some := by simp
  refine ⟨fun x y ⟨v, hv, hne⟩ => ?_, fun x y x' y' h1 h2 h3 h4 => ?_⟩
  · rw [liftE_apply]
    rcases v with _ | b
    · have hne' : envPart x ≠ envPart y := hne
      simp [hne']
    · have hb : b ∉ S := fun hb => hv (Finset.mem_map_of_mem _ hb)
      have hne' : blkPart x b ≠ blkPart y b := hne
      rw [hN.1 _ _ ⟨b, hb, hne'⟩, zero_mul]
  · have hx : envPart x = envPart y := h3 none hnone
    have hx' : envPart x' = envPart y' := h4 none hnone
    rw [liftE_apply, liftE_apply]
    simp only [hx, hx', ↓reduceIte, mul_one]
    have hm : ∀ b ∈ S, (some b : Option B) ∈ S.map Function.Embedding.some :=
      fun b hb => Finset.mem_map_of_mem _ hb
    have hn : ∀ b ∉ S, (some b : Option B) ∉ S.map Function.Embedding.some :=
      fun b hb hm' => hb (by simpa using hm')
    exact hN.2 (blkPart x) (blkPart y) (blkPart x') (blkPart y')
      (fun b hb => h1 (some b) (hm b hb)) (fun b hb => h2 (some b) (hm b hb))
      (fun b hb => h3 (some b) (hn b hb)) (fun b hb => h4 (some b) (hn b hb))

/-- **An operator whose environment slices act on the blocks of `S` acts on those blocks and the
environment.** -/
theorem isSupportedOn_of_psl [DecidableEq B]
    {M : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ} {S : Finset B}
    (h : ∀ e e', ManyBody.IsSupportedOn (X := fun _ : B => Y) (psl e e' M) S) :
    ManyBody.IsSupportedOn (X := EnvReg B E Y) M (insert none (S.map Function.Embedding.some)) := by
  have hm : ∀ b ∈ S, (some b : Option B) ∈ insert none (S.map Function.Embedding.some) :=
    fun b hb => some_mem_envBlk.2 hb
  have hn : ∀ b ∉ S, (some b : Option B) ∉ insert none (S.map Function.Embedding.some) :=
    fun b hb hm' => hb (some_mem_envBlk.1 hm')
  refine ⟨fun x y ⟨v, hv, hne⟩ => ?_, fun x y x' y' h1 h2 h3 h4 => ?_⟩
  · rw [apply_eq_psl' M x y]
    rcases v with _ | b
    · exact absurd (Finset.mem_insert_self _ _) hv
    · have hne' : blkPart x b ≠ blkPart y b := hne
      exact (h _ _).1 _ _ ⟨b, fun hb => hv (hm b hb), hne'⟩
  · have he : envPart x = envPart x' := h1 none (Finset.mem_insert_self _ _)
    have he' : envPart y = envPart y' := h2 none (Finset.mem_insert_self _ _)
    rw [apply_eq_psl' M x y, apply_eq_psl' M x' y', he, he']
    exact (h _ _).2 (blkPart x) (blkPart y) (blkPart x') (blkPart y')
      (fun b hb => h1 (some b) (hm b hb)) (fun b hb => h2 (some b) (hm b hb))
      (fun b hb => h3 (some b) (hn b hb)) (fun b hb => h4 (some b) (hn b hb))

end EnvSlice

/-! ### The layout with the shared environment -/

namespace Layout

variable {n : ℕ} {B Lk : Type} [DecidableEq B]

/-- **The layout with a persistent environment shared by all blocks**: the blocks `some b` of
`Λ` and the environment `none`, acted on by every location; the links of `Λ` and an environment
link from every location to the next. -/
def withEnv (Λ : Layout n B Lk) : Layout n (Option B) (Lk ⊕ Fin (n + 1)) where
  W :=
    { prod := Sum.elim Λ.W.prod fun i => i.castSucc
      cons := Sum.elim Λ.W.cons fun i => i.succ
      rk := Λ.W.rk
      rk_lt := fun k => match k with
        | .inl k => Λ.W.rk_lt k
        | .inr i => by
          simp only [Sum.elim_inr, Λ.rk_eq, Fin.val_castSucc, Fin.val_succ]
          omega
      depth := Λ.W.depth
      rk_lt_depth := Λ.W.rk_lt_depth }
  rk_eq := Λ.rk_eq
  blk j := insert none ((Λ.blk j).map Function.Embedding.some)
  lblk := Sum.elim (fun k => some (Λ.lblk k)) fun _ => none
  lblk_prod k := match k with
    | .inl k => EnvSlice.some_mem_envBlk.2 (Λ.lblk_prod k)
    | .inr _ => Finset.mem_insert_self _ _
  lblk_cons k := match k with
    | .inl k => EnvSlice.some_mem_envBlk.2 (Λ.lblk_cons k)
    | .inr _ => Finset.mem_insert_self _ _
  lblk_between k j h1 h2 := match k with
    | .inl k => fun h => Λ.lblk_between k j h1 h2 (EnvSlice.some_mem_envBlk.1 h)
    | .inr i => by
      simp only [Sum.elim_inr, Fin.val_castSucc, Fin.val_succ] at h1 h2
      omega
  lblk_inj k k' h1 h2 := match k, k' with
    | .inl k, .inl k' => congrArg Sum.inl (Λ.lblk_inj k k' h1 (Option.some_injective _ h2))
    | .inr _, .inr _ => congrArg Sum.inr (Fin.castSucc_injective _ h1)
    | .inl _, .inr _ => (Option.some_ne_none _ h2).elim
    | .inr _, .inl _ => (Option.some_ne_none _ h2.symm).elim

variable (Λ : Layout n B Lk)

@[simp] theorem withEnv_prod_inl (k : Lk) : Λ.withEnv.W.prod (.inl k) = Λ.W.prod k := rfl
@[simp] theorem withEnv_cons_inl (k : Lk) : Λ.withEnv.W.cons (.inl k) = Λ.W.cons k := rfl
@[simp] theorem withEnv_prod_inr (i : Fin (n + 1)) : Λ.withEnv.W.prod (.inr i) = i.castSucc :=
  rfl
@[simp] theorem withEnv_cons_inr (i : Fin (n + 1)) : Λ.withEnv.W.cons (.inr i) = i.succ := rfl
@[simp] theorem withEnv_lblk_inl (k : Lk) : Λ.withEnv.lblk (.inl k) = some (Λ.lblk k) := rfl
@[simp] theorem withEnv_lblk_inr (i : Fin (n + 1)) : Λ.withEnv.lblk (.inr i) = none := rfl
theorem withEnv_blk (j : Fin (n + 2)) :
    Λ.withEnv.blk j = insert none ((Λ.blk j).map Function.Embedding.some) := rfl

/-- If every block of a location after the preparation is fed by a link, so is the layout with
the shared environment (the environment by its environment link). -/
theorem withEnv_fed (hfed : Λ.Fed) : Λ.withEnv.Fed := by
  intro j hj o ho
  rcases o with _ | b
  · refine ⟨.inr ⟨j.val - 1, by omega⟩, ?_, rfl⟩
    ext
    simp only [withEnv_cons_inr, Fin.val_succ]
    omega
  · obtain ⟨k, hk, hkb⟩ := hfed j hj b (EnvSlice.some_mem_envBlk.1 ho)
    exact ⟨.inl k, hk, by simp [hkb]⟩

end Layout

/-! ### Regrouping the syndromes and the environment -/

namespace EnvSlice

variable {E : Type}

/-- Regrouping `(L × R) × E` as `L × (R × E)`: the decoded register with the environment. -/
def envAssoc {α R : Type} (Z : Matrix ((α × R) × E) ((α × R) × E) ℂ) :
    Matrix (α × (R × E)) (α × (R × E)) ℂ :=
  Z.submatrix (Equiv.prodAssoc α R E).symm (Equiv.prodAssoc α R E).symm

theorem envAssoc_mul [Fintype E] {α R : Type} [Fintype α] [Fintype R]
    (Z Z' : Matrix ((α × R) × E) ((α × R) × E) ℂ) :
    envAssoc Z * envAssoc Z' = envAssoc (Z * Z') :=
  submatrix_mul_equiv _ _ _ _ _

theorem envAssoc_inj {α R : Type} {Z Z' : Matrix ((α × R) × E) ((α × R) × E) ℂ}
    (h : envAssoc Z = envAssoc Z') : Z = Z' := by
  ext ⟨⟨l, s⟩, e⟩ ⟨⟨l', s'⟩, e'⟩
  exact congrFun (congrFun h (l, (s, e))) (l', (s', e'))

theorem kron_eq_envAssoc {α R : Type} (X : Matrix α α ℂ) (A : Matrix (R × E) (R × E) ℂ) :
    X ⊗ₖ A = envAssoc ((X ⊗ₖ A).submatrix (Equiv.prodAssoc α R E) (Equiv.prodAssoc α R E)) := by
  ext ⟨l, s, e⟩ ⟨l', s', e'⟩
  rfl

theorem esl_kron_assoc {α R : Type} (e e' : E) (X : Matrix α α ℂ)
    (A : Matrix (R × E) (R × E) ℂ) :
    esl e e' ((X ⊗ₖ A).submatrix (Equiv.prodAssoc α R E) (Equiv.prodAssoc α R E)) =
      X ⊗ₖ esl e e' A := by
  ext ⟨l, s⟩ ⟨l', s'⟩
  rfl

theorem kron_kron_one [DecidableEq E] {α R : Type} (X : Matrix α α ℂ) (P : Matrix R R ℂ) :
    X ⊗ₖ (P ⊗ₖ (1 : Matrix E E ℂ)) = envAssoc ((X ⊗ₖ P) ⊗ₖ (1 : Matrix E E ℂ)) := by
  ext ⟨l, s, e⟩ ⟨l', s', e'⟩
  simp [envAssoc, kroneckerMap_apply, mul_assoc]

end EnvSlice

/-! ### The simulation by a code with a shared environment -/

namespace BlockCode

open EnvSlice HilbertStrip

variable {Y Lb Rb : Type} [Fintype Y] [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb]
  [DecidableEq Rb] (Q : BlockCode Y Lb Rb) {B : Type} [Fintype B] [DecidableEq B]
  {E : Type} [Fintype E] [DecidableEq E]

section Decoder

variable (B E) in
/-- **The \*-decoder with a shared environment**: the product of the decoders of the blocks, the
identity on the environment. -/
noncomputable def gDecE : Matrix ((B → Lb) × ((B → Rb) × E)) (∀ o, EnvReg B E Y o) ℂ :=
  (Q.gDec B ⊗ₖ (1 : Matrix E E ℂ)).submatrix (Equiv.prodAssoc (B → Lb) (B → Rb) E).symm
    (physEquiv B E Y)

theorem gDecE_isometry : (Q.gDecE B E)ᴴ * Q.gDecE B E = 1 := by
  rw [gDecE, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Q.gDec_isometry, Matrix.one_mul, one_kronecker_one,
    submatrix_one_equiv]

theorem gDecE_unitary : Q.gDecE B E * (Q.gDecE B E)ᴴ = 1 := by
  rw [gDecE, conjTranspose_submatrix, submatrix_mul_equiv, conjTranspose_kronecker,
    conjTranspose_one, ← mul_kronecker_mul, Q.gDec_unitary, Matrix.one_mul, one_kronecker_one,
    submatrix_one_equiv]

theorem gDecE_conj_ofPair (N : Matrix ((B → Y) × E) ((B → Y) × E) ℂ) :
    Q.gDecE B E * ofPair N * (Q.gDecE B E)ᴴ =
      envAssoc ((Q.gDec B ⊗ₖ (1 : Matrix E E ℂ)) * N * (Q.gDec B ⊗ₖ (1 : Matrix E E ℂ))ᴴ) := by
  rw [gDecE, ofPair, conjTranspose_submatrix, submatrix_mul_equiv, submatrix_mul_equiv]
  rfl

/-- **The decoded operator, environment slice by environment slice.** -/
theorem gDecE_conj (X : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ) :
    Q.gDecE B E * X * (Q.gDecE B E)ᴴ =
      envAssoc ((Q.gDec B ⊗ₖ (1 : Matrix E E ℂ)) * toPair X *
        (Q.gDec B ⊗ₖ (1 : Matrix E E ℂ))ᴴ) := by
  conv_lhs => rw [← ofPair_toPair X]
  exact Q.gDecE_conj_ofPair _

theorem esl_gDecE_conj (e e' : E) (X : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ) :
    esl e e' ((Q.gDec B ⊗ₖ (1 : Matrix E E ℂ)) * toPair X *
      (Q.gDec B ⊗ₖ (1 : Matrix E E ℂ))ᴴ) = Q.gDec B * psl e e' X * (Q.gDec B)ᴴ := by
  rw [conjTranspose_kronecker, conjTranspose_one, esl_mul_kron_one, esl_kron_one_mul]
  rfl

theorem gDecE_conj_liftE (N : Matrix (B → Y) (B → Y) ℂ) :
    Q.gDecE B E * liftE N * (Q.gDecE B E)ᴴ =
      envAssoc ((Q.gDec B * N * (Q.gDec B)ᴴ) ⊗ₖ (1 : Matrix E E ℂ)) := by
  rw [liftE, gDecE_conj_ofPair, conjTranspose_kronecker, conjTranspose_one, ← mul_kronecker_mul,
    ← mul_kronecker_mul]
  simp only [Matrix.mul_one]

theorem gDecE_conj_mul (X X' : Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ) :
    Q.gDecE B E * (X * X') * (Q.gDecE B E)ᴴ =
      (Q.gDecE B E * X * (Q.gDecE B E)ᴴ) * (Q.gDecE B E * X' * (Q.gDecE B E)ᴴ) := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (Q.gDecE B E)ᴴ (Q.gDecE B E), Q.gDecE_isometry, Matrix.one_mul]

end Decoder

section Sim

variable {n : ℕ} {Out : Type} (C : StripCircuit n (B → Lb) Out) {Lk : Type}
  (Λ : Layout n B Lk) (t : ℕ) (Le Lg : Type)

/-- The EC gadgets admissible with a shared environment: on the link of a block, a
trace-preserving map whose Kraus operators are EC gadget operators of the block (the identity on
the environment); on an environment link, the identity. -/
def envAdmEC : Lk ⊕ Fin (n + 1) → Finset Le → KFam (∀ o, EnvReg B E Y o) → Prop
  | .inl k, Fs, K => K.IsTP ∧ ∀ a, ∃ N, K.op a = liftE (place1 (Λ.lblk k) N) ∧ Q.IsECb t N Fs.card
  | .inr _, _, K => K.IsTP ∧ ∀ a, K.op a = 1

/-- **The multi-block simulation `FT(C)` by a code with a persistent environment shared by all
blocks** (Gottesman, Definitions 10.5, 10.6 with the persistent environment of Section 10.1.3).
The physical register is the blocks and the environment `E` (initially in the state `ρE`); the
\*-decoder is the product of the decoders of the blocks times the identity on `E`. A gadget is any
trace-preserving map on the blocks of its location and the environment whose Kraus operators have
environment slices `⟨e| K |e'⟩` satisfying the multi-block GPP and GCP; an EC gadget acts on its
block only. -/
noncomputable def mbSimEnv (ρE : Matrix E E ℂ) (hρE : ρE.PosSemidef) (hρE1 : ρE.trace = 1) :
    MBSim C Λ.withEnv (EnvReg B E Y) ((B → Rb) × E) Le Lg where
  dec := Q.gDecE B E
  dec_isometry := Q.gDecE_isometry
  dec_unitary := Q.gDecE_unitary
  initState :=
    (Q.gDecE B E)ᴴ * (vecMulVec C.input (star C.input) ⊗ₖ (Q.synZeroG B ⊗ₖ ρE)) * Q.gDecE B E
  initEnv := Q.synZeroG B ⊗ₖ ρE
  initEnv_psd := (posSemidef_vecMulVec_self_star _).kronecker hρE
  initEnv_trace := by rw [trace_kronecker, Q.synZeroG_trace, hρE1, one_mul]
  dec_initState := by
    simp only [← Matrix.mul_assoc, Q.gDecE_unitary, Matrix.one_mul]
    rw [Matrix.mul_assoc, Q.gDecE_unitary, Matrix.mul_one]
  admEC := Q.envAdmEC Λ t Le
  admGad j Fs K := K.IsTP ∧ ∀ a e e', Q.IsGaMB t (Λ.blk j) (C.gate j) (psl e e' (K.op a)) Fs.card
  isTP_of_admEC k _ _ h := by
    rcases k with k | i
    · exact h.1
    · exact h.1
  isTP_of_admGad _ _ _ h := h.1
  supp_of_admEC k _ _ h a := by
    rcases k with k | i
    · obtain ⟨N, hN, -⟩ := h.2 a
      rw [hN]
      simpa using isSupportedOn_liftE (E := E) (isSupportedOn_place1 (Λ.lblk k) N)
    · rw [h.2 a]
      exact ManyBody.isSupportedOn_one _
  supp_of_admGad _ _ _ h a := isSupportedOn_of_psl fun e e' => (h.2 a e e').supp

end Sim

section Correct

variable {n : ℕ} {Out : Type} (C : StripCircuit n (B → Lb) Out) {Lk : Type} [Fintype Lk]
  [DecidableEq Lk] (Λ : Layout n B Lk) {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] {ρE : Matrix E E ℂ} {hρE : ρE.PosSemidef} {hρE1 : ρE.trace = 1}

variable {Q C Λ} in
omit [Fintype Lk] in
/-- **The EC gadgets of links on distinct blocks compose to a product operator on the blocks**,
the identity on the shared environment. -/
theorem mbSimEnv_listK_op_eq {Φ : Finset (Site n (Lk ⊕ Fin (n + 1)) Le Lg)}
    (r : (Q.mbSimEnv C Λ t Le Lg ρE hρE hρE1).Realization Φ) (s : Finset (Lk ⊕ Fin (n + 1)))
    (hs : ∀ k ∈ s, ∀ k' ∈ s, Λ.withEnv.lblk k = Λ.withEnv.lblk k' → k = k')
    (a : (r.listK s).idx) :
    ∃ K : B → Matrix Y Y ℂ, (r.listK s).op a = liftE (piKronecker K) ∧
      ∀ c, K c = 1 ∨ ∃ k, Sum.inl k ∈ s ∧ Λ.lblk k = c ∧
        Q.IsECb t (K c) (ecFaults Φ (Sum.inl k)).card := by
  have key : ∀ l : List (Lk ⊕ Fin (n + 1)), l.Nodup → (∀ k ∈ l, k ∈ s) →
      ∀ a : (KFam.listComp (l.map r.ec)).idx, ∃ K : B → Matrix Y Y ℂ,
        (KFam.listComp (l.map r.ec)).op a = liftE (piKronecker K) ∧
        ∀ c, K c = 1 ∨ ∃ k, Sum.inl k ∈ l ∧ Λ.lblk k = c ∧
          Q.IsECb t (K c) (ecFaults Φ (Sum.inl k)).card := by
    intro l
    induction l with
    | nil =>
      intro _ _ a
      exact ⟨fun _ => 1, by rw [piKronecker_one, liftE_one]; rfl, fun _ => Or.inl rfl⟩
    | cons k₀ l ih =>
      intro hnd hsub a
      obtain ⟨K, hK, hKc⟩ := ih (List.nodup_cons.1 hnd).2
        (fun k hk => hsub k (List.mem_cons_of_mem _ hk)) a.1
      rcases k₀ with k₀ | i
      · obtain ⟨N, hN, hEC⟩ := (r.ec_adm (Sum.inl k₀)).2 a.2
        have hK0 : K (Λ.lblk k₀) = 1 := by
          rcases hKc (Λ.lblk k₀) with h | ⟨k, hk, hkb, -⟩
          · exact h
          · exfalso
            have := hs _ (hsub _ (List.mem_cons_of_mem _ hk)) _ (hsub _ List.mem_cons_self)
              (by simp [hkb])
            exact (List.nodup_cons.1 hnd).1 (this ▸ hk)
        refine ⟨Function.update K (Λ.lblk k₀) N, ?_, fun c => ?_⟩
        · change (r.ec (Sum.inl k₀)).op a.2 * (KFam.listComp (l.map r.ec)).op a.1 = _
          rw [hK, hN, liftE_mul, place1_mul_piKron, hK0, Matrix.mul_one]
        · by_cases hc : c = Λ.lblk k₀
          · subst hc
            exact Or.inr ⟨k₀, List.mem_cons_self, rfl, by rw [Function.update_self]; exact hEC⟩
          · rw [Function.update_of_ne hc]
            rcases hKc c with h | ⟨k, hk, hkb, hE⟩
            · exact Or.inl h
            · exact Or.inr ⟨k, List.mem_cons_of_mem _ hk, hkb, hE⟩
      · refine ⟨K, ?_, fun c => (hKc c).imp_right fun ⟨k, hk, h⟩ =>
          ⟨k, List.mem_cons_of_mem _ hk, h⟩⟩
        change (r.ec (Sum.inr i)).op a.2 * (KFam.listComp (l.map r.ec)).op a.1 = _
        rw [(r.ec_adm (Sum.inr i)).2 a.2, Matrix.one_mul, hK]
  obtain ⟨K, hK, hKc⟩ := key s.toList (Finset.nodup_toList s)
    (fun k hk => Finset.mem_toList.1 hk) a
  exact ⟨K, hK, fun c => (hKc c).imp_right fun ⟨k, hk, h⟩ => ⟨k, Finset.mem_toList.1 hk, h⟩⟩

/-- **Theorem 14.1 for the multi-block simulation by a code with a shared persistent
environment**: if every block of a location after the preparation is fed by a link, every exRec
with at most `t` faults (counting the locations of the EC gadgets of the environment links) is
correct for \*-decoding; the operator `A` of an exRec acts on the syndromes and on the shared
environment. Theorem 10.3 at the level of exRecs: the environment slices of the gadgets are
correct, so the whole gadget is. -/
theorem mbSimEnv_correct (hfed : Λ.Fed) :
    (Q.mbSimEnv C Λ t Le Lg ρE hρE hρE1).Correct
      (DagExRec.Wiring.countBad (Le := Le) (Lg := fun _ => Lg) t) := by
  intro Φ r j cut hgood
  have hle : (Λ.withEnv.W.faultsIn Φ j cut).card ≤ t := by
    simp only [DagExRec.Wiring.countBad, not_le] at hgood
    omega
  set S := Λ.blk j with hS
  set ins := univ.filter fun k : Lk => Λ.W.cons k = j with hins
  set outs := univ.filter fun k : Lk => Λ.W.prod k = j ∧ cut (Sum.inl k) = false with houts
  set sk : Lk → ℕ := fun k => (ecFaults Φ (Sum.inl k)).card with hsk
  set ρ : B → ℕ := fun b => ∑ k ∈ ins with Λ.lblk k = b, sk k with hρ
  set s := (gadFaults Φ j).card with hs
  have hdisj : Disjoint ins outs := by
    rw [Finset.disjoint_left]
    intro k hk hk'
    have h1 := (Finset.mem_filter.1 hk).2
    have h2 := (Finset.mem_filter.1 hk').2.1
    have := Λ.prod_lt_cons k
    rw [h1, h2] at this
    exact lt_irrefl _ this
  have hcount : ∑ k ∈ ins, sk k + s + ∑ k ∈ outs, sk k ≤ t := by
    have h := Λ.withEnv.W.sum_card_le_card_faultsIn (Φ := Φ) (cut := cut)
      ((ins ∪ outs).map Function.Embedding.inl) (fun k => ecFaults Φ k) (gadFaults Φ j)
      (fun k hk => by
        obtain ⟨k0, hk0, rfl⟩ := Finset.mem_map.1 hk
        rcases Finset.mem_union.1 hk0 with hk | hk
        · exact Or.inl (Finset.mem_filter.1 hk).2
        · exact Or.inr (Finset.mem_filter.1 hk).2)
      (fun k _ a ha => (Finset.mem_filter.1 ha).2) (fun a ha => (Finset.mem_filter.1 ha).2)
    rw [Finset.sum_map, Finset.sum_union hdisj] at h
    change ∑ k ∈ ins, sk k + ∑ k ∈ outs, sk k + s ≤ _ at h
    omega
  have hρsum : ∑ b ∈ S, ρ b = ∑ k ∈ ins, sk k :=
    Finset.sum_fiberwise_of_maps_to (fun k hk => by
      have := Λ.lblk_cons k
      rwa [(Finset.mem_filter.1 hk).2] at this) sk
  have hsk_le : ∀ k ∈ ins, sk k ≤ t := fun k hk => by
    have := Finset.single_le_sum (fun k _ => Nat.zero_le (sk k)) hk
    omega
  have hρk : ∀ k, Λ.W.cons k = j → ρ (Λ.lblk k) = sk k := by
    intro k hk
    change ∑ k' ∈ ins with Λ.lblk k' = Λ.lblk k, sk k' = sk k
    have hmem : k ∈ ins.filter fun k' => Λ.lblk k' = Λ.lblk k :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩, rfl⟩
    refine Finset.sum_eq_single_of_mem k hmem fun k' hk' hne => ?_
    exfalso
    obtain ⟨hk'1, hk'2⟩ := Finset.mem_filter.1 hk'
    exact Λ.lblk_ne_of_live (Λ.live_of_cons_eq (Finset.mem_filter.1 hk'1).2)
      (Λ.live_of_cons_eq hk) hne hk'2
  refine ⟨Q.gFilt S ρ ⊗ₖ (1 : Matrix E E ℂ), Sum.elim (fun k => liftE (place1 (Λ.lblk k)
      (Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (sk k)) * Q.D))) fun _ => 1, ?_, ?_, fun _ => ?_,
    fun k hk => ?_, fun hj0 σ hσ => ?_, fun a => ?_⟩
  · rw [IsHermitian, conjTranspose_kronecker, (Q.gFilt_isHermitian S ρ).eq, conjTranspose_one]
  · rw [← mul_kronecker_mul, Q.gFilt_mul_self, Matrix.one_mul]
  · change (Q.gFilt S ρ ⊗ₖ (1 : Matrix E E ℂ)) * (Q.synZeroG B ⊗ₖ ρE) = Q.synZeroG B ⊗ₖ ρE
    rw [← mul_kronecker_mul, Matrix.one_mul, synZeroG, Matrix.mul_vecMulVec, gFilt_mulVec_single]
  · rcases k with k | i
    · have hk' : k ∈ ins := Finset.mem_filter.2 ⟨Finset.mem_univ _, hk⟩
      simp only [Sum.elim_inl]
      refine ⟨?_, ?_, fun a => ?_⟩
      · rw [IsHermitian, liftE_conjTranspose, place1_conjTranspose]
        congr 2
        rw [conjTranspose_mul, conjTranspose_mul, conjTranspose_conjTranspose,
          conjTranspose_kronecker, conjTranspose_one, (Q.filt_isHermitian _).eq, Matrix.mul_assoc]
      · simpa using isSupportedOn_liftE (E := E) (isSupportedOn_place1 (Λ.lblk k) _)
      · obtain ⟨N, hN, hEC⟩ := (r.ec_adm (Sum.inl k)).2 a
        rw [hN, liftE_mul, place1_mul]
        congr 2
        have h := hEC.ecrp (hsk_le k hk')
        calc Q.Dᴴ * ((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (sk k)) * Q.D * N
            = Q.Dᴴ * (((1 : Matrix Lb Lb ℂ) ⊗ₖ Q.filt (sk k)) * (Q.D * N * Q.Dᴴ)) * Q.D := by
              simp only [Matrix.mul_assoc, Q.D_isometry, Matrix.mul_one]
          _ = N := by
              rw [h]
              simp only [← Matrix.mul_assoc, Q.D_isometry, Matrix.one_mul]
              rw [Matrix.mul_assoc, Q.D_isometry, Matrix.mul_one]
    · simp only [Sum.elim_inr]
      exact ⟨isHermitian_one, ManyBody.isSupportedOn_one _, fun a => Matrix.one_mul _⟩
  · have hQ : StripSim.inProj C j = 1 := by simp [StripSim.inProj, hj0]
    change (StripSim.inProj C j ⊗ₖ (Q.gFilt S ρ ⊗ₖ (1 : Matrix E E ℂ))) *
      (Q.gDecE B E * σ * (Q.gDecE B E)ᴴ) = Q.gDecE B E * σ * (Q.gDecE B E)ᴴ
    rw [hQ, kron_kron_one, Q.gDecE_conj σ, envAssoc_mul]
    congr 1
    refine esl_ext fun e e' => ?_
    rw [esl_kron_one_mul, Q.esl_gDecE_conj]
    change ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ piKronecker fun b =>
      if b ∈ S then Q.filt (ρ b) else 1) * _ = _
    refine one_kronecker_gFilt_mul_eq (fun b => Q.filt (ρ b)) fun b hb => ?_
    obtain ⟨k, hk, hkb⟩ := hfed j hj0 b hb
    have h1 := congrArg (fun Z => Q.gDecE B E * Z * (Q.gDecE B E)ᴴ) (hσ (Sum.inl k) hk)
    simp only [Sum.elim_inl] at h1
    rw [gDecE_conj_mul, gDecE_conj_liftE, Q.gDecE_conj σ, envAssoc_mul] at h1
    have h2 := congrArg (esl e e') (envAssoc_inj h1)
    rw [esl_kron_one_mul, Q.esl_gDecE_conj, gDec_conj_place1_filter] at h2
    rw [← hkb, hρk k hk]
    exact h2
  · rcases a with ⟨a₁, a₂⟩
    obtain ⟨K, hK, hKc⟩ := mbSimEnv_listK_op_eq r
      (univ.filter fun k => Λ.withEnv.W.prod k = j ∧ cut k = false)
      (fun k hk k' hk' hkk' => Λ.withEnv.lblk_inj k k'
        ((Finset.mem_filter.1 hk).2.1.trans (Finset.mem_filter.1 hk').2.1.symm) hkk') a₂
    have hr : ∑ b ∈ Λ.blk j, ρ b + s ≤ t := by
      have : ∑ b ∈ Λ.blk j, ρ b = ∑ k ∈ ins, sk k := hρsum
      omega
    have hK' : ∀ c, K c = 1 ∨ (c ∈ Λ.blk j ∧ ∃ s', ∑ b ∈ Λ.blk j, ρ b + s + s' ≤ t ∧
        Q.IsECb t (K c) s') := fun c => by
      rcases hKc c with h | ⟨k, hk, hkc, hE⟩
      · exact Or.inl h
      · have hk2 := (Finset.mem_filter.1 hk).2
        have hp : Λ.W.prod k = j := hk2.1
        have hko : k ∈ outs := Finset.mem_filter.2 ⟨Finset.mem_univ _, hp, hk2.2⟩
        refine Or.inr ⟨?_, sk k, ?_, hE⟩
        · rw [← hkc]
          have := Λ.lblk_prod k
          rwa [hp] at this
        · have := Finset.single_le_sum (f := sk) (fun _ _ => Nat.zero_le _) hko
          have : ∑ b ∈ Λ.blk j, ρ b = ∑ k ∈ ins, sk k := hρsum
          omega
    have hA : ∀ e e', ∃ A : Matrix (B → Rb) (B → Rb) ℂ,
        Q.gDec B * (piKronecker K * psl e e' ((r.gad j).op a₁)) * (Q.gDec B)ᴴ *
          ((1 : Matrix (B → Lb) (B → Lb) ℂ) ⊗ₖ Q.gFilt (Λ.blk j) ρ) = C.gate j ⊗ₖ A :=
      fun e e' => Q.rect_correct ((r.gad_adm j).2 a₁ e e') hr K hK'
    choose A hA using hA
    let Abig : Matrix ((B → Rb) × E) ((B → Rb) × E) ℂ := fun p q => A p.2 q.2 p.1 q.1
    refine ⟨Abig, ?_⟩
    change Q.gDecE B E * ((r.listK (univ.filter fun k => Λ.withEnv.W.prod k = j ∧
        cut k = false)).op a₂ * (r.gad j).op a₁) * (Q.gDecE B E)ᴴ *
      (StripSim.inProj C j ⊗ₖ (Q.gFilt (Λ.blk j) ρ ⊗ₖ (1 : Matrix E E ℂ))) = _
    rw [hK, gDecE_conj_mul, gDecE_conj_liftE, Q.gDecE_conj, kron_kron_one, envAssoc_mul,
      envAssoc_mul, kron_eq_envAssoc (C.gate j * StripSim.inProj C j) Abig]
    congr 1
    refine esl_ext fun e e' => ?_
    rw [esl_mul_kron_one, esl_kron_one_mul, Q.esl_gDecE_conj, esl_kron_assoc]
    change _ = (C.gate j * StripSim.inProj C j) ⊗ₖ A e e'
    rw [← gDec_conj_mul, ← Matrix.one_mul (StripSim.inProj C j),
      ← Matrix.mul_one (Q.gFilt (Λ.blk j) ρ), mul_kronecker_mul, ← Matrix.mul_assoc, hA e e',
      ← mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]

end Correct

section LevelReduction

variable {n : ℕ} {Out : Type} [Fintype Out] [DecidableEq Out] (C : StripCircuit n (B → Lb) Out)
  {Lk : Type} [Fintype Lk]
  [DecidableEq Lk] (Λ : Layout n B Lk) {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] {ρE : Matrix E E ℂ} {hρE : ρE.PosSemidef} {hρE1 : ρE.trace = 1}

variable {Q C Λ} in
omit [Fintype Out] in
/-- **Lemma 14.5 with a persistent environment shared by all blocks**: the noisy `FT(C)`, its
gadgets acting jointly on their blocks and the shared environment, is simulated, with the same
outcome distribution, by a noisy `C` (with the syndromes and the environment as its environment)
whose noisy locations are exactly the bad exRecs of Procedure 14.1. -/
theorem mbSimEnv_simReal_out (hfed : Λ.Fed)
    {Φ : Finset (Site n (Lk ⊕ Fin (n + 1)) Le Lg)}
    (r : (Q.mbSimEnv C Λ t Le Lg ρE hρE hρE1).Realization Φ) :
    (r.simReal _ (Q.mbSimEnv_correct C Λ hfed)).out = r.out :=
  r.simReal_out _

variable {Q C Λ} in
omit [Fintype Out] in
/-- **Theorem 14.2 with a persistent environment shared by all blocks**: if every exRec has at
most `t` faults, the output of `FT(C)` is ideal. -/
theorem mbSimEnv_out_eq_ideal (hfed : Λ.Fed)
    {Φ : Finset (Site n (Lk ⊕ Fin (n + 1)) Le Lg)}
    (r : (Q.mbSimEnv C Λ t Le Lg ρE hρE hρE1).Realization Φ)
    (h : ∀ j, (Λ.withEnv.W.faultsIn Φ j fun _ => false).card ≤ t) :
    r.out = C.ideal :=
  r.out_eq_ideal (Q.mbSimEnv_correct C Λ hfed)
    (Λ.withEnv.W.badBy_eq_empty_of_full fun j hj => by
      have := h j
      change t + 1 ≤ _ at hj
      omega)

/-- **Theorem 14.6 with a persistent environment shared by all blocks** (Gottesman, eq. (14.49)):
adversarial local stochastic noise of rate at most `q` on `FT(C)` is simulated, with the same
outcome distribution, by adversarial local stochastic noise of rate at most
`A.choose (t + 1) * q ^ (t + 1)` on `C`, `A = 2 (|B| + 1) |Le| + |Lg|`. -/
theorem mbSimEnv_levelReduces (hfed : Λ.Fed) (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((Q.mbSimEnv C Λ t Le Lg ρE hρE hρE1).ftNoisy _ (Q.mbSimEnv_correct C Λ hfed)
      MBSim.not_countBad_empty) (C.noisy ((B → Rb) × E)) q
      ((2 * Fintype.card (Option B) * Fintype.card Le + Fintype.card Lg).choose (t + 1) *
        q ^ (t + 1)) :=
  MBSim.levelReduces_count (Q.mbSimEnv_correct C Λ hfed)
    (fun j => Λ.withEnv.card_exRec_le j _) I hq

/-- **One level of the threshold theorem with a persistent environment shared by all blocks**
(Gottesman, Theorem 10.4 and eq. (14.59), one level). -/
theorem mbSimEnv_statDist_le (hfed : Λ.Fed) {I : Type*} [Fintype I]
    (ν : AdvNoise ((Q.mbSimEnv C Λ t Le Lg ρE hρE hρE1).ftNoisy _
      (Q.mbSimEnv_correct C Λ hfed) MBSim.not_countBad_empty) I) {q : ℝ} (hq : 0 ≤ q)
    (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out C.ideal ≤ (n + 2) *
      ((2 * Fintype.card (Option B) * Fintype.card Le + Fintype.card Lg).choose (t + 1) *
        q ^ (t + 1)) :=
  MBSim.statDist_out_le (Q.mbSimEnv_correct C Λ hfed) (fun j => Λ.withEnv.card_exRec_le j _) ν
    hq hν

end LevelReduction

/-! ### Admissible gadgets acting jointly on the blocks and the environment -/

section Admissible

variable {t : ℕ}

theorem isGaMB_zero (S : Finset B) (U : Matrix (B → Lb) (B → Lb) ℂ) (s : ℕ) :
    Q.IsGaMB t S U 0 s :=
  ⟨ManyBody.IsSupportedOn.zero S, fun _ _ => by simp, fun _ _ => ⟨0, by simp⟩⟩

variable {Q} in
theorem IsGaMB.add {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {op op' : Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (h : Q.IsGaMB t S U op s)
    (h' : Q.IsGaMB t S U op' s) : Q.IsGaMB t S U (op + op') s := by
  refine ⟨h.supp.add h'.supp, fun r hr => ?_, fun r hr => ?_⟩
  · simp only [Matrix.mul_add, Matrix.add_mul]
    rw [h.gpp r hr, h'.gpp r hr]
  · obtain ⟨A, hA⟩ := h.gcp r hr
    obtain ⟨A', hA'⟩ := h'.gcp r hr
    refine ⟨A + A', ?_⟩
    rw [Matrix.mul_add, Matrix.add_mul, Matrix.add_mul, hA, hA', kronecker_add]

variable {Q} in
/-- **Combinations of gadget branches with faults at the faulty locations are gadget branches**
(the closure used in Theorem 10.3). -/
theorem isGaMB_sum {ι : Type} (u : Finset ι) {S : Finset B} {U : Matrix (B → Lb) (B → Lb) ℂ}
    {G : ι → Matrix (B → Y) (B → Y) ℂ} {s : ℕ} (h : ∀ i ∈ u, Q.IsGaMB t S U (G i) s) :
    Q.IsGaMB t S U (∑ i ∈ u, G i) s := by
  classical
  induction u using Finset.induction_on with
  | empty => simpa using Q.isGaMB_zero S U s
  | insert i u hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

omit [Fintype E] [DecidableEq E] [Fintype Y] [DecidableEq Y] [Fintype B] [DecidableEq B] in
theorem psl_sum {ι : Type} (u : Finset ι) (e e' : E)
    (M : ι → Matrix (∀ o, EnvReg B E Y o) (∀ o, EnvReg B E Y o) ℂ) :
    psl e e' (∑ i ∈ u, M i) = ∑ i ∈ u, psl e e' (M i) := by
  ext x y
  simp [psl, esl, toPair, Matrix.sum_apply]

variable {n : ℕ} {Out : Type} {C : StripCircuit n (B → Lb) Out} {Lk : Type} {Λ : Layout n B Lk}
  {Le Lg : Type} {ρE : Matrix E E ℂ} {hρE : ρE.PosSemidef} {hρE1 : ρE.trace = 1}

/-- **Gadgets interacting with the shared environment are admissible** (the persistent-environment
form of Theorem 10.3): a trace-preserving map whose Kraus operators are sums `∑ i, Gᵢ ⊗ Wᵢ` of
gadget branches `Gᵢ` (with the faulty locations `Fs`) times arbitrary operators `Wᵢ` on the
environment. -/
theorem mbSimEnv_admGad_of_sum (j : Fin (n + 2)) (Fs : Finset Lg)
    (K : KFam (∀ o, EnvReg B E Y o)) (hTP : K.IsTP)
    (hK : ∀ a, ∃ (ι : Type) (_ : Fintype ι) (G : ι → Matrix (B → Y) (B → Y) ℂ)
      (W : ι → Matrix E E ℂ), K.op a = ∑ i, liftE (G i) * envOp (W i) ∧
        ∀ i, Q.IsGaMB t (Λ.blk j) (C.gate j) (G i) Fs.card) :
    (Q.mbSimEnv C Λ t Le Lg ρE hρE hρE1).admGad j Fs K := by
  refine ⟨hTP, fun a e e' => ?_⟩
  obtain ⟨ι, _, G, W, hop, hG⟩ := hK a
  rw [hop, psl_sum]
  simp only [psl_liftE_mul_envOp]
  exact isGaMB_sum _ fun i _ => (hG i).smul _

end Admissible

/-! ### Realizations -/

section Realizations

variable {n : ℕ} {Out : Type} (C : StripCircuit n (B → Lb) Out) {Lk : Type} [Fintype Lk]
  [DecidableEq Lk] (Λ : Layout n B Lk) {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg] {ρE : Matrix E E ℂ} {hρE : ρE.PosSemidef} {hρE1 : ρE.trace = 1}

/-- The fault path without the environment links: the faulty locations of the EC gadgets of the
links of the blocks, and of the gadgets. -/
def restrictSites (Φ : Finset (Site n (Lk ⊕ Fin (n + 1)) Le Lg)) : Finset (Site n Lk Le Lg) :=
  univ.filter fun x => Sum.map (Prod.map Sum.inl id) id x ∈ Φ

theorem ecFaults_restrictSites (Φ : Finset (Site n (Lk ⊕ Fin (n + 1)) Le Lg)) (k : Lk) :
    ecFaults (restrictSites Φ) k = ecFaults Φ (Sum.inl k) := by
  ext a
  simp only [ecFaults, restrictSites, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem gadFaults_restrictSites (Φ : Finset (Site n (Lk ⊕ Fin (n + 1)) Le Lg))
    (j : Fin (n + 2)) : gadFaults (restrictSites Φ) j = gadFaults Φ j := by
  ext a
  simp only [gadFaults, restrictSites, Finset.mem_filter, Finset.mem_univ, true_and]
  rfl

theorem isTP_liftK {F : KFam (B → Y)} (hF : F.IsTP) :
    (KFam.mk F.idx fun a => liftE (E := E) (F.op a)).IsTP := by
  have hF' : ∑ a, (F.op a)ᴴ * F.op a = 1 := hF
  change ∑ a, (liftE (E := E) (F.op a))ᴴ * liftE (F.op a) = 1
  simp only [liftE_conjTranspose, liftE_mul]
  rw [← liftE_sum, hF', liftE_one]

theorem isTP_envK {W : KFam E} (hW : W.IsTP) :
    (KFam.mk W.idx fun w => envOp (B := B) (Y := Y) (W.op w)).IsTP := by
  have hW' : ∑ w, (W.op w)ᴴ * W.op w = 1 := hW
  change ∑ w, (envOp (B := B) (Y := Y) (W.op w))ᴴ * envOp (W.op w) = 1
  simp only [envOp_conjTranspose, envOp_mul]
  rw [← envOp_sum, hW', envOp_one]

variable {Q C Λ} in
/-- **Realizations of `FT(C)` with a shared environment from realizations without it**: the EC
gadgets and gadgets of a realization of `mbSim` (on the fault path without the environment links),
each gadget preceded by an arbitrary channel `Wf j` on the shared environment, the environment
links idle. -/
noncomputable def mbSimEnvOf {Φ : Finset (Site n (Lk ⊕ Fin (n + 1)) Le Lg)}
    (r : (Q.mbSim C Λ t Le Lg).Realization (restrictSites Φ)) (Wf : Fin (n + 2) → KFam E)
    (hW : ∀ j, (Wf j).IsTP) : (Q.mbSimEnv C Λ t Le Lg ρE hρE hρE1).Realization Φ where
  ec := Sum.elim (fun k => KFam.mk (r.ec k).idx fun a => liftE ((r.ec k).op a))
    fun _ => KFam.one
  gad j := (KFam.mk (r.gad j).idx fun a => liftE ((r.gad j).op a)).comp
    (KFam.mk (Wf j).idx fun w => envOp ((Wf j).op w))
  ec_adm k := by
    rcases k with k | i
    · refine ⟨isTP_liftK (r.ec_tp k), fun a => ?_⟩
      obtain ⟨N, hN, hE⟩ := (r.ec_adm k).2 a
      refine ⟨N, by simp only [Sum.elim_inl]; rw [hN], ?_⟩
      rw [← ecFaults_restrictSites]
      exact hE
    · exact ⟨KFam.isTP_one, fun _ => rfl⟩
  gad_adm j := by
    refine ⟨(isTP_liftK (r.gad_tp j)).comp (isTP_envK (hW j)), fun a e e' => ?_⟩
    change Q.IsGaMB t (Λ.blk j) (C.gate j)
      (psl e e' (liftE ((r.gad j).op a.2) * envOp ((Wf j).op a.1))) _
    rw [psl_liftE_mul_envOp, ← gadFaults_restrictSites]
    exact ((r.gad_adm j).2 a.2).smul _

variable {Q C Λ} in
omit [Fintype Lk] in
/-- Realizations with a shared environment exist whenever realizations without it do, for every
choice of channels on the environment. -/
theorem mbSimEnv_nonempty [Finite Lk]
    (h : ∀ Φ, Nonempty ((Q.mbSim C Λ t Le Lg).Realization Φ)) (Wf : Fin (n + 2) → KFam E)
    (hW : ∀ j, (Wf j).IsTP) (Φ : Finset (Site n (Lk ⊕ Fin (n + 1)) Le Lg)) :
    Nonempty ((Q.mbSimEnv C Λ t Le Lg ρE hρE hρE1).Realization Φ) :=
  have := Fintype.ofFinite Lk
  ⟨mbSimEnvOf (h (restrictSites Φ)).some Wf hW⟩

end Realizations

end BlockCode

/-! ### The concrete instance: universal circuits encoded in the Steane code -/

namespace Stab

section SteaneEnv

open HilbertStrip HilbertStrip.CodeSim BlockCode

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} {E : Type} [Fintype E]
  [DecidableEq E]

/-- **Lemma 14.5, Theorem 14.2 and Theorem 14.6 with a persistent environment shared by all
blocks, all hypotheses discharged, for universal multi-qubit circuits encoded in the Steane code**
(`t = 1`, one level). Let `C` be a circuit of Clifford+`T` locations laid out by the blocks of
its locations, the preparation and the measurement acting on all blocks, and let `E` be the
adversary's persistent memory, initially in the state `ρE`. There are a frame and an encoded zero
state of the Steane code for which, in the simulation with gadgets acting jointly on their blocks
and `E`:
* the good exRecs are correct (Theorem 14.1);
* realizations exist for every fault path and every choice of channels on `E` at the gadgets;
* every realization is simulated, with the same outcomes, by a noisy `C` with the syndromes and
  `E` as environment, noisy exactly at the bad exRecs (Lemma 14.5);
* with at most one fault in every exRec the outcome is ideal (Theorem 14.2);
* adversarial local stochastic noise of rate at most `q` on `FT(C)` is simulated by noise of rate
  at most `A.choose 2 * q ^ 2` on `C`, `A = 98 (|B| + 1) + 28` (Theorem 14.6). -/
theorem steaneMBEnv_universal [Fintype Out] [DecidableEq Out]
    (C : StripCircuit n (B → Fin 1 → F2) Out)
    (blk : Fin (n + 2) → Finset B) (hfirst : ∀ b, b ∈ blk 0)
    (hlast : ∀ b, b ∈ blk (Fin.last (n + 1)))
    (hC : ∀ j, IsCliffordTLoc C (Layout.ofBlocks blk hlast) j) (ρE : Matrix E E ℂ)
    (hρE : ρE.PosSemidef) (hρE1 : ρE.trace = 1) :
    ∃ (F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank))
      (z : F.toLogicalFrame.ZeroState)
      (hP : ((blockCode F z).mbSimEnv C (Layout.ofBlocks blk hlast) 1 SteaneLe SteaneLg ρE hρE
        hρE1).Correct (DagExRec.Wiring.countBad (Le := SteaneLe) (Lg := fun _ => SteaneLg) 1)),
      (∀ (Wf : Fin (n + 2) → KFam E), (∀ j, (Wf j).IsTP) → ∀ Φ,
        Nonempty (((blockCode F z).mbSimEnv C (Layout.ofBlocks blk hlast) 1 SteaneLe SteaneLg ρE
          hρE hρE1).Realization Φ)) ∧
      (∀ Φ (r : ((blockCode F z).mbSimEnv C (Layout.ofBlocks blk hlast) 1 SteaneLe SteaneLg ρE
          hρE hρE1).Realization Φ), (r.simReal _ hP).out = r.out ∧
        ((∀ j, ((Layout.ofBlocks blk hlast).withEnv.W.faultsIn Φ j fun _ => false).card ≤ 1) →
          r.out = C.ideal)) ∧
      ∀ (I : Type) [Fintype I] (q : ℝ), 0 ≤ q →
        LevelReduces I (((blockCode F z).mbSimEnv C (Layout.ofBlocks blk hlast) 1 SteaneLe
          SteaneLg ρE hρE hρE1).ftNoisy _ hP MBSim.not_countBad_empty)
          (C.noisy ((B → Fin Steane713.code.rank → F2) × E)) q
          ((2 * Fintype.card (Option B) * Fintype.card SteaneLe +
            Fintype.card SteaneLg).choose (1 + 1) * q ^ (1 + 1)) := by
  obtain ⟨F, hZ, hX, hMin⟩ := exists_frame_transversal
  obtain ⟨z⟩ := StabCode.LogicalFrame.nonempty_zeroState F.toLogicalFrame
  have hfed := Layout.ofBlocks_fed blk hlast hfirst
  exact ⟨F, z, (blockCode F z).mbSimEnv_correct C _ hfed,
    fun Wf hW Φ => mbSimEnv_nonempty (fun Φ => steaneMB_nonempty hZ hX hMin hC Φ) Wf hW Φ,
    fun Φ r => ⟨mbSimEnv_simReal_out hfed r, mbSimEnv_out_eq_ideal hfed r⟩,
    fun I _ q hq => (blockCode F z).mbSimEnv_levelReduces C _ hfed I hq⟩

end SteaneEnv

end Stab

end HilbertMB
