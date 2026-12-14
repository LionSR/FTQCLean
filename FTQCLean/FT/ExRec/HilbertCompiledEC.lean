/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertSteaneFTECProj

/-!
# `FT(C)` with error correction between the locations: the compiled circuit

`FTQCLean.FT.ExRec.HilbertDepthOneTower` compiles circuits in which every block is acted on at most
once, so that `FT(C)` needs no EC gadget. `FTQCLean.FT.ExRec.HilbertSteaneFTEC` writes the Steane EC
gadget with verified ancillas as `118` channel locations of the level below and proves its ECRP
and ECCP under the plain fault count. This file builds the **compiled circuit `FT(C)` of a circuit
of idles and `CNOT`s of any depth**, with this EC gadget on every link (Definition 10.6), as a
`HilbertStrip.ChCircuit` of the level below; `FTQCLean.FT.ExRec.HilbertCompiledECLevel` proves
that it is one level of a tower of channel circuits under arbitrary block-local CP faults.

## The compiled circuit

* A block `b` of the circuit becomes the qubits `(b, q)`, `q : ECQ2`: its `7` data qubits
  `(b, dq i)` and the workspace of its EC gadgets (two ancilla blocks, the records, the qubits of
  the two verifications), reused by every EC gadget of the block (`dq`, `wsOf`, `qsplit`).
* The location `v` becomes `7 + 118 · #(links leaving v)` locations (`GSpec.Slot`, `GSpec.locEq`):
  the column `i` of its transversal gadget (the column gate on the qubits `(c, dq i)`, `c` a block
  of `v`, `GSpec.slotGate`), then for each link leaving `v` the `118` locations `ftGate l` of the
  EC gadget on the qubits of the block of the link.
* The input is the encoded input with zero syndromes and the workspaces in `|0⟩`; the readout
  decodes the data qubits of every block with the Hamming decoder (`GSpec.compileEC`).
* Every location of the compiled circuit is a projective instrument (`GSpec.isProj_slotGate`,
  from `SteaneCh.isProj_ftGate`), so `compileEC` is a channel circuit; the qubits of a location
  are `GSpec.blk1`.

## Main definitions

* `res`, `grp`, `gOp`: an operator of the next level grouped by block, and its restriction to one
  block (`eq_place1_res`, `res_mul`, `isBlockLocal_res_gOp`).
* `blkEq`, `datEq`, `dslice`: the register of the next level in the coordinates of the Steane
  blocks (data qubits, workspaces and environments), and the slices of an operator between
  configurations of the workspaces and environments.
* `GSpec B n Out`: a circuit of idles and `CNOT`s of any depth with any input and readout map;
  `GSpec.compileEC`, `GSpec.blk1`, `GSpec.emb` (the locations of the compiled circuit as locations
  of `FT(C)`).

## Main results

* `dslice_eq_column`, `colK_ideal`, `dslice_mem_colOps`, `dslice_chain_mem`: the data slices of
  the gadget of a location, made of block-local locations of the next level each acting on one
  column, are combinations of transversal operators with the column gates on the good columns
  (the analogue of `DepthOne.tsl_chain_mem` with the workspaces of the EC gadgets).
* `GSpec.locEq_symm_val`, `GSpec.slotSite_injective`: the time order of the compiled circuit.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 10.5, 10.6, Section 12.3.1, Theorem 12.5, Section 13.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace CompiledEC

open HilbertStrip Steane713 Hamming743 PauliFrame.TInjection PauliFrame.ECCircuit BlockCode Stab
  EnvSlice EnvCode DepthOne SteaneCh

/-! ### Operators on one block of a product register -/

section Place

variable {B W : Type} [Fintype B] [DecidableEq B] [DecidableEq W]

/-- **The restriction of an operator to the block `b`**, the other blocks being in the
configuration `g0`. -/
def res (b : B) (g0 : B → W) (N : Matrix (B → W) (B → W) ℂ) : Matrix W W ℂ :=
  Matrix.of fun z z' => N (Function.update g0 b z) (Function.update g0 b z')

theorem place1_apply (b : B) (N : Matrix W W ℂ) (σ τ : B → W) :
    place1 b N σ τ = if ∀ c, c ≠ b → σ c = τ c then N (σ b) (τ b) else 0 := by
  rw [place1, piKronecker_apply, ← Finset.mul_prod_erase univ _ (mem_univ b), Function.update_self]
  have h : ∀ c ∈ univ.erase b, (Function.update (fun _ => (1 : Matrix W W ℂ)) b N c) (σ c)
      (τ c) = if σ c = τ c then 1 else 0 := by
    intro c hc
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hc), Matrix.one_apply]
  rw [Finset.prod_congr rfl h, Finset.prod_ite_zero, Finset.prod_const_one]
  by_cases hc : ∀ c, c ≠ b → σ c = τ c
  · rw [ite_eq_left (fun c hc' => hc c (Finset.ne_of_mem_erase hc')), ite_eq_left hc, mul_one]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc fun c hcb => h c (by simp [hcb])), mul_zero]

theorem res_place1 (b : B) (g0 : B → W) (N : Matrix W W ℂ) : res b g0 (place1 b N) = N := by
  ext z z'
  rw [res, of_apply, place1_apply, ite_eq_left fun c hc => by
    rw [Function.update_of_ne hc, Function.update_of_ne hc]]
  simp

/-- **An operator on the block `b` is `place1 b` of its restriction.** -/
theorem eq_place1_res {N : Matrix (B → W) (B → W) ℂ} {b : B}
    (h : ManyBody.IsSupportedOn (X := fun _ : B => W) N {b}) (g0 : B → W) :
    N = place1 b (res b g0 N) := by
  ext σ τ
  rw [place1_apply]
  split_ifs with hc
  · refine h.2 σ τ _ _ (fun v hv => ?_) (fun v hv => ?_) (fun v hv => hc v (by simpa using hv))
      (fun v hv => ?_)
    · rw [mem_singleton.1 hv, Function.update_self]
    · rw [mem_singleton.1 hv, Function.update_self]
    · rw [Function.update_of_ne (by simpa using hv), Function.update_of_ne (by simpa using hv)]
  · push Not at hc
    obtain ⟨c, hcb, hne⟩ := hc
    exact h.1 σ τ ⟨c, by simpa using hcb, hne⟩

theorem place1_injective (b : B) {N N' : Matrix W W ℂ} (h : place1 b N = place1 b N') :
    N = N' := by
  ext z z'
  have h' := congrArg (res b fun _ => z) h
  rw [res_place1, res_place1] at h'
  rw [h']

omit [DecidableEq W] in
/-- **The restriction of a product of operators on the block `b`** is the product of the
restrictions. -/
theorem res_mul [Fintype W] {N N' : Matrix (B → W) (B → W) ℂ} {b : B}
    (h : ManyBody.IsSupportedOn (X := fun _ : B => W) N {b})
    (h' : ManyBody.IsSupportedOn (X := fun _ : B => W) N' {b}) (g0 : B → W) :
    res b g0 (N * N') = res b g0 N * res b g0 N' := by
  classical
  conv_lhs => rw [eq_place1_res h g0, eq_place1_res h' g0, place1_mul, res_place1]

variable {Y : Type} [DecidableEq Y]

/-- Reading an operator on one block through a bijection of every block. -/
theorem place1_submatrix_piCongr (b : B) (N : Matrix W W ℂ) (e : Y ≃ W) :
    (place1 b N).submatrix (Equiv.piCongrRight fun _ : B => e)
      (Equiv.piCongrRight fun _ : B => e) = place1 b (N.submatrix e e) := by
  ext σ τ
  simp only [submatrix_apply, place1_apply, Equiv.piCongrRight_apply, Pi.map_apply,
    e.injective.eq_iff]

omit [Fintype B] [DecidableEq B] [DecidableEq W] [DecidableEq Y] in
theorem isSupportedOn_submatrix_piCongr {N : Matrix (B → W) (B → W) ℂ} {S : Finset B}
    (h : ManyBody.IsSupportedOn (X := fun _ : B => W) N S) (e : Y ≃ W) :
    ManyBody.IsSupportedOn (X := fun _ : B => Y)
      (N.submatrix (Equiv.piCongrRight fun _ : B => e) (Equiv.piCongrRight fun _ : B => e)) S :=
  ⟨fun σ τ ⟨v, hv, hne⟩ => h.1 _ _ ⟨v, hv, fun h' => hne (e.injective h')⟩,
    fun σ τ σ' τ' h1 h2 h3 h4 => h.2 _ _ _ _ (fun v hv => by simp [h1 v hv])
      (fun v hv => by simp [h2 v hv]) (fun v hv => by simp [h3 v hv])
      (fun v hv => by simp [h4 v hv])⟩

end Place

/-! ### The qubits of the next level grouped by block -/

section Group

variable (B Q E : Type)

/-- **The qubits `(b, q)` of the next level and their environments, grouped by block `b`.** -/
def grp : (B × Q → F2) × (B × Q → E) ≃ (B → (Q → F2) × (Q → E)) where
  toFun p b := (fun q => p.1 (b, q), fun q => p.2 (b, q))
  invFun g := (fun x => (g x.1).1 x.2, fun x => (g x.1).2 x.2)
  left_inv _ := rfl
  right_inv _ := rfl

variable {B Q E}

/-- An operator of the next level, grouped by block. -/
def gOp (M : Matrix ((B × Q → F2) × (B × Q → E)) ((B × Q → F2) × (B × Q → E)) ℂ) :
    Matrix (B → (Q → F2) × (Q → E)) (B → (Q → F2) × (Q → E)) ℂ :=
  M.submatrix (grp B Q E).symm (grp B Q E).symm

theorem gOp_mul [Fintype B] [DecidableEq B] [Fintype Q] [DecidableEq Q] [Fintype E]
    (M N : Matrix ((B × Q → F2) × (B × Q → E)) ((B × Q → F2) × (B × Q → E)) ℂ) :
    gOp (M * N) = gOp M * gOp N :=
  (submatrix_mul_equiv M N _ _ _).symm

/-- **An operator of the next level acting on the qubits of the blocks of `S` and their
environments acts, grouped by block, on the blocks of `S`.** -/
theorem isSupportedOn_gOp [Finite Q]
    {M : Matrix ((B × Q → F2) × (B × Q → E)) ((B × Q → F2) × (B × Q → E)) ℂ}
    {T : Finset (B × Q)} {S : Finset B} (hM : IsBlockLocal M T) (hT : ∀ x ∈ T, x.1 ∈ S) :
    ManyBody.IsSupportedOn (X := fun _ : B => (Q → F2) × (Q → E)) (gOp M) S := by
  have := Fintype.ofFinite Q
  let g : B × Q → (Q → F2) × (Q → E) → F2 × E := fun p y => (y.1 p.2, y.2 p.2)
  have hE : gOp M = (regroupOp M).submatrix (fun u b' => g b' (u b'.1))
      (fun u b' => g b' (u b'.1)) := by
    ext u u'
    rfl
  have h1 : ManyBody.IsSupportedOn (X := fun _ : B × Q => F2 × E) (regroupOp M) (S ×ˢ univ) :=
    ManyBody.IsSupportedOn.mono hM fun x hx => mem_product.2 ⟨hT x hx, mem_univ _⟩
  rw [hE]
  exact isSupportedOn_submatrix_regroup h1 Prod.fst g (fun b' => by simp)
    fun v x x' hx => Prod.ext (funext fun q => congrArg Prod.fst (hx (v, q) rfl))
      (funext fun q => congrArg Prod.snd (hx (v, q) rfl))

variable [DecidableEq B]

/-- The environment configuration of the next level with the environments `e` on the qubits of
the block `b`, the others as in `g0`. -/
def envLift (b : B) (g0 : B → (Q → F2) × (Q → E)) (e : Q → E) : B × Q → E :=
  fun x => if x.1 = b then e x.2 else (g0 x.1).2 x.2

theorem grp_symm_update (b : B) (g0 : B → (Q → F2) × (Q → E)) (z : (Q → F2) × (Q → E)) :
    (grp B Q E).symm (Function.update g0 b z) =
      (fun x => if x.1 = b then z.1 x.2 else (g0 x.1).1 x.2, envLift b g0 z.2) := by
  refine Prod.ext (funext fun x => ?_) (funext fun x => ?_)
  · obtain ⟨c, q⟩ := x
    change (Function.update g0 b z c).1 q = _
    by_cases hx : c = b
    · subst hx
      simp
    · rw [Function.update_of_ne hx]
      simp [hx]
  · obtain ⟨c, q⟩ := x
    change (Function.update g0 b z c).2 q = _
    by_cases hx : c = b
    · subst hx
      simp [envLift]
    · rw [Function.update_of_ne hx]
      simp [envLift, hx]

/-- **The restriction to one block of an operator acting on the qubits `{b} × T`** acts on the
qubits of `T` and their environments. -/
theorem isBlockLocal_res_gOp
    {M : Matrix ((B × Q → F2) × (B × Q → E)) ((B × Q → F2) × (B × Q → E)) ℂ} {b : B}
    {T : Finset Q} (hM : IsBlockLocal M ({b} ×ˢ T)) (g0 : B → (Q → F2) × (Q → E)) :
    IsBlockLocal (res b g0 (gOp M)) T := by
  -- the configuration of the next level with `τ` on the block `b`
  let L : (Q → F2 × E) → (B × Q → F2 × E) := fun τ x =>
    if x.1 = b then τ x.2 else ((g0 x.1).1 x.2, (g0 x.1).2 x.2)
  have hE : ∀ τ τ', regroupOp (res b g0 (gOp M)) τ τ' = regroupOp M (L τ) (L τ') := by
    intro τ τ'
    change M ((grp B Q E).symm (Function.update g0 b _))
      ((grp B Q E).symm (Function.update g0 b _)) = _
    rw [grp_symm_update, grp_symm_update]
    congr 1
    · refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
        by_cases hx : x.1 = b <;> simp [L, envLift, hx]
    · refine Prod.ext (funext fun x => ?_) (funext fun x => ?_) <;>
        by_cases hx : x.1 = b <;> simp [L, envLift, hx]
  have hmem : ∀ x : B × Q, x ∈ ({b} : Finset B) ×ˢ T ↔ x.1 = b ∧ x.2 ∈ T := fun x => by
    simp only [mem_product, mem_singleton]
  refine ⟨fun τ τ' ⟨q, hq, hne⟩ => ?_, fun τ τ' σ σ' h1 h2 h3 h4 => ?_⟩
  · rw [hE]
    exact hM.1 _ _ ⟨(b, q), fun h => hq ((hmem _).1 h).2, by simpa [L] using hne⟩
  · rw [hE, hE]
    refine hM.2 _ _ _ _ (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
    · obtain ⟨hxb, hxT⟩ := (hmem x).1 hx
      simp [L, hxb, h1 x.2 hxT]
    · obtain ⟨hxb, hxT⟩ := (hmem x).1 hx
      simp [L, hxb, h2 x.2 hxT]
    · by_cases hxb : x.1 = b
      · simp only [L, hxb, ite_true]
        exact h3 x.2 fun h => hx ((hmem x).2 ⟨hxb, h⟩)
      · simp [L, hxb]
    · by_cases hxb : x.1 = b
      · simp only [L, hxb, ite_true]
        exact h4 x.2 fun h => hx ((hmem x).2 ⟨hxb, h⟩)
      · simp [L, hxb]

end Group

/-! ### The qubits of one block: data qubits, workspace and environments -/

section Block

/-- **The data qubit `i` of a block** (the block `0` of the register of the EC gadget). -/
def dq (i : Fin 7) : ECQ2 := Sum.inl (Sum.inl (0, i))

theorem dq_injective : Function.Injective dq := fun i j h => by
  simpa [dq] using h

/-- The data qubits of a block. -/
def IsData (q : ECQ2) : Prop := ∃ i, q = dq i

/-- The workspace bits of a configuration of the qubits of a block: the two ancilla blocks, the
records and the qubits of the verifications. -/
def wsOf (σ : Reg2) : (Fin 7 → F2) × (Fin 7 → F2) × Rg × (XQ → F2) :=
  (b1 (σ ∘ Sum.inl ∘ Sum.inl), b2 (σ ∘ Sum.inl ∘ Sum.inl), σ ∘ Sum.inl ∘ Sum.inr, σ ∘ Sum.inr)

variable {Eb : Type}

theorem blkEquiv2_dq (d : Fin 7 → F2) (w : EnvE2 Eb) (i : Fin 7) :
    (blkEquiv2 Eb (d, w)).1 (dq i) = d i :=
  rfl

theorem wsOf_blkEquiv2 (d : Fin 7 → F2) (w : EnvE2 Eb) : wsOf (blkEquiv2 Eb (d, w)).1 = w.1 :=
  rfl

/-- **The workspace qubits of a block do not depend on its data qubits.** -/
theorem blkEquiv2_nondata {q : ECQ2} (hq : ¬IsData q) (d d' : Fin 7 → F2) {w w' : EnvE2 Eb}
    (hw : w.1 = w'.1) : (blkEquiv2 Eb (d, w)).1 q = (blkEquiv2 Eb (d', w')).1 q := by
  obtain ⟨⟨a, b, r, x⟩, e⟩ := w
  obtain ⟨⟨a', b', r', x'⟩, e'⟩ := w'
  simp only [Prod.mk.injEq] at hw
  obtain ⟨rfl, rfl, rfl, rfl⟩ := hw
  rcases q with (⟨c, j⟩ | r) | x
  · have hc : c ≠ 0 := fun hc => hq ⟨j, by rw [hc]; rfl⟩
    change gl d a b (c, j) = gl d' a b (c, j)
    simp [gl, hc]
  · rfl
  · rfl

/-- **Configurations of a block agreeing on the workspace qubits have the same workspace
bits.** -/
theorem wsOf_eq_of_agree {σ σ' : Reg2} (h : ∀ q, ¬IsData q → σ q = σ' q) :
    wsOf σ = wsOf σ' := by
  have hd : ∀ q, (∀ i, q ≠ dq i) → σ q = σ' q := fun q hq => h q fun ⟨i, hi⟩ => hq i hi
  simp only [wsOf, Prod.mk.injEq]
  refine ⟨funext fun j => hd _ fun i hi => ?_, funext fun j => hd _ fun i hi => ?_,
    funext fun r => hd _ fun i hi => ?_, funext fun x => hd _ fun i hi => ?_⟩
  · simp [dq] at hi
  · simp [dq] at hi
  · simp [dq] at hi
  · simp [dq] at hi

end Block

/-! ### The register of the next level in the coordinates of the Steane blocks -/

section Coords

/-- The workspace and environment register of a block is finite (a named instance keeps the
instance problems of functions into it small). -/
instance instFintypeEnvE2 (Eb : Type) [Fintype Eb] [DecidableEq Eb] : Fintype (EnvE2 Eb) :=
  instFintypeProd _ _

variable (B Eb : Type)

/-- **The physical register of the blocks with their workspaces and environments, as the qubits
and the environments of the next level.** -/
def blkEq : (B → (Fin 7 → F2) × EnvE2 Eb) ≃ (B × ECQ2 → F2) × (B × ECQ2 → Eb) :=
  (Equiv.piCongrRight fun _ => blkEquiv2 Eb).trans (grp B ECQ2 Eb).symm

/-- **The data qubits of the blocks and the rest (workspaces and environments), as the qubits
and the environments of the next level.** -/
def datEq : (B → Fin 7 → F2) × (B → EnvE2 Eb) ≃ (B × ECQ2 → F2) × (B × ECQ2 → Eb) :=
  (eP B (Fin 7 → F2) (EnvE2 Eb)).symm.trans (blkEq B Eb)

variable {B Eb}

theorem datEq_fst (y : B → Fin 7 → F2) (u : B → EnvE2 Eb) (x : B × ECQ2) :
    (datEq B Eb (y, u)).1 x = (blkEquiv2 Eb (y x.1, u x.1)).1 x.2 :=
  rfl

theorem datEq_snd (y : B → Fin 7 → F2) (u : B → EnvE2 Eb) (x : B × ECQ2) :
    (datEq B Eb (y, u)).2 x = (u x.1).2 x.2 :=
  rfl

theorem datEq_dq (y : B → Fin 7 → F2) (u : B → EnvE2 Eb) (c : B) (i : Fin 7) :
    (datEq B Eb (y, u)).1 (c, dq i) = y c i :=
  rfl

/-- The register of the next level. -/
abbrev L1 (B Eb : Type) : Type := (B × ECQ2 → F2) × (B × ECQ2 → Eb)

/-- **The data slice of an operator of the next level**: the operator on the data qubits of the
blocks between the configurations `u`, `u'` of the workspaces and the environments. -/
def dslice (u u' : B → EnvE2 Eb) (M : Matrix (L1 B Eb) (L1 B Eb) ℂ) :
    Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ :=
  Matrix.of fun y y' => M (datEq B Eb (y, u)) (datEq B Eb (y', u'))

theorem dslice_eq (u u' : B → EnvE2 Eb) (M : Matrix (L1 B Eb) (L1 B Eb) ℂ) :
    dslice u u' M = esl u u' ((M.submatrix (blkEq B Eb) (blkEq B Eb)).submatrix
      (eP B (Fin 7 → F2) (EnvE2 Eb)).symm (eP B (Fin 7 → F2) (EnvE2 Eb)).symm) :=
  rfl

variable [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb]

theorem dslice_mul (u u' : B → EnvE2 Eb) (M N : Matrix (L1 B Eb) (L1 B Eb) ℂ) :
    dslice u u' (M * N) = ∑ u'', dslice u u'' M * dslice u'' u' N := by
  ext y y'
  classical
  simp only [dslice, of_apply, Matrix.mul_apply, Matrix.sum_apply]
  rw [← (datEq B Eb).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]

omit [DecidableEq B] [Fintype Eb] in
theorem dslice_one (u u' : B → EnvE2 Eb) :
    dslice u u' (1 : Matrix (L1 B Eb) (L1 B Eb) ℂ) = (if u = u' then (1 : ℂ) else 0) • 1 := by
  ext y y'
  simp only [dslice, of_apply, Matrix.one_apply, (datEq B Eb).injective.eq_iff, Prod.mk.injEq,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h : u = u' <;> by_cases h' : y = y' <;> simp [h, h']

end Coords

/-! ### Transversal gadgets of the next level -/

section Column

variable {B Eb : Type} [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb]

/-- The data configuration with `x` on the column `i` of the blocks of `S`, `0` elsewhere. -/
def extC (S : Finset B) (i : Fin 7) (x : {c // c ∈ S} → F2) : B → Fin 7 → F2 :=
  fun c k => if h : c ∈ S ∧ k = i then x ⟨c, h.1⟩ else 0

/-- **The column operator of a data slice**: the entries between configurations supported on
the column `i` of the blocks of `S`. -/
def colK (u u' : B → EnvE2 Eb) (M : Matrix (L1 B Eb) (L1 B Eb) ℂ) (S : Finset B) (i : Fin 7) :
    Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ :=
  Matrix.of fun x x' => dslice u u' M (extC S i x) (extC S i x')

/-- The workspaces and environments `u`, `u'` agree off the column `i` of the blocks of `S`:
the same workspace bits, the same environments off the qubits `(c, dq i)`, `c ∈ S`. -/
def AgreeOff (S : Finset B) (i : Fin 7) (u u' : B → EnvE2 Eb) : Prop :=
  (∀ c, (u c).1 = (u' c).1) ∧ ∀ c q, ¬(c ∈ S ∧ q = dq i) → (u c).2 q = (u' c).2 q

omit [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb] in
theorem mem_col_iff (S : Finset B) (i : Fin 7) (x : B × ECQ2) :
    x ∈ S ×ˢ {dq i} ↔ x.1 ∈ S ∧ x.2 = dq i := by
  simp only [mem_product, mem_singleton]

omit [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb] in
/-- **Configurations agreeing off a column of the data qubits, with workspaces and environments
agreeing off it, agree on every qubit and environment off the column.** -/
theorem datEq_agree {S : Finset B} {i : Fin 7} {u u' : B → EnvE2 Eb} (hA : AgreeOff S i u u')
    {z z' : B → Fin 7 → F2} (hz : ∀ c k, ¬(c ∈ S ∧ k = i) → z c k = z' c k) (x : B × ECQ2)
    (hx : x ∉ S ×ˢ {dq i}) :
    (datEq B Eb (z, u)).1 x = (datEq B Eb (z', u')).1 x ∧
      (datEq B Eb (z, u)).2 x = (datEq B Eb (z', u')).2 x := by
  obtain ⟨c, q⟩ := x
  have hx' : ¬(c ∈ S ∧ q = dq i) := fun h => hx ((mem_col_iff S i _).2 h)
  refine ⟨?_, hA.2 c q hx'⟩
  by_cases hq : IsData q
  · obtain ⟨k, rfl⟩ := hq
    exact hz c k fun h => hx' ⟨h.1, by rw [h.2]⟩
  · exact blkEquiv2_nondata hq _ _ (hA.1 c)

omit [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb] in
/-- **A block-local operator on the column `i` of `S` vanishes between workspaces and
environments that differ off the column.** -/
theorem eq_zero_of_not_agreeOff {M : Matrix (L1 B Eb) (L1 B Eb) ℂ} {S : Finset B} {i : Fin 7}
    (hM : IsBlockLocal M (S ×ˢ {dq i})) {u u' : B → EnvE2 Eb} (hA : ¬AgreeOff S i u u')
    (z z' : B → Fin 7 → F2) : M (datEq B Eb (z, u)) (datEq B Eb (z', u')) = 0 := by
  change regroupOp M (fun x => ((datEq B Eb (z, u)).1 x, (datEq B Eb (z, u)).2 x))
    (fun x => ((datEq B Eb (z', u')).1 x, (datEq B Eb (z', u')).2 x)) = 0
  unfold AgreeOff at hA
  rw [not_and_or] at hA
  rcases hA with hA | hA
  · push Not at hA
    obtain ⟨c, hc⟩ := hA
    have : ∃ q, ¬IsData q ∧ (blkEquiv2 Eb (z c, u c)).1 q ≠ (blkEquiv2 Eb (z' c, u' c)).1 q := by
      by_contra hcon
      push Not at hcon
      have h := wsOf_eq_of_agree hcon
      rw [wsOf_blkEquiv2, wsOf_blkEquiv2] at h
      exact hc h
    obtain ⟨q, hq, hne⟩ := this
    refine hM.1 _ _ ⟨(c, q), fun h => hq ⟨i, ((mem_col_iff S i _).1 h).2⟩, fun h => hne ?_⟩
    exact congrArg Prod.fst h
  · push Not at hA
    obtain ⟨c, q, hcq, hne⟩ := hA
    exact hM.1 _ _ ⟨(c, q), fun h => hcq ((mem_col_iff S i _).1 h).1
      ((mem_col_iff S i _).1 h).2, fun h => hne (congrArg Prod.snd h)⟩

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The data slice of an operator acting on the column `i` of the blocks of `S` is a
transversal operator with the single nontrivial column `i`.** -/
theorem dslice_eq_column {M : Matrix (L1 B Eb) (L1 B Eb) ℂ} {S : Finset B} {i : Fin 7}
    (hM : IsBlockLocal M (S ×ˢ {dq i})) (u u' : B → EnvE2 Eb) :
    dslice u u' M = ManyBody.place (X := fun _ => Fin 7 → F2) S
      (QCode.transversalOp (X := fun _ : Fin 7 => F2)
        (Function.update (fun _ => 1) i (colK u u' M S i))) := by
  ext y y'
  rw [ManyBody.place_apply, transversalOp_update_apply]
  by_cases hA : AgreeOff S i u u'
  · by_cases hy : ∀ c k, ¬(c ∈ S ∧ k = i) → y c k = y' c k
    · have h1 : ∀ v ∉ S, y v = y' v := fun v hv => funext fun k => hy v k fun h => hv h.1
      have h2 : ∀ k ≠ i, (fun a : {c // c ∈ S} => y a k) = fun a : {c // c ∈ S} => y' a k :=
        fun k hk => funext fun a => hy a k fun h => hk h.2
      rw [ite_eq_left h1, ite_eq_left h2]
      have hext : ∀ (z : B → Fin 7 → F2) c k, ¬(c ∈ S ∧ k = i) →
          extC S i (fun a : {c // c ∈ S} => z a i) c k = 0 := fun z c k h => by
        simp [extC, h]
      change regroupOp M (fun x => ((datEq B Eb (y, u)).1 x, (datEq B Eb (y, u)).2 x))
          (fun x => ((datEq B Eb (y', u')).1 x, (datEq B Eb (y', u')).2 x)) =
        regroupOp M (fun x => ((datEq B Eb (extC S i fun a => y a i, u)).1 x,
            (datEq B Eb (extC S i fun a => y a i, u)).2 x))
          (fun x => ((datEq B Eb (extC S i fun a => y' a i, u')).1 x,
            (datEq B Eb (extC S i fun a => y' a i, u')).2 x))
      refine hM.2 _ _ _ _ (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_) (fun x hx => ?_)
      · obtain ⟨c, q⟩ := x
        obtain ⟨hc, rfl⟩ := (mem_col_iff S i _).1 hx
        simp [datEq_dq, extC, hc, datEq_snd]
      · obtain ⟨c, q⟩ := x
        obtain ⟨hc, rfl⟩ := (mem_col_iff S i _).1 hx
        simp [datEq_dq, extC, hc, datEq_snd]
      · obtain ⟨h1, h2⟩ := datEq_agree hA hy x hx
        rw [h1, h2]
      · obtain ⟨h1, h2⟩ := datEq_agree (z := extC S i fun a => y a i)
          (z' := extC S i fun a => y' a i) hA (fun c k h => by rw [hext _ c k h, hext _ c k h])
          x hx
        rw [h1, h2]
    · push Not at hy
      obtain ⟨c, k, hck, hne⟩ := hy
      have h0 : dslice u u' M y y' = 0 := by
        change regroupOp M (fun x => ((datEq B Eb (y, u)).1 x, (datEq B Eb (y, u)).2 x))
          (fun x => ((datEq B Eb (y', u')).1 x, (datEq B Eb (y', u')).2 x)) = 0
        refine hM.1 _ _ ⟨(c, dq k), fun h => ?_, fun h => hne (congrArg Prod.fst h)⟩
        obtain ⟨h1, h2⟩ := (mem_col_iff S i _).1 h
        exact hck h1 (dq_injective h2)
      rw [h0]
      symm
      split_ifs with h1 h2
      · exfalso
        by_cases hc : c ∈ S
        · exact hne (congrFun (h2 k (hck hc)) ⟨c, hc⟩)
        · exact hne (congrFun (h1 c hc) k)
      · rfl
      · rfl
  · have h0 : ∀ z z', dslice u u' M z z' = 0 := fun z z' => eq_zero_of_not_agreeOff hM hA z z'
    rw [h0]
    split_ifs <;> simp [colK, h0]

/-- The qubits `(c, dq i)`, `c ∈ S`: the column `i` of the data qubits of the blocks of `S`. -/
def colι (S : Finset B) (i : Fin 7) : {c // c ∈ S} → B × ECQ2 := fun c => (c.val, dq i)

omit [Fintype B] [DecidableEq B] [Fintype Eb] [DecidableEq Eb] in
theorem colι_injective (S : Finset B) (i : Fin 7) : Function.Injective (colι S i) :=
  fun _ _ h => Subtype.ext (congrArg Prod.fst h)

/-- The environments of a configuration of the workspaces and environments of the blocks. -/
def envOf (u : B → EnvE2 Eb) : B × ECQ2 → Eb := fun x => (u x.1).2 x.2

omit [Fintype Eb] [DecidableEq Eb] in
open scoped Classical in
/-- **The column operator of an ideal location of a column**: the column gate, times the
environment operator, between equal workspace bits. -/
theorem colK_ideal (u u' : B → EnvE2 Eb) (S : Finset B) (i : Fin 7)
    (G : Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ)
    (A : Matrix (B × ECQ2 → Eb) (B × ECQ2 → Eb) ℂ) :
    colK u u' (liftI (colι S i) G ⊗ₖ A) S i =
      (if ∀ c, (u c).1 = (u' c).1 then A (envOf u) (envOf u') else 0) • G := by
  have hcomp : ∀ (z : {c // c ∈ S} → F2) (w : B → EnvE2 Eb),
      (datEq B Eb (extC S i z, w)).1 ∘ colι S i = z := by
    intro z w
    funext a
    simp [colι, datEq_dq, extC, a.property]
  have hoff : ∀ x x' : {c // c ∈ S} → F2, OffImg (colι S i) (datEq B Eb (extC S i x, u)).1
      (datEq B Eb (extC S i x', u')).1 ↔ ∀ c, (u c).1 = (u' c).1 := by
    intro x x'
    constructor
    · intro hO c
      have h := wsOf_eq_of_agree (σ := (blkEquiv2 Eb (extC S i x c, u c)).1)
        (σ' := (blkEquiv2 Eb (extC S i x' c, u' c)).1) fun q hq =>
          hO (c, q) fun a ha => hq ⟨i, (congrArg Prod.snd ha).symm⟩
      rwa [wsOf_blkEquiv2, wsOf_blkEquiv2] at h
    · rintro hw ⟨c, q⟩ hnot
      by_cases hq : IsData q
      · obtain ⟨k, rfl⟩ := hq
        have hck : ¬(c ∈ S ∧ k = i) := fun h => hnot ⟨c, h.1⟩ (by simp [colι, h.2])
        change extC S i x c k = extC S i x' c k
        simp [extC, hck]
      · exact blkEquiv2_nondata hq _ _ (hw c)
  ext x x'
  simp only [colK, dslice, of_apply, kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul, liftI]
  by_cases h : ∀ c, (u c).1 = (u' c).1
  · rw [ite_eq_left ((hoff x x').2 h), ite_eq_left h, hcomp, hcomp, mul_comm]
    rfl
  · rw [ite_eq_right fun h' => h ((hoff x x').1 h'), ite_eq_right h, zero_mul, zero_mul]

omit [Fintype Eb] [DecidableEq Eb] in
theorem placeOn_update_smul (S : Finset B) (i : Fin 7) (c : ℂ)
    (K : Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) :
    ManyBody.place (X := fun _ => Fin 7 → F2) S (QCode.transversalOp (X := fun _ : Fin 7 => F2)
      (Function.update (fun _ => 1) i (c • K))) =
    c • ManyBody.place (X := fun _ => Fin 7 → F2) S (QCode.transversalOp (X := fun _ : Fin 7 => F2)
      (Function.update (fun _ => 1) i K)) := by
  ext y y'
  simp only [ManyBody.place_apply, transversalOp_update_apply, Matrix.smul_apply, smul_eq_mul]
  split_ifs <;> simp

omit [Fintype Eb] [DecidableEq Eb] in
/-- **The data slices of a location of the column `i` of a transversal gadget** are column
operators: anything if the location is faulty, the column gate if it is ideal. -/
theorem dslice_mem_colOps (g : DGate B) (Fs : Finset (Fin 7)) (i : Fin 7)
    {M : Matrix (L1 B Eb) (L1 B Eb) ℂ} (hM : IsBlockLocal M (g.blk ×ˢ {dq i}))
    (hid : i ∉ Fs → ∃ A, M = liftI (colι g.blk i) g.colGate ⊗ₖ A) (u u' : B → EnvE2 Eb) :
    dslice u u' M ∈ Submodule.span ℂ (colOps g Fs i) := by
  rw [dslice_eq_column hM]
  by_cases hi : i ∈ Fs
  · exact Submodule.subset_span ⟨_, Or.inl hi, rfl⟩
  · obtain ⟨A, rfl⟩ := hid hi
    rw [colK_ideal, placeOn_update_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, Or.inr rfl, rfl⟩)

/-- **The data slices of a chain of maps making up a transversal gadget** lie in the span of the
partial transversal gadgets (the analogue of `DepthOne.tsl_chain_mem` with the workspaces of the
blocks). -/
theorem dslice_chain_mem (g : DGate B) (Fs : Finset (Fin 7)) (f : ℕ → KFam (L1 B Eb))
    (a0 : ℕ) (hf : ∀ (i : Fin 7) k (u u' : B → EnvE2 Eb),
      dslice u u' ((f (a0 + i.val)).op k) ∈ Submodule.span ℂ (colOps g Fs i)) :
    ∀ m ≤ 7, ∀ p (u u' : B → EnvE2 Eb),
      dslice u u' ((KFam.chain f a0 m).op p) ∈ Submodule.span ℂ (partGad g Fs m)
  | 0, _, _, u, u' => by
    change dslice u u' 1 ∈ _
    rw [dslice_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_partGad g Fs))
  | m + 1, hm, p, u, u' => by
    change dslice u u' ((f (a0 + m)).op p.2 * (KFam.chain f a0 m).op p.1) ∈ _
    rw [dslice_mul]
    refine Submodule.sum_mem _ fun u'' _ => ?_
    have h := Submodule.mul_mem_mul (hf ⟨m, by omega⟩ p.2 u u'')
      (dslice_chain_mem g Fs f a0 hf m (by omega) p.1 u'' u')
    rw [Submodule.span_mul_span] at h
    exact Submodule.span_mono (colOps_mul_partGad g Fs ⟨m, by omega⟩) h

end Column

/-! ### The qubits of the next level: data qubits and workspace bits -/

section Split

/-- The workspace bits of one block: the two ancilla blocks, the records and the qubits of the
verifications. -/
abbrev WSb : Type := (Fin 7 → F2) × (Fin 7 → F2) × Rg × (XQ → F2)

/-- The workspace bits of a block form a finite type (a named instance keeps the instance
problems of functions into it small). -/
instance instFintypeWSb : Fintype WSb :=
  instFintypeProd _ _

noncomputable instance instDecidableEqWSb : DecidableEq WSb :=
  Classical.decEq _

variable (B : Type)

/-- **The qubits of the next level as the data qubits of the blocks and their workspace bits.** -/
def qsplit : (B × ECQ2 → F2) ≃ (B → Fin 7 → F2) × (B → WSb) where
  toFun σ := (fun b i => σ (b, dq i), fun b => wsOf fun q => σ (b, q))
  invFun p x := (blkEquiv2 Unit (p.1 x.1, (p.2 x.1, fun _ => ()))).1 x.2
  left_inv σ := by
    funext x
    obtain ⟨b, q⟩ := x
    have h := (blkEquiv2 Unit).apply_symm_apply ((fun q => σ (b, q)), fun _ => ())
    exact congrFun (congrArg Prod.fst h) q
  right_inv _ := rfl

variable {B}

theorem datEq_fst_eq {Eb : Type} (y : B → Fin 7 → F2) (u : B → EnvE2 Eb) :
    (datEq B Eb (y, u)).1 = (qsplit B).symm (y, fun b => (u b).1) :=
  rfl

end Split

/-! ### Circuits of idles and `CNOT`s of any depth, and their compilation with error correction -/

/-- **A circuit of idles and `CNOT`s of any depth** on blocks with one logical qubit each, with
an arbitrary input state and an arbitrary classical post-processing of the final `Z` readout. A
block may be acted on by any number of locations (compare `DepthOne.DSpec`, where every block is
acted on at most once). -/
structure GSpec (B : Type) [Fintype B] [DecidableEq B] (n : ℕ) (Out : Type) where
  /-- The gate of each location. -/
  kind : Fin (n + 2) → DGate B
  /-- The input state. -/
  input : (B → Fin 1 → F2) → ℂ
  input_norm : star input ⬝ᵥ input = 1
  /-- The classical post-processing of the readout. -/
  read : (B → Fin 1 → F2) → Out

namespace GSpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} (D : GSpec B n Out)

/-- The blocks of each location. -/
def blk (j : Fin (n + 2)) : Finset B :=
  (D.kind j).blk

/-- The circuit. -/
noncomputable def circuit : StripCircuit n (B → Fin 1 → F2) Out where
  gate j := (D.kind j).mat
  gate_isometry j := (D.kind j).mat_isometry
  input := D.input
  input_norm := D.input_norm
  read := D.read

theorem gate_local (j : Fin (n + 2)) :
    ManyBody.IsSupportedOn (X := fun _ : B => Fin 1 → F2) (D.circuit.gate j) (D.blk j) :=
  (D.kind j).isSupportedOn_mat

/-- The links of the circuit: a location and a block it acts on, if a later location acts on
the block. -/
abbrev Lk : Type := Layout.ULink D.blk

/-- The block structure of the circuit. -/
abbrev lay : Layout n B D.Lk := Layout.ofUses D.blk

/-- The links leaving the location `v`. -/
def outs (v : Fin (n + 2)) : Finset D.Lk :=
  MBSim.outL D.lay v

/-- The number of links leaving the location `v`. -/
def cnt (v : Fin (n + 2)) : ℕ :=
  (D.outs v).card

/-- **The order of the EC gadgets after the location `v`** in the compiled circuit. -/
noncomputable def segL (v : Fin (n + 2)) : List D.Lk :=
  (D.outs v).toList.reverse

theorem length_segL (v : Fin (n + 2)) : (D.segL v).length = D.cnt v := by
  simp [segL, cnt]

/-- The `m`-th link leaving `v`, in the order of the compiled circuit. -/
noncomputable def seg (v : Fin (n + 2)) (m : Fin (D.cnt v)) : D.Lk :=
  (D.segL v).get (Fin.cast (D.length_segL v).symm m)

theorem seg_mem (v : Fin (n + 2)) (m : Fin (D.cnt v)) : D.seg v m ∈ D.outs v := by
  have h := List.get_mem (D.segL v) (Fin.cast (D.length_segL v).symm m)
  exact Finset.mem_toList.1 (List.mem_reverse.1 h)

theorem prod_seg (v : Fin (n + 2)) (m : Fin (D.cnt v)) : D.lay.W.prod (D.seg v m) = v :=
  (Finset.mem_filter.1 (D.seg_mem v m)).2

theorem seg_injective (v : Fin (n + 2)) : Function.Injective (D.seg v) := by
  intro m m' h
  have hnd : (D.segL v).Nodup := List.nodup_reverse.2 (Finset.nodup_toList _)
  have := hnd.get_inj_iff.1 h
  exact Fin.ext (by simpa using congrArg Fin.val this)

/-- The position of a link among the links leaving its producer. -/
noncomputable def segIdx (k : D.Lk) : Fin (D.cnt (D.lay.W.prod k)) :=
  ⟨(D.segL (D.lay.W.prod k)).idxOf k, by
    rw [← D.length_segL]
    refine List.idxOf_lt_length_iff.2 ?_
    simp [segL, outs, MBSim.outL]⟩

theorem seg_segIdx (k : D.Lk) : D.seg (D.lay.W.prod k) (D.segIdx k) = k := by
  simp [seg, segIdx]

/-- The number of locations of the compiled circuit for the location `v`: the `7` columns of
its transversal gadget, and `118` locations for the EC gadget of each link leaving it. -/
def len (v : Fin (n + 2)) : ℕ :=
  7 + D.cnt v * 118

/-- **The locations of the compiled circuit for the location `v`**: a column of its gadget, or
a location of the EC gadget of a link leaving it. -/
abbrev Slot (v : Fin (n + 2)) : Type :=
  Fin 7 ⊕ (Fin (D.cnt v) × Fin 118)

/-- The slots in time order. -/
def slotE (v : Fin (n + 2)) : D.Slot v ≃ Fin (D.len v) :=
  (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv

theorem slotE_inl (v : Fin (n + 2)) (i : Fin 7) : (D.slotE v (Sum.inl i) : ℕ) = i :=
  rfl

theorem slotE_inr (v : Fin (n + 2)) (m : Fin (D.cnt v)) (l : Fin 118) :
    (D.slotE v (Sum.inr (m, l)) : ℕ) = 7 + (l + 118 * m) :=
  rfl

/-- The number of locations of the compiled circuit. -/
def total : ℕ :=
  ∑ v, D.len v

/-- The compiled circuit has `n1 + 2` locations. -/
def n1 : ℕ :=
  D.total - 2

theorem total_eq : D.total = D.n1 + 2 := by
  have h : 2 ≤ D.total := by
    have h1 : ∑ _v : Fin (n + 2), 7 ≤ D.total := Finset.sum_le_sum fun v _ => by
      simp [len]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
    omega
  rw [n1]
  omega

/-- **The locations of the compiled circuit**, in time order: for every location `v` of the
circuit, the columns of its gadget, then the EC gadgets of the links leaving it. -/
def locEq : Fin (D.n1 + 2) ≃ Σ v, D.Slot v :=
  (finCongr D.total_eq.symm).trans
    (finSigmaFinEquiv.symm.trans (Equiv.sigmaCongrRight fun v => (D.slotE v).symm))

/-- The number of locations of the compiled circuit for the location `u` (`0` past the end). -/
def lenN (u : ℕ) : ℕ :=
  if h : u < n + 2 then D.len ⟨u, h⟩ else 0

/-- **The first location of the compiled circuit for the location `v`.** -/
def start (v : ℕ) : ℕ :=
  ∑ u ∈ range v, D.lenN u

theorem start_succ (v : ℕ) : D.start (v + 1) = D.start v + D.lenN v :=
  Finset.sum_range_succ _ _

theorem locEq_symm_val (v : Fin (n + 2)) (s : D.Slot v) :
    (D.locEq.symm ⟨v, s⟩ : ℕ) = D.start v + D.slotE v s := by
  have h : ∑ i : Fin v, D.len (Fin.castLE v.isLt.le i) = D.start v := by
    rw [start, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [lenN, show (i : ℕ) < n + 2 by omega]
    rfl
  have e1 : (D.locEq.symm ⟨v, s⟩ : ℕ) =
      (finSigmaFinEquiv (n := D.len) ⟨v, D.slotE v s⟩ : ℕ) :=
    rfl
  rw [e1, finSigmaFinEquiv_apply, h]

/-- **The location of `FT(C)` of each slot**: the column `i` of the gadget of `v`, or the
location `l` of the EC gadget of the `m`-th link leaving `v`. -/
noncomputable def slotSite (v : Fin (n + 2)) : D.Slot v → Site n D.Lk (Fin 118) (Fin 7)
  | Sum.inl i => DagExRec.Site.gad v i
  | Sum.inr (m, l) => DagExRec.Site.ec (D.seg v m) l

theorem slotSite_injective : ∀ x y : Σ v, D.Slot v, D.slotSite x.1 x.2 = D.slotSite y.1 y.2 →
    x = y
  | ⟨v, Sum.inl i⟩, ⟨v', Sum.inl i'⟩, h => by
    simp only [slotSite, DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.inj_iff] at h
    obtain ⟨rfl, h⟩ := h
    rw [eq_of_heq h]
  | ⟨v, Sum.inl i⟩, ⟨v', Sum.inr (m, l)⟩, h => by
    simp [slotSite, DagExRec.Site.gad, DagExRec.Site.ec] at h
  | ⟨v, Sum.inr (m, l)⟩, ⟨v', Sum.inl i⟩, h => by
    simp [slotSite, DagExRec.Site.gad, DagExRec.Site.ec] at h
  | ⟨v, Sum.inr (m, l)⟩, ⟨v', Sum.inr (m', l')⟩, h => by
    obtain ⟨hk, rfl⟩ := DagExRec.Site.ec_injective2 h
    have hv : v = v' := by rw [← D.prod_seg v m, hk, D.prod_seg]
    subst hv
    rw [D.seg_injective v hk]

/-- **The embedding of the locations of the compiled circuit into the locations of `FT(C)`.** -/
noncomputable def emb : Fin (D.n1 + 2) ↪ Site n D.Lk (Fin 118) (Fin 7) where
  toFun p := D.slotSite (D.locEq p).1 (D.locEq p).2
  inj' _ _ h := D.locEq.injective (D.slotSite_injective _ _ h)

/-- **The ideal channel of each slot**: the column gate on the qubits `(c, dq i)` of the blocks
of `v`, or the location `l` of the Steane EC gadget with verified ancillas on the qubits of the
block of the link. -/
noncomputable def slotGate (v : Fin (n + 2)) : D.Slot v → KFam (B × ECQ2 → F2)
  | Sum.inl i => liftK (colι (D.kind v).blk i) (KFam.unitFam (D.kind v).colGate)
  | Sum.inr (m, l) => liftK (fun q : ECQ2 => (D.lay.lblk (D.seg v m), q)) (ftGate l)

/-- **The qubits of each slot.** -/
noncomputable def slotBlk (v : Fin (n + 2)) : D.Slot v → Finset (B × ECQ2)
  | Sum.inl i => (D.kind v).blk ×ˢ {dq i}
  | Sum.inr (m, l) => {D.lay.lblk (D.seg v m)} ×ˢ ftSupp l

theorem isProj_slotGate (v : Fin (n + 2)) : ∀ s, (D.slotGate v s).IsProj
  | Sum.inl i => by
    have : Nonempty ({c // c ∈ (D.kind v).blk} → F2) := ⟨fun _ => 0⟩
    exact isProj_liftK (colι_injective _ i) (KFam.isProj_unitFam (D.kind v).colGate_unitary)
  | Sum.inr (m, l) => isProj_liftK (fun q q' h => (Prod.mk.injEq _ _ _ _ ▸ h).2)
      (isProj_ftGate l.isLt)

/-- **The compiled circuit `FT(C)` with error correction** (Gottesman, Definition 10.6): every
location `v` of the circuit of idles and `CNOT`s becomes the `7` locations of its transversal
gadget, each followed, for every link leaving `v`, by the `118` locations of the Steane EC gadget
with verified ancillas on the qubits of the block of the link
(`FTQCLean.FT.ExRec.HilbertSteaneFTEC`). A block of the circuit becomes the qubits `(b, q)`,
`q : ECQ2`: its `7` data qubits `(b, dq i)` and the workspace of its EC gadgets. The input is
encoded with zero syndromes, the workspaces start in `|0⟩`; the readout decodes the data qubits
of every block with the Hamming decoder. -/
noncomputable def compileEC : ChCircuit D.n1 (B × ECQ2 → F2) Out where
  gate p := D.slotGate (D.locEq p).1 (D.locEq p).2
  gate_proj p := D.isProj_slotGate _ _
  input σ := encIn D.input (qsplit B σ).1 * (if (qsplit B σ).2 = 0 then 1 else 0)
  input_norm := by
    refine Eq.trans ?_ (encIn_norm D.input_norm)
    rw [dotProduct, dotProduct, ← (qsplit B).symm.sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_eq_single 0 (fun w _ hw => by simp [hw]) (by simp)]
    simp
  read σ := D.read (dmap (qsplit B σ).1)

/-- **The qubits of each location of the compiled circuit.** -/
noncomputable def blk1 (p : Fin (D.n1 + 2)) : Finset (B × ECQ2) :=
  D.slotBlk (D.locEq p).1 (D.locEq p).2

end GSpec

end CompiledEC

end HilbertMB
