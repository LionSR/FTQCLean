/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertEnvCode

/-!
# A multi-level threshold with a nontrivial readout under arbitrary block-local CP faults

# A multi-level threshold with a nontrivial readout under arbitrary block-local CP faults

`HilbertMB.toleratesRate_hilbertTower` reduces Theorem 10.4 under arbitrary block-local CP faults
to one hypothesis per level, `HilbertLevel.sim`: every realization of the next level with
block-local faults is a realization of a fault-tolerant simulation `FT(C)` with the same outcome
distribution. Earlier instances had a trivial readout. Here `HilbertLevel.sim` is discharged
for a real compilation into the Steane code with a **nontrivial readout**: a depth-one circuit of
idles and `CNOT`s on blocks with one logical qubit each, with any input state and any classical
post-processing of the final `Z` readout.

## The model

* `DGate B`: the transversal idle of a set of blocks, or the `CNOT` between two blocks.
* `DSpec B n Out`: a circuit of `n + 2` such locations, each block acted on by at most one
  location, with an input state and a readout map.
* `DSpec.compile`: the compilation into the Steane code. A block `b` becomes the `7` qubits
  `(b, i)`; the location `j` becomes the `7` locations `(j, i)` (`locE`), the location `(j, i)`
  applying the gate to the qubits `i` of the blocks of `j` (`DGate.lift`). The input is encoded
  with zero syndromes (`encIn`). The readout decodes every block with the Hamming decoder
  (`decodeBit`) and applies the readout map of the circuit.
* The fault-tolerant simulation (`simP`) is `BlockCode.mbSimE` for the Steane code **with the
  environments of the `7` qubits of a block carried in its syndrome register**
  (`BlockCode.envExt`), with the CSS frame of `exists_cssFrame_transversal`. Its decoded initial
  environment (`sigma0`) is the arbitrary, possibly entangled, initial environment of the
  realization. The gadget of `j` (`gadK`) is the composition of the `7` locations `(j, i)` of the
  realization, each an arbitrary block-local CP map on its qubits and their environments if
  faulty.

## Main results

* `DGate.lift_mat_submatrix`: a gate of the compiled circuit acts transversally on one column of
  the Steane blocks.
* `tsl_chain_mem`, `exists_column_of_isSupportedOn`, `isSupportedOn_esl`: the environment slices
  of a composition of block-local maps, one per column, are combinations of transversal operators
  with the column gate on the good columns and anything on the faulty ones.
* `isGaMB_gadK`: the gadget of every location satisfies the multi-block GPP and GCP of the Steane
  code with environments, with as many faults as faulty columns (from `steaneCX_isGaMB`,
  `steaneWait_isGaMB`, `BlockCode.isGaMB_envExt`).
* `initState_simP`, `ftState_simReal`, `out_simReal`: the realization of the compiled circuit is
  a realization of the noisy `FT(C)` with the same outcome distribution: the decoded logical
  readout is the physical readout followed by the Hamming decoding (`sum_gDec_conj_apply`).
* `DSpec.hilbertLevel`: **`HilbertLevel` for a nontrivial readout** (`t = 1`, no EC gadgets,
  gadgets of `7` locations).
* `toleratesRate_towerSpec` (**Theorem 10.4 under arbitrary block-local CP faults, multi-level,
  with a nontrivial readout**): the tower of Steane compilations of a depth-one circuit tolerates
  every rate below `1 / 21`; `statDist_le_towerSpec` gives the accuracy of eq. (14.57).
* `toleratesRate_cnotTower`: a concrete instance, a `CNOT` from `|1⟩|0⟩` reading out its target.

## What remains

* **Depth one, idles and `CNOT`s only.** A block acted on twice has a link, and the link needs an
  EC gadget (`MBSim.admEC` asks for `ECRP`). The Steane EC gadget measures ancillas and applies
  classically controlled corrections. Its decoded properties with environments hold
  (`Stab.steaneEC_envExt_isECb`). But a location of `HilbertStrip.StripCircuit` is unitary on the
  logical register when it is not faulty (`Realization.loc_ideal`), so the EC gadget cannot be
  written as locations of the next level. Coherent EC by Clifford unitaries is impossible
  (`not_coherentEC_of_not_scalar`). Measurement and classical feed-forward need a circuit model
  whose ideal locations are channels (instruments), and a level reduction for it: the current
  level reduction (`MBSim.simRealLocal`) simulates faulty gadgets by locations of the form
  `gate ⊗ A`.
* Other gates (`H`, `T`, preparation and measurement gadgets) are not compiled here. The `T` and
  `H` gadgets satisfy the gadget properties (`steaneT_isGaMB`, `steaneH_isGaMB`), but `T` uses
  measurement and feed-forward.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.2, 10.3, 10.5, Theorem 10.1, Proposition 11.1, Theorem 10.4,
Section 12.3 (transversal measurement), Section 14.3 (Lemma 14.5, Theorems 14.6, 14.7, eqs.
(14.50), (14.57)).
-/

open Finset Matrix
open scoped Kronecker Pointwise ComplexOrder

namespace HilbertMB

namespace DepthOne

open HilbertStrip Steane713 Hamming743 PauliFrame.TInjection BlockCode Stab EnvSlice EnvCode

/-! ### Permutation matrices -/

section Perm

variable {α : Type} [DecidableEq α]

/-- The matrix of a map of basis states: `|f y⟩⟨y|` summed over `y`. -/
def permM (f : α → α) : Matrix α α ℂ :=
  Matrix.of fun x y => if x = f y then 1 else 0

theorem permM_apply (f : α → α) (x y : α) : permM f x y = if x = f y then 1 else 0 :=
  rfl

theorem permM_id : permM (id : α → α) = 1 := by
  ext x y
  simp [permM, Matrix.one_apply]

theorem submatrix_permM {β : Type} [DecidableEq β] (e : β ≃ α) (f : α → α) :
    (permM f).submatrix e e = permM (e.symm ∘ f ∘ e) := by
  ext x y
  simp only [permM, submatrix_apply, of_apply, Function.comp_apply, Equiv.eq_symm_apply]

theorem placeOn_permM {ι : Type} [Fintype ι] [DecidableEq ι] {X : ι → Type}
    [∀ i, DecidableEq (X i)] (S : Finset ι)
    (g : (∀ i : {i // i ∈ S}, X i) → ∀ i : {i // i ∈ S}, X i) :
    ManyBody.place S (permM g) =
      permM (fun y v => if h : v ∈ S then g (fun c => y c) ⟨v, h⟩ else y v) := by
  ext σ τ
  have key : ((∀ v ∉ S, σ v = τ v) ∧ (fun c : {i // i ∈ S} => σ c) = g (fun c => τ c)) ↔
      σ = fun v => if h : v ∈ S then g (fun c => τ c) ⟨v, h⟩ else τ v := by
    constructor
    · rintro ⟨h1, h2⟩
      funext v
      by_cases hv : v ∈ S
      · simp only [hv, ↓reduceDIte]
        exact congrFun h2 ⟨v, hv⟩
      · simp only [hv, ↓reduceDIte]
        exact h1 v hv
    · intro h
      refine ⟨fun v hv => by rw [h]; simp [hv], funext fun c => ?_⟩
      rw [h]
      simp [c.property]
  rw [ManyBody.place_apply, permM_apply, permM_apply]
  by_cases hk : σ = fun v => if h : v ∈ S then g (fun c => τ c) ⟨v, h⟩ else τ v
  · have h12 := key.2 hk
    rw [ite_eq_left h12.1, ite_eq_left h12.2, ite_eq_left hk]
  · rw [ite_eq_right hk]
    by_cases h1 : ∀ v ∉ S, σ v = τ v
    · rw [ite_eq_left h1, ite_eq_right (fun h2 => hk (key.1 ⟨h1, h2⟩))]
    · rw [ite_eq_right h1]

theorem transversalOp_permM {B ι A : Type} [Fintype B] [Fintype ι]
    [DecidableEq A] (g : ι → (B → A) → (B → A)) :
    QCode.transversalOp (X := fun _ : ι => A) (fun i => permM (g i)) =
      permM (fun τ a i => g i (fun c => τ c i) a) := by
  ext σ τ
  rw [QCode.transversalOp_apply, permM_apply]
  simp only [permM_apply]
  rw [Finset.prod_ite_zero, Finset.prod_const_one]
  congr 1
  apply propext
  constructor
  · intro h
    funext a i
    exact congrFun (h i (mem_univ i)) a
  · rintro rfl i -
    rfl

end Perm

/-! ### The qubits of the next level -/

/-- The qubits `(b, i)` of the next level, each with one logical qubit, as the `7` qubits `i` of
the Steane block `b`. -/
def qE (B : Type) : ((B × Fin 7) → Fin 1 → F2) ≃ (B → Fin 7 → F2) where
  toFun y b i := y (b, i) 0
  invFun w p _ := w p.1 p.2
  left_inv y := by
    funext p k
    rw [Subsingleton.elim k 0]
  right_inv _ := rfl

/-! ### The gates of depth-one circuits -/

/-- **The gates of the circuits of the tower**: the transversal idle of a set of blocks, and the
`CNOT` between two blocks. -/
inductive DGate (B : Type)
  /-- The idle of the blocks of `S`. -/
  | idle (S : Finset B)
  /-- The `CNOT` from the block `b₁` to the block `b₂`. -/
  | cx (b₁ b₂ : B) (h : b₁ ≠ b₂)

namespace DGate

variable {B : Type} [DecidableEq B]

/-- The blocks a gate acts on. -/
def blk : DGate B → Finset B
  | idle S => S
  | cx b₁ b₂ _ => pairBlocks b₁ b₂

/-- The ideal action of a gate on the logical qubits of the blocks. -/
noncomputable def mat [Fintype B] : DGate B → Matrix (B → Fin 1 → F2) (B → Fin 1 → F2) ℂ
  | idle _ => 1
  | cx b₁ b₂ _ => cxL b₁ b₂

/-- The gate on the qubits `i` of its blocks, for every position `i` of the transversal gadget. -/
noncomputable def colGate :
    (g : DGate B) → Matrix ({c // c ∈ g.blk} → F2) ({c // c ∈ g.blk} → F2) ℂ
  | idle _ => 1
  | cx b₁ b₂ _ => blkCX ⟨b₁, mem_pairBlocks_left b₁ b₂⟩ ⟨b₂, mem_pairBlocks_right b₁ b₂⟩ F2

/-- The gate of the next level on the qubits `i` of the blocks of `g`. -/
def lift (i : Fin 7) : DGate B → DGate (B × Fin 7)
  | idle S => idle (S ×ˢ {i})
  | cx b₁ b₂ h => cx (b₁, i) (b₂, i) (by simpa using h)

theorem mat_isometry [Fintype B] : ∀ g : DGate B, (g.mat)ᴴ * g.mat = 1
  | idle _ => by simp [mat]
  | cx _ _ h => cxL_isometry h

theorem isSupportedOn_mat [Fintype B] : ∀ g : DGate B,
    ManyBody.IsSupportedOn (X := fun _ : B => Fin 1 → F2) g.mat g.blk
  | idle S => ManyBody.isSupportedOn_one S
  | cx b₁ b₂ _ => by
    unfold mat blk cxL
    exact ManyBody.place_mem_supportedOperators (X := fun _ : B => Fin 1 → F2) (D := pairBlocks b₁
        b₂) _

theorem lift_blk (i : Fin 7) : ∀ g : DGate B, (g.lift i).blk = g.blk ×ˢ {i}
  | idle _ => rfl
  | cx b₁ b₂ _ => by
    ext ⟨b, k⟩
    simp only [lift, blk, pairBlocks, mem_insert, mem_singleton, Prod.mk.injEq, mem_product]
    tauto

theorem colGate_unitary : ∀ g : DGate B, (g.colGate)ᴴ * g.colGate = 1
  | idle _ => by simp [colGate]
  | cx b₁ b₂ h => blkCX_unitary PauliFrame.f2_add_self fun e => h (congrArg Subtype.val e)

/-- **The gate of the next level on the qubits `i`, in the coordinates of the Steane blocks**: the
transversal operator with the column gate at the position `i` and the identity elsewhere. -/
theorem lift_mat_submatrix [Fintype B] (i : Fin 7) : ∀ g : DGate B,
    ((g.lift i).mat).submatrix (qE B).symm (qE B).symm =
      ManyBody.place (X := fun _ => Fin 7 → F2) g.blk (QCode.transversalOp (X := fun _ : Fin 7 =>
          F2)
        (Function.update (fun _ => 1) i g.colGate))
  | idle S => by
    simp only [lift, mat, colGate, submatrix_one_equiv, Function.update_eq_self,
      QCode.transversalOp_one, ManyBody.place_one]
  | cx b₁ b₂ h => by
    have hu : Function.update (fun _ : Fin 7 => (1 : Matrix ({c // c ∈ pairBlocks b₁ b₂} → F2)
        ({c // c ∈ pairBlocks b₁ b₂} → F2) ℂ)) i
        (blkCX ⟨b₁, mem_pairBlocks_left b₁ b₂⟩ ⟨b₂, mem_pairBlocks_right b₁ b₂⟩ F2) =
        fun k => permM (Function.update (fun _ => id) i
          (blkCXBits ⟨b₁, mem_pairBlocks_left b₁ b₂⟩ ⟨b₂, mem_pairBlocks_right b₁ b₂⟩) k) := by
      funext k
      by_cases hk : k = i
      · subst hk
        simp only [Function.update_self]
        rfl
      · simp only [Function.update_of_ne hk, permM_id]
    change (cxL (b₁, i) (b₂, i)).submatrix (qE B).symm (qE B).symm =
      ManyBody.place (X := fun _ => Fin 7 → F2) (pairBlocks b₁ b₂) (QCode.transversalOp
        (X := fun _ : Fin 7 => F2) (Function.update (fun _ => 1) i
          (blkCX ⟨b₁, mem_pairBlocks_left b₁ b₂⟩ ⟨b₂, mem_pairBlocks_right b₁ b₂⟩ F2)))
    rw [hu, transversalOp_permM, placeOn_permM, cxL]
    change (ManyBody.place _ (permM _)).submatrix _ _ = _
    rw [placeOn_permM, submatrix_permM]
    congr 1
    funext w b k
    simp only [Function.comp_apply, Equiv.symm_symm]
    simp only [qE, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
    by_cases hb : b ∈ pairBlocks b₁ b₂
    · rw [dite_eq_left hb]
      by_cases hki : k = i
      · subst hki
        have hbk : (b, k) ∈ pairBlocks (b₁, k) (b₂, k) := by
          simp only [pairBlocks, mem_insert, mem_singleton] at hb ⊢
          rcases hb with rfl | rfl <;> simp
        rw [dite_eq_left hbk]
        simp only [Function.update_self, blkCXBits, Function.update_apply, Subtype.mk.injEq,
          Prod.mk.injEq, and_true]
        split_ifs <;> rfl
      · have hbk : (b, k) ∉ pairBlocks (b₁, i) (b₂, i) := by
          simp [pairBlocks, hki]
        rw [dite_eq_right hbk]
        simp only [Function.update_of_ne hki, id]
    · have hbk : (b, k) ∉ pairBlocks (b₁, i) (b₂, i) := by
        simp only [pairBlocks, mem_insert, mem_singleton, Prod.mk.injEq, not_or] at hb ⊢
        exact ⟨fun h => hb.1 h.1, fun h => hb.2 h.1⟩
      rw [dite_eq_right hbk, dite_eq_right hb]

variable [Fintype B] {κ : Type} [Fintype κ] [DecidableEq κ] {F : Steane713.code.Frame (Fin 1) κ}
  {z : F.toLogicalFrame.ZeroState}

/-- **The multi-block GPP and GCP of the transversal gadget of a gate** of the Steane code
(`t = 1`), with arbitrary operators `Fo i` after the column gates of the positions of `Φ`. -/
theorem isGaMB_gadget (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX)
    (hMin : F.IsMinWeight) : ∀ (g : DGate B) {Φ : Finset (Fin 7)} {s : ℕ}, Φ.card ≤ s →
    ∀ {Fo : Fin 7 → Matrix ({c // c ∈ g.blk} → F2) ({c // c ∈ g.blk} → F2) ℂ},
    (∀ i ∉ Φ, Fo i = 1) →
    (blockCode F z).IsGaMB 1 g.blk g.mat (ManyBody.place (X := fun _ => Fin 7 → F2) g.blk
      (QCode.transversalOp (X := fun _ : Fin 7 => F2) fun i => Fo i * g.colGate)) s
  | idle S, _, _, hΦ, Fo, hF => by
    simp only [colGate, Matrix.mul_one, mat]
    exact steaneWait_isGaMB hMin S hΦ hF
  | cx _ _ h, _, _, hΦ, _, hF => steaneCX_isGaMB hZ hX hMin h hΦ hF

end DGate

/-! ### Operators on one column of the Steane blocks -/

section Column

variable {B : Type}

@[simp]
theorem qE_symm_apply (w : B → Fin 7 → F2) (p : B × Fin 7) : (qE B).symm w p = fun _ => w p.1 p.2 :=
  rfl

@[simp]
theorem qE_apply (y : (B × Fin 7) → Fin 1 → F2) (b : B) (i : Fin 7) : qE B y b i = y (b, i) 0 :=
  rfl

/-- The entries of a transversal operator with one nontrivial column `m`. -/
theorem transversalOp_update_apply {S : Finset B} (m : Fin 7)
    (K : Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (σ τ : {c // c ∈ S} → Fin 7 → F2) :
    QCode.transversalOp (X := fun _ : Fin 7 => F2) (Function.update (fun _ => 1) m K) σ τ =
      if ∀ i ≠ m, (fun a => σ a i) = (fun a => τ a i) then K (fun a => σ a m) (fun a => τ a m)
      else 0 := by
  rw [QCode.transversalOp_apply, ← Finset.mul_prod_erase univ _ (mem_univ m),
    Function.update_self]
  have h : ∀ i ∈ univ.erase m, (Function.update (fun _ => (1 : Matrix ({c // c ∈ S} → F2)
      ({c // c ∈ S} → F2) ℂ)) m K i) (fun a => σ a i) (fun a => τ a i) =
      if (fun a => σ a i) = (fun a => τ a i) then 1 else 0 := by
    intro i hi
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hi), Matrix.one_apply]
  rw [Finset.prod_congr rfl h, Finset.prod_ite_zero, Finset.prod_const_one]
  by_cases hc : ∀ i ≠ m, (fun a => σ a i) = (fun a => τ a i)
  · rw [ite_eq_left (fun i hi => hc i (Finset.ne_of_mem_erase hi)), ite_eq_left hc, mul_one]
  · rw [ite_eq_right hc, ite_eq_right (fun h => hc fun i hi => h i (by simp [hi])), mul_zero]

variable [Fintype B] [DecidableEq B]

/-- **An operator on the qubits `(b, m)`, `b ∈ S`, of the next level is a transversal operator
with the single nontrivial column `m`** on the Steane blocks of `S`. -/
theorem exists_column_of_isSupportedOn {S : Finset B} {m : Fin 7}
    {M : Matrix ((B × Fin 7) → Fin 1 → F2) ((B × Fin 7) → Fin 1 → F2) ℂ}
    (hM : ManyBody.IsSupportedOn (X := fun _ : B × Fin 7 => Fin 1 → F2) M (S ×ˢ {m})) :
    ∃ K : Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ,
      M.submatrix (qE B).symm (qE B).symm = ManyBody.place (X := fun _ => Fin 7 → F2) S
        (QCode.transversalOp (X := fun _ : Fin 7 => F2) (Function.update (fun _ => 1) m K)) := by
  let ext : ({c // c ∈ S} → F2) → B → Fin 7 → F2 :=
    fun x b i => if h : b ∈ S ∧ i = m then x ⟨b, h.1⟩ else 0
  refine ⟨Matrix.of fun x y => M ((qE B).symm (ext x)) ((qE B).symm (ext y)), ?_⟩
  ext w w'
  rw [submatrix_apply, ManyBody.place_apply, transversalOp_update_apply]
  have hmem : ∀ b i, (b, i) ∈ S ×ˢ {m} ↔ b ∈ S ∧ i = m := fun b i => by
    simp only [mem_product, mem_singleton]
  by_cases hag : ∀ b i, ¬ (b ∈ S ∧ i = m) → w b i = w' b i
  · have h1 : ∀ v : {c // c ∉ S}, w v = w' v :=
      fun v => funext fun i => hag v i fun h => v.property h.1
    have h2 : ∀ i ≠ m, (fun a : {c // c ∈ S} => w a i) = (fun a : {c // c ∈ S} => w' a i) :=
      fun i hi => funext fun a => hag a i fun h => hi h.2
    rw [ite_eq_left (fun v hv => h1 ⟨v, hv⟩), ite_eq_left h2, of_apply]
    refine hM.apply_eq (fun v hv => ?_) (fun v hv => ?_) (fun v hv => ?_)
    · obtain ⟨b, i⟩ := v
      obtain ⟨hb, rfl⟩ := (hmem b i).1 hv
      simp [ext, hb]
    · obtain ⟨b, i⟩ := v
      obtain ⟨hb, rfl⟩ := (hmem b i).1 hv
      simp [ext, hb]
    · obtain ⟨b, i⟩ := v
      have hn : ¬ (b ∈ S ∧ i = m) := fun h => hv ((hmem b i).2 h)
      simp only [qE_symm_apply, ext, hn]
      simp [hag b i hn]
  · push Not at hag
    obtain ⟨b, i, hn, hne⟩ := hag
    rw [hM.apply_eq_zero (v := (b, i)) (fun h => hn ((hmem b i).1 h).1 ((hmem b i).1 h).2)
      (fun h => hne (by simpa using congrFun h 0))]
    by_cases hb : b ∈ S
    · have hi : i ≠ m := hn hb
      split_ifs with hc1 hc2
      · exact absurd (congrFun (hc2 i hi) ⟨b, hb⟩) hne
      · rfl
      · rfl
    · rw [ite_eq_right fun h => hne (congrFun (h b hb) i)]

omit [Fintype B] [DecidableEq B] in
/-- **Regrouping the sites preserves the support**: an operator on the sites `B'` supported on
`T`, read through a map `ρ` of configurations of `B` whose value at `b'` depends only on the
site `π b'` (injectively over the fibres), is supported on `S` when `T = π⁻¹ S`. -/
theorem isSupportedOn_submatrix_regroup {B' X X' : Type} {N : Matrix (B' → X') (B' → X') ℂ}
    {T : Finset B'} {S : Finset B} (hN : ManyBody.IsSupportedOn (X := fun _ : B' => X') N T)
    (π : B' → B) (g : B' → X → X') (hT : ∀ b', b' ∈ T ↔ π b' ∈ S)
    (hinj : ∀ v x x', (∀ b', π b' = v → g b' x = g b' x') → x = x') :
    ManyBody.IsSupportedOn (X := fun _ : B => X)
      (N.submatrix (fun u b' => g b' (u (π b'))) (fun u b' => g b' (u (π b')))) S := by
  refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · have : ∃ b', π b' = v ∧ g b' (σ v) ≠ g b' (τ v) := by
      by_contra hc
      push Not at hc
      exact hne (hinj v _ _ hc)
    obtain ⟨b', rfl, hb'⟩ := this
    exact hN.1 _ _ ⟨b', fun h => hv ((hT b').1 h), hb'⟩
  · refine hN.2 _ _ _ _ (fun b' hb' => ?_) (fun b' hb' => ?_) (fun b' hb' => ?_)
      (fun b' hb' => ?_)
    · exact congrArg (g b') (h1 _ ((hT b').1 hb'))
    · exact congrArg (g b') (h2 _ ((hT b').1 hb'))
    · exact congrArg (g b') (h3 _ fun h => hb' ((hT b').2 h))
    · exact congrArg (g b') (h4 _ fun h => hb' ((hT b').2 h))

end Column

/-! ### Environment slices in the coordinates of the Steane blocks -/

section Slice

variable {B : Type} {Eb : Type}

/-- The register of the qubits and environments of the next level. -/
abbrev NReg (B Eb : Type) : Type := ((B × Fin 7) → Fin 1 → F2) × ((B × Fin 7) → Eb)

/-- **The environment slice of an operator of the next level, in the coordinates of the Steane
blocks**: the operator on the qubits between the environment configurations `e`, `e'`. -/
def tsl (e e' : (B × Fin 7) → Eb) (N : Matrix (NReg B Eb) (NReg B Eb) ℂ) :
    Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ :=
  (esl e e' N).submatrix (qE B).symm (qE B).symm

theorem tsl_mul [Fintype B] [DecidableEq B] [Fintype Eb] (e e' : (B × Fin 7) → Eb)
    (M N : Matrix (NReg B Eb) (NReg B Eb) ℂ) :
    tsl e e' (M * N) = ∑ e'', tsl e e'' M * tsl e'' e' N := by
  ext w w'
  simp only [tsl, esl, submatrix_apply, Matrix.mul_apply, Matrix.sum_apply, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun e'' _ => ?_
  exact ((qE B).symm.sum_comp fun y => M ((qE B).symm w, e) (y, e'') *
    N (y, e'') ((qE B).symm w', e')).symm

theorem tsl_one [Fintype B] [DecidableEq Eb] (e e' : (B × Fin 7) → Eb) :
    tsl e e' (1 : Matrix (NReg B Eb) (NReg B Eb) ℂ) = (if e = e' then (1 : ℂ) else 0) • 1 := by
  ext w w'
  simp only [tsl, esl, submatrix_apply, Matrix.one_apply, Prod.mk.injEq, Matrix.smul_apply,
    (qE B).symm.injective.eq_iff]
  by_cases h : e = e' <;> by_cases h' : w = w' <;> simp [h, h']

theorem tsl_kron (e e' : (B × Fin 7) → Eb) (G : Matrix ((B × Fin 7) → Fin 1 → F2)
    ((B × Fin 7) → Fin 1 → F2) ℂ) (A : Matrix ((B × Fin 7) → Eb) ((B × Fin 7) → Eb) ℂ) :
    tsl e e' (G ⊗ₖ A) = A e e' • G.submatrix (qE B).symm (qE B).symm := by
  rw [tsl, esl_kron]
  rfl

/-- **The environment slices of a block-local operator are supported on its blocks.** -/
theorem isSupportedOn_esl {B' Lb E : Type} {M : Matrix ((B' → Lb) × (B' → E))
    ((B' → Lb) × (B' → E)) ℂ} {T : Finset B'} (h : IsBlockLocal M T) (e e' : B' → E) :
    ManyBody.IsSupportedOn (X := fun _ : B' => Lb) (esl e e' M) T := by
  by_cases he : ∀ v ∉ T, e v = e' v
  · refine ⟨fun σ τ ⟨v, hv, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
    · exact h.1 (fun b => (σ b, e b)) (fun b => (τ b, e' b))
        ⟨v, hv, fun hc => hne (congrArg Prod.fst hc)⟩
    · exact h.2 (fun b => (σ b, e b)) (fun b => (τ b, e' b)) (fun b => (σ' b, e b))
        (fun b => (τ' b, e' b)) (fun v hv => by simp [h1 v hv]) (fun v hv => by simp [h2 v hv])
        (fun v hv => by simp [h3 v hv, he v hv]) (fun v hv => by simp [h4 v hv, he v hv])
  · push Not at he
    obtain ⟨v, hv, hne⟩ := he
    have h0 : esl e e' M = 0 := by
      ext σ τ
      exact h.1 (fun b => (σ b, e b)) (fun b => (τ b, e' b))
        ⟨v, hv, fun hc => hne (congrArg Prod.snd hc)⟩
    rw [h0]
    exact ManyBody.IsSupportedOn.zero T

end Slice

/-! ### The span of the partial transversal gadgets -/

section Span

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The partial transversal gadgets after `m` columns: the column gate `V i` on the good columns
before `m`, anything on the faulty columns before `m`, the identity from `m` on. -/
def partG (S : Finset B) (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ)
    (Fs : Finset (Fin 7)) (m : ℕ) : Set (Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ) :=
  {M | ∃ W : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ,
    (∀ i : Fin 7, m ≤ i.val → W i = 1) ∧ (∀ i : Fin 7, i.val < m → i ∉ Fs → W i = V i) ∧
      M = ManyBody.place (X := fun _ => Fin 7 → F2) S
        (QCode.transversalOp (X := fun _ : Fin 7 => F2) W)}

/-- The operators of the column `i`: the column gate if `i` is good, anything if it is faulty. -/
def colG (S : Finset B) (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ)
    (Fs : Finset (Fin 7)) (i : Fin 7) : Set (Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ) :=
  {M | ∃ K : Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ, (i ∈ Fs ∨ K = V i) ∧
    M = ManyBody.place (X := fun _ => Fin 7 → F2) S
      (QCode.transversalOp (X := fun _ : Fin 7 => F2) (Function.update (fun _ => 1) i K))}

theorem one_mem_partG (S : Finset B) (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ)
    (Fs : Finset (Fin 7)) : 1 ∈ partG S V Fs 0 :=
  ⟨fun _ => 1, fun _ _ => rfl, fun i hi => absurd hi (Nat.not_lt_zero _), by
    rw [QCode.transversalOp_one, ManyBody.place_one]⟩

theorem colG_mul_partG (S : Finset B)
    (V : Fin 7 → Matrix ({c // c ∈ S} → F2) ({c // c ∈ S} → F2) ℂ) (Fs : Finset (Fin 7))
    (i : Fin 7) : colG S V Fs i * partG S V Fs i.val ⊆ partG S V Fs (i.val + 1) := by
  rintro _ ⟨_, ⟨K, hK, rfl⟩, _, ⟨W, hW1, hW2, rfl⟩, rfl⟩
  refine ⟨Function.update W i K, fun l hl => ?_, fun l hl hlF => ?_, ?_⟩
  · have hli : l ≠ i := fun h => by subst h; omega
    rw [Function.update_of_ne hli]
    exact hW1 l (by omega)
  · by_cases hli : l = i
    · subst hli
      rw [Function.update_self]
      exact hK.resolve_left hlF
    · rw [Function.update_of_ne hli]
      exact hW2 l (by have : l.val ≠ i.val := fun h => hli (Fin.ext h); omega) hlF
  · change ManyBody.place _ _ * ManyBody.place _ _ = _
    rw [← ManyBody.place_mul, QCode.transversalOp_mul]
    congr 2
    funext l
    by_cases hli : l = i
    · subst hli
      rw [Function.update_self, Function.update_self, hW1 l le_rfl, Matrix.mul_one]
    · rw [Function.update_of_ne hli, Function.update_of_ne hli, Matrix.one_mul]

/-- The partial transversal gadgets of `g` after `m` columns, with the faulty columns `Fs`. -/
noncomputable abbrev partGad (g : DGate B) (Fs : Finset (Fin 7)) (m : ℕ) :
    Set (Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ) :=
  partG g.blk (fun _ => g.colGate) Fs m

/-- The operators of one column `i` of the gadget of `g`, with the faulty columns `Fs`. -/
noncomputable abbrev colOps (g : DGate B) (Fs : Finset (Fin 7)) (i : Fin 7) :
    Set (Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ) :=
  colG g.blk (fun _ => g.colGate) Fs i

variable {κ : Type} [Fintype κ] [DecidableEq κ] {F : Steane713.code.Frame (Fin 1) κ}
  {z : F.toLogicalFrame.ZeroState}

/-- **Every operator in the span of the complete transversal gadgets satisfies the multi-block
GPP and GCP** of the Steane code with `t = 1`. -/
theorem isGaMB_of_mem_span (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX)
    (hMin : F.IsMinWeight) (g : DGate B) (Fs : Finset (Fin 7))
    {M : Matrix (B → Fin 7 → F2) (B → Fin 7 → F2) ℂ}
    (hM : M ∈ Submodule.span ℂ (partGad g Fs 7)) :
    (blockCode F z).IsGaMB 1 g.blk g.mat M Fs.card := by
  induction hM using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨W, -, hW2, rfl⟩ := hx
    have hu := g.colGate_unitary
    have hu' : g.colGate * (g.colGate)ᴴ = 1 := mul_eq_one_comm.1 hu
    have hW : W = fun i => (W i * (g.colGate)ᴴ) * g.colGate := by
      funext i
      rw [Matrix.mul_assoc, hu, Matrix.mul_one]
    rw [hW]
    refine DGate.isGaMB_gadget hZ hX hMin g le_rfl fun i hi => ?_
    rw [hW2 i i.isLt hi, hu']
  | zero => exact (blockCode F z).isGaMB_zero _ _ _
  | add x y _ _ hx hy => exact hx.add hy
  | smul c x _ hx => exact hx.smul c

end Span

/-! ### Chains of block-local maps on one column at a time -/

section Chain

variable {B : Type} [Fintype B] [DecidableEq B] {Eb : Type} [Fintype Eb] [DecidableEq Eb]

/-- **The environment slices of the composition of the locations of the next level making up a
transversal gadget** lie in the span of the partial transversal gadgets: if the `i`-th map acts
on the column `i` (as the column gate, or anything for a faulty column), the composition of the
first `m` maps acts as a partial transversal gadget after `m` columns. -/
theorem tsl_chain_mem (g : DGate B) (Fs : Finset (Fin 7)) (f : ℕ → HilbertStrip.KFam (NReg B Eb))
    (a0 : ℕ) (hf : ∀ (i : Fin 7) k (e e' : (B × Fin 7) → Eb),
      tsl e e' ((f (a0 + i.val)).op k) ∈ Submodule.span ℂ (colOps g Fs i)) :
    ∀ m ≤ 7, ∀ p (e e' : (B × Fin 7) → Eb),
      tsl e e' ((HilbertStrip.KFam.chain f a0 m).op p) ∈ Submodule.span ℂ (partGad g Fs m)
  | 0, _, _, e, e' => by
    change tsl e e' 1 ∈ _
    rw [tsl_one]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (one_mem_partG _ _ Fs))
  | m + 1, hm, p, e, e' => by
    change tsl e e' ((f (a0 + m)).op p.2 * (HilbertStrip.KFam.chain f a0 m).op p.1) ∈ _
    rw [tsl_mul]
    refine Submodule.sum_mem _ fun e'' _ => ?_
    have h := Submodule.mul_mem_mul (hf ⟨m, by omega⟩ p.2 e e'')
      (tsl_chain_mem g Fs f a0 hf m (by omega) p.1 e'' e')
    rw [Submodule.span_mul_span] at h
    exact Submodule.span_mono (colG_mul_partG _ _ Fs ⟨m, by omega⟩) h

omit [DecidableEq Eb] in
/-- **A chain of maps acting on the blocks of `T` and their environments acts on them.** -/
theorem isBlockLocal_chain {B' Lb : Type} [Fintype B'] [DecidableEq B'] [Fintype Lb]
    [DecidableEq Lb] [DecidableEq Eb] {T : Finset B'}
    (f : ℕ → HilbertStrip.KFam ((B' → Lb) × (B' → Eb))) (a0 M : ℕ)
    (hf : ∀ i < M, ∀ k, IsBlockLocal ((f (a0 + i)).op k) T) :
    ∀ m ≤ M, ∀ p, IsBlockLocal ((HilbertStrip.KFam.chain f a0 m).op p) T
  | 0, _, _ => by
    change IsBlockLocal 1 T
    unfold IsBlockLocal regroupOp
    rw [submatrix_one_equiv]
    exact ManyBody.isSupportedOn_one T
  | m + 1, hm, p => (hf m (by omega) p.2).mul (isBlockLocal_chain f a0 M hf m (by omega) p.1)

end Chain

/-! ### Reindexed maps -/

section Reindex

open HilbertStrip

variable {X X' : Type} [Fintype X] [Fintype X']

/-- A map on `X` read on `X'` through the bijection `e`. -/
def kReindex (e : X' ≃ X) (K : KFam X) : KFam X' :=
  ⟨K.idx, fun a => (K.op a).submatrix e e⟩

theorem isTP_kReindex [DecidableEq X] [DecidableEq X'] (e : X' ≃ X) {K : KFam X}
    (h : K.IsTP) : (kReindex e K).IsTP := by
  unfold KFam.IsTP at *
  change ∑ a, ((K.op a).submatrix e e)ᴴ * (K.op a).submatrix e e = 1
  ext x y
  have h' := congrArg (fun M => M (e x) (e y)) h
  simp only [Matrix.sum_apply] at h'
  simp only [conjTranspose_submatrix, submatrix_mul_equiv, Matrix.sum_apply, submatrix_apply, h',
    Matrix.one_apply, e.injective.eq_iff]

theorem app_kReindex (e : X' ≃ X) (K : KFam X) (ρ : Matrix X X ℂ) :
    (kReindex e K).app (ρ.submatrix e e) = (K.app ρ).submatrix e e := by
  ext x y
  simp only [KFam.app, kReindex, conjTranspose_submatrix, submatrix_mul_equiv, Matrix.sum_apply,
    submatrix_apply]
  rfl

/-- The trace of a matrix read through a bijection. -/
theorem trace_submatrix_equiv {α : Type} [Fintype α] (e : α ≃ X) (M : Matrix X X ℂ) :
    (M.submatrix e e).trace = M.trace := by
  simp only [Matrix.trace, diag_apply, submatrix_apply]
  exact e.sum_comp fun x => M x x

omit [Fintype X'] in
theorem nonempty_of_trace_eq_one {M : Matrix X X ℂ} (h : M.trace = 1) : Nonempty X := by
  by_contra hX
  rw [not_nonempty_iff] at hX
  simp [Matrix.trace, Finset.univ_eq_empty] at h

end Reindex

/-! ### The Steane code of the compilation -/

/-- A frame of the Steane code with the transversal logical operators, of least weight, whose
`X` corrections have weight at most one (`exists_cssFrame_transversal`). -/
noncomputable def sFrame : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank) :=
  exists_cssFrame_transversal.choose

theorem sFrame_zbar : sFrame.zbar 0 = logicalZ := exists_cssFrame_transversal.choose_spec.1

theorem sFrame_xbar : sFrame.xbar 0 = logicalX := exists_cssFrame_transversal.choose_spec.2.1

theorem sFrame_isMinWeight : sFrame.IsMinWeight := exists_cssFrame_transversal.choose_spec.2.2.1

theorem sFrame_dec (s : Fin Steane713.code.rank → F2) : hammingNorm (sFrame.dec s).x ≤ 1 :=
  exists_cssFrame_transversal.choose_spec.2.2.2 s

/-- A logical zero state of the frame. -/
noncomputable def sZero : sFrame.toLogicalFrame.ZeroState :=
  Classical.choice (StabCode.LogicalFrame.nonempty_zeroState _)

/-- **The Steane code of the compilation**, with the \*-decoder of the frame `sFrame`. -/
noncomputable abbrev sCode : BlockCode (Fin 7 → F2) (Fin 1 → F2) (Fin Steane713.code.rank → F2) :=
  blockCode sFrame sZero

section Encode

variable {B : Type} [Fintype B] [DecidableEq B]

/-- The syndrome-zero state of the blocks. -/
noncomputable def synZ (B : Type) [Fintype B] [DecidableEq B] :
    (B → Fin Steane713.code.rank → F2) → ℂ :=
  Pi.single (fun _ => sCode.zero) 1

/-- **The encoded input**: the logical state `ψ` encoded in Steane blocks with zero syndromes,
`G† (ψ ⊗ |0⟩)`. -/
noncomputable def encIn (ψ : (B → Fin 1 → F2) → ℂ) : (B → Fin 7 → F2) → ℂ :=
  (sCode.gDec B)ᴴ *ᵥ fun p => ψ p.1 * synZ B p.2

theorem encIn_norm {ψ : (B → Fin 1 → F2) → ℂ} (hψ : star ψ ⬝ᵥ ψ = 1) :
    star (encIn ψ) ⬝ᵥ encIn ψ = 1 := by
  have hU : ((sCode.gDec B)ᴴ)ᴴ * (sCode.gDec B)ᴴ = 1 := by
    rw [conjTranspose_conjTranspose]
    exact sCode.gDec_unitary
  rw [encIn, star_mulVec_dotProduct_mulVec_of_isometry hU, ← hψ]
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply, star_mul']
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single (fun _ => sCode.zero)]
  · simp [synZ]
  · intro ρ _ hρ
    simp [synZ, Pi.single_eq_of_ne hρ]
  · simp

end Encode

/-! ### Depth-one circuits and their compilation -/

/-- The locations `(j, i)` of the next level: the column `i` of the transversal gadget of the
location `j`, as the location `7 j + i`. -/
def locE (n : ℕ) : Fin (n + 2) × Fin 7 ≃ Fin (7 * n + 12 + 2) :=
  finProdFinEquiv.trans (finCongr (by ring))

theorem locE_val (n : ℕ) (p : Fin (n + 2) × Fin 7) : (locE n p).val = p.2.val + 7 * p.1.val :=
  rfl

/-- **A depth-one circuit of idles and `CNOT`s** on blocks with one logical qubit each, with an
arbitrary input state and an arbitrary classical post-processing of the final `Z` readout:
every block is acted on by at most one location. -/
structure DSpec (B : Type) [Fintype B] [DecidableEq B] (n : ℕ) (Out : Type) where
  /-- The gate of each location. -/
  kind : Fin (n + 2) → DGate B
  /-- Different locations act on different blocks. -/
  disj : ∀ j j', j ≠ j' → Disjoint (kind j).blk (kind j').blk
  /-- The input state. -/
  input : (B → Fin 1 → F2) → ℂ
  input_norm : star input ⬝ᵥ input = 1
  /-- The classical post-processing of the readout. -/
  read : (B → Fin 1 → F2) → Out

namespace DSpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type}

/-- The blocks of each location. -/
def blk (D : DSpec B n Out) (j : Fin (n + 2)) : Finset B :=
  (D.kind j).blk

/-- The circuit. -/
noncomputable def circuit (D : DSpec B n Out) : StripCircuit n (B → Fin 1 → F2) Out where
  gate j := (D.kind j).mat
  gate_isometry j := (D.kind j).mat_isometry
  input := D.input
  input_norm := D.input_norm
  read := D.read

theorem gate_local (D : DSpec B n Out) (j : Fin (n + 2)) :
    ManyBody.IsSupportedOn (X := fun _ : B => Fin 1 → F2) (D.circuit.gate j) (D.blk j) :=
  (D.kind j).isSupportedOn_mat

/-- **A depth-one circuit has no links**: no block is acted on twice, so the fault-tolerant
simulation has no EC gadgets. -/
instance isEmpty_uLink (D : DSpec B n Out) : IsEmpty (Layout.ULink D.blk) :=
  ⟨fun ⟨⟨j, b⟩, hb, u, hu, hbu⟩ => by
    have hne : j ≠ u := fun h => by subst h; exact lt_irrefl _ hu
    exact disjoint_left.1 (D.disj j u hne) hb hbu⟩

/-- **The compilation of a depth-one circuit into the Steane code**: every location `j` becomes
the transversal gadget of its gate, the `7` locations `(j, i)` acting on the qubits `i` of its
blocks; the input is encoded with zero syndromes; the readout is decoded block by block with
the Hamming decoder. -/
noncomputable def compile (D : DSpec B n Out) : DSpec (B × Fin 7) (7 * n + 12) Out where
  kind j' := (D.kind ((locE n).symm j').1).lift ((locE n).symm j').2
  disj j₁ j₂ h := by
    rw [DGate.lift_blk, DGate.lift_blk]
    by_cases hj : ((locE n).symm j₁).1 = ((locE n).symm j₂).1
    · have hi : ((locE n).symm j₁).2 ≠ ((locE n).symm j₂).2 :=
        fun hi => h ((locE n).symm.injective (Prod.ext hj hi))
      exact disjoint_product.2 (Or.inr (disjoint_singleton.2 hi))
    · exact disjoint_product.2 (Or.inl (D.disj _ _ hj))
  input y := encIn D.input (qE B y)
  input_norm := by
    rw [← encIn_norm D.input_norm]
    exact (qE B).sum_comp fun w => star (encIn D.input w) * encIn D.input w
  read y := D.read fun b _ => decodeBit (qE B y b)

theorem compile_kind_locE (D : DSpec B n Out) (p : Fin (n + 2) × Fin 7) :
    D.compile.kind (locE n p) = (D.kind p.1).lift p.2 := by
  simp [compile]

theorem compile_blk_locE (D : DSpec B n Out) (p : Fin (n + 2) × Fin 7) :
    D.compile.blk (locE n p) = D.blk p.1 ×ˢ {p.2} := by
  rw [blk, compile_kind_locE, DGate.lift_blk]
  rfl

end DSpec

/-! ### The compiled circuit with block-local faults is a fault-tolerant simulation -/

/-- **The gadget locations of `FT(C)` of the locations of the compiled circuit**: the location
`(j, i)` is the location `i` of the gadget of `j`. -/
def gEmb (n : ℕ) (Lk : Type) : Fin (7 * n + 12 + 2) ↪ Site n Lk Empty (Fin 7) where
  toFun j' := DagExRec.Site.gad ((locE n).symm j').1 ((locE n).symm j').2
  inj' a b h := by
    simp only [DagExRec.Site.gad, Sum.inr.injEq, Sigma.mk.inj_iff, heq_eq_eq] at h
    exact (locE n).symm.injective (Prod.ext h.1 h.2)

theorem gEmb_locE (n : ℕ) (Lk : Type) (p : Fin (n + 2) × Fin 7) :
    gEmb n Lk (locE n p) = DagExRec.Site.gad p.1 p.2 := by
  change DagExRec.Site.gad (Lk := Lk) (Le := Empty) (Lg := fun _ : Fin (n + 2) => Fin 7)
    ((locE n).symm (locE n p)).1 ((locE n).symm (locE n p)).2 = _
  simp only [Equiv.symm_apply_apply]

/-- The faulty columns of the gadget of the location `j`. -/
def colFaults {n : ℕ} (F' : Finset (Fin (7 * n + 12 + 2))) (j : Fin (n + 2)) : Finset (Fin 7) :=
  univ.filter fun i => locE n (j, i) ∈ F'

theorem gadFaults_map_gEmb {n : ℕ} {Lk : Type} [DecidableEq Lk] (F' : Finset (Fin (7 * n + 12 + 2)))
    (j : Fin (n + 2)) : gadFaults (F'.map (gEmb n Lk)) j = colFaults F' j := by
  ext i
  have h : (DagExRec.Site.gad j i : Site n Lk Empty (Fin 7)) = gEmb n Lk (locE n (j, i)) :=
    (gEmb_locE n Lk (j, i)).symm
  simp only [gadFaults, colFaults, mem_filter, mem_univ, true_and, h, mem_map']

/-- The Steane blocks with the environments of their qubits, as the qubits and the environments
of the next level. -/
def tauE (B Eb : Type) : (B → (Fin 7 → F2) × (Fin 7 → Eb)) ≃ NReg B Eb :=
  (EnvCode.eP B (Fin 7 → F2) (Fin 7 → Eb)).trans
    (Equiv.prodCongr (qE B).symm (Equiv.curry B (Fin 7) Eb).symm)

/-- **Placing an operator on one block with environments, acting trivially on the
environment.** -/
theorem place1_kronecker_one {B Rb E : Type} [Fintype B] [DecidableEq B] [DecidableEq Rb]
    [DecidableEq E] (b : B) (N : Matrix Rb Rb ℂ) :
    place1 b (N ⊗ₖ (1 : Matrix E E ℂ)) =
      (place1 b N ⊗ₖ (1 : Matrix (B → E) (B → E) ℂ)).submatrix (EnvCode.eP B Rb E)
        (EnvCode.eP B Rb E) := by
  ext σ τ
  simp only [place1, piKronecker_apply, submatrix_apply, kroneckerMap_apply, EnvCode.one_apply_pi,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun c _ => ?_
  by_cases hc : c = b
  · subst hc
    simp only [Function.update_self, kroneckerMap_apply]
    rfl
  · simp only [Function.update_of_ne hc]
    rw [show (1 : Matrix (Rb × E) (Rb × E) ℂ) = 1 ⊗ₖ 1 from one_kronecker_one.symm]
    rfl

section Witness

open HilbertStrip

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out] (D : DSpec B n Out) {F' : Finset (Fin (7 * n + 12 + 2))} {Eb : Type}
  [Fintype Eb] [DecidableEq Eb] (R : D.compile.circuit.LocalRealization D.compile.blk Eb F')

/-- **The gadget of the location `j`**: the composition of the `7` locations `(j, i)` of the
compiled circuit, on the Steane blocks with the environments of their qubits. -/
noncomputable def gadK (j : Fin (n + 2)) : KFam (B → (Fin 7 → F2) × (Fin 7 → Eb)) :=
  kReindex (tauE B Eb) (KFam.chain R.toRealization.locN (7 * j.val) 7)

omit [Fintype Out] [DecidableEq Out] in
theorem locN_locE (j : Fin (n + 2)) (i : Fin 7) :
    R.toRealization.locN (7 * j.val + i.val) = R.loc (locE n (j, i)) := by
  have h : 7 * j.val + i.val < 7 * n + 12 + 2 := by
    have := j.isLt
    have := i.isLt
    omega
  rw [StripCircuit.Realization.locN, dite_eq_left h]
  congr 1
  ext
  rw [locE_val]
  simp only
  ring

omit [Fintype Out] [DecidableEq Out] in
/-- **Each location of the compiled circuit acts on one column of the gadget**, as the column
gate if it is not faulty. -/
theorem tsl_loc_mem (j : Fin (n + 2)) (i : Fin 7) (k : (R.loc (locE n (j, i))).idx)
    (e e' : (B × Fin 7) → Eb) :
    tsl e e' ((R.loc (locE n (j, i))).op k) ∈
      Submodule.span ℂ (colOps (D.kind j) (colFaults F' j) i) := by
  by_cases hF : locE n (j, i) ∈ F'
  · have hloc := R.loc_local (locE n (j, i)) k
    rw [D.compile_blk_locE] at hloc
    obtain ⟨K, hK⟩ := exists_column_of_isSupportedOn (isSupportedOn_esl hloc e e')
    exact Submodule.subset_span ⟨K, Or.inl (by simp [colFaults, hF]), hK⟩
  · obtain ⟨A, hA⟩ := R.loc_ideal _ hF k
    rw [hA, tsl_kron]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨(D.kind j).colGate, Or.inr rfl, ?_⟩)
    change ((D.compile.kind (locE n (j, i))).mat).submatrix _ _ = _
    rw [D.compile_kind_locE]
    exact DGate.lift_mat_submatrix i (D.kind j)

omit [Fintype Out] [DecidableEq Out] in
theorem isBlockLocal_gadChain (j : Fin (n + 2)) (p) :
    IsBlockLocal ((KFam.chain R.toRealization.locN (7 * j.val) 7).op p) (D.blk j ×ˢ univ) := by
  refine isBlockLocal_chain _ _ 7 (fun i hi => ?_) 7 le_rfl p
  have h := locN_locE D R j ⟨i, hi⟩
  simp only at h
  rw [h]
  intro k
  have hloc := R.loc_local (locE n (j, ⟨i, hi⟩)) k
  rw [D.compile_blk_locE] at hloc
  exact ManyBody.IsSupportedOn.mono hloc (product_subset_product_right (subset_univ _))

omit [Fintype Out] [DecidableEq Out] in
/-- **The gadget of `j` acts on the Steane blocks of `j` and their environments.** -/
theorem isSupportedOn_gadK (j : Fin (n + 2)) (a) :
    ManyBody.IsSupportedOn (X := fun _ : B => (Fin 7 → F2) × (Fin 7 → Eb)) ((gadK D R j).op a)
      (D.blk j) := by
  set M := (KFam.chain R.toRealization.locN (7 * j.val) 7).op a
  let g : B × Fin 7 → (Fin 7 → F2) × (Fin 7 → Eb) → (Fin 1 → F2) × Eb :=
    fun p y => ((fun _ => y.1 p.2), y.2 p.2)
  have hE : (gadK D R j).op a = (regroupOp M).submatrix (fun u b' => g b' (u b'.1))
      (fun u b' => g b' (u b'.1)) := by
    ext u u'
    rfl
  have h1 : ManyBody.IsSupportedOn (X := fun _ : B × Fin 7 => (Fin 1 → F2) × Eb) (regroupOp M)
      (D.blk j ×ˢ univ) := isBlockLocal_gadChain D R j a
  have hT : ∀ b' : B × Fin 7, b' ∈ D.blk j ×ˢ univ ↔ b'.1 ∈ D.blk j := fun b' => by
    simp only [mem_product, mem_univ, and_true]
  have hinj : ∀ (v : B) (x x' : (Fin 7 → F2) × (Fin 7 → Eb)),
      (∀ b' : B × Fin 7, b'.1 = v → g b' x = g b' x') → x = x' := fun v x x' hx =>
    Prod.ext (funext fun i => congrFun (congrArg Prod.fst (hx (v, i) rfl)) 0)
      (funext fun i => congrArg Prod.snd (hx (v, i) rfl))
  rw [hE]
  exact isSupportedOn_submatrix_regroup h1 Prod.fst g hT hinj

omit [Fintype Out] [DecidableEq Out] in
theorem esl_gadK (j : Fin (n + 2)) (a) (u u' : B → Fin 7 → Eb) :
    esl u u' (((gadK D R j).op a).submatrix (EnvCode.eP B (Fin 7 → F2) (Fin 7 → Eb)).symm
      (EnvCode.eP B (Fin 7 → F2) (Fin 7 → Eb)).symm) =
      tsl ((Equiv.curry B (Fin 7) Eb).symm u) ((Equiv.curry B (Fin 7) Eb).symm u')
        ((KFam.chain R.toRealization.locN (7 * j.val) 7).op a) :=
  rfl

omit [Fintype Out] [DecidableEq Out] in
/-- **The gadget of `j` satisfies the multi-block GPP and GCP** of the Steane code with the
environments of its qubits, with as many faults as faulty columns. -/
theorem isGaMB_gadK (e₀ : Fin 7 → Eb) (j : Fin (n + 2)) (a) :
    (sCode.envExt (Fin 7 → Eb) e₀).IsGaMB 1 (D.blk j) (D.kind j).mat ((gadK D R j).op a)
      (colFaults F' j).card := by
  refine isGaMB_envExt sCode e₀ (isSupportedOn_gadK D R j a) fun u u' => ?_
  rw [esl_gadK]
  refine isGaMB_of_mem_span sFrame_zbar sFrame_xbar sFrame_isMinWeight (D.kind j) _
    (tsl_chain_mem (D.kind j) (colFaults F' j) R.toRealization.locN (7 * j.val)
      (fun i => ?_) 7 le_rfl a _ _)
  rw [locN_locE D R j i]
  exact tsl_loc_mem D R j i

/-- The decoded initial state of the syndromes (zero) and of the environments of the qubits (the
initial state of the environment of the realization). -/
noncomputable def sigma0 :
    Matrix (B → (Fin Steane713.code.rank → F2) × (Fin 7 → Eb))
      (B → (Fin Steane713.code.rank → F2) × (Fin 7 → Eb)) ℂ :=
  (sCode.synZeroG B ⊗ₖ R.env.submatrix (Equiv.curry B (Fin 7) Eb).symm
    (Equiv.curry B (Fin 7) Eb).symm).submatrix (EnvCode.eP B _ _) (EnvCode.eP B _ _)

omit [Fintype Out] [DecidableEq Out] in
theorem sigma0_psd : (sigma0 D R).PosSemidef :=
  ((posSemidef_vecMulVec_self_star _).kronecker (R.toRealization.env_psd.submatrix _)).submatrix _

omit [Fintype Out] [DecidableEq Out] in
theorem sigma0_trace : (sigma0 D R).trace = 1 := by
  rw [sigma0, trace_submatrix_equiv, trace_kronecker, synZeroG_trace, trace_submatrix_equiv,
    R.toRealization.env_trace, one_mul]

omit [Fintype Out] [DecidableEq Out] in
theorem place1_filt_mul_sigma0 (e₀ : Fin 7 → Eb) (b : B) :
    place1 b ((sCode.envExt (Fin 7 → Eb) e₀).filt 0) * sigma0 D R = sigma0 D R := by
  rw [envExt_filt, place1_kronecker_one, sigma0, submatrix_mul_equiv, ← mul_kronecker_mul,
    place1_filt_mul_synZeroG, Matrix.one_mul]

/-- **The fault-tolerant simulation `FT(C)`** of the depth-one circuit by the Steane code with the
environments of the qubits carried in the syndrome register. -/
noncomputable def simP (e₀ : Fin 7 → Eb) :
    MBSim D.circuit (Layout.ofUses D.blk) (fun _ : B => (Fin 7 → F2) × (Fin 7 → Eb))
      (B → (Fin Steane713.code.rank → F2) × (Fin 7 → Eb)) Empty (Fin 7) :=
  (sCode.envExt (Fin 7 → Eb) e₀).mbSimE D.circuit (Layout.ofUses D.blk) 1 (fun _ => 1) Empty
    (Fin 7) (sigma0 D R) (sigma0_psd D R) (sigma0_trace D R)

/-- **The realization of the noisy `FT(C)` given by a realization of the compiled circuit with
block-local faults**: the gadget of `j` is the composition of the locations `(j, i)`. -/
noncomputable def simReal (e₀ : Fin 7 → Eb) :
    (simP D R e₀).Realization (F'.map (gEmb n (Layout.ULink D.blk))) where
  ec k := isEmptyElim k
  gad := gadK D R
  ec_adm k := isEmptyElim k
  gad_adm j := by
    refine ⟨isTP_kReindex _ (KFam.isTP_chain R.toRealization.isTP_locN _ 7), fun a => ?_⟩
    rw [gadFaults_map_gEmb]
    exact (isGaMB_gadK D R e₀ j a).isGaMBP _

omit [Fintype Out] [DecidableEq Out] in
/-- **The encoded initial state of `FT(C)` is the initial state of the compiled circuit**: the
encoded input with zero syndromes, the environments as in the realization. -/
theorem initState_simP (e₀ : Fin 7 → Eb) :
    (simP D R e₀).initState = R.toRealization.initState.submatrix (tauE B Eb) (tauE B Eb) := by
  set v : (B → Fin 1 → F2) × (B → Fin Steane713.code.rank → F2) → ℂ :=
    fun p => D.input p.1 * synZ B p.2 with hv
  have h1 : vecMulVec D.circuit.input (star D.circuit.input) ⊗ₖ sigma0 D R =
      (vecMulVec v (star v) ⊗ₖ R.env.submatrix (Equiv.curry B (Fin 7) Eb).symm
        (Equiv.curry B (Fin 7) Eb).symm).submatrix (EnvCode.eD B (Fin 7 → Eb) (Fin 1 → F2)
        (Fin Steane713.code.rank → F2)) (EnvCode.eD B (Fin 7 → Eb) (Fin 1 → F2)
        (Fin Steane713.code.rank → F2)) := by
    ext ⟨x, q⟩ ⟨x', q'⟩
    simp only [sigma0, synZeroG, kroneckerMap_apply, submatrix_apply, vecMulVec_apply,
      Pi.star_apply, star_mul', hv, synZ, DSpec.circuit]
    have e1 : (EnvCode.eD B (Fin 7 → Eb) (Fin 1 → F2) (Fin Steane713.code.rank → F2) (x, q)) =
        ((x, (EnvCode.eP B _ _ q).1), (EnvCode.eP B _ _ q).2) := rfl
    have e2 : (EnvCode.eD B (Fin 7 → Eb) (Fin 1 → F2) (Fin Steane713.code.rank → F2) (x', q')) =
        ((x', (EnvCode.eP B _ _ q').1), (EnvCode.eP B _ _ q').2) := rfl
    rw [e1, e2]
    ring
  have h2 : (sCode.gDec B)ᴴ * vecMulVec v (star v) * sCode.gDec B =
      vecMulVec (encIn D.input) (star (encIn D.input)) := by
    rw [Matrix.mul_vecMulVec, Matrix.vecMulVec_mul, encIn, Matrix.star_mulVec,
      conjTranspose_conjTranspose]
  change ((sCode.envExt (Fin 7 → Eb) e₀).gDec B)ᴴ *
    (vecMulVec D.circuit.input (star D.circuit.input) ⊗ₖ sigma0 D R) *
      (sCode.envExt (Fin 7 → Eb) e₀).gDec B = _
  rw [h1, conjTranspose_gDec_envExt_mul, h2]
  ext u u'
  rfl

omit [Fintype Out] [DecidableEq Out] in
/-- **The state of `FT(C)` after the first `v` locations of `C` is the state of the compiled
circuit after its first `7 v` locations.** -/
theorem ftState_simReal (e₀ : Fin 7 → Eb) :
    ∀ v ≤ n + 2, (simReal D R e₀).ftState v =
      (R.toRealization.state (7 * v)).submatrix (tauE B Eb) (tauE B Eb)
  | 0, _ => by
    rw [MBSim.Realization.ftState, initState_simP, StripCircuit.Realization.state]
    change _ = (KFam.one.app _).submatrix _ _
    rw [KFam.app_one]
  | v + 1, hv => by
    have hlt : v < n + 2 := by omega
    rw [MBSim.Realization.ftState, dite_eq_left hlt]
    have hout : MBSim.outL (Layout.ofUses D.blk) ⟨v, hlt⟩ = ∅ := Finset.eq_empty_of_isEmpty _
    rw [hout, MBSim.Realization.ecP_empty, one_apply_eq_self, KFam.chan_apply,
      ftState_simReal e₀ v (by omega)]
    change (gadK D R ⟨v, hlt⟩).app _ = _
    rw [gadK, app_kReindex, StripCircuit.Realization.state, StripCircuit.Realization.state,
      show 7 * (v + 1) = 7 * v + 7 by ring, KFam.app_chain_add, zero_add]

/-- The Hamming-decoded logical values of the Steane blocks. -/
def dmap (y : B → Fin 7 → F2) : B → Fin 1 → F2 :=
  fun b _ => decodeBit (y b)

omit [Fintype B] [DecidableEq B] in
theorem decodeBit_eq_iff (x : B → Fin 1 → F2) (y : B → Fin 7 → F2) :
    (∀ b, decodeBit (y b) = x b 0) ↔ dmap y = x := by
  constructor
  · intro h
    funext b k
    rw [Subsingleton.elim k 0]
    exact h b
  · rintro rfl b
    rfl

omit [Fintype Out] in
/-- **The outcome distribution of the noisy `FT(C)` is that of the compiled circuit**: decoding
the final state of `FT(C)` and reading out the logical qubits is reading out the physical qubits
and decoding every block with the Hamming decoder. -/
theorem out_simReal (e₀ : Fin 7 → Eb) : (simReal D R e₀).out = R.toRealization.out := by
  funext o
  have hst := ftState_simReal D R e₀ (n + 2) le_rfl
  rw [show 7 * (n + 2) = 7 * n + 12 + 2 by ring] at hst
  set N := R.toRealization.state (7 * n + 12 + 2) with hN
  set Ge := (sCode.envExt (Fin 7 → Eb) e₀).gDec B
  set f : (B → Fin 7 → F2) → (B → Fin 7 → Eb) → ℂ :=
    fun y u => N ((qE B).symm y, (Equiv.curry B (Fin 7) Eb).symm u)
      ((qE B).symm y, (Equiv.curry B (Fin 7) Eb).symm u) with hf
  change ∑ x with D.read x = o, ∑ q, ((Ge * (simReal D R e₀).ftState (n + 2) * Geᴴ) (x, q)
    (x, q)).re = ∑ y with D.compile.read y = o, ∑ e, (N (y, e) (y, e)).re
  rw [hst]
  calc ∑ x with D.read x = o, ∑ q, ((Ge * N.submatrix (tauE B Eb) (tauE B Eb) * Geᴴ) (x, q)
        (x, q)).re
      = ∑ x with D.read x = o, ∑ y with dmap y = x, ∑ u, (f y u).re := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Complex.re_sum, sum_conj_gDec_envExt_apply]
        simp only [sum_gDec_conj_apply sFrame_zbar sFrame_xbar sFrame_dec sZero x,
          Complex.re_sum]
        rw [Finset.sum_comm, Finset.filter_congr (fun y _ => decodeBit_eq_iff x y)]
        rfl
    _ = ∑ y with D.read (dmap y) = o, ∑ u, (f y u).re := by
        rw [← Finset.sum_fiberwise_of_maps_to (s := univ.filter fun y => D.read (dmap y) = o)
          (t := univ.filter fun x => D.read x = o) (g := dmap)
          (fun y hy => by simpa using hy)]
        refine Finset.sum_congr rfl fun x hx => ?_
        rw [Finset.filter_filter]
        refine Finset.sum_congr (Finset.filter_congr fun y _ => ?_) fun _ _ => rfl
        have hx' := (mem_filter.1 hx).2
        exact ⟨fun h => ⟨h ▸ hx', h⟩, fun h => h.2⟩
    _ = ∑ y with D.compile.read y = o, ∑ e, (N (y, e) (y, e)).re := by
        rw [Finset.sum_filter, Finset.sum_filter, ← (qE B).symm.sum_comp]
        refine Finset.sum_congr rfl fun y _ => ?_
        have hr : D.compile.read ((qE B).symm y) = D.read (dmap y) := rfl
        rw [hr]
        split_ifs
        · exact ((Equiv.curry B (Fin 7) Eb).symm.sum_comp
            fun e => (N ((qE B).symm y, e) ((qE B).symm y, e)).re)
        · rfl

end Witness

/-! ### One level of the tower and the multi-level threshold -/

namespace DSpec

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **The compiled depth-one circuit with block-local faults is a fault-tolerant simulation of the
depth-one circuit by the Steane code** (`HilbertLevel.sim` discharged for a nontrivial readout):
every realization of the compiled circuit with arbitrary block-local CP faults confined to `F'`,
with environments of any type, is a realization of the noisy `FT(C)` for the Steane code with
the environments of the qubits in its syndrome register, confined to the image of `F'`, with the
same outcome distribution. -/
noncomputable def hilbertLevel [Nonempty B] (D : DSpec B n Out) :
    HilbertLevel D.compile.circuit D.compile.blk D.circuit (Layout.ofUses D.blk) 1 Empty
      (Fin 7) where
  e := gEmb n _
  gate_local := D.gate_local
  sim {F'} r := by
    obtain ⟨f⟩ := nonempty_of_trace_eq_one r.real.toRealization.env_trace
    obtain ⟨b₀⟩ := ‹Nonempty B›
    let e₀ : Fin 7 → r.Eb := fun _ => f (b₀, 0)
    exact ⟨{ Y := (Fin 7 → F2) × (Fin 7 → r.Eb)
             Rb := (Fin Steane713.code.rank → F2) × (Fin 7 → r.Eb)
             Q := sCode.envExt (Fin 7 → r.Eb) e₀
             P := simP D r.real e₀
             dec_eq := rfl
             correct := mbSimE_correctL (sCode.envExt (Fin 7 → r.Eb) e₀)
               (Layout.ofUses_fedOrFresh _) (isPrepSpec_one _)
               (place1_filt_mul_sigma0 D r.real e₀)
             real := simReal D r.real e₀
             out_eq := out_simReal D r.real e₀ }⟩

end DSpec

/-! ### The tower of compilations -/

/-- The blocks of the level `k` of the tower: `7 ^ k` qubits for each block of the level `0`. -/
def towerB (B : Type) : ℕ → Type
  | 0 => B
  | k + 1 => towerB B k × Fin 7

/-- The number of locations (minus two) of the level `k` of the tower. -/
def towerN (n : ℕ) : ℕ → ℕ
  | 0 => n
  | k + 1 => 7 * towerN n k + 12

instance towerB.instFintype (B : Type) [Fintype B] : ∀ k, Fintype (towerB B k)
  | 0 => inferInstanceAs (Fintype B)
  | k + 1 =>
    letI := towerB.instFintype B k
    inferInstanceAs (Fintype (towerB B k × Fin 7))

instance towerB.instDecidableEq (B : Type) [DecidableEq B] : ∀ k, DecidableEq (towerB B k)
  | 0 => inferInstanceAs (DecidableEq B)
  | k + 1 =>
    letI := towerB.instDecidableEq B k
    inferInstanceAs (DecidableEq (towerB B k × Fin 7))

instance towerB.instNonempty (B : Type) [Nonempty B] : ∀ k, Nonempty (towerB B k)
  | 0 => inferInstanceAs (Nonempty B)
  | k + 1 =>
    letI := towerB.instNonempty B k
    inferInstanceAs (Nonempty (towerB B k × Fin 7))

variable {B : Type} [Fintype B] [DecidableEq B] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **The tower of compilations** of a depth-one circuit: the level `k + 1` is the compilation of
the level `k` into the Steane code. -/
noncomputable def towerSpec (D : DSpec B n Out) : ∀ k, DSpec (towerB B k) (towerN n k) Out
  | 0 => D
  | k + 1 => (towerSpec D k).compile

/-- The threshold of the tower: `C(7, 2)⁻¹ = 1 / 21`. -/
theorem thresholdRate_seven : thresholdRate ((7 : ℕ).choose (1 + 1) : ℝ) 1 = 1 / 21 := by
  have h := thresholdRate_pow (c := ((7 : ℕ).choose (1 + 1) : ℝ)) (t := 1)
    (by norm_num [Nat.choose]) one_ne_zero
  rw [pow_one] at h
  rw [h]
  norm_num [Nat.choose]

omit [Fintype Out] [DecidableEq Out] in
theorem card_exRec_towerSpec_le (D : DSpec B n Out) (k : ℕ) (j : Fin (towerN n k + 2)) :
    #((Layout.ofUses (towerSpec D k).blk).W.exRec (Le := Empty) (Lg := fun _ => Fin 7) j
      fun _ => false) ≤ 7 :=
  ((Layout.ofUses (towerSpec D k).blk).card_exRec_le_of_card_blk (Le := Empty) (Lg := Fin 7)
    (m := Fintype.card (towerB B k)) (fun _ => card_le_univ _) j _).trans (by simp)

/-- **Theorem 10.4 under arbitrary block-local CP faults with a nontrivial readout** (Gottesman,
Theorem 10.4 with Definitions 10.2, 10.3, Theorem 14.7, eq. (14.50)): the tower of Steane
compilations of a depth-one circuit of idles and `CNOT`s, with any input state and any classical
post-processing of the final `Z` readout, where every faulty location of every level applies an
arbitrary trace-preserving CP map to its qubits and their environments, tolerates every rate
below `1 / 21`: its high levels compute the ideal outcome distribution of the circuit to every
accuracy. -/
theorem toleratesRate_towerSpec [Nonempty B] (D : DSpec B n Out) (I : Type) [Fintype I] {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p < 1 / 21) :
    ToleratesRate I (fun k => (towerSpec D k).circuit.noisyLocalAny
      (Layout.ofUses (towerSpec D k).blk).blk) p :=
  toleratesRate_hilbertTower (Lb := fun _ => Fin 1 → F2) (Le := fun _ => Empty)
    (Lg := fun _ => Fin 7) (fun k => (towerSpec D k).circuit)
    (fun k => Layout.ofUses (towerSpec D k).blk) (fun k => (towerSpec D k).hilbertLevel)
    one_ne_zero (by norm_num) (card_exRec_towerSpec_le D) I hp0 (thresholdRate_seven ▸ hp)

/-- **The accuracy of the level `l` of the tower** (Gottesman, Theorem 14.7, eq. (14.57)): under
arbitrary block-local CP faults of rate `p ≤ 1 / 21` at the level `l`, the outcome distribution
is within `(n + 2) / 21 * (21 p) ^ (2 ^ l)` of the ideal outcome distribution of the circuit. -/
theorem statDist_le_towerSpec [Nonempty B] (D : DSpec B n Out) {I : Type} [Fintype I] {p : ℝ}
    (hp0 : 0 ≤ p) (hp : p ≤ 1 / 21) (l : ℕ)
    (ν : AdvNoise ((towerSpec D l).circuit.noisyLocalAny (Layout.ofUses (towerSpec D l).blk).blk)
      I) (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out D.circuit.ideal ≤ (n + 2 : ℕ) * (1 / 21 * (p / (1 / 21)) ^ (2 ^
        l)) := by
  have h := statDist_le_hilbertTower (Lb := fun _ => Fin 1 → F2) (Le := fun _ => Empty)
    (Lg := fun _ => Fin 7) (fun k => (towerSpec D k).circuit)
    (fun k => Layout.ofUses (towerSpec D k).blk) (fun k => (towerSpec D k).hilbertLevel)
    one_ne_zero (by norm_num) (card_exRec_towerSpec_le D) hp0 (thresholdRate_seven ▸ hp) l ν hν
  rw [thresholdRate_seven] at h
  exact h

/-! ### A concrete instance: a `CNOT` with a nontrivial readout -/

/-- **A `CNOT` on two blocks**, from the input `|1⟩|0⟩`, reading out the target: the ideal
outcome is `1` with certainty. -/
noncomputable def cnotSpec : DSpec (Fin 2) 0 F2 where
  kind j := if j = 0 then DGate.cx 0 1 (by decide) else DGate.idle ∅
  disj j j' h := by
    fin_cases j <;> fin_cases j' <;> simp_all [DGate.blk]
  input := Pi.single (fun b _ => if b = 0 then 1 else 0) 1
  input_norm := by
    simp [dotProduct, Pi.single_apply]
  read x := x 1 0

/-- **A concrete instance of the multi-level threshold under arbitrary block-local CP faults with a
nontrivial readout**: the Steane tower of a `CNOT` reading out its target tolerates every rate
below `1 / 21`. -/
theorem toleratesRate_cnotTower (I : Type) [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : p < 1 / 21) :
    ToleratesRate I (fun k => (towerSpec cnotSpec k).circuit.noisyLocalAny
      (Layout.ofUses (towerSpec cnotSpec k).blk).blk) p :=
  toleratesRate_towerSpec cnotSpec I hp0 hp

end DepthOne

end HilbertMB
