/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.SrcNode
import FTQCLean.FT.SurfaceUniversal.Cnot

/-!
# A distillation round as a program run by gadgets

Section 17.3.5 runs the distillation circuit of Protocol 13.2 with lattice surgery: the circuit
only needs resets to `|0⟩` and `|+⟩`, measurements of `Z Z`, `X X`, `Z`, `X`, and the input
states. This file states the round as a logical program and runs it by gadgets.

* `LogicalRound J vin vout`: a program of Clifford instructions (`LInstr.IsCliff`) on logical
  qubits `A`, the input qubits `inp : J ↪ A`, the output qubit `out`, an acceptance rule and a
  Pauli frame of the output, both functions of the records, such that for every word of records
  * (accept) if it accepts and at most two inputs are not multiples of their targets, the
    frame-corrected output is the target on `out` times a state of the other qubits;
  * (reject) if it rejects while every input is a multiple of its target, the output vanishes.
  The two instances are `SrcProg15` (`|T⟩`, Protocol 13.2) and `SrcProg7` (`|Y⟩`).
* `LogicalRound.toRoundMap`: the run of such a program by gadgets on the register of patches
  (`Realization.ofGadgets`, `Run.A`), the inputs placed on their patches and every other patch
  in its encoded `|0̄⟩` (or the spare states), the Pauli frame applied to the output patch, the
  other patches read out completely. It is a `RoundMap` with weight `|prog| β`.

**Restrictions:** the Pauli frame of the output is applied as a noiseless Pauli operator on the
patch (in the phenomenological model only measurements and data are faulty); fresh patches start
in code states; the gadgets must preserve the code space of the register (`hG`), which the
gadgets of the library do because each ends with a perfect readout and consistent corrections.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 (Protocol 17.7) and Section 13.3 (Protocol 13.2).
-/

open Finset Matrix PatchRegister

namespace SurfaceComputation

open LatticeSurgery

section Logical

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The instructions that the library runs without sources: all but the Hadamard and the resets
to `|T⟩` and `|Y⟩`. -/
def LInstr.IsCliff : LInstr A → Prop
  | .had _ => False
  | .prep _ .magicT => False
  | .prep _ .stateY => False
  | _ => True

/-- The product of the step operators of a program for a word of records, the first step
applied first. -/
noncomputable def progProd (P : List (GInstr A)) (l : Fin P.length → F2) :
    Matrix (A → F2) (A → F2) ℂ :=
  (List.ofFn fun t => progOp P t l).reverse.prod

/-- The input state of a round: the states `w j` on the input qubits `inp j`, `|0⟩` on the
others. -/
noncomputable def inState {J : Type} [Fintype J] (inp : J ↪ A) (w : J → F2 → ℂ) :
    (A → F2) → ℂ :=
  fun u => (∏ j, w j (u (inp j))) * if ∀ a, (∀ j, inp j ≠ a) → u a = 0 then 1 else 0

/-- The Pauli operator `X^a Z^b` on the qubit `o` (the `Z` part applied first). -/
noncomputable def pauliAt (o : A) (a b : F2) : Matrix (A → F2) (A → F2) ℂ :=
  Matrix.of fun u u' => if u = u' + Pi.single o a then (-1 : ℂ) ^ (b.val * (u' o).val) else 0

/-- A state of the logical qubits is the state `v` on the qubit `o` times a state of the other
qubits. -/
def IsProductAt (o : A) (v : F2 → ℂ) (Φ : (A → F2) → ℂ) : Prop :=
  ∃ w : (A → F2) → ℂ, ∀ u, Φ u = v (u o) * w (Function.update u o 0)

end Logical

section Witness

variable {Loc Ω : Type*} {path : Ω → Finset Loc} {ρ : Loc → ℝ}

/-- **Union rule for disjoint regions.** The weights of events witnessed in disjoint regions add,
whatever the signs of the rates: the two bad families share at most the empty set. -/
theorem Witnessed.or_of_disjoint [DecidableEq Loc] {R₁ R₂ : Finset Loc} (hd : Disjoint R₁ R₂)
    {E₁ E₂ : Ω → Prop} {b₁ b₂ : ℝ} (h₁ : Witnessed path ρ R₁ E₁ b₁)
    (h₂ : Witnessed path ρ R₂ E₂ b₂) :
    Witnessed path ρ (R₁ ∪ R₂) (fun ω => E₁ ω ∨ E₂ ω) (b₁ + b₂) := by
  obtain ⟨F₁, hF₁, hw₁, he₁⟩ := h₁
  obtain ⟨F₂, hF₂, hw₂, he₂⟩ := h₂
  refine ⟨F₁ ∪ F₂, fun f hf => ?_, fun ω hω => ?_, ?_⟩
  · rcases mem_union.mp hf with hf | hf
    · exact (hF₁ f hf).trans subset_union_left
    · exact (hF₂ f hf).trans subset_union_right
  · rcases hω with hω | hω
    · obtain ⟨f, hf, hfp⟩ := hw₁ ω hω
      exact ⟨f, mem_union_left _ hf, hfp⟩
    · obtain ⟨f, hf, hfp⟩ := hw₂ ω hω
      exact ⟨f, mem_union_right _ hf, hfp⟩
  · have h := sum_union_inter (s₁ := F₁) (s₂ := F₂) (f := fun f => ∏ l ∈ f, ρ l)
    have hi : 0 ≤ ∑ f ∈ F₁ ∩ F₂, ∏ l ∈ f, ρ l := by
      refine sum_nonneg fun f hf => ?_
      obtain ⟨hf₁, hf₂⟩ := mem_inter.mp hf
      have h0 : f = ∅ := subset_empty.mp <| by
        rw [← disjoint_iff_inter_eq_empty.mp hd]
        exact subset_inter (hF₁ f hf₁) (hF₂ f hf₂)
      rw [h0, prod_empty]
      exact zero_le_one
    change ∑ f ∈ F₁ ∪ F₂, ∏ l ∈ f, ρ l ≤ b₁ + b₂
    have e₁ : ∑ f ∈ F₁, ∏ l ∈ f, ρ l ≤ b₁ := he₁
    have e₂ : ∑ f ∈ F₂, ∏ l ∈ f, ρ l ≤ b₂ := he₂
    linarith

/-- **Finite union rule for pairwise disjoint regions**, whatever the signs of the rates. -/
theorem Witnessed.biUnion_of_disjoint [DecidableEq Loc] {ι : Type*} (s : Finset ι)
    {R : ι → Finset Loc} {E : ι → Ω → Prop} {b : ι → ℝ}
    (hd : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (R i) (R j))
    (h : ∀ i ∈ s, Witnessed path ρ (R i) (E i) (b i)) :
    Witnessed path ρ (s.biUnion R) (fun ω => ∃ i ∈ s, E i ω) (∑ i ∈ s, b i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact (Witnessed.bot ∅).mono (by simp) (by simp) (by simp)
  | insert a s ha ih =>
    have hs := ih (fun i hi j hj => hd i (mem_insert_of_mem hi) j (mem_insert_of_mem hj))
      fun i hi => h i (mem_insert_of_mem hi)
    have hdis : Disjoint (R a) (s.biUnion R) := by
      rw [disjoint_biUnion_right]
      intro j hj
      exact hd a (mem_insert_self a s) j (mem_insert_of_mem hj) fun e => ha (e ▸ hj)
    refine ((h a (mem_insert_self a s)).or_of_disjoint hdis hs).mono
      (by rw [biUnion_insert]) ?_ (by rw [sum_insert ha])
    rintro ω ⟨i, hi, hE⟩
    rcases mem_insert.mp hi with rfl | hi
    · exact Or.inl hE
    · exact Or.inr ⟨i, hi, hE⟩

end Witness

/-- A product of matrices each preserving a subspace preserves it. -/
theorem list_prod_mulVec_mem {V : Type*} [Fintype V] [DecidableEq V]
    (S : Submodule ℂ (V → ℂ)) :
    ∀ l : List (Matrix V V ℂ), (∀ M ∈ l, ∀ ψ ∈ S, M *ᵥ ψ ∈ S) → ∀ ψ ∈ S, l.prod *ᵥ ψ ∈ S
  | [], _, ψ, hψ => by simpa using hψ
  | M :: l, h, ψ, hψ => by
    rw [List.prod_cons, ← mulVec_mulVec]
    exact h M List.mem_cons_self _
      (list_prod_mulVec_mem S l (fun M' hM' => h M' (List.mem_cons_of_mem _ hM')) ψ hψ)

section Cut

variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α]

/-- Summed over the words of the other patches, the squared norms of the cuts of a register
vector at the patch `k` add up to its squared norm. -/
theorem sum_vecNormSq_cut (k : Fin n) (Ψ : Reg n α → ℂ) :
    ∑ z : {z : Reg n α // getP k z = 0}, vecNormSq (fun y => Ψ (setP k z.val y)) =
      vecNormSq Ψ := by
  let e : {z : Reg n α // getP k z = 0} × (α → F2) ≃ Reg n α :=
    { toFun := fun p => setP k p.1.val p.2
      invFun := fun X => (⟨setP k X 0, getP_setP X 0⟩, getP k X)
      left_inv := fun p => Prod.ext (Subtype.ext
          (show setP k (setP k p.1.val p.2) 0 = p.1.val by
            rw [setP_setP_self]
            exact (congrArg (setP k p.1.val) p.1.property.symm).trans (setP_getP k _)))
        (getP_setP _ _)
      right_inv := fun X => by simp only [setP_setP_self, setP_getP] }
  simp only [vecNormSq]
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Cutting a register vector at the patch `k` commutes with an operator on that patch. -/
theorem cut_onPatch (k : Fin n) (B : Matrix (α → F2) (α → F2) ℂ) (Ψ : Reg n α → ℂ)
    (z : Reg n α) :
    (fun y => (onPatch k B *ᵥ Ψ) (setP k z y)) = B *ᵥ fun y => Ψ (setP k z y) := by
  funext y
  rw [onPatch_mulVec, getP_setP]
  simp only [setP_setP_self, Matrix.mulVec, dotProduct]

/-- The squared norm of a product state of the register is the product of the squared norms of
its factors. -/
theorem vecNormSq_prod (f : Fin n → (α → F2) → ℂ) :
    vecNormSq (fun X : Reg n α => ∏ l, f l (getP l X)) = ∏ l, vecNormSq (f l) := by
  apply Complex.ofReal_injective
  rw [vecNormSq_eq_dotProduct, PatchRegister.star_prod_dotProduct_prod, Complex.ofReal_prod]
  exact prod_congr rfl fun l _ => (vecNormSq_eq_dotProduct _).symm

/-- A product of code states of the patches is a code state of the register. -/
theorem prod_mem_regCode {S1 : StabCode α} (f : Fin n → (α → F2) → ℂ)
    (hf : ∀ l, f l ∈ S1.codeSpace) :
    (fun X : Reg n α => ∏ l, f l (getP l X)) ∈ regCode n S1 :=
  fun k g hg => PatchRegister.onPatch_mulVec_prod k _ (StabCode.mem_codeSpace.mp (hf k) g hg)

end Cut

section Encoded

variable {m : ℕ}

/-- The values of an encoded state of a patch. -/
theorem patchState_apply (v : F2 → ℂ) (y : SurfaceQubit m → F2) :
    patchState m v y = ∑ a, v a * (surfaceLogicalBlock m).ket a y := by
  simp [patchState, Finset.sum_apply]

/-- Encoded states of a patch depend linearly on the logical state. -/
theorem patchState_smul (c : ℂ) (v : F2 → ℂ) : patchState m (c • v) = c • patchState m v := by
  simp only [patchState, Finset.smul_sum, smul_smul, Pi.smul_apply, smul_eq_mul]

/-- The coefficients of an encoded state are its inner products with the encoded basis. -/
theorem star_ket_dotProduct_patchState (v : F2 → ℂ) (a : F2) :
    star ((surfaceLogicalBlock m).ket a) ⬝ᵥ patchState m v = v a := by
  simp [patchState, dotProduct_sum, LogicalBlock.star_ket_dotProduct]

/-- Encoded states of a patch determine the logical state. -/
theorem patchState_injective : Function.Injective (patchState m) := fun v v' h =>
  funext fun a => by rw [← star_ket_dotProduct_patchState v a, h, star_ket_dotProduct_patchState]

/-- **A code state of a patch is an encoded state.** -/
theorem eq_patchState {χ : (SurfaceQubit m → F2) → ℂ}
    (hχ : χ ∈ (surfaceCode m).toStabCode.codeSpace) :
    χ = patchState m (fun a => SurfaceUniversal.nX m * χ (a • surfaceXLog m)) := by
  funext v
  rw [apply_eq_sum_ket hχ v, patchState_apply, Finset.mul_sum]
  exact sum_congr rfl fun a _ => by ring

variable {κ : Type} [Fintype κ] [DecidableEq κ]

/-- The values of the encoding of the logical register. -/
theorem regEnc_apply (Φ : (κ → F2) → ℂ) (X : SurfReg (nPatch κ) m) :
    regEnc m Φ X = ∑ u, Φ u * regBasis m u X := by
  rw [MergeRecords.regEnc_eq_sum, Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]

omit [DecidableEq κ] in
/-- The states of the patches in the encoding of a basis state are unit vectors. -/
theorem vecNormSq_patchKet (u : κ → F2) (k : Fin (nPatch κ)) :
    vecNormSq (patchKet m u k) = 1 := by
  apply Complex.ofReal_injective
  rw [vecNormSq_eq_dotProduct, star_patchKet_dotProduct_self, Complex.ofReal_one]

/-- Changing the bit of the logical qubit `x` does not change the states of the other
patches. -/
theorem patchKet_update_of_ne (u : κ → F2) (x : κ) (a : F2) {k : Fin (nPatch κ)}
    (hk : k ≠ dataPatch x) : patchKet m (Function.update u x a) k = patchKet m u k := by
  induction k using Fin.addCases with
  | left q =>
    have hq : (Fintype.equivFin κ).symm q ≠ x := fun e => hk (by simp [dataPatch, ← e])
    simp [patchKet, Function.update_of_ne hq]
  | right s => simp [patchKet]

omit [DecidableEq κ] in
/-- The state of a patch in the encoding of a basis state that vanishes on the logical qubits of
that patch is the state of the patch in the encoding of `0`. -/
theorem patchKet_eq_zero_of (u : κ → F2) {k : Fin (nPatch κ)}
    (hk : ∀ x, dataPatch x = k → u x = 0) : patchKet m u k = patchKet m 0 k := by
  induction k using Fin.addCases with
  | left q =>
    simp [patchKet, hk ((Fintype.equivFin κ).symm q) (by simp [dataPatch])]
  | right s => simp [patchKet]

/-- Updating the state of the patch of `x` to `|u x + a⟩` gives the encoding of
`u + a e_x`. -/
theorem update_patchKet_add (u : κ → F2) (x : κ) (a : F2) :
    Function.update (patchKet m u) (dataPatch x) ((surfaceLogicalBlock m).ket (u x + a)) =
      patchKet m (u + Pi.single x a) := by
  funext l
  by_cases hl : l = dataPatch x
  · subst hl
    rw [Function.update_self, MergeRecords.patchKet_dataPatch, Pi.add_apply, Pi.single_eq_same]
  · rw [Function.update_of_ne hl]
    induction l using Fin.addCases with
    | left q =>
      have hq : (Fintype.equivFin κ).symm q ≠ x := fun e => hl (by simp [dataPatch, ← e])
      simp [patchKet, Pi.single_eq_of_ne hq]
    | right s => simp [patchKet]

omit [DecidableEq κ] in
/-- The encoding of a basis state, evaluated on a register word whose patch `k` is `y`. -/
theorem regBasis_setP (u : κ → F2) (k : Fin (nPatch κ)) (z : SurfReg (nPatch κ) m)
    (y : SurfaceQubit m → F2) :
    regBasis m u (setP k z y) = patchKet m u k y * ∏ l ∈ {k}ᶜ, patchKet m u l (getP l z) := by
  simp only [regBasis]
  rw [Fintype.prod_eq_mul_prod_compl k, getP_setP]
  exact congrArg _ (prod_congr rfl fun l hl => by rw [getP_setP_ne (by simpa using hl)])

/-- **The cut of the encoding of a product state.** If the logical state is `v` on `o` times a
state of the other qubits, its encoding, cut at the patch of `o`, is a multiple of the encoded
`v`. -/
theorem exists_cut_regEnc_eq_smul {o : κ} {v : F2 → ℂ} {Φ : (κ → F2) → ℂ}
    (hΦ : IsProductAt o v Φ) (z : SurfReg (nPatch κ) m) :
    ∃ c : ℂ, (fun y => regEnc m Φ (setP (dataPatch o) z y)) = c • patchState m v := by
  obtain ⟨w, hw⟩ := hΦ
  have hD : ∀ (u : κ → F2) a,
      ∏ l ∈ {dataPatch o}ᶜ, patchKet m (Function.update u o a) l (getP l z) =
        ∏ l ∈ {dataPatch o}ᶜ, patchKet m u l (getP l z) := fun u a =>
    prod_congr rfl fun l hl => by rw [patchKet_update_of_ne u o a (by simpa using hl)]
  let e : (κ → F2) ≃ F2 × {u : κ → F2 // u o = 0} :=
    { toFun := fun u => (u o, ⟨Function.update u o 0, by simp⟩)
      invFun := fun p => Function.update p.2.val o p.1
      left_inv := fun u => by simp
      right_inv := fun p => by
        obtain ⟨a, u, hu⟩ := p
        simp [Function.update_eq_self_iff, hu] }
  refine ⟨∑ u : {u : κ → F2 // u o = 0},
    w u.val * ∏ l ∈ {dataPatch o}ᶜ, patchKet m u.val l (getP l z), funext fun y => ?_⟩
  rw [regEnc_apply, Pi.smul_apply, smul_eq_mul, patchState_apply, Finset.sum_mul_sum,
    Finset.sum_comm, ← e.symm.sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => sum_congr rfl fun u _ => ?_
  have hu : Function.update (Function.update u.val o a) o 0 = u.val := by
    rw [Function.update_idem, Function.update_eq_self_iff]
    exact u.property.symm
  simp only [e, Equiv.coe_fn_symm_mk, regBasis_setP, MergeRecords.patchKet_dataPatch, hw,
    Function.update_self, hu, hD]
  ring

end Encoded

section Logical

variable {A : Type} [Fintype A] [DecidableEq A]

/-- The action of `pauliAt o a b`: the state read at `u + a e_o`, with the sign of `Z^b`. -/
theorem pauliAt_mulVec_pow (o : A) (a b : F2) (Φ : (A → F2) → ℂ) (u : A → F2) :
    (pauliAt o a b *ᵥ Φ) u =
      (-1 : ℂ) ^ (b.val * ((u + Pi.single o a : A → F2) o).val) * Φ (u + Pi.single o a) := by
  simp only [mulVec, dotProduct, pauliAt, of_apply, ite_mul, zero_mul]
  rw [Finset.sum_eq_single (u + Pi.single o a)]
  · simp [add_assoc, F2.vec_add_self]
  · intro u' _ hu'
    simp only [ite_eq_right_iff]
    intro h
    exact absurd (by rw [h, add_assoc, F2.vec_add_self, add_zero]) hu'
  · simp

/-- Summing over the words that vanish off the image of an embedding is summing over the words
of its domain. -/
theorem sum_filter_vanish_eq {J : Type} [Fintype J] [DecidableEq J] {M : Type*}
    [AddCommMonoid M] (inp : J ↪ A) (G : (J → F2) → M) :
    ∑ u : A → F2 with ∀ a, (∀ j, inp j ≠ a) → u a = 0, G (fun j => u (inp j)) =
      ∑ f, G f := by
  refine Finset.sum_nbij' (fun u j => u (inp j)) (fun f => Function.extend inp f 0)
    (fun _ _ => mem_univ _) (fun f _ => ?_) (fun u hu => ?_) (fun f _ => ?_) fun _ _ => rfl
  · simp only [mem_filter, mem_univ, true_and]
    intro a ha
    rw [Function.extend_apply' _ _ _ fun ⟨j, hj⟩ => ha j hj]
    rfl
  · funext a
    by_cases ha : ∃ j, inp j = a
    · obtain ⟨j, rfl⟩ := ha
      exact inp.injective.extend_apply _ _ j
    · rw [Function.extend_apply' _ _ _ ha]
      exact ((mem_filter.mp hu).2 a fun j hj => ha ⟨j, hj⟩).symm
  · funext j
    exact inp.injective.extend_apply _ _ j

end Logical

open Classical in
/-- **A logical distillation round** with inputs `J` of targets `vin` and output target `vout`:
a program of Clifford instructions, its input and output qubits, an acceptance rule and the
Pauli frame of the output, with the two properties of Protocol 13.2: an accepting run with at
most two bad inputs delivers the target, and a run with good inputs never rejects. -/
structure LogicalRound (J : Type) [Fintype J] (vin : J → F2 → ℂ) (vout : F2 → ℂ) where
  /-- The logical qubits of the round. -/
  A : Type
  /-- The logical qubits are finitely many. -/
  [fintypeA : Fintype A]
  /-- Equality of logical qubits is decidable. -/
  [decEqA : DecidableEq A]
  /-- The program. -/
  prog : List (GInstr A)
  /-- The program uses Clifford instructions only. -/
  cliff : ∀ t : Fin prog.length, (prog.get t).instr.IsCliff
  /-- The input qubits. -/
  inp : J ↪ A
  /-- The output qubit. -/
  out : A
  /-- The output qubit is not an input qubit. -/
  out_ne : ∀ j, inp j ≠ out
  /-- The acceptance rule. -/
  accept : (Fin prog.length → F2) → Bool
  /-- The Pauli frame `X^a Z^b` of the output. -/
  frame : (Fin prog.length → F2) → F2 × F2
  /-- An accepting run with at most two bad inputs delivers the target on the output. -/
  good : ∀ (l : Fin prog.length → F2) (w : J → F2 → ℂ), accept l = true →
    #{j | ¬ ∃ c : ℂ, w j = c • vin j} ≤ 2 →
    IsProductAt out vout
      (pauliAt out (frame l).1 (frame l).2 *ᵥ (progProd prog l *ᵥ inState inp w))
  /-- A run with inputs that are all multiples of their targets does not reject. -/
  reject : ∀ (l : Fin prog.length → F2) (w : J → F2 → ℂ), accept l = false →
    (∀ j, ∃ c : ℂ, w j = c • vin j) → progProd prog l *ᵥ inState inp w = 0

attribute [instance] LogicalRound.fintypeA LogicalRound.decEqA

namespace LogicalRound

variable {J : Type} [Fintype J] {vin : J → F2 → ℂ} {vout : F2 → ℂ}
  {m : ℕ} {p β : ℝ} (L : LogicalRound J vin vout)
  (G : ∀ t : Fin L.prog.length, Gadget (regEnc m) (L.prog.get t).instr.kraus p β)

/-- The physical state of a patch before the round: the input `χ j` on the patch of `inp j`, the
encoded `|0̄⟩` (and the spare states) on the other patches. -/
noncomputable def initPatch (χ : J → (SurfaceQubit m → F2) → ℂ) (k : Fin (nPatch L.A)) :
    (SurfaceQubit m → F2) → ℂ :=
  open Classical in
  if h : ∃ j, dataPatch (L.inp j) = k then χ h.choose else patchKet m 0 k

/-- The physical state of the register before the round. -/
noncomputable def initPhys (χ : J → (SurfaceQubit m → F2) → ℂ) : SurfReg (nPatch L.A) m → ℂ :=
  fun X => ∏ k, L.initPatch χ k (getP k X)

/-- The records of the physical round: a coordinate of every step (a record of some gadget or
the mark of a skipped step) and the readout word of the other patches. -/
noncomputable abbrev PhysRec : Type :=
  (Fin L.prog.length → Option (Σ t : Fin L.prog.length, (G t).Rec)) ×
    {z : SurfReg (nPatch L.A) m // getP (dataPatch L.out) z = 0}

/-- The coordinates of the run for the faulty locations `F` and a record. -/
def coords (F : Finset (RunLoc G)) (r : PhysRec L G) : Fin L.prog.length → RunCoord G :=
  fun t => (F, r.1 t)

/-- The word of recorded bits of the run. -/
noncomputable def bits (F : Finset (RunLoc G)) (r : PhysRec L G) : Fin L.prog.length → F2 :=
  fun t => Run.bit G (coords L G F r t)

/-- The logical `X̄^a Z̄^b` on one patch, applied as a Pauli operator on its qubits. -/
noncomputable def patchPauli (m : ℕ) (a b : F2) :
    Matrix (SurfaceQubit m → F2) (SurfaceQubit m → F2) ℂ :=
  Pauli.toMatrix (Pauli.ofX (a • surfaceXLog m)) *
    Pauli.toMatrix (Pauli.ofZ (b • surfaceZLogRight m))

/-- **The output of the physical round**: run the gadgets on the initial register, cut the
patch of the output qubit at the readout word of the other patches, apply the Pauli frame. -/
noncomputable def physOut (F : Finset (RunLoc G)) (r : PhysRec L G)
    (χ : J → (SurfaceQubit m → F2) → ℂ) : (SurfaceQubit m → F2) → ℂ :=
  patchPauli m (L.frame (L.bits G F r)).1 (L.frame (L.bits G F r)).2 *ᵥ fun y =>
    (runProd L.prog.length (Run.A G) (L.coords G F r) *ᵥ L.initPhys χ)
      (setP (dataPatch L.out) r.2.val y)

/-- The failure event of the physical round: some executed step fails. -/
def physFails (θ : Finset (RunLoc G) × PhysRec L G) : Prop :=
  ∃ t, ¬ Run.Good G t (L.coords G θ.1 θ.2)

/-- The coordinates of the run do not depend on the readout word. -/
theorem coords_mk (F : Finset (RunLoc G)) (x : Fin L.prog.length → Option (Σ t, (G t).Rec))
    (z : {z : SurfReg (nPatch L.A) m // getP (dataPatch L.out) z = 0}) :
    L.coords G F (x, z) = fun t => (F, x t) := rfl

/-- The patches of the input qubits. -/
noncomputable def inpPatch : J ↪ Fin (nPatch L.A) :=
  ⟨fun j => dataPatch (L.inp j), fun _ _ h =>
    L.inp.injective (by_contra fun hne => dataPatch_ne hne h)⟩

/-- The patch of the input `j` is the patch of the qubit `inp j`. -/
@[simp]
theorem inpPatch_apply (j : J) : L.inpPatch j = dataPatch (L.inp j) := rfl

/-- The initial state of the patch of the input `j` is `χ j`. -/
theorem initPatch_inpPatch (χ : J → (SurfaceQubit m → F2) → ℂ) (j : J) :
    L.initPatch χ (L.inpPatch j) = χ j := by
  unfold initPatch
  split_ifs with h
  · exact congrArg χ (L.inpPatch.injective h.choose_spec)
  · exact absurd ⟨j, rfl⟩ h

/-- The initial state of a patch of no input is the state of that patch in the encoding of
`0`. -/
theorem initPatch_of_notMem (χ : J → (SurfaceQubit m → F2) → ℂ) {k : Fin (nPatch L.A)}
    (hk : k ∉ univ.map L.inpPatch) : L.initPatch χ k = patchKet m 0 k := by
  unfold initPatch
  split_ifs with h
  · obtain ⟨j, hj⟩ := h
    exact absurd (hj ▸ mem_map_of_mem L.inpPatch (mem_univ j)) hk
  · rfl

/-- A product over the patches splits into the patches of the inputs and the others. -/
theorem prod_eq_prod_inpPatch_mul {M : Type*} [CommMonoid M] (g : Fin (nPatch L.A) → M) :
    ∏ k, g k = (∏ j, g (L.inpPatch j)) * ∏ k ∈ (univ.map L.inpPatch)ᶜ, g k := by
  rw [← prod_map univ L.inpPatch g, prod_mul_prod_compl]

/-- The initial register state has the squared norm of the inputs. -/
theorem vecNormSq_initPhys (χ : J → (SurfaceQubit m → F2) → ℂ) :
    vecNormSq (L.initPhys χ) = ∏ j, vecNormSq (χ j) := by
  unfold initPhys
  rw [vecNormSq_prod, L.prod_eq_prod_inpPatch_mul]
  simp only [initPatch_inpPatch]
  rw [prod_eq_one (s := (univ.map L.inpPatch)ᶜ) fun k hk => by
    rw [L.initPatch_of_notMem χ (mem_compl.mp hk), vecNormSq_patchKet], mul_one]

/-- For code states as inputs, the initial register state is a code state. -/
theorem initPhys_mem (χ : J → (SurfaceQubit m → F2) → ℂ)
    (hχ : ∀ j, χ j ∈ (surfaceCode m).toStabCode.codeSpace) :
    L.initPhys χ ∈ surfRegCode (nPatch L.A) m :=
  prod_mem_regCode _ fun k => by
    unfold initPatch
    split_ifs
    exacts [hχ _, patchKet_mem m 0 k]

/-- **The initial register state of encoded inputs** is the encoding of the input state of the
round. -/
theorem initPhys_patchState (w : J → F2 → ℂ) :
    L.initPhys (fun j => patchState m (w j)) = regEnc m (inState L.inp w) := by
  classical
  funext X
  have hC : ∀ u : L.A → F2, (∀ a, (∀ j, L.inp j ≠ a) → u a = 0) →
      regBasis m u X =
        (∏ j, (surfaceLogicalBlock m).ket (u (L.inp j)) (getP (L.inpPatch j) X)) *
          ∏ k ∈ (univ.map L.inpPatch)ᶜ, patchKet m 0 k (getP k X) := by
    intro u hu
    simp only [regBasis]
    rw [L.prod_eq_prod_inpPatch_mul]
    congr 1
    · exact prod_congr rfl fun j _ => by rw [inpPatch_apply, MergeRecords.patchKet_dataPatch]
    · refine prod_congr rfl fun k hk => ?_
      rw [patchKet_eq_zero_of u fun x hx => hu x fun j hj => ?_]
      exact (mem_compl.mp hk) (hx ▸ hj ▸ mem_map_of_mem L.inpPatch (mem_univ j))
  rw [regEnc_apply]
  simp only [inState, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [← sum_filter, sum_congr rfl fun u hu => by
    rw [hC u (mem_filter.mp hu).2, ← mul_assoc, ← prod_mul_distrib], ← sum_mul,
    sum_filter_vanish_eq L.inp
      (fun f => ∏ j, w j (f j) * (surfaceLogicalBlock m).ket (f j) (getP (L.inpPatch j) X)),
    ← Fintype.prod_sum fun j a => w j a * (surfaceLogicalBlock m).ket a (getP (L.inpPatch j) X)]
  simp only [initPhys]
  rw [L.prod_eq_prod_inpPatch_mul]
  simp only [initPatch_inpPatch, patchState_apply]
  congr 1
  exact prod_congr rfl fun k hk => by rw [L.initPatch_of_notMem _ (mem_compl.mp hk)]

/-- A step of the run preserves the code space of the register when the gadgets do. -/
theorem runA_mulVec_mem
    (hG : ∀ t F r (Ψ : SurfReg (nPatch L.A) m → ℂ), Ψ ∈ surfRegCode (nPatch L.A) m →
      (G t).op F r *ᵥ Ψ ∈ surfRegCode (nPatch L.A) m)
    (t : Fin L.prog.length) (ω : Fin L.prog.length → RunCoord G)
    {Ψ : SurfReg (nPatch L.A) m → ℂ} (hΨ : Ψ ∈ surfRegCode (nPatch L.A) m) :
    Run.A G t ω *ᵥ Ψ ∈ surfRegCode (nPatch L.A) m := by
  unfold Run.A
  cases (ω t).2 with
  | none =>
    simp only [Option.elim]
    split_ifs
    · rw [zero_mulVec]
      exact Submodule.zero_mem _
    · rwa [one_mulVec]
  | some x =>
    simp only [Option.elim]
    split_ifs
    · exact hG _ _ _ _ hΨ
    · rw [zero_mulVec]
      exact Submodule.zero_mem _

/-- The run preserves the code space of the register when the gadgets do. -/
theorem runProd_mulVec_mem
    (hG : ∀ t F r (Ψ : SurfReg (nPatch L.A) m → ℂ), Ψ ∈ surfRegCode (nPatch L.A) m →
      (G t).op F r *ᵥ Ψ ∈ surfRegCode (nPatch L.A) m)
    (ω : Fin L.prog.length → RunCoord G) {Ψ : SurfReg (nPatch L.A) m → ℂ}
    (hΨ : Ψ ∈ surfRegCode (nPatch L.A) m) :
    runProd L.prog.length (Run.A G) ω *ᵥ Ψ ∈ surfRegCode (nPatch L.A) m :=
  list_prod_mulVec_mem _ _ (fun M hM => by
    obtain ⟨t, rfl⟩ := List.mem_ofFn.mp (List.mem_reverse.mp hM)
    exact fun ψ hψ => L.runA_mulVec_mem G hG t ω hψ) Ψ hΨ

/-- Summed over the records of the steps, the run preserves the squared norm. -/
theorem sum_vecNormSq_runProd (F : Finset (RunLoc G)) (ψ : SurfReg (nPatch L.A) m → ℂ) :
    ∑ x : Fin L.prog.length → Option (Σ t, (G t).Rec),
      vecNormSq (runProd L.prog.length (Run.A G) (fun t => (F, x t)) *ᵥ ψ) = vecNormSq ψ := by
  classical
  rw [← sum_vecNormSq_runProd_eq L.prog.length (Run.A G) Prod.fst (Run.A_causal G)
    (fun t ω f ψ => by convert Run.A_complete G t ω f ψ) (fun _ => F) ψ]
  refine sum_nbij' (fun x t => (F, x t)) (fun ω t => (ω t).2) (fun _ _ => by simp)
    (fun _ _ => mem_univ _) (fun _ _ => rfl) (fun ω hω => funext fun t => ?_) fun _ _ => rfl
  exact Prod.ext ((mem_filter.mp hω).2 t).symm rfl

/-- **The run on encoded states**: if no step fails, the run acts on an encoded state as the
product of the scalars of the steps times the encoded program for the recorded bits. -/
theorem runProd_coords_regEnc {F : Finset (RunLoc G)} {r : PhysRec L G}
    (h : ¬ L.physFails G (F, r)) (φ : (L.A → F2) → ℂ) :
    runProd L.prog.length (Run.A G) (L.coords G F r) *ᵥ regEnc m φ =
      (∏ t, Run.c G t (L.coords G F r)) • regEnc m (progProd L.prog (L.bits G F r) *ᵥ φ) :=
  ofFn_reverse_prod_mulVec_enc (regEnc m) _ _ _ _
    (fun t φ => Run.A_law G t _ (by_contra fun ht => h ⟨t, ht⟩) φ) φ

/-- The logical Pauli operators of a patch preserve its code space. -/
theorem patchPauli_mulVec_mem (a b : F2) {ψ : (SurfaceQubit m → F2) → ℂ}
    (hψ : ψ ∈ (surfaceCode m).toStabCode.codeSpace) :
    patchPauli m a b *ᵥ ψ ∈ (surfaceCode m).toStabCode.codeSpace := by
  rw [patchPauli, ← mulVec_mulVec]
  refine StabCode.toMatrix_mulVec_mem_codeSpace ?_ (StabCode.toMatrix_mulVec_mem_codeSpace ?_ hψ)
  · rw [CSSCode.ofX_mem_normalizer_toStabCode_iff]
    exact Submodule.smul_mem _ _ (surfaceXLog_mem_dual_C_Z m)
  · rw [CSSCode.ofZ_mem_normalizer_toStabCode_iff]
    exact Submodule.smul_mem _ _ (surfaceZLogRight_mem_dual_C_X m)

/-- The logical Pauli operators of a patch preserve squared norms. -/
theorem vecNormSq_patchPauli_mulVec (a b : F2) (ψ : (SurfaceQubit m → F2) → ℂ) :
    vecNormSq (patchPauli m a b *ᵥ ψ) = vecNormSq ψ :=
  vecNormSq_mulVec_of_mem_unitaryGroup
    (mul_mem (Pauli.toMatrix_mem_unitaryGroup _) (Pauli.toMatrix_mem_unitaryGroup _)) ψ

/-- The action of `X̄^a Z̄^b` on the encoded basis states of a patch. -/
theorem patchPauli_mulVec_ket (a b c : F2) :
    patchPauli m a b *ᵥ (surfaceLogicalBlock m).ket c =
      (-1 : ℂ) ^ (b.val * c.val) • (surfaceLogicalBlock m).ket (c + a) := by
  have hX : Pauli.ofX (a • surfaceXLog m) = (surfaceLogicalBlock m).logX ^ a.val := by
    rcases F2.eq_zero_or_eq_one a with rfl | rfl
    · simp
    · rw [one_smul]
      exact (pow_one _).symm
  have hZ : Pauli.ofZ (b • surfaceZLogRight m) = (surfaceLogicalBlock m).logZ ^ b.val := by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl
    · simp
    · rw [one_smul]
      exact (pow_one _).symm
  have hv : (b * c).val = b.val * c.val := by
    rcases F2.eq_zero_or_eq_one b with rfl | rfl <;>
      rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> rfl
  rw [patchPauli, ← mulVec_mulVec, hZ, LogicalBlock.logZ_pow_mulVec_ket, mulVec_smul, hX,
    LogicalBlock.logX_pow_mulVec_ket, hv]

/-- The logical Pauli operator `X̄^a Z̄^b` on the patch of `o` maps the encoded basis state `u` to
`(-1)^{b u_o}` times the encoded basis state `u + a e_o`. -/
theorem onPatch_patchPauli_regBasis {κ : Type} [Fintype κ] [DecidableEq κ] (o : κ) (a b : F2)
    (u : κ → F2) :
    onPatch (dataPatch o) (patchPauli m a b) *ᵥ regBasis m u =
      (-1 : ℂ) ^ (b.val * (u o).val) • regBasis m (u + Pi.single o a) := by
  have h1 : patchPauli m a b *ᵥ patchKet m u (dataPatch o) =
      (-1 : ℂ) ^ (b.val * (u o).val) • (surfaceLogicalBlock m).ket (u o + a) := by
    rw [MergeRecords.patchKet_dataPatch, patchPauli_mulVec_ket]
  have h2 : ∀ u' : κ → F2, regBasis m u' = fun X => ∏ l, patchKet m u' l (getP l X) :=
    fun _ => rfl
  rw [h2, h2, MergeRecords.onPatch_mulVec_prod, h1, ← update_patchKet_add]
  funext X
  rw [Pi.smul_apply, smul_eq_mul, Fintype.prod_eq_mul_prod_compl (dataPatch o),
    Fintype.prod_eq_mul_prod_compl (dataPatch o), Function.update_self, Function.update_self,
    Pi.smul_apply, smul_eq_mul, mul_assoc]
  congr 2
  exact prod_congr rfl fun l hl => by
    rw [Function.update_of_ne (by simpa using hl), Function.update_of_ne (by simpa using hl)]

/-- The logical Pauli operator `X̄^a Z̄^b` on the patch of `o` acts on encoded states as
`pauliAt o a b`. -/
theorem onPatch_patchPauli_regEnc {κ : Type} [Fintype κ] [DecidableEq κ] (o : κ) (a b : F2)
    (Φ : (κ → F2) → ℂ) :
    onPatch (dataPatch o) (patchPauli m a b) *ᵥ regEnc m Φ = regEnc m (pauliAt o a b *ᵥ Φ) := by
  have hinv : ∀ u : κ → F2, u + Pi.single o a + Pi.single o a = u := fun u => by
    rw [add_assoc, F2.vec_add_self, add_zero]
  rw [MergeRecords.mulVec_regEnc (fun u => (-1 : ℂ) ^ (b.val * (u o).val))
    ⟨fun u => u + (Pi.single o a : κ → F2), fun u => u + (Pi.single o a : κ → F2), hinv, hinv⟩
    (onPatch_patchPauli_regBasis o a b) Φ]
  exact congrArg _ (funext fun u => (pauliAt_mulVec_pow o a b Φ u).symm)

/-- **The physical round is complete**: its outputs have the total squared norm of the
inputs. -/
theorem physOut_complete (F : Finset (RunLoc G)) (χ : J → (SurfaceQubit m → F2) → ℂ) :
    ∑ r, vecNormSq (L.physOut G F r χ) = ∏ j, vecNormSq (χ j) := by
  rw [Fintype.sum_prod_type]
  simp only [physOut, coords_mk, vecNormSq_patchPauli_mulVec, sum_vecNormSq_cut]
  rw [L.sum_vecNormSq_runProd G F, vecNormSq_initPhys]

/-- **The outputs are code states** when the gadgets preserve the code space and the inputs are
code states. -/
theorem physOut_mem
    (hG : ∀ t F r (Ψ : SurfReg (nPatch L.A) m → ℂ), Ψ ∈ surfRegCode (nPatch L.A) m →
      (G t).op F r *ᵥ Ψ ∈ surfRegCode (nPatch L.A) m)
    (F : Finset (RunLoc G)) (r : PhysRec L G) (χ : J → (SurfaceQubit m → F2) → ℂ)
    (hχ : ∀ j, χ j ∈ (surfaceCode m).toStabCode.codeSpace) :
    L.physOut G F r χ ∈ (surfaceCode m).toStabCode.codeSpace :=
  patchPauli_mulVec_mem _ _
    (patch_mem (L.runProd_mulVec_mem G hG _ (L.initPhys_mem χ hχ)) (dataPatch L.out) r.2.val)

-- The weight bound holds for every sign of `β`: the steps occupy disjoint sets of locations.
set_option linter.unusedVariables false in
/-- **The failure of the physical round is witnessed** with weight `|prog| β`. -/
theorem physFails_witnessed (hβ : 0 ≤ β) :
    Witnessed (fun θ : Finset (RunLoc G) × PhysRec L G => θ.1) (fun _ => p) Finset.univ
      (L.physFails G) (L.prog.length * β) := by
  classical
  obtain ⟨Fam, -, hw, he⟩ := Witnessed.biUnion_of_disjoint (path := Run.path G)
    (ρ := fun _ => p) (E := fun t ω => ¬ Run.Good G t ω) (b := fun _ => β) univ
    (R := fun t => univ.map ⟨Sigma.mk t, sigma_mk_injective⟩)
    (fun t _ s _ hts => disjoint_left.mpr fun l hl hl' => hts <| by
      obtain ⟨x, -, rfl⟩ := mem_map.mp hl
      obtain ⟨y, -, hy⟩ := mem_map.mp hl'
      exact (congrArg Sigma.fst hy).symm)
    fun t _ => Run.witnessed_not_good G t
  refine ⟨Fam, fun _ _ => subset_univ _, fun θ ⟨t, ht⟩ => ?_, ?_⟩
  · obtain ⟨f, hf, hfp⟩ := hw (L.coords G θ.1 θ.2) ⟨t, mem_univ _, ht⟩
    exact ⟨f, hf, hfp.trans fun l hl => (mem_filter.mp hl).2⟩
  · simpa using he

open Classical in
/-- **An accepting good run with at most two bad inputs delivers the target.** -/
theorem physOut_good (F : Finset (RunLoc G)) (r : PhysRec L G)
    (χ : J → (SurfaceQubit m → F2) → ℂ) (hf : ¬ L.physFails G (F, r))
    (ha : L.accept (L.bits G F r) = true)
    (hχ : ∀ j, χ j ∈ (surfaceCode m).toStabCode.codeSpace)
    (hbad : #{j | ¬ ∃ c : ℂ, χ j = c • patchState m (vin j)} ≤ 2) :
    ∃ c : ℂ, L.physOut G F r χ = c • patchState m vout := by
  obtain ⟨w, rfl⟩ : ∃ w : J → F2 → ℂ, χ = fun j => patchState m (w j) :=
    ⟨_, funext fun j => eq_patchState (hχ j)⟩
  have hbad' : #{j | ¬ ∃ c : ℂ, w j = c • vin j} ≤ 2 := by
    refine le_trans (card_le_card fun j hj => ?_) hbad
    simp only [mem_filter, mem_univ, true_and] at hj ⊢
    rintro ⟨c, hc⟩
    exact hj ⟨c, patchState_injective (hc.trans (patchState_smul c (vin j)).symm)⟩
  obtain ⟨c', hc'⟩ := exists_cut_regEnc_eq_smul (L.good (L.bits G F r) w ha hbad') r.2.val
  refine ⟨(∏ t, Run.c G t (L.coords G F r)) * c', ?_⟩
  rw [physOut, ← cut_onPatch, L.initPhys_patchState, L.runProd_coords_regEnc G hf, mulVec_smul,
    onPatch_patchPauli_regEnc]
  funext y
  have hy := congrFun hc' y
  simp only [Pi.smul_apply, smul_eq_mul] at hy ⊢
  rw [hy, mul_assoc]

/-- **A good run with good inputs does not reject.** -/
theorem physOut_reject (F : Finset (RunLoc G)) (r : PhysRec L G)
    (χ : J → (SurfaceQubit m → F2) → ℂ) (hf : ¬ L.physFails G (F, r))
    (ha : L.accept (L.bits G F r) = false)
    (hχ : ∀ j, ∃ c : ℂ, χ j = c • patchState m (vin j)) : L.physOut G F r χ = 0 := by
  choose c hc using hχ
  have hχ' : χ = fun j => patchState m (c j • vin j) :=
    funext fun j => by rw [hc, patchState_smul]
  rw [physOut, hχ', L.initPhys_patchState, L.runProd_coords_regEnc G hf,
    L.reject _ _ ha fun j => ⟨c j, rfl⟩, map_zero, smul_zero]
  exact mulVec_zero _

end LogicalRound

/-- **The physical round of a logical round**, run by gadgets that preserve the code space:
a `RoundMap` with weight `|prog| β`. -/
noncomputable def LogicalRound.toRoundMap {J : Type} [Fintype J]
    {vin : J → F2 → ℂ} {vout : F2 → ℂ} {m : ℕ} {p β : ℝ} (L : LogicalRound J vin vout)
    (G : ∀ t : Fin L.prog.length, Gadget (regEnc m) (L.prog.get t).instr.kraus p β)
    (hG : ∀ t F r (Ψ : SurfReg (nPatch L.A) m → ℂ), Ψ ∈ surfRegCode (nPatch L.A) m →
      (G t).op F r *ᵥ Ψ ∈ surfRegCode (nPatch L.A) m)
    (hβ : 0 ≤ β) : RoundMap m J vin vout p (L.prog.length * β) where
  Slot := RunLoc G
  Rec := L.PhysRec G
  decEqRec := Classical.decEq _
  out := L.physOut G
  accept r := L.accept fun t => Run.bit G (∅, r.1 t)
  complete F χ _ := L.physOut_complete G F χ
  mem F r χ hχ := L.physOut_mem G hG F r χ hχ
  fails := L.physFails G
  witnessed := L.physFails_witnessed G hβ
  good F r χ hf ha hχ hbad := L.physOut_good G F r χ hf ha hχ hbad
  reject F r χ hf ha hχ := L.physOut_reject G F r χ hf ha hχ

end SurfaceComputation
