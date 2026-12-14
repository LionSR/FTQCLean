/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertSteaneVerifiedPrep

/-!
# The Steane EC gadget with verified ancillas: Theorem 12.5 under the plain location count

`FTQCLean.FT.ExRec.HilbertSteaneECChannel` proves Theorem 12.5 for the Steane EC gadget written
as channel locations with the fault count `ecWeight` (a faulty preparation of an encoded ancilla
counts as seven faults). This file replaces the two ancilla preparations by the verified
preparations of `FTQCLean.FT.ExRec.HilbertSteaneVerifiedPrep` (the second followed by a
transversal Hadamard), and proves the ECRP and ECCP of the resulting `118`-location gadget under
the **plain location count**: one faulty location, of any kind, counts as one fault.

## The gadget

The qubits `ECQ2 = ECQ ⊕ (Fin 2 × ECQ)`: those of the EC gadget, and for each ancilla a copy of the
register of the verification (`ιV κ`: the kept block of the verification `κ` is the ancilla block
`κ + 1` of the EC gadget; its copies and records are fresh qubits). The locations (`ftGate`,
`ftSupp`):

* `0 … 37`: the verified preparation of `|0̄⟩` on the ancilla block `1`;
* `38 … 75`: the verified preparation of `|0̄⟩` on the ancilla block `2`;
* `76 … 82`: the transversal Hadamard on the ancilla block `2` (`hOp`), giving `|+̄⟩`
  (`ampX_zeroState`, `hadB2_prep`);
* `83 … 117`: the locations `2 … 36` of the Steane EC gadget (`ecGate`).

A realization (`FTReal`) puts at each location a family of Kraus operators acting on the qubits of
the location and their environments, ideal outside the fault path `F`.

## Main results

* `liftI`, `liftI_mul`, `liftI_piKron`, `isSupportedOn_liftI`: operators placed on a subset of the
  qubits.
* `xsl_liftI_ιV`: the slice of a verification between configurations of its copies and records,
  on the ancilla block.
* `h_stage`, `hadB2_prep`: the seven Hadamard locations with one fault; a single-qubit error on
  `|0̄⟩` after the transversal Hadamard is a single-qubit error on `|+̄⟩`.
* `fc_ec`, `fc_anc1`, `fc_anc2`: the EC locations after the prepared ancillas, with one fault in the
  EC locations, or a single-qubit error on one ancilla moved into the fault of its transversal
  `CNOT` (`restSl_mem`).
* `ftSl_mem`, `esl_ftGad_mem_steaneECOps` (**the hypothesis of `Stab.steaneEC_envExt_isECb`
  discharged under the plain count**).
* `ftGad_isECb` (**Theorem 12.5 for the Steane EC gadget with fault-tolerant ancilla preparation,
  written as channel locations, plain location count**, `t = 1`): every Kraus operator of every
  realization with block-local faults confined to `F` satisfies the decoded ECRP and ECCP of the
  Steane code, the ancillas, records, verification qubits and environments in the syndrome
  register, with `#F` faults.
* `ftGate_local`, `idealFTReal`, `idealFTReal_isECb_one`: the ideal locations act on their qubits;
  realizations exist, also with any single location in the fault path.

## Restrictions

* The encoded preparations inside the verifications are single (seven-qubit) locations; see
  `FTQCLean.FT.ExRec.HilbertSteaneVerifiedPrep`.
* The gadget is not yet inserted between the locations of a compiled circuit of a tower: the
  compilation of a channel circuit with these EC gadgets into a `HilbertMB.ChWitness` per level
  (measurement and classically controlled gadgets of the level below, the registers of a level
  compiled at the next level) remains.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1–10.3, 10.17, 10.18, Section 12.3.1 (Figures 12.8–12.9),
Theorem 12.5, Section 13.1.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

namespace SteaneCh

open PauliFrame.ECCircuit PauliFrame.TInjection Steane713 Hamming743 HilbertStrip EnvSlice

/-! ### Operators placed on a subset of the qubits -/

section LiftI

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

/-- Two configurations agreeing off the image of `ι`. -/
def OffImg (ι : α → β) (σ τ : β → F2) : Prop := ∀ b, (∀ a, ι a ≠ b) → σ b = τ b

instance (ι : α → β) (σ τ : β → F2) : Decidable (OffImg ι σ τ) := by
  unfold OffImg
  infer_instance

/-- **An operator on the qubits `α` placed on the qubits `ι α`**, the identity elsewhere. -/
def liftI (ι : α → β) (M : Matrix (α → F2) (α → F2) ℂ) : Matrix (β → F2) (β → F2) ℂ :=
  Matrix.of fun σ τ => if OffImg ι σ τ then M (σ ∘ ι) (τ ∘ ι) else 0

/-- The configuration `u` on the image of `ι`, `σ` elsewhere. -/
noncomputable def glueI (ι : α → β) (u : α → F2) (σ : β → F2) : β → F2 :=
  fun b => if h : ∃ a, ι a = b then u h.choose else σ b

omit [Fintype β] in
theorem glueI_comp {ι : α → β} (hι : Function.Injective ι) (u : α → F2) (σ : β → F2) :
    glueI ι u σ ∘ ι = u := by
  funext a
  have h : ∃ a', ι a' = ι a := ⟨a, rfl⟩
  simp only [Function.comp_apply, glueI, dite_eq_left h]
  rw [hι h.choose_spec]

omit [Fintype β] in
theorem offImg_glueI (ι : α → β) (u : α → F2) (σ : β → F2) : OffImg ι (glueI ι u σ) σ := by
  intro b hb
  simp only [glueI]
  rw [dite_eq_right (fun ⟨a, ha⟩ => hb a ha)]

omit [Fintype β] in
theorem eq_glueI {ι : α → β} {ρ σ : β → F2} (h : OffImg ι ρ σ) :
    ρ = glueI ι (ρ ∘ ι) σ := by
  funext b
  simp only [glueI]
  split_ifs with hb
  · rw [Function.comp_apply, hb.choose_spec]
  · exact h b fun a ha => hb ⟨a, ha⟩

omit [Fintype α] [Fintype β] [DecidableEq β] in
theorem offImg_symm {ι : α → β} {σ τ : β → F2} (h : OffImg ι σ τ) : OffImg ι τ σ :=
  fun b hb => (h b hb).symm

omit [Fintype α] [Fintype β] [DecidableEq β] in
theorem offImg_trans {ι : α → β} {σ ρ τ : β → F2} (h : OffImg ι σ ρ) (h' : OffImg ι ρ τ) :
    OffImg ι σ τ :=
  fun b hb => (h b hb).trans (h' b hb)

theorem sum_offImg [DecidableEq α] {ι : α → β} (hι : Function.Injective ι) (f : (β → F2) → ℂ)
    (σ : β → F2)
    (hf : ∀ ρ, f ρ ≠ 0 → OffImg ι ρ σ) : ∑ ρ, f ρ = ∑ u, f (glueI ι u σ) := by
  have hinj : Function.Injective fun u : α → F2 => glueI ι u σ := fun u u' h => by
    rw [← glueI_comp hι u σ, ← glueI_comp hι u' σ]
    exact congrArg (· ∘ ι) h
  rw [← Finset.sum_image (s := univ) (g := fun u => glueI ι u σ) (f := f)
    (fun u _ u' _ h => hinj h)]
  refine (Finset.sum_subset (Finset.subset_univ _) fun ρ _ hρ => ?_).symm
  by_contra h
  exact hρ (Finset.mem_image.2 ⟨ρ ∘ ι, mem_univ _, (eq_glueI (hf ρ h)).symm⟩)

theorem liftI_mul [DecidableEq α] {ι : α → β} (hι : Function.Injective ι)
    (M N : Matrix (α → F2) (α → F2) ℂ) :
    liftI ι (M * N) = liftI ι M * liftI ι N := by
  ext σ τ
  rw [Matrix.mul_apply]
  simp only [liftI, Matrix.of_apply]
  by_cases h : OffImg ι σ τ
  · rw [ite_eq_left h, Matrix.mul_apply, sum_offImg hι _ σ (fun ρ hρ => by
      by_contra h'
      exact hρ (by rw [ite_eq_right (fun h'' => h' (offImg_symm h'')), zero_mul]))]
    refine Finset.sum_congr rfl fun u _ => ?_
    have h1 : OffImg ι σ (glueI ι u σ) := offImg_symm (offImg_glueI ι u σ)
    have h2 : OffImg ι (glueI ι u σ) τ := offImg_trans (offImg_glueI ι u σ) h
    rw [ite_eq_left h1, ite_eq_left h2, glueI_comp hι]
  · rw [ite_eq_right h]
    refine (Finset.sum_eq_zero fun ρ _ => ?_).symm
    by_cases h1 : OffImg ι σ ρ
    · rw [ite_eq_right (fun h2 => h (offImg_trans h1 h2)), mul_zero]
    · rw [ite_eq_right h1, zero_mul]

theorem liftI_one (ι : α → β) :
    liftI ι (1 : Matrix (α → F2) (α → F2) ℂ) = 1 := by
  ext σ τ
  simp only [liftI, Matrix.of_apply, Matrix.one_apply]
  by_cases h : σ = τ
  · subst h
    have h1 : OffImg ι σ σ := fun _ _ => rfl
    simp [h1]
  · rw [ite_eq_right h]
    by_cases h' : OffImg ι σ τ
    · rw [ite_eq_left h', ite_eq_right]
      intro he
      apply h
      funext b
      by_cases hb : ∃ a, ι a = b
      · obtain ⟨a, rfl⟩ := hb
        exact congrFun he a
      · exact h' b fun a ha => hb ⟨a, ha⟩
    · rw [ite_eq_right h']

theorem liftI_add (ι : α → β) (M N : Matrix (α → F2) (α → F2) ℂ) :
    liftI ι (M + N) = liftI ι M + liftI ι N := by
  ext σ τ
  simp only [liftI, Matrix.of_apply, Matrix.add_apply]
  split_ifs <;> simp

theorem liftI_smul (ι : α → β) (c : ℂ) (M : Matrix (α → F2) (α → F2) ℂ) :
    liftI ι (c • M) = c • liftI ι M := by
  ext σ τ
  simp only [liftI, Matrix.of_apply, Matrix.smul_apply]
  split_ifs <;> simp

theorem liftI_sum {ι' : Type} (ι : α → β) (s : Finset ι')
    (M : ι' → Matrix (α → F2) (α → F2) ℂ) :
    liftI ι (∑ i ∈ s, M i) = ∑ i ∈ s, liftI ι (M i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext σ τ
    simp [liftI]
  | insert i s hi ih => rw [Finset.sum_insert hi, Finset.sum_insert hi, liftI_add, ih]

omit [Fintype β] in
theorem dite_choose {X : Type} {ι : α → β} (hι : Function.Injective ι) (g : α → X) (d : X)
    (a : α) : (if h : ∃ a', ι a' = ι a then g h.choose else d) = g a := by
  rw [dite_eq_left ⟨a, rfl⟩]
  congr 1
  exact hι (Exists.choose_spec (p := fun a' => ι a' = ι a) ⟨a, rfl⟩)

/-- **Product operators placed on the image.** -/
theorem liftI_piKron {ι : α → β} (hι : Function.Injective ι)
    (K : α → Matrix F2 F2 ℂ) :
    liftI ι (piKronecker K) = piKronecker fun b => if h : ∃ a, ι a = b then K h.choose else 1 := by
  ext σ τ
  simp only [liftI, Matrix.of_apply, piKronecker_apply]
  rw [← Finset.prod_compl_mul_prod (s := univ.image ι)]
  have himg : ∏ b ∈ univ.image ι, (if h : ∃ a, ι a = b then K h.choose else 1) (σ b) (τ b) =
      ∏ a, K a (σ (ι a)) (τ (ι a)) := by
    rw [Finset.prod_image (fun a _ a' _ h => hι h)]
    refine Finset.prod_congr rfl fun a _ => ?_
    rw [dite_choose hι K 1 a]
  have hoff : ∏ b ∈ (univ.image ι)ᶜ, (if h : ∃ a, ι a = b then K h.choose else 1) (σ b) (τ b) =
      if OffImg ι σ τ then 1 else 0 := by
    rw [Finset.prod_congr rfl (g := fun b => if σ b = τ b then (1 : ℂ) else 0) (fun b hb => by
      have hb' : ¬∃ a, ι a = b := fun ⟨a, ha⟩ => by
        simp only [Finset.mem_compl, Finset.mem_image, Finset.mem_univ, true_and] at hb
        exact hb ⟨a, ha⟩
      rw [dite_eq_right hb', Matrix.one_apply]), Finset.prod_boole]
    congr 1
    apply propext
    constructor
    · intro h b hb
      exact h b (by simpa using hb)
    · intro h b hb
      exact h b (by simpa using hb)
  rw [himg, hoff]
  split_ifs <;> simp

theorem liftI_piKron_ite [DecidableEq α] {ι : α → β} (hι : Function.Injective ι) (S : Finset α)
    (B : β → Matrix F2 F2 ℂ) :
    (piKronecker fun b => if b ∈ S.map ⟨ι, hι⟩ then B b else 1) =
      liftI ι (piKronecker fun a => if a ∈ S then B (ι a) else 1) := by
  rw [liftI_piKron hι]
  congr 1
  funext b
  by_cases h : ∃ a, ι a = b
  · obtain ⟨a, rfl⟩ := h
    rw [dite_choose hι (fun a => if a ∈ S then B (ι a) else 1)]
    have hm : ι a ∈ S.map ⟨ι, hι⟩ ↔ a ∈ S := Finset.mem_map' ⟨ι, hι⟩
    by_cases hS : a ∈ S
    · rw [ite_eq_left hS, ite_eq_left (hm.2 hS)]
    · rw [ite_eq_right hS, ite_eq_right (fun h => hS (hm.1 h))]
  · rw [dite_eq_right h, ite_eq_right]
    intro hm
    obtain ⟨a, -, hab⟩ := Finset.mem_map.1 hm
    exact h ⟨a, hab⟩

theorem isSupportedOn_liftI {ι : α → β} (hι : Function.Injective ι)
    {M : Matrix (α → F2) (α → F2) ℂ}
    {S : Finset α} (hM : ManyBody.IsSupportedOn M S) : ManyBody.IsSupportedOn (liftI ι M) (S.map ⟨ι,
        hι⟩) := by
  classical
  have h := mem_span_piKron_of_isSupportedOn hM
  have h2 : liftI ι M ∈ Submodule.span ℂ (Set.range fun B : β → Matrix F2 F2 ℂ =>
      piKronecker fun b => if b ∈ S.map ⟨ι, hι⟩ then B b else 1) := by
    refine mem_of_span_of_linear (liftI ι) (liftI_add ι) (liftI_smul ι) h ?_
    rintro _ ⟨B, rfl⟩
    refine Submodule.subset_span ⟨fun b => if h : ∃ a, ι a = b then B h.choose else 1, ?_⟩
    dsimp only
    rw [liftI_piKron_ite hι]
    congr 2
    funext a
    rw [dite_choose hι B 1 a]
  rw [HilbertMB.SteaneCh.span_range_piKronecker_ite] at h2
  exact h2

end LiftI

/-! ### The register of the gadget -/

/-- The qubits of the copies and records of the two verifications: `(κ, q)` is the qubit `q` of the
register of the verification of the ancilla `κ + 1` (its block `0` is not used: the kept block of
the verification is the ancilla block `κ + 1` of the EC gadget). -/
abbrev XQ : Type := Fin 2 × ECQ

/-- The qubits of the level below making up one block with its EC gadget and the verifications of
its ancillas. -/
abbrev ECQ2 : Type := ECQ ⊕ XQ

instance : DecidableEq ECQ2 := instDecidableEqSum

instance : Fintype ECQ2 := instFintypeSum _ _

/-- The register of the gadget. -/
abbrev Reg2 : Type := ECQ2 → F2

/-- **The qubits of the verification `κ`** in the register of the gadget: its kept block is the
ancilla block `κ + 1` of the EC gadget. -/
def ιV (κ : Fin 2) : ECQ → ECQ2
  | Sum.inl q => if q.1 = 0 then Sum.inl (Sum.inl (κ.succ, q.2)) else Sum.inr (κ, Sum.inl q)
  | Sum.inr q => Sum.inr (κ, Sum.inr q)

theorem ιV_inl_zero (κ : Fin 2) (i : Fin 7) :
    ιV κ (Sum.inl (0, i)) = Sum.inl (Sum.inl (κ.succ, i)) := rfl

theorem ιV_inl_ne (κ : Fin 2) {c : Fin 3} (hc : c ≠ 0) (i : Fin 7) :
    ιV κ (Sum.inl (c, i)) = Sum.inr (κ, Sum.inl (c, i)) := by
  simp [ιV, hc]

theorem ιV_inr (κ : Fin 2) (q : RIdx) : ιV κ (Sum.inr q) = Sum.inr (κ, Sum.inr q) := rfl

theorem ιV_injective (κ : Fin 2) : Function.Injective (ιV κ) := by
  rintro (⟨c, i⟩ | q) (⟨c', i'⟩ | q') h
  · by_cases hc : c = 0 <;> by_cases hc' : c' = 0
    · subst hc hc'
      rw [ιV_inl_zero, ιV_inl_zero] at h
      simp only [Sum.inl.injEq, Prod.mk.injEq, true_and] at h
      rw [h]
    · subst hc
      rw [ιV_inl_zero, ιV_inl_ne κ hc'] at h
      simp at h
    · subst hc'
      rw [ιV_inl_zero, ιV_inl_ne κ hc] at h
      simp at h
    · rw [ιV_inl_ne κ hc, ιV_inl_ne κ hc'] at h
      simp only [Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq, true_and] at h
      rw [h.1, h.2]
  · by_cases hc : c = 0
    · subst hc
      rw [ιV_inl_zero, ιV_inr] at h
      simp at h
    · rw [ιV_inl_ne κ hc, ιV_inr] at h
      simp at h
  · by_cases hc : c' = 0
    · subst hc
      rw [ιV_inl_zero, ιV_inr] at h
      simp at h
    · rw [ιV_inl_ne κ hc, ιV_inr] at h
      simp at h
  · rw [ιV_inr, ιV_inr] at h
    simp only [Sum.inr.injEq, Prod.mk.injEq, true_and] at h
    rw [h]

theorem ιV_eq_inr {κ : Fin 2} {a : ECQ} {p : XQ} (h : ιV κ a = Sum.inr p) : p.1 = κ := by
  rcases a with ⟨c, i⟩ | q
  · by_cases hc : c = 0
    · subst hc
      rw [ιV_inl_zero] at h
      simp at h
    · rw [ιV_inl_ne κ hc] at h
      simp only [Sum.inr.injEq] at h
      rw [← h]
  · rw [ιV_inr] at h
    simp only [Sum.inr.injEq] at h
    rw [← h]

theorem ιV_ne_inr_zero (κ : Fin 2) (a : ECQ) (i : Fin 7) :
    ιV κ a ≠ Sum.inr (κ, Sum.inl (0, i)) := by
  intro h
  rcases a with ⟨c, j⟩ | q
  · by_cases hc : c = 0
    · subst hc
      rw [ιV_inl_zero] at h
      simp at h
    · rw [ιV_inl_ne κ hc] at h
      simp only [Sum.inr.injEq, Prod.mk.injEq, Sum.inl.injEq, true_and] at h
      exact hc h.1
  · rw [ιV_inr] at h
    simp at h

/-- The qubits of the block `c`. -/
def blkι (c : Fin 3) : Fin 7 → ECQ := fun i => Sum.inl (c, i)

theorem blkι_injective (c : Fin 3) : Function.Injective (blkι c) := fun i i' h => by
  simpa [blkι] using h

/-- **The slice of an operator of the gadget between configurations of the verification qubits**,
an operator on the register of the EC gadget. -/
def xsl (x x' : XQ → F2) (M : Matrix Reg2 Reg2 ℂ) : Matrix Reg Reg ℂ :=
  Matrix.of fun σ τ => M (Sum.elim σ x) (Sum.elim τ x')

theorem sum_reg2 (f : Reg2 → ℂ) : ∑ σ, f σ = ∑ x : XQ → F2, ∑ σ : Reg, f (Sum.elim σ x) := by
  rw [Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow ECQ XQ F2) f
    (fun p => f (Sum.elim p.1 p.2)) (fun σ => congrArg f (Sum.elim_comp_inl_inr σ).symm),
    Fintype.sum_prod_type, Finset.sum_comm]

theorem xsl_mul (x x' : XQ → F2) (M N : Matrix Reg2 Reg2 ℂ) :
    xsl x x' (M * N) = ∑ x'', xsl x x'' M * xsl x'' x' N := by
  ext σ τ
  rw [Matrix.sum_apply]
  simp only [xsl, Matrix.of_apply]
  rw [Matrix.mul_apply, sum_reg2]
  refine Finset.sum_congr rfl fun x'' _ => ?_
  rw [Matrix.mul_apply]
  rfl

theorem xsl_liftI_inl (x x'' : XQ → F2) (A : Matrix Reg Reg ℂ) :
    xsl x x'' (liftI Sum.inl A) = if x = x'' then A else 0 := by
  ext σ τ
  simp only [xsl, liftI, Matrix.of_apply]
  have e : OffImg Sum.inl (Sum.elim σ x : Reg2) (Sum.elim τ x'') ↔ x = x'' := by
    constructor
    · intro h
      funext p
      exact h (Sum.inr p) (fun a ha => by simp at ha)
    · rintro rfl b hb
      rcases b with b | b
      · exact absurd rfl (hb b)
      · rfl
  by_cases h : x = x''
  · rw [ite_eq_left (e.2 h), ite_eq_left h]
    rfl
  · rw [ite_eq_right (fun h' => h (e.1 h')), ite_eq_right h]
    rfl

theorem xsl_liftI_inl_mul (x x' : XQ → F2) (A : Matrix Reg Reg ℂ) (N : Matrix Reg2 Reg2 ℂ) :
    xsl x x' (liftI Sum.inl A * N) = A * xsl x x' N := by
  rw [xsl_mul, Finset.sum_eq_single x]
  · rw [xsl_liftI_inl, ite_eq_left rfl]
  · intro x'' _ h
    rw [xsl_liftI_inl, ite_eq_right (Ne.symm h), Matrix.zero_mul]
  · intro h
    exact absurd (mem_univ _) h

/-- The first copy of the verification `κ` in a configuration of the verification qubits. -/
def xB (κ : Fin 2) (x : XQ → F2) : Fin 7 → F2 := fun i => x (κ, Sum.inl (1, i))

/-- The second copy of the verification `κ`. -/
def xC (κ : Fin 2) (x : XQ → F2) : Fin 7 → F2 := fun i => x (κ, Sum.inl (2, i))

/-- The records of the verification `κ`. -/
def xR (κ : Fin 2) (x : XQ → F2) : Rg := fun q => x (κ, Sum.inr q)

/-- Configurations of the verification qubits agreeing off the qubits of the verification `κ`. -/
def OffX (κ : Fin 2) (x x' : XQ → F2) : Prop :=
  (∀ p : XQ, p.1 ≠ κ → x p = x' p) ∧ ∀ i, x (κ, Sum.inl (0, i)) = x' (κ, Sum.inl (0, i))

instance (κ : Fin 2) (x x' : XQ → F2) : Decidable (OffX κ x x') := by
  unfold OffX
  infer_instance

theorem elim_comp_ιV (κ : Fin 2) (σ : Reg) (x : XQ → F2) :
    (Sum.elim σ x : Reg2) ∘ ιV κ =
      Sum.elim (gl (σ ∘ blkι κ.succ) (xB κ x) (xC κ x)) (xR κ x) := by
  funext q
  rcases q with ⟨c, i⟩ | q
  · fin_cases c <;> rfl
  · rfl

theorem offImg_ιV_iff (κ : Fin 2) (σ τ : Reg) (x x' : XQ → F2) :
    OffImg (ιV κ) (Sum.elim σ x : Reg2) (Sum.elim τ x') ↔
      OffX κ x x' ∧ OffImg (blkι κ.succ) σ τ := by
  constructor
  · intro h
    refine ⟨⟨fun p hp => h (Sum.inr p) fun a ha => hp (ιV_eq_inr ha),
      fun i => h (Sum.inr (κ, Sum.inl (0, i))) fun a => ιV_ne_inr_zero κ a i⟩,
      fun b hb => h (Sum.inl b) fun a ha => ?_⟩
    rcases a with ⟨c, j⟩ | q
    · by_cases hc : c = 0
      · subst hc
        rw [ιV_inl_zero] at ha
        simp only [Sum.inl.injEq] at ha
        exact hb j ha
      · rw [ιV_inl_ne κ hc] at ha
        simp at ha
    · rw [ιV_inr] at ha
      simp at ha
  · rintro ⟨⟨h1, h2⟩, h3⟩ b hb
    rcases b with b | ⟨κ', q⟩
    · exact h3 b fun j hj => hb (Sum.inl (0, j)) (by rw [ιV_inl_zero, ← hj]; rfl)
    · by_cases hκ : κ' = κ
      · subst hκ
        rcases q with ⟨c, j⟩ | q
        · by_cases hc : c = 0
          · subst hc
            exact h2 j
          · exact absurd (ιV_inl_ne κ' hc j) (hb _)
        · exact absurd (ιV_inr κ' q) (hb _)
      · exact h1 (κ', q) hκ

/-- **The slice of a verification**: on the ancilla block of the EC gadget, the slice of the
verification between the configurations of its copies and records. -/
theorem xsl_liftI_ιV (κ : Fin 2) (x x' : XQ → F2) (N : Matrix Reg Reg ℂ) :
    xsl x x' (liftI (ιV κ) N) = (if OffX κ x x' then (1 : ℂ) else 0) •
      liftI (blkι κ.succ)
        (vsl (xB κ x) (xC κ x) (xB κ x') (xC κ x') (rslR (xR κ x) (xR κ x') N)) := by
  ext σ τ
  simp only [xsl, liftI, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, offImg_ιV_iff,
    elim_comp_ιV]
  by_cases h1 : OffX κ x x'
  · by_cases h2 : OffImg (blkι κ.succ) σ τ
    · rw [ite_eq_left ⟨h1, h2⟩, ite_eq_left h1, ite_eq_left h2, one_mul]
      rfl
    · rw [ite_eq_right (fun h => h2 h.2), ite_eq_right h2, mul_zero]
  · rw [ite_eq_right (fun h => h1 h.1), ite_eq_right h1, zero_mul]

/-! ### Operators on one block placed on the register -/

theorem liftI_blk_colOp (c : Fin 3) (f : (Fin 7 → F2) → ℂ) (y : Fin 7 → F2) :
    liftI (blkι c) (colOp f y) = kr (resetV c f y) 1 := by
  ext σ τ
  have hoff : OffImg (blkι c) σ τ ↔ (∀ q : Fin 3 × Fin 7, q.1 ≠ c → σ (Sum.inl q) =
      τ (Sum.inl q)) ∧ σ ∘ Sum.inr = τ ∘ Sum.inr := by
    constructor
    · intro h
      refine ⟨fun q hq => h _ fun i hi => hq ?_, funext fun q => h _ fun i hi => ?_⟩
      · have := Sum.inl.inj hi
        rw [← this]
      · simp [blkι] at hi
    · rintro ⟨h1, h2⟩ b hb
      rcases b with ⟨c', i⟩ | q
      · refine h1 (c', i) fun h => hb i ?_
        simp only at h
        rw [h]
        rfl
      · exact congrFun h2 q
  change (if OffImg (blkι c) σ τ then (if τ ∘ blkι c = y then f (σ ∘ blkι c) else 0) else 0) =
    (if τ ∘ blkι c = y ∧ ∀ q : Fin 3 × Fin 7, q.1 ≠ c → σ (Sum.inl q) = τ (Sum.inl q) then
      f (σ ∘ blkι c) else 0) * (if σ ∘ Sum.inr = τ ∘ Sum.inr then 1 else 0)
  by_cases h1 : ∀ q : Fin 3 × Fin 7, q.1 ≠ c → σ (Sum.inl q) = τ (Sum.inl q) <;>
    by_cases h2 : σ ∘ Sum.inr = τ ∘ Sum.inr <;> by_cases hy : τ ∘ blkι c = y
  all_goals first
    | rw [ite_eq_left (hoff.2 ⟨h1, h2⟩), ite_eq_left hy, ite_eq_left ⟨hy, h1⟩, ite_eq_left h2,
        mul_one]
    | rw [ite_eq_left (hoff.2 ⟨h1, h2⟩), ite_eq_right hy, ite_eq_right (fun h => hy h.1),
        zero_mul]
    | rw [ite_eq_right (fun h => h2 (hoff.1 h).2), ite_eq_right h2, mul_zero]
    | rw [ite_eq_right (fun h => h1 (hoff.1 h).1), ite_eq_right (fun h => h1 h.2), zero_mul]

theorem kr_piKron_one (A : Fin 3 × Fin 7 → Matrix F2 F2 ℂ) :
    kr (piKronecker A) 1 = piKronecker (Sum.elim A fun _ => 1) := by
  rw [piKron_ECQ, Sum.elim_comp_inl, Sum.elim_comp_inr, piKronecker_one]

theorem liftI_blk_onQ (c : Fin 3) (q : Fin 7) (e : Matrix F2 F2 ℂ) :
    liftI (blkι c) (piKronecker (Function.update (fun _ => 1) q e)) = kr (onQ (c, q) e) 1 := by
  rw [liftI_piKron (blkι_injective c), onQ, kr_piKron_one]
  congr 1
  funext b
  rcases b with ⟨c', i⟩ | r
  · by_cases hc : c' = c
    · subst hc
      rw [show (Sum.inl (c', i) : ECQ) = blkι c' i from rfl,
        dite_choose (blkι_injective c') (Function.update (fun _ => 1) q e) 1 i]
      change _ = Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) (c', q) e (c', i)
      by_cases hiq : i = q
      · subst hiq
        simp
      · rw [Function.update_of_ne hiq, Function.update_of_ne (by simp [hiq])]
    · have h : ¬∃ j, blkι c j = Sum.inl (c', i) := fun ⟨j, hj⟩ => hc (by
        simp only [blkι, Sum.inl.injEq, Prod.mk.injEq] at hj
        exact hj.1.symm)
      rw [dite_eq_right h]
      simp only [Sum.elim_inl]
      rw [Function.update_of_ne (by simp [hc])]
  · have h : ¬∃ j, blkι c j = Sum.inr r := fun ⟨j, hj⟩ => by simp [blkι] at hj
    rw [dite_eq_right h]
    rfl

theorem onQ7_mul_colOp (q : Fin 7) (e : Matrix F2 F2 ℂ) (f : (Fin 7 → F2) → ℂ)
    (y : Fin 7 → F2) :
    piKronecker (Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) q e) * colOp f y =
      colOp (actQ q e f) y := by
  have hE : ManyBody.IsSupportedOn (X := fun _ : Fin 7 => F2)
      (piKronecker (Function.update (fun _ => (1 : Matrix F2 F2 ℂ)) q e)) {q} := by
    rw [piKron_update_eq_ite]
    exact (show ManyBody.IsSupportedOn (piKronecker fun i ↦ if i ∈ _ then _ else 1) _ from
        ManyBody.piKronecker_mem_supportedOperators fun _ hi ↦ ite_eq_right hi)
  ext d d'
  rw [Matrix.mul_apply, sum_eq_sum_update _ d q (fun u hu j hj => by
    by_contra hne
    exact hu (by rw [hE.apply_eq_zero (by simpa using hj) (Ne.symm hne), zero_mul]))]
  simp only [colOp, Matrix.of_apply, actQ]
  by_cases hd : d' = y
  · simp only [ite_eq_left hd]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [piKronecker_update_apply, Finset.prod_eq_one (fun j hj => by
      have hjq : j ≠ q := by simpa using hj
      rw [Function.update_of_ne hjq]
      exact Matrix.one_apply_eq _), mul_one, Function.update_self]
  · simp [hd]

/-- **Columns in a span**: an operator all of whose columns lie in the span of `S` is a combination
of the operators `|f⟩⟨y|`, `f ∈ S`. -/
theorem mem_span_colOp {S : Set ((Fin 7 → F2) → ℂ)} {M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (hM : M ∈ colSub (Submodule.span ℂ S)) :
    M ∈ Submodule.span ℂ {N | ∃ f ∈ S, ∃ y, N = colOp f y} := by
  have e : M = ∑ y, colOp (fun d => M d y) y := by
    ext d d'
    rw [Matrix.sum_apply, Finset.sum_eq_single d']
    · simp [colOp]
    · intro y _ hy
      simp [colOp, Ne.symm hy]
    · intro h
      exact absurd (mem_univ _) h
  rw [e]
  refine Submodule.sum_mem _ fun y _ => ?_
  refine mem_of_span_of_linear (fun f => colOp f y) (fun f g => ?_) (fun k f => ?_) (hM y) ?_
  · ext d d'
    simp only [colOp, Matrix.of_apply, Matrix.add_apply, Pi.add_apply]
    split_ifs <;> simp
  · ext d d'
    simp only [colOp, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply]
    split_ifs <;> simp
  · intro f hf
    exact Submodule.subset_span ⟨f, hf, y, rfl⟩

/-- **The columns of a verification as preparations on the register**: a single-qubit error on
`|0̄⟩`, or `|0̄⟩` itself (`e = 1`). -/
theorem liftI_blk_mem (c : Fin 3) {M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (hM : M ∈ colSub sxV1) :
    liftI (blkι c) M ∈ Submodule.span ℂ {N | ∃ (q : Fin 7) (e : Matrix F2 F2 ℂ) (y : Fin 7 → F2),
      N = kr (onQ (c, q) e) 1 * kr (resetV c sxInd y) 1} := by
  refine mem_of_span_of_linear (liftI (blkι c)) (liftI_add _) (liftI_smul _) (mem_span_colOp hM) ?_
  rintro _ ⟨_, ⟨⟨q, e⟩, rfl⟩, y, rfl⟩
  refine Submodule.subset_span ⟨q, e, y, ?_⟩
  rw [← onQ7_mul_colOp, liftI_mul (blkι_injective c), liftI_blk_onQ, liftI_blk_colOp]

theorem onQ_one (s : Fin 3 × Fin 7) : onQ s 1 = 1 := by
  rw [onQ, show Function.update (fun _ : Fin 3 × Fin 7 => (1 : Matrix F2 F2 ℂ)) s 1 = fun _ => 1
    from Function.update_eq_self _ _, piKronecker_one]

theorem liftI_blk_mem_ideal (c : Fin 3) {M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (hM : M ∈ colSub (Submodule.span ℂ {sxInd})) :
    liftI (blkι c) M ∈ Submodule.span ℂ {N | ∃ y : Fin 7 → F2, N = kr (resetV c sxInd y) 1} := by
  refine mem_of_span_of_linear (liftI (blkι c)) (liftI_add _) (liftI_smul _) (mem_span_colOp hM) ?_
  rintro _ ⟨_, rfl, y, rfl⟩
  exact Submodule.subset_span ⟨y, liftI_blk_colOp c _ y⟩

/-! ### The transversal Hadamard on the `|+̄⟩` ancilla -/

/-- The Hadamard gate. -/
noncomputable def hadM : Matrix F2 F2 ℂ := Matrix.of fun m a => hb m a

theorem hb_comm (m a : F2) : hb m a = hb a m := by
  rw [hb, hb, mul_comm m a]

theorem hadM_mul_self : hadM * hadM = 1 := by
  ext y y'
  rw [Matrix.mul_apply, Matrix.one_apply]
  simp only [hadM, Matrix.of_apply]
  rw [← sum_hb_mul_hb y y']
  exact Finset.sum_congr rfl fun v _ => by rw [hb_comm y v]

/-- **The Hadamard location** on the qubit `i` of the `|+̄⟩` ancilla. -/
noncomputable def hOp (i : Fin 7) : Matrix Reg Reg ℂ := kr (onQ (2, i) hadM) 1

/-- The transversal Hadamard on the block `2`. -/
noncomputable def hadB2 : Matrix V V ℂ := piKronecker fun q => if q.1 = 2 then hadM else 1

theorem onQ_mul_onQ (s : Fin 3 × Fin 7) (e e' : Matrix F2 F2 ℂ) :
    onQ s e * onQ s e' = onQ s (e * e') := by
  rw [onQ, onQ, onQ, piKronecker_mul]
  congr 1
  funext s'
  by_cases hs : s' = s
  · subst hs
    simp
  · simp [Function.update_of_ne hs]

theorem hOp_mul_self (i : Fin 7) : hOp i * hOp i = 1 := by
  rw [hOp, kr_mul, Matrix.mul_one, onQ_mul_onQ, hadM_mul_self, onQ_one, kr_one]

theorem isSupportedOn_hOp (i : Fin 7) :
    ManyBody.IsSupportedOn (hOp i) (({(2, i)} : Finset (Fin 3 × Fin 7)).disjSum ∅) :=
  kr_isSupportedOn (isSupportedOn_onQ _ _) (ManyBody.isSupportedOn_one _)

theorem prodUpTo_hOp : prodUpTo (fun t => hOp (fin7 t)) 7 = kr hadB2 1 := by
  simp only [hOp]
  rw [prodUpTo_kr, prodUpTo_one']
  refine congrArg (kr · 1) ?_
  simp only [onQ]
  rw [prodUpTo_piKron, hadB2]
  congr 1
  funext ⟨c, i⟩
  have e : ∀ t < 7, Function.update (fun _ : Fin 3 × Fin 7 => (1 : Matrix F2 F2 ℂ)) (2, fin7 t)
      hadM (c, i) = if t = i.val then (if c = 2 then hadM else 1) else 1 := fun t ht => by
    by_cases h : ((c, i) : Fin 3 × Fin 7) = (2, fin7 t)
    · obtain ⟨h1, h2⟩ := Prod.mk.inj h
      rw [h, Function.update_self, ite_eq_left (by rw [h2, fin7_val_of_lt ht]), ite_eq_left h1]
    · rw [Function.update_of_ne h]
      split_ifs with h1 h2
      · exact absurd (by rw [h2, h1]; exact congrArg _ (Fin.ext (fin7_val_of_lt i.isLt)).symm) h
      · rfl
      · rfl
  rw [prodUpTo_congr e, prodUpTo_ite_one, ite_eq_left i.isLt]

theorem onQ_two_eq (q : Fin 7) (e : Matrix F2 F2 ℂ) :
    onQ (2, q) e = piKronecker (Function.update (fun _ => 1) (2, q) e) := rfl

/-- **Single-qubit operators pass through the transversal Hadamard.** -/
theorem hadB2_mul_onQ (q : Fin 7) (e : Matrix F2 F2 ℂ) :
    hadB2 * onQ (2, q) e = onQ (2, q) (hadM * e * hadM) * hadB2 := by
  rw [hadB2, onQ, onQ, piKronecker_mul, piKronecker_mul]
  congr 1
  funext s
  by_cases hs : s = (2, q)
  · subst hs
    simp only [Function.update_self, ite_true]
    rw [Matrix.mul_assoc, hadM_mul_self, Matrix.mul_one]
  · rw [Function.update_of_ne hs, Function.update_of_ne hs, Matrix.mul_one, Matrix.one_mul]

theorem hadB2_apply_gl (w : V) (d a b : Fin 7 → F2) :
    hadB2 w (gl d a b) = (if b0 w = d ∧ b1 w = a then 1 else 0) * hadRow (b2 w) b := by
  rw [hadB2, piKronecker_apply, Fintype.prod_prod_type, Fin.prod_univ_three, hadRow_eq_prod]
  simp only [Fin.isValue, show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide,
    ite_false, ite_true, Matrix.one_apply, gl_zero, gl_one, gl_two, hadM, Matrix.of_apply]
  rw [Finset.prod_boole, Finset.prod_boole]
  have e1 : (∀ i ∈ univ, w (0, i) = d i) ↔ b0 w = d := by simp [funext_iff, b0]
  have e2 : (∀ i ∈ univ, w (1, i) = a i) ↔ b1 w = a := by simp [funext_iff, b1]
  simp only [e1, e2]
  by_cases h1 : b0 w = d <;> by_cases h2 : b1 w = a <;> simp [h1, h2, b2]

/-- **The transversal Hadamard after a preparation of the block `2`.** -/
theorem hadB2_mul_resetV (φ : (Fin 7 → F2) → ℂ) (y : Fin 7 → F2) :
    hadB2 * resetV 2 φ y = resetV 2 (fun m => ampX m φ) y := by
  ext w v
  rw [Matrix.mul_apply, sum_V, Finset.sum_eq_single (b0 w), Finset.sum_eq_single (b1 w)]
  · simp only [hadB2_apply_gl, and_self, ite_true, one_mul]
    conv_lhs => arg 2; ext b; rw [← gl_b v, resetV_two_gl]
    conv_rhs => rw [← gl_b w, ← gl_b v, resetV_two_gl]
    simp only [ampX]
    split_ifs <;> simp
  · intro a _ ha
    exact Finset.sum_eq_zero fun b _ => by
      rw [hadB2_apply_gl, ite_eq_right (fun h => ha h.2.symm), zero_mul, zero_mul]
  · intro h
    exact absurd (mem_univ _) h
  · intro d _ hd
    exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => by
      rw [hadB2_apply_gl, ite_eq_right (fun h => hd h.1.symm), zero_mul, zero_mul]
  · intro h
    exact absurd (mem_univ _) h

/-! ### The `|+̄⟩` ancilla from `|0̄⟩` -/

/-- **The transversal Hadamard maps `|0̄⟩` to `|+̄⟩`**: the amplitude of the transversal `X`
readout of `|0̄⟩` is constant on `C_X^⊥` and vanishes off it. -/
theorem ampX_zeroState (m : Fin 7 → F2) :
    ampX m (zeroState css) = ampX 0 (zeroState css) * plusState css m := by
  have hsd : css.C_X = css.C_Z := isSelfDual
  by_cases hm : m ∈ css.C_Z.dual
  · simp only [plusState, ite_eq_left hm, mul_one, ampX]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a ∈ css.C_X
    · congr 1
      have h0 : m ⬝ᵥ a = 0 := by
        rw [dotProduct_comm]
        exact LinearCode.mem_dual.1 hm a (hsd ▸ ha)
      rw [hadRow, hadRow, h0, zero_dotProduct]
    · simp [zeroState, ha]
  · simp only [plusState, ite_eq_right hm, mul_zero]
    by_contra h
    exact hm (hsd ▸ mem_dual_of_ampX_zeroState_ne_zero h)

/-- `|+̄⟩` of the Steane code, normalized: the state of the second ancilla of the EC gadget. -/
noncomputable def zetaP : (Fin 7 → F2) → ℂ := nrmz (plusState css)

-- Mathlib's `Real.lt`/`Real.le` unfold to Cauchy sequences; keep them opaque so that checking
-- the positivity of a finite sum does not evaluate it.
attribute [local irreducible] Real.instLT Real.instLE in
theorem zetaP_eq : ∃ κ : ℂ, κ ≠ 0 ∧ zetaP = κ • plusState css := by
  refine ⟨_, ?_, rfl⟩
  refine inv_ne_zero (Complex.ofReal_ne_zero.2 (Real.sqrt_ne_zero'.2 ?_))
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum
    (fun x _ => Complex.normSq_nonneg (plusState css x)) (mem_univ 0))
  simp [plusState]

theorem resetV_smul (c : Fin 3) (k : ℂ) (φ : (Fin 7 → F2) → ℂ) (y : Fin 7 → F2) :
    resetV c (k • φ) y = k • resetV c φ y := by
  ext w v
  simp only [resetV, Matrix.of_apply, Matrix.smul_apply, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

/-- **A single-qubit error on `|0̄⟩` after the transversal Hadamard** is a single-qubit error on
`|+̄⟩`. -/
theorem hadB2_prep (q : Fin 7) (e : Matrix F2 F2 ℂ) (y : Fin 7 → F2) :
    ∃ k : ℂ, hadB2 * (onQ (2, q) e * resetV 2 sxInd y) =
      k • (onQ (2, q) (hadM * e * hadM) * resetV 2 zetaP y) := by
  obtain ⟨κ, hκ, hκe⟩ := zetaP_eq
  refine ⟨ampX 0 (zeroState css) * κ⁻¹, ?_⟩
  rw [← Matrix.mul_assoc, hadB2_mul_onQ, Matrix.mul_assoc, ← zeroState_css_eq, hadB2_mul_resetV]
  have e : (fun m => ampX m (zeroState css)) = (ampX 0 (zeroState css) * κ⁻¹) • zetaP := by
    funext m
    rw [ampX_zeroState, hκe]
    simp only [Pi.smul_apply, smul_eq_mul]
    field_simp
  rw [e, resetV_smul, Matrix.mul_smul]

/-- **The seven Hadamard locations with at most one fault**: the transversal Hadamard after a
single-qubit operator on the block `2` (the identity without fault). -/
theorem h_stage {FH : Finset ℕ} (hFH : FH.card ≤ 1) (Z : ℕ → Matrix Reg Reg ℂ)
    (hZ : ∀ t < 7, t ∉ FH → Z t = hOp (fin7 t))
    (hF : ∀ t < 7, t ∈ FH → Z t ∈ faultSet (({(2, fin7 t)} : Finset (Fin 3 × Fin 7)).disjSum ∅)) :
    ∃ (q : Fin 7) (e : Matrix F2 F2 ℂ), ((∀ t < 7, t ∉ FH) → e = 1) ∧
      prodUpTo Z 7 = kr (hadB2 * onQ (2, q) e) 1 := by
  have hone : ∀ l l', l ∈ FH → l' ∈ FH → l = l' := fun l l' hl hl' =>
    Finset.card_le_one.1 hFH l hl l' hl'
  by_cases hf : ∃ t0 < 7, t0 ∈ FH
  · obtain ⟨t0, ht0, hF0⟩ := hf
    obtain ⟨B, hB⟩ := hF t0 ht0 hF0
    simp only at hB
    rw [piKron_disjSum_empty] at hB
    have hW : (piKronecker fun q => if q ∈ ({(2, fin7 t0)} : Finset (Fin 3 × Fin 7)) then
        B (Sum.inl q) else 1) = onQ (2, fin7 t0) (B (Sum.inl (2, fin7 t0))) := by
      rw [onQ, piKron_update_eq_ite]
      congr 1
      funext q
      by_cases hq : q = (2, fin7 t0)
      · subst hq
        simp
      · simp [hq]
    rw [hW] at hB
    set U : ℕ → Matrix Reg Reg ℂ := fun t => if t < 7 then hOp (fin7 t) else 1
    set N := kr (onQ (2, fin7 t0) (hadM * B (Sum.inl (2, fin7 t0)))) 1
    have hZU : ∀ t < 7, Z t = Function.update U t0 (U t0 * N) t := by
      intro t ht
      by_cases htt : t = t0
      · subst htt
        rw [Function.update_self, ← hB]
        simp only [U, ite_eq_left ht, N, hOp, kr_mul, Matrix.mul_one, onQ_mul_onQ,
          ← Matrix.mul_assoc, hadM_mul_self, Matrix.one_mul]
      · rw [Function.update_of_ne htt, hZ t ht (fun h => htt (hone _ _ h hF0))]
        simp [U, ht]
    refine ⟨fin7 t0, hadM * B (Sum.inl (2, fin7 t0)), fun h => absurd hF0 (h t0 ht0), ?_⟩
    rw [prodUpTo_congr hZU, prodUpTo_update_mul_right U t0 N (fun t htt => ?_) 7,
      ite_eq_left ht0, prodUpTo_congr (fun t ht => show U t = hOp (fin7 t) by simp [U, ht]),
      prodUpTo_hOp, kr_mul, Matrix.mul_one]
    by_cases ht : t < 7
    · have hne := fin7_ne ht0 ht (Ne.symm htt)
      have hc := (isSupportedOn_onQ (2, fin7 t0)
        (hadM * B (Sum.inl (2, fin7 t0)))).commute_of_disjoint (isSupportedOn_onQ (2, fin7 t) hadM)
        (Finset.disjoint_singleton.2 (fun h => hne (Prod.mk.inj h).2))
      simp only [U, ite_eq_left ht, N, hOp]
      rw [kr_mul, kr_mul, hc]
    · simp [U, ht]
  · push Not at hf
    refine ⟨0, 1, fun _ => rfl, ?_⟩
    rw [onQ_one, Matrix.mul_one, ← prodUpTo_hOp]
    exact prodUpTo_congr fun t ht => hZ t ht (hf t ht)

/-! ### The EC gadget after the verified ancillas -/

theorem prodUpTo_update_eq {X : Type} [Fintype X] [DecidableEq X] (Y : ℕ → Matrix X X ℂ)
    {k n : ℕ} (h : k < n) (W : Matrix X X ℂ) :
    prodUpTo (Function.update Y k W) n =
      prodUpTo (fun t => Y (k + 1 + t)) (n - (k + 1)) * W * prodUpTo Y k := by
  have e : n = (k + 1) + (n - (k + 1)) := by omega
  rw [e, prodUpTo_add, prodUpTo_succ, Function.update_self, ← e,
    prodUpTo_congr (Y := fun t => Function.update Y k W (k + 1 + t))
      (Y' := fun t => Y (k + 1 + t)) (fun t _ => Function.update_of_ne (by omega) _ _),
    prodUpTo_congr (Y := Function.update Y k W) (Y' := Y) (n := k)
      (fun t ht => Function.update_of_ne (by omega) _ _), ← Matrix.mul_assoc]

/-- **A fault after the operator `k` of a chain**, commuting with the earlier operators, moved to
the end of the chain. -/
theorem prodUpTo_update_mul_right' {X : Type} [Fintype X] [DecidableEq X] (U : ℕ → Matrix X X ℂ)
    {k n : ℕ} (h : k < n) (W : Matrix X X ℂ) (hW : ∀ t < k, W * U t = U t * W) :
    prodUpTo (Function.update U k (U k * W)) n = prodUpTo U n * W := by
  have hc : ∀ m, m ≤ k → W * prodUpTo U m = prodUpTo U m * W := by
    intro m hm
    induction m with
    | zero => rw [prodUpTo_zero, Matrix.mul_one, Matrix.one_mul]
    | succ m ih =>
      rw [prodUpTo_succ, ← Matrix.mul_assoc, hW m (by omega), Matrix.mul_assoc, ih (by omega),
        Matrix.mul_assoc]
  have hU := prodUpTo_update_eq U h (U k)
  rw [Function.update_eq_self] at hU
  rw [prodUpTo_update_eq U h, hU]
  simp only [Matrix.mul_assoc]
  rw [hc k le_rfl]

/-- The operators of the EC gadget with the two prepared ancillas. -/
noncomputable def ecY (Z : ℕ → Matrix Reg Reg ℂ) (x1 x2 : Fin 7 → F2) : ℕ → Matrix Reg Reg ℂ :=
  fun l => if l = 0 then prepOp 1 zeta0 x1 else if l = 1 then prepOp 2 zetaP x2 else Z (l - 2)

theorem prodUpTo_ecY (Z : ℕ → Matrix Reg Reg ℂ) (x1 x2 : Fin 7 → F2) :
    prodUpTo (ecY Z x1 x2) 37 = prodUpTo Z 35 * (prepOp 2 zetaP x2 * prepOp 1 zeta0 x1) := by
  rw [show prodUpTo (ecY Z x1 x2) 37 = prodUpTo (ecY Z x1 x2) (2 + 35) from rfl, prodUpTo_add,
    prodUpTo_congr (Y' := Z) (fun t _ => by simp [ecY, show 2 + t ≠ 1 by omega]),
    show prodUpTo (ecY Z x1 x2) 2 = ecY Z x1 x2 1 * (ecY Z x1 x2 0 * 1) from rfl,
    Matrix.mul_one, show ecY Z x1 x2 1 = prepOp 2 zetaP x2 by simp [ecY],
    show ecY Z x1 x2 0 = prepOp 1 zeta0 x1 by simp [ecY]]

theorem ecY_mem {FE : Finset ℕ} (h0 : 0 ∉ FE) (h1 : 1 ∉ FE) {Z : ℕ → Matrix Reg Reg ℂ}
    (hZ : ∀ t < 35, Z t ∈ locSet FE (2 + t)) (x1 x2 : Fin 7 → F2) :
    ∀ l < 37, ecY Z x1 x2 l ∈ locSet FE l := by
  intro l hl
  by_cases hl0 : l = 0
  · subst hl0
    rw [locSet, ite_eq_right h0]
    exact ⟨x1, rfl⟩
  by_cases hl1 : l = 1
  · subst hl1
    rw [locSet, ite_eq_right h1]
    exact ⟨x2, rfl⟩
  obtain ⟨t, rfl⟩ : ∃ t, l = 2 + t := ⟨l - 2, by omega⟩
  simp only [ecY, ite_eq_right hl0, ite_eq_right hl1, Nat.add_sub_cancel_left]
  exact hZ t (by omega)

/-- **The EC gadget after the two prepared ancillas** (no fault in the preparations). -/
theorem fc_ec {FE : Finset ℕ} (hFE : FE.card ≤ 1) (h0 : 0 ∉ FE) (h1 : 1 ∉ FE)
    {Z : ℕ → Matrix Reg Reg ℂ} (hZ : ∀ t < 35, Z t ∈ locSet FE (2 + t)) (x1 x2 : Fin 7 → F2)
    (a b a' b' : Fin 7 → F2) (r r' : Rg) :
    vsl a b a' b' (rslR r r' (prodUpTo Z 35 * (prepOp 2 zetaP x2 * prepOp 1 zeta0 x1))) ∈
      Submodule.span ℂ (Stab.steaneECOps FE.card) := by
  rw [← prodUpTo_ecY]
  exact restSl_mem hFE h0 h1 _ (ecY_mem h0 h1 hZ x1 x2) a b a' b' r r'

theorem ecY_update (Z : ℕ → Matrix Reg Reg ℂ) (x1 x2 : Fin 7 → F2) (k : ℕ)
    (W : Matrix Reg Reg ℂ) :
    ecY (Function.update Z k W) x1 x2 = Function.update (ecY Z x1 x2) (2 + k) W := by
  funext l
  by_cases hl : l = 2 + k
  · subst hl
    simp [ecY, show 2 + k ≠ 1 by omega]
  · rw [Function.update_of_ne hl]
    simp only [ecY]
    split_ifs
    · rfl
    · rfl
    · rw [Function.update_of_ne (by omega)]

/-- **One fault on the qubit `2 + k` slot of the EC gadget with ideal ancillas**: combinations of
Kraus operators of `steaneEC` with one fault. -/
theorem fc_slot {Z : ℕ → Matrix Reg Reg ℂ} (hZ : ∀ t < 35, Z t ∈ Set.range (ecGate (2 + t)).op)
    {k : ℕ} (hk : k < 35) {W : Matrix Reg Reg ℂ} (hW : ManyBody.IsSupportedOn W (ecSupp (2 + k)))
    (x1 x2 a b a' b' : Fin 7 → F2) (r r' : Rg) :
    vsl a b a' b' (rslR r r' (prodUpTo (Function.update (ecY Z x1 x2) (2 + k) W) 37)) ∈
      Submodule.span ℂ (Stab.steaneECOps 1) := by
  refine mem_of_span_of_linear
    (fun W => vsl a b a' b' (rslR r r' (prodUpTo (Function.update (ecY Z x1 x2) (2 + k) W) 37)))
    (fun A B => by
      simp only [prodUpTo_update_eq _ (show 2 + k < 37 by omega), Matrix.mul_add, Matrix.add_mul,
        rslR_add, vsl_add])
    (fun c A => by
      simp only [prodUpTo_update_eq _ (show 2 + k < 37 by omega), Matrix.mul_smul,
        Matrix.smul_mul, rslR_smul, vsl_smul])
    (mem_span_piKron_of_isSupportedOn hW) ?_
  rintro _ ⟨B, rfl⟩
  have h := restSl_mem (F := {2 + k}) (by simp) (by simp; omega) (by simp; omega)
    (Function.update (ecY Z x1 x2) (2 + k) (piKronecker fun q => if q ∈ ecSupp (2 + k) then B q else
        1))
    (fun l hl => ?_) a b a' b' r r'
  · simpa using h
  · by_cases hlk : l = 2 + k
    · subst hlk
      rw [locSet, ite_eq_left (Finset.mem_singleton_self _), Function.update_self]
      exact ⟨B, rfl⟩
    · rw [locSet, ite_eq_right (by simpa using hlk), Function.update_of_ne hlk]
      have hm := ecY_mem (FE := ∅) (by simp) (by simp)
        (fun t ht => by rw [locSet, ite_eq_right (Finset.notMem_empty _)]; exact hZ t ht) x1 x2 l hl
      rwa [locSet, ite_eq_right (Finset.notMem_empty _)] at hm

theorem kr_onQ_isSupportedOn (s : Fin 3 × Fin 7) (e : Matrix F2 F2 ℂ) :
    ManyBody.IsSupportedOn (kr (onQ s e) 1) (({s} : Finset (Fin 3 × Fin 7)).disjSum ∅) :=
  kr_isSupportedOn (isSupportedOn_onQ _ _) (ManyBody.isSupportedOn_one _)

theorem cxOp_isSupportedOn (c g : Fin 3) (k : Fin 7) :
    ManyBody.IsSupportedOn (cxOp c g k) (({(c, k), (g, k)} : Finset (Fin 3 × Fin 7)).disjSum ∅) :=
  kr_isSupportedOn (isSupportedOn_cx1 _) (ManyBody.isSupportedOn_one _)

theorem Z_cx1 {Z : ℕ → Matrix Reg Reg ℂ} (hZ : ∀ t < 35, Z t ∈ Set.range (ecGate (2 + t)).op)
    {t : ℕ} (ht : t < 7) : Z t = cxOp 1 0 (fin7 t) := by
  have h := hZ t (by omega)
  rw [ecGate_cx1 ht] at h
  exact eq_of_mem_range_unitFam h

theorem Z_cx2 {Z : ℕ → Matrix Reg Reg ℂ} (hZ : ∀ t < 35, Z t ∈ Set.range (ecGate (2 + t)).op)
    {t : ℕ} (ht : t < 7) : Z (7 + t) = cxOp 0 2 (fin7 t) := by
  have h := hZ (7 + t) (by omega)
  rw [show 2 + (7 + t) = 9 + t by omega, ecGate_cx2 ht] at h
  exact eq_of_mem_range_unitFam h

/-- **A single-qubit error on the `|0̄⟩` ancilla**, the EC locations ideal. -/
theorem fc_anc1 {Z : ℕ → Matrix Reg Reg ℂ} (hZ : ∀ t < 35, Z t ∈ Set.range (ecGate (2 + t)).op)
    (q : Fin 7) (e : Matrix F2 F2 ℂ) (x1 x2 a b a' b' : Fin 7 → F2) (r r' : Rg) :
    vsl a b a' b' (rslR r r' (prodUpTo Z 35 * (prepOp 2 zetaP x2 *
      (kr (onQ (1, q) e) 1 * prepOp 1 zeta0 x1)))) ∈ Submodule.span ℂ (Stab.steaneECOps 1) := by
  set E := kr (onQ (1, q) e) 1
  have hk : q.val < 7 := q.isLt
  have hcomm : ∀ t < q.val, E * Z t = Z t * E := fun t ht => by
    rw [Z_cx1 hZ (by omega)]
    refine (kr_onQ_isSupportedOn _ _).commute_of_disjoint (cxOp_isSupportedOn _ _ _) ?_
    have hne : fin7 t ≠ q := fun h => by
      have := congrArg Fin.val h
      rw [fin7_val_of_lt (by omega)] at this
      omega
    rw [Finset.disjoint_left]
    rintro (s | s) h1 h2
    · simp only [Finset.inl_mem_disjSum, Finset.mem_singleton, Finset.mem_insert] at h1 h2
      subst h1
      rcases h2 with h2 | h2 <;> simp only [Prod.mk.injEq] at h2
      · exact hne h2.2.symm
      · exact absurd h2.1 (by decide)
    · simp at h1
  have hE2 : E * prepOp 2 zetaP x2 = prepOp 2 zetaP x2 * E := by
    simp only [E, prepOp, kr_mul, Matrix.mul_one]
    rw [onQ_commute_resetV (by simp)]
  have hprod : prodUpTo Z 35 * (prepOp 2 zetaP x2 * (E * prepOp 1 zeta0 x1)) =
      prodUpTo (Function.update (ecY Z x1 x2) (2 + q.val) (Z q.val * E)) 37 := by
    rw [← ecY_update, prodUpTo_ecY, prodUpTo_update_mul_right' Z (by omega) E hcomm,
      Matrix.mul_assoc, ← Matrix.mul_assoc E, hE2, Matrix.mul_assoc]
  rw [hprod]
  refine fc_slot hZ (by omega) ?_ x1 x2 a b a' b' r r'
  rw [Z_cx1 hZ hk, ecSupp_cx1 hk]
  have hq : fin7 q.val = q := Fin.ext (fin7_val_of_lt hk)
  rw [hq]
  refine ((cxOp_isSupportedOn 1 0 q).mul ((kr_onQ_isSupportedOn _ _).mono ?_))
  intro s hs
  simp only [Finset.mem_disjSum, Finset.mem_singleton] at hs ⊢
  rcases hs with ⟨s', rfl, rfl⟩ | ⟨s', hs', -⟩
  · simp
  · simp at hs'

/-- **A single-qubit error on the `|+̄⟩` ancilla**, the EC locations ideal. -/
theorem fc_anc2 {Z : ℕ → Matrix Reg Reg ℂ} (hZ : ∀ t < 35, Z t ∈ Set.range (ecGate (2 + t)).op)
    (q : Fin 7) (e : Matrix F2 F2 ℂ) (x1 x2 a b a' b' : Fin 7 → F2) (r r' : Rg) :
    vsl a b a' b' (rslR r r' (prodUpTo Z 35 * ((kr (onQ (2, q) e) 1 * prepOp 2 zetaP x2) *
      prepOp 1 zeta0 x1))) ∈ Submodule.span ℂ (Stab.steaneECOps 1) := by
  set E := kr (onQ (2, q) e) 1
  have hk : q.val < 7 := q.isLt
  have hcomm : ∀ t < 7 + q.val, E * Z t = Z t * E := fun t ht => by
    by_cases ht7 : t < 7
    · rw [Z_cx1 hZ ht7]
      refine (kr_onQ_isSupportedOn _ _).commute_of_disjoint (cxOp_isSupportedOn _ _ _) ?_
      rw [Finset.disjoint_left]
      rintro (s | s) h1 h2
      · simp only [Finset.inl_mem_disjSum, Finset.mem_singleton, Finset.mem_insert] at h1 h2
        subst h1
        rcases h2 with h2 | h2 <;> simp only [Prod.mk.injEq] at h2 <;> exact absurd h2.1 (by decide)
      · simp at h1
    · obtain ⟨u, rfl⟩ : ∃ u, t = 7 + u := ⟨t - 7, by omega⟩
      rw [Z_cx2 hZ (by omega)]
      refine (kr_onQ_isSupportedOn _ _).commute_of_disjoint (cxOp_isSupportedOn _ _ _) ?_
      have hne : fin7 u ≠ q := fun h => by
        have := congrArg Fin.val h
        rw [fin7_val_of_lt (by omega)] at this
        omega
      rw [Finset.disjoint_left]
      rintro (s | s) h1 h2
      · simp only [Finset.inl_mem_disjSum, Finset.mem_singleton, Finset.mem_insert] at h1 h2
        subst h1
        rcases h2 with h2 | h2 <;> simp only [Prod.mk.injEq] at h2
        · exact absurd h2.1 (by decide)
        · exact hne h2.2.symm
      · simp at h1
  have hprod : prodUpTo Z 35 * ((E * prepOp 2 zetaP x2) * prepOp 1 zeta0 x1) =
      prodUpTo (Function.update (ecY Z x1 x2) (2 + (7 + q.val)) (Z (7 + q.val) * E)) 37 := by
    rw [← ecY_update, prodUpTo_ecY, prodUpTo_update_mul_right' Z (by omega) E hcomm,
      Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hprod]
  refine fc_slot hZ (by omega) ?_ x1 x2 a b a' b' r r'
  rw [Z_cx2 hZ hk, show 2 + (7 + q.val) = 9 + q.val by omega, ecSupp_cx2 hk]
  have hq : fin7 q.val = q := Fin.ext (fin7_val_of_lt hk)
  rw [hq]
  refine ((cxOp_isSupportedOn 0 2 q).mul ((kr_onQ_isSupportedOn _ _).mono ?_))
  intro s hs
  simp only [Finset.mem_disjSum, Finset.mem_singleton] at hs ⊢
  rcases hs with ⟨s', rfl, rfl⟩ | ⟨s', hs', -⟩
  · simp
  · simp at hs'

/-! ### The gadget -/

/-- A family of operators placed on the qubits `ι α`. -/
def liftK {α β : Type} [Fintype α] [Fintype β] [DecidableEq β] (ι : α → β)
    (G : KFam (α → F2)) : KFam (β → F2) :=
  ⟨G.idx, fun k => liftI ι (G.op k)⟩

/-- **The ideal channel of the location `l` of the Steane EC gadget with verified ancillas**
(`l < 118`): the verified preparation of `|0̄⟩` on the ancilla block `1` (`0 … 37`), the verified
preparation of `|0̄⟩` on the ancilla block `2` (`38 … 75`), the transversal Hadamard turning it
into `|+̄⟩` (`76 … 82`), and the locations `2 … 36` of the Steane EC gadget (`83 … 117`). -/
noncomputable def ftGate (l : ℕ) : KFam Reg2 :=
  if l < 38 then liftK (ιV 0) (vGate l)
  else if l < 76 then liftK (ιV 1) (vGate (l - 38))
  else if l < 83 then liftK Sum.inl (KFam.unitFam (hOp (fin7 (l - 76))))
  else if l < 118 then liftK Sum.inl (ecGate (l - 81))
  else KFam.one

/-- **The qubits of the location `l` of the gadget.** -/
def ftSupp (l : ℕ) : Finset ECQ2 :=
  if l < 38 then (vSupp l).map ⟨ιV 0, ιV_injective 0⟩
  else if l < 76 then (vSupp (l - 38)).map ⟨ιV 1, ιV_injective 1⟩
  else if l < 83 then ((({(2, fin7 (l - 76))} : Finset (Fin 3 × Fin 7)).disjSum ∅)).map
    ⟨Sum.inl, Sum.inl_injective⟩
  else if l < 118 then (ecSupp (l - 81)).map ⟨Sum.inl, Sum.inl_injective⟩
  else ∅

/-- The product operators acting on the qubits of `T` of the gadget. -/
def faultSet2 (T : Finset ECQ2) : Set (Matrix Reg2 Reg2 ℂ) :=
  Set.range fun B : ECQ2 → Matrix F2 F2 ℂ => piKronecker fun q => if q ∈ T then B q else 1

/-- The environment slices of the maps at the location `l` of the gadget. -/
noncomputable def ftLocSet (F : Finset ℕ) (l : ℕ) : Set (Matrix Reg2 Reg2 ℂ) :=
  if l ∈ F then faultSet2 (ftSupp l) else Set.range (ftGate l).op

theorem prodUpTo_liftI {ι : ECQ → ECQ2} (hι : Function.Injective ι) (Z : ℕ → Matrix Reg Reg ℂ) :
    ∀ n, prodUpTo (fun t => liftI ι (Z t)) n = liftI ι (prodUpTo Z n)
  | 0 => (liftI_one ι).symm
  | n + 1 => by rw [prodUpTo_succ, prodUpTo_liftI hι Z n, ← liftI_mul hι]; rfl

/-- **The locations of a stretch of the gadget placed on `ι`**, pulled back. -/
theorem pull_block {F : Finset ℕ} {Y : ℕ → Matrix Reg2 Reg2 ℂ}
    (hY : ∀ l < 118, Y l ∈ ftLocSet F l) (off n : ℕ) (hn : off + n ≤ 118) {ι : ECQ → ECQ2}
    (hι : Function.Injective ι) (Gf : ℕ → KFam Reg) (Sf : ℕ → Finset ECQ)
    (hgate : ∀ t < n, ftGate (off + t) = liftK ι (Gf t))
    (hsupp : ∀ t < n, ftSupp (off + t) = (Sf t).map ⟨ι, hι⟩) :
    ∃ Z : ℕ → Matrix Reg Reg ℂ, (∀ t < n, Z t ∈ (if off + t ∈ F then faultSet (Sf t) else
      Set.range (Gf t).op)) ∧ prodUpTo (fun t => Y (off + t)) n = liftI ι (prodUpTo Z n) := by
  have h : ∀ t, ∃ Z : Matrix Reg Reg ℂ, t < n → Y (off + t) = liftI ι Z ∧
      Z ∈ (if off + t ∈ F then faultSet (Sf t) else Set.range (Gf t).op) := by
    intro t
    by_cases ht : t < n
    · have hm := hY (off + t) (by omega)
      rw [ftLocSet] at hm
      by_cases hF : off + t ∈ F
      · rw [ite_eq_left hF, hsupp t ht] at hm
        obtain ⟨B, hB⟩ := hm
        refine ⟨_, fun _ => ⟨?_, by rw [ite_eq_left hF]; exact ⟨fun a => B (ι a), rfl⟩⟩⟩
        rw [← hB]
        exact liftI_piKron_ite hι _ B
      · rw [ite_eq_right hF, hgate t ht] at hm
        obtain ⟨k, hk⟩ := hm
        exact ⟨(Gf t).op k, fun _ => ⟨hk.symm, by rw [ite_eq_right hF]; exact ⟨k, rfl⟩⟩⟩
    · exact ⟨0, fun h => absurd h ht⟩
  choose Z hZ using h
  refine ⟨Z, fun t ht => (hZ t ht).2, ?_⟩
  rw [← prodUpTo_liftI hι]
  exact prodUpTo_congr fun t ht => (hZ t ht).1

theorem ftGate_ver0 {t : ℕ} (ht : t < 38) : ftGate (0 + t) = liftK (ιV 0) (vGate t) := by
  rw [ftGate, ite_eq_left (by omega), zero_add]

theorem ftSupp_ver0 {t : ℕ} (ht : t < 38) :
    ftSupp (0 + t) = (vSupp t).map ⟨ιV 0, ιV_injective 0⟩ := by
  rw [ftSupp, ite_eq_left (by omega), zero_add]

theorem ftGate_ver1 {t : ℕ} (ht : t < 38) : ftGate (38 + t) = liftK (ιV 1) (vGate t) := by
  rw [ftGate, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem ftSupp_ver1 {t : ℕ} (ht : t < 38) :
    ftSupp (38 + t) = (vSupp t).map ⟨ιV 1, ιV_injective 1⟩ := by
  rw [ftSupp, ite_eq_right (by omega), ite_eq_left (by omega), Nat.add_sub_cancel_left]

theorem ftGate_had {t : ℕ} (ht : t < 7) :
    ftGate (76 + t) = liftK Sum.inl (KFam.unitFam (hOp (fin7 t))) := by
  rw [ftGate, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem ftSupp_had {t : ℕ} (ht : t < 7) :
    ftSupp (76 + t) = ((({(2, fin7 t)} : Finset (Fin 3 × Fin 7)).disjSum ∅)).map
      ⟨Sum.inl, Sum.inl_injective⟩ := by
  rw [ftSupp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left (by omega),
    Nat.add_sub_cancel_left]

theorem ftGate_ec {t : ℕ} (ht : t < 35) : ftGate (83 + t) = liftK Sum.inl (ecGate (2 + t)) := by
  rw [ftGate, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), show 83 + t - 81 = 2 + t by omega]

theorem ftSupp_ec {t : ℕ} (ht : t < 35) :
    ftSupp (83 + t) = (ecSupp (2 + t)).map ⟨Sum.inl, Sum.inl_injective⟩ := by
  rw [ftSupp, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
    ite_eq_left (by omega), show 83 + t - 81 = 2 + t by omega]

theorem steaneECOps_mono {s s' : ℕ} (h : s ≤ s') : Stab.steaneECOps s ⊆ Stab.steaneECOps s' := by
  rintro _ ⟨mA, mB, Φ, A, Kr, a, h1, h2, h3⟩
  exact ⟨mA, mB, Φ, A, Kr, a, h1, h2.trans h, h3⟩

theorem card_preimage_le (F : Finset ℕ) (off n : ℕ) :
    ((range n).filter fun t => off + t ∈ F).card ≤ F.card :=
  Finset.card_le_card_of_injOn (fun t => off + t) (fun t ht => (Finset.mem_filter.1 ht).2)
    (fun t _ t' _ h => by simpa using h)

/-! ### The slices of the gadget -/

/-- The columns of a verification on the register, ideal when `P` holds. -/
theorem liftI_blk_mem' (c : Fin 3) (P : Prop) {M : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ}
    (hM : M ∈ colSub sxV1) (hMi : P → M ∈ colSub (Submodule.span ℂ {sxInd})) :
    liftI (blkι c) M ∈ Submodule.span ℂ {N | ∃ (q : Fin 7) (e : Matrix F2 F2 ℂ) (y : Fin 7 → F2),
      (P → e = 1) ∧ N = kr (onQ (c, q) e) 1 * kr (resetV c sxInd y) 1} := by
  by_cases hP : P
  · refine Submodule.span_mono ?_ (liftI_blk_mem_ideal c (hMi hP))
    rintro _ ⟨y, rfl⟩
    exact ⟨0, 1, y, fun _ => rfl, by rw [onQ_one, kr_one, Matrix.one_mul]⟩
  · refine Submodule.span_mono ?_ (liftI_blk_mem c hM)
    rintro _ ⟨q, e, y, rfl⟩
    exact ⟨q, e, y, fun h => absurd h hP, rfl⟩

theorem sxInd_eq : ∃ k : ℂ, sxInd = k • zeta0 := by
  obtain ⟨κ, hκ, he⟩ := zeta0_eq
  exact ⟨κ⁻¹, by rw [he, smul_smul, inv_mul_cancel₀ hκ, one_smul]⟩

theorem prep1_eq (q : Fin 7) (e : Matrix F2 F2 ℂ) (y : Fin 7 → F2) :
    ∃ k : ℂ, kr (onQ (1, q) e) 1 * kr (resetV 1 sxInd y) 1 =
      k • (kr (onQ (1, q) e) 1 * prepOp 1 zeta0 y) := by
  obtain ⟨k, hk⟩ := sxInd_eq
  exact ⟨k, by rw [hk, resetV_smul, kr_smul_left, Matrix.mul_smul, prepOp]⟩

theorem prep2_eq (qh q : Fin 7) (eh e : Matrix F2 F2 ℂ) (y : Fin 7 → F2) (h : eh = 1 ∨ e = 1) :
    ∃ (k : ℂ) (q' : Fin 7) (e' : Matrix F2 F2 ℂ), (eh = 1 → e = 1 → e' = 1) ∧
      kr (hadB2 * onQ (2, qh) eh) 1 * (kr (onQ (2, q) e) 1 * kr (resetV 2 sxInd y) 1) =
        k • (kr (onQ (2, q') e') 1 * prepOp 2 zetaP y) := by
  rw [kr_mul, kr_mul, Matrix.mul_one, Matrix.mul_one]
  rcases h with rfl | rfl
  · rw [onQ_one, Matrix.mul_one]
    obtain ⟨k, hk⟩ := hadB2_prep q e y
    refine ⟨k, q, hadM * e * hadM, fun _ he => by rw [he, Matrix.mul_one, hadM_mul_self], ?_⟩
    rw [hk, kr_smul_left, prepOp, kr_mul, Matrix.mul_one]
  · rw [onQ_one, Matrix.one_mul, Matrix.mul_assoc]
    obtain ⟨k, hk⟩ := hadB2_prep qh eh y
    refine ⟨k, qh, hadM * eh * hadM, fun he _ => by rw [he, Matrix.mul_one, hadM_mul_self], ?_⟩
    rw [hk, kr_smul_left, prepOp, kr_mul, Matrix.mul_one]

/-- The slices as a linear map. -/
def vslL (a b a' b' : Fin 7 → F2) (r r' : Rg) :
    Matrix Reg Reg ℂ →ₗ[ℂ] Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ where
  toFun M := vsl a b a' b' (rslR r r' M)
  map_add' M N := by rw [rslR_add, vsl_add]
  map_smul' c M := by rw [rslR_smul, vsl_smul]; rfl

/-- **The gadget with explicit single-qubit errors on the prepared ancillas**: at most one of the
fault in the EC locations, the error `e1` on the `|0̄⟩` ancilla, the error `e2` on the copy of
`|0̄⟩` turned into `|+̄⟩` and the error `eh` of the transversal Hadamard is present. -/
theorem core_gen {s : ℕ} {FE : Finset ℕ} (hFEc : FE.card ≤ s) (hFE1 : FE.card ≤ 1) (h0 : 0 ∉ FE)
    (h1 : 1 ∉ FE) {ZE : ℕ → Matrix Reg Reg ℂ} (hZE : ∀ t < 35, ZE t ∈ locSet FE (2 + t))
    (q1 q2 qh : Fin 7) (e1 e2 eh : Matrix F2 F2 ℂ) (y1 y2 : Fin 7 → F2)
    (hcase : (e1 = 1 ∧ e2 = 1 ∧ eh = 1) ∨
      (1 ≤ s ∧ FE = ∅ ∧ ((e2 = 1 ∧ eh = 1) ∨ (e1 = 1 ∧ (eh = 1 ∨ e2 = 1)))))
    (a b a' b' : Fin 7 → F2) (r r' : Rg) :
    vsl a b a' b' (rslR r r' (prodUpTo ZE 35 * (kr (hadB2 * onQ (2, qh) eh) 1 *
      ((kr (onQ (2, q2) e2) 1 * kr (resetV 2 sxInd y2) 1) *
        (kr (onQ (1, q1) e1) 1 * kr (resetV 1 sxInd y1) 1))))) ∈
      Submodule.span ℂ (Stab.steaneECOps s) := by
  obtain ⟨k1, hk1⟩ := prep1_eq q1 e1 y1
  have hsm : ∀ (k k' : ℂ) (A B : Matrix Reg Reg ℂ),
      vsl a b a' b' (rslR r r' (prodUpTo ZE 35 * ((k • A) * (k' • B)))) =
        (k * k') • vsl a b a' b' (rslR r r' (prodUpTo ZE 35 * (A * B))) := by
    intro k k' A B
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, rslR_smul, vsl_smul, mul_comm k']
  rcases hcase with ⟨rfl, rfl, rfl⟩ | ⟨hs, hFEe, hc⟩
  · obtain ⟨k2, q', e', he', hk2⟩ := prep2_eq qh q2 1 1 y2 (Or.inl rfl)
    rw [he' rfl rfl] at hk2
    rw [← Matrix.mul_assoc (kr (hadB2 * onQ (2, qh) 1) 1), hk2, hk1, hsm]
    simp only [onQ_one, kr_one, Matrix.one_mul]
    exact Submodule.smul_mem _ _ (Submodule.span_mono (steaneECOps_mono hFEc)
      (fc_ec hFE1 h0 h1 hZE y1 y2 a b a' b' r r'))
  · have hZi : ∀ t < 35, ZE t ∈ Set.range (ecGate (2 + t)).op := fun t ht => by
      have h := hZE t ht
      rwa [locSet, ite_eq_right (by rw [hFEe]; exact Finset.notMem_empty _)] at h
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, hc'⟩
    · obtain ⟨k2, q', e', he', hk2⟩ := prep2_eq qh q2 1 1 y2 (Or.inl rfl)
      rw [he' rfl rfl] at hk2
      rw [← Matrix.mul_assoc (kr (hadB2 * onQ (2, qh) 1) 1), hk2, hk1, hsm]
      simp only [onQ_one, kr_one, Matrix.one_mul]
      exact Submodule.smul_mem _ _ (Submodule.span_mono (steaneECOps_mono hs)
        (fc_anc1 hZi q1 e1 y1 y2 a b a' b' r r'))
    · obtain ⟨k2, q', e', -, hk2⟩ := prep2_eq qh q2 eh e2 y2 hc'
      rw [← Matrix.mul_assoc (kr (hadB2 * onQ (2, qh) eh) 1), hk2, hk1, hsm]
      simp only [onQ_one, kr_one, Matrix.one_mul]
      exact Submodule.smul_mem _ _ (Submodule.span_mono (steaneECOps_mono hs)
        (fc_anc2 hZi q' e' y1 y2 a b a' b' r r'))

/-- **Theorem 12.5 for the Steane EC gadget with verified ancillas, under the plain location
count**: for every product of one operator per location of the gadget (`118` locations), ideal
outside the fault path `F` and arbitrary on the qubits of the faulty locations, with at most one
faulty location, the slices between configurations of the ancillas, the copies and the records are
combinations of Kraus operators of `steaneEC` with `#F` faults. -/
theorem ftSl_mem {F : Finset ℕ} (hF1 : F.card ≤ 1) {Y : ℕ → Matrix Reg2 Reg2 ℂ}
    (hY : ∀ l < 118, Y l ∈ ftLocSet F l) (a b a' b' : Fin 7 → F2) (r r' : Rg)
    (x x' : XQ → F2) :
    vsl a b a' b' (rslR r r' (xsl x x' (prodUpTo Y 118))) ∈
      Submodule.span ℂ (Stab.steaneECOps F.card) := by
  have hone : ∀ l l', l ∈ F → l' ∈ F → l = l' := fun l l' hl hl' =>
    Finset.card_le_one.1 hF1 l hl l' hl'
  obtain ⟨Z0, hZ0, hP0⟩ := pull_block hY 0 38 (by norm_num) (ιV_injective 0) vGate vSupp
    (fun t ht => ftGate_ver0 ht) (fun t ht => ftSupp_ver0 ht)
  obtain ⟨Z1, hZ1, hP1⟩ := pull_block hY 38 38 (by norm_num) (ιV_injective 1) vGate vSupp
    (fun t ht => ftGate_ver1 ht) (fun t ht => ftSupp_ver1 ht)
  obtain ⟨ZH, hZH, hPH⟩ := pull_block hY 76 7 (by norm_num) Sum.inl_injective
    (fun t => KFam.unitFam (hOp (fin7 t)))
    (fun t => ({(2, fin7 t)} : Finset (Fin 3 × Fin 7)).disjSum ∅)
    (fun t ht => ftGate_had ht) (fun t ht => ftSupp_had ht)
  obtain ⟨ZE, hZE, hPE⟩ := pull_block hY 83 35 (by norm_num) Sum.inl_injective
    (fun t => ecGate (2 + t)) (fun t => ecSupp (2 + t))
    (fun t ht => ftGate_ec ht) (fun t ht => ftSupp_ec ht)
  -- the fault paths of the parts
  set F0 := (range 38).filter fun t => 0 + t ∈ F with hF0def
  set F1 := (range 38).filter fun t => 38 + t ∈ F with hF1def
  set FH := (range 7).filter fun t => 76 + t ∈ F with hFHdef
  set FE := ((range 35).filter fun t => 83 + t ∈ F).map ⟨fun t => 2 + t, add_right_injective 2⟩
    with hFEdef
  have hFE : ∀ t < 35, 2 + t ∈ FE ↔ 83 + t ∈ F := fun t ht => by
    simp [hFEdef, ht]
  have hFE0 : 0 ∉ FE := by simp [hFEdef]
  have hFE1 : 1 ∉ FE := by simp [hFEdef]; omega
  have hcard : ∀ (off n : ℕ), ((range n).filter fun t => off + t ∈ F).card ≤ 1 :=
    fun off n => (card_preimage_le F off n).trans hF1
  have hFEc : FE.card ≤ F.card := by
    rw [hFEdef, Finset.card_map]
    exact card_preimage_le F 83 35
  have hZ0' : ∀ l < 38, Z0 l ∈ vLocSet F0 l := fun l hl => by
    have h := hZ0 l hl
    by_cases hl' : 0 + l ∈ F
    · rw [ite_eq_left hl'] at h
      rw [vLocSet, ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_range.2 hl, hl'⟩)]
      exact h
    · rw [ite_eq_right hl'] at h
      rw [vLocSet, ite_eq_right (show l ∉ F0 from fun h' => hl' (Finset.mem_filter.1 h').2)]
      exact h
  have hZ1' : ∀ l < 38, Z1 l ∈ vLocSet F1 l := fun l hl => by
    have h := hZ1 l hl
    by_cases hl' : 38 + l ∈ F
    · rw [ite_eq_left hl'] at h
      rw [vLocSet, ite_eq_left (Finset.mem_filter.2 ⟨Finset.mem_range.2 hl, hl'⟩)]
      exact h
    · rw [ite_eq_right hl'] at h
      rw [vLocSet, ite_eq_right (show l ∉ F1 from fun h' => hl' (Finset.mem_filter.1 h').2)]
      exact h
  have hZE' : ∀ t < 35, ZE t ∈ locSet FE (2 + t) := fun t ht => by
    have h := hZE t ht
    by_cases ht' : 83 + t ∈ F
    · rw [ite_eq_left ht'] at h
      rw [locSet, ite_eq_left ((hFE t ht).2 ht')]
      exact h
    · rw [ite_eq_right ht'] at h
      rw [locSet, ite_eq_right (fun h' => ht' ((hFE t ht).1 h'))]
      exact h
  obtain ⟨qh, eh, heh, hHst⟩ := h_stage (hcard 76 7) ZH
    (fun t ht hn => by
      have h := hZH t ht
      rw [ite_eq_right (fun h' => hn (Finset.mem_filter.2 ⟨Finset.mem_range.2 ht, h'⟩))] at h
      exact eq_of_mem_range_unitFam h)
    (fun t ht hn => by
      have h := hZH t ht
      rw [ite_eq_left (Finset.mem_filter.1 hn).2] at h
      exact h)
  -- the product of the gadget
  have hprod : prodUpTo Y 118 = liftI Sum.inl (prodUpTo ZE 35) * (liftI Sum.inl (prodUpTo ZH 7) *
      (liftI (ιV 1) (prodUpTo Z1 38) * liftI (ιV 0) (prodUpTo Z0 38))) := by
    rw [show prodUpTo Y 118 = prodUpTo Y (83 + 35) from rfl, prodUpTo_add, hPE,
      show prodUpTo Y 83 = prodUpTo Y (76 + 7) from rfl, prodUpTo_add, hPH,
      show prodUpTo Y 76 = prodUpTo Y (38 + 38) from rfl, prodUpTo_add, hP1, ← hP0]
    simp only [zero_add]
  rw [hprod, xsl_liftI_inl_mul, xsl_liftI_inl_mul, xsl_mul, hHst]
  simp only [xsl_liftI_ιV, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_sum]
  change vslL a b a' b' r r' _ ∈ _
  rw [map_sum]
  refine Submodule.sum_mem _ fun x1 _ => ?_
  rw [map_smul, map_smul]
  refine Submodule.smul_mem _ _ (Submodule.smul_mem _ _ ?_)
  -- the verifications
  have hV0 := ver_mem (hcard 0 38) hZ0' (xB 0 x1) (xC 0 x1) (xB 0 x') (xC 0 x') (xR 0 x1) (xR 0 x')
  have hV1 := ver_mem (hcard 38 38) hZ1' (xB 1 x) (xC 1 x) (xB 1 x1) (xC 1 x1) (xR 1 x) (xR 1 x1)
  have hL1 := liftI_blk_mem' 1 (∀ l < 38, l ∉ F0) hV0.1 hV0.2
  have hL2 := liftI_blk_mem' 2 (∀ l < 38, l ∉ F1) hV1.1 hV1.2
  change vslL a b a' b' r r' (prodUpTo ZE 35 * (kr (hadB2 * onQ (2, qh) eh) 1 *
    (liftI (blkι 2) _ * liftI (blkι 1) _))) ∈ _
  refine mem_of_span_of_linear (fun M2 => vslL a b a' b' r r' (prodUpTo ZE 35 *
    (kr (hadB2 * onQ (2, qh) eh) 1 * (M2 * liftI (blkι 1) _))))
    (fun A B => by simp only [Matrix.add_mul, Matrix.mul_add, map_add])
    (fun c A => by simp only [Matrix.smul_mul, Matrix.mul_smul, map_smul]) hL2 ?_
  rintro _ ⟨q2, e2, y2, he2, rfl⟩
  refine mem_of_span_of_linear (fun M1 => vslL a b a' b' r r' (prodUpTo ZE 35 *
    (kr (hadB2 * onQ (2, qh) eh) 1 * ((kr (onQ (2, q2) e2) 1 * kr (resetV 2 sxInd y2) 1) * M1))))
    (fun A B => by simp only [Matrix.mul_add, map_add])
    (fun c A => by simp only [Matrix.mul_smul, map_smul]) hL1 ?_
  rintro _ ⟨q1, e1, y1, he1, rfl⟩
  refine core_gen hFEc ((Finset.card_map _).le.trans (hcard 83 35)) hFE0 hFE1 hZE' q1 q2 qh
    e1 e2 eh y1 y2 ?_ a b a' b' r r'
  -- where the fault is
  have hpos : ∀ l ∈ F, 1 ≤ F.card := fun l hl => Finset.card_pos.2 ⟨l, hl⟩
  by_cases hf0 : ∃ l < 38, l ∈ F0
  · obtain ⟨l0, hl0, hF0l⟩ := hf0
    have hF0l' := (Finset.mem_filter.1 hF0l).2
    have hn1 : ∀ l < 38, l ∉ F1 := fun l _ h => by
      have := hone _ _ (Finset.mem_filter.1 h).2 hF0l'
      omega
    have hnH : ∀ t < 7, t ∉ FH := fun t _ h => by
      have := hone _ _ (Finset.mem_filter.1 h).2 hF0l'
      omega
    have hnE : FE = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro l hl
      rw [hFEdef] at hl
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hl
      have := hone _ _ (Finset.mem_filter.1 ht).2 hF0l'
      omega
    exact Or.inr ⟨hpos _ hF0l', hnE, Or.inl ⟨he2 hn1, heh hnH⟩⟩
  push Not at hf0
  have he1' := he1 hf0
  by_cases hf1 : ∃ l < 38, l ∈ F1
  · obtain ⟨l0, hl0, hF1l⟩ := hf1
    have hF1l' := (Finset.mem_filter.1 hF1l).2
    have hnH : ∀ t < 7, t ∉ FH := fun t _ h => by
      have := hone _ _ (Finset.mem_filter.1 h).2 hF1l'
      omega
    have hnE : FE = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro l hl
      rw [hFEdef] at hl
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hl
      have := hone _ _ (Finset.mem_filter.1 ht).2 hF1l'
      omega
    exact Or.inr ⟨hpos _ hF1l', hnE, Or.inr ⟨he1', Or.inl (heh hnH)⟩⟩
  push Not at hf1
  have he2' := he2 hf1
  by_cases hfH : ∃ t < 7, t ∈ FH
  · obtain ⟨t0, ht0, hFHt⟩ := hfH
    have hFHt' := (Finset.mem_filter.1 hFHt).2
    have hnE : FE = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro l hl
      rw [hFEdef] at hl
      obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hl
      have := hone _ _ (Finset.mem_filter.1 ht).2 hFHt'
      omega
    exact Or.inr ⟨hpos _ hFHt', hnE, Or.inr ⟨he1', Or.inr he2'⟩⟩
  push Not at hfH
  exact Or.inl ⟨he1', he2', heh hfH⟩

/-! ### The gadget on the block with its environments -/

/-- **A realization of the Steane EC gadget with verified ancillas, with block-local faults
confined to `F`** (Definitions 10.2, 10.3 with a persistent environment `Eb` per qubit of the
level below): the maps `f (a0 + l)` of the `118` locations `l` act on the qubits of the location
and their environments, and outside `F` they are ideal locations of their channels. -/
structure FTReal (Eb : Type) [Fintype Eb] [DecidableEq Eb] (F : Finset ℕ) where
  /-- The maps at the locations of the level below. -/
  f : ℕ → KFam (Reg2 × (ECQ2 → Eb))
  /-- The first location of the gadget. -/
  a0 : ℕ
  /-- Every location acts on its qubits and their environments. -/
  loc_local : ∀ l < 118, ∀ k, IsBlockLocal ((f (a0 + l)).op k) (ftSupp l)
  /-- The locations outside `F` are ideal locations of their channels. -/
  loc_ideal : ∀ l < 118, l ∉ F → KFam.IdealOn (ftGate l) (f (a0 + l))

/-- **The gadget of a realization**: the composition of its `118` locations. -/
noncomputable def FTReal.gad {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ}
    (R : FTReal Eb F) : KFam (Reg2 × (ECQ2 → Eb)) :=
  KFam.chain R.f R.a0 118

theorem esl_ftLoc_mem {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ} (R : FTReal Eb F)
    {l : ℕ} (hl : l < 118) (k : (R.f (R.a0 + l)).idx) (e e' : ECQ2 → Eb) :
    esl e e' ((R.f (R.a0 + l)).op k) ∈ Submodule.span ℂ (ftLocSet F l) := by
  by_cases hF : l ∈ F
  · rw [ftLocSet, ite_eq_left hF, faultSet2, HilbertMB.SteaneCh.span_range_piKronecker_ite]
    exact DepthOne.isSupportedOn_esl (R.loc_local l hl k) e e'
  · rw [ftLocSet, ite_eq_right hF]
    obtain ⟨lab, A, hK, -⟩ := R.loc_ideal l hl hF
    rw [hK k, esl_kron]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨lab k, rfl⟩)

theorem esl_ftGad_mem {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ} (R : FTReal Eb F)
    (p : R.gad.idx) (e e' : ECQ2 → Eb) :
    esl e e' (R.gad.op p) ∈ Submodule.span ℂ (prodSet (ftLocSet F) 118) :=
  esl_chain_mem R.f R.a0 (ftLocSet F) 118 (fun _ hl k e e' => esl_ftLoc_mem R hl k e e') 118
    le_rfl p e e'

/-- The register of the gadget other than the data qubits: the ancilla blocks, the classical
registers, the qubits of the verifications and the environments of all the qubits. -/
abbrev EnvE2 (Eb : Type) : Type := ((Fin 7 → F2) × (Fin 7 → F2) × Rg × (XQ → F2)) × (ECQ2 → Eb)

noncomputable instance (Eb : Type) : DecidableEq (EnvE2 Eb) := Classical.decEq _

/-- The register of the level below as the data qubits of the block times the rest. -/
def blkEquiv2 (Eb : Type) : (Fin 7 → F2) × EnvE2 Eb ≃ Reg2 × (ECQ2 → Eb) where
  toFun p := (Sum.elim (Sum.elim (gl p.1 p.2.1.1 p.2.1.2.1) p.2.1.2.2.1) p.2.1.2.2.2, p.2.2)
  invFun σ := (b0 (σ.1 ∘ Sum.inl ∘ Sum.inl), ((b1 (σ.1 ∘ Sum.inl ∘ Sum.inl),
    b2 (σ.1 ∘ Sum.inl ∘ Sum.inl), σ.1 ∘ Sum.inl ∘ Sum.inr, σ.1 ∘ Sum.inr), σ.2))
  left_inv p := by
    obtain ⟨d, ⟨a, b, r, x⟩, e⟩ := p
    simp [Function.comp_def]
  right_inv σ := by
    obtain ⟨v, e⟩ := σ
    simp only [Prod.mk.injEq, and_true]
    rw [gl_b]
    funext q
    rcases q with q | q
    · rcases q with q | q <;> rfl
    · rfl

/-- An operator of the level below, on the data qubits of the block times the rest. -/
def blkOp2 {Eb : Type} (N : Matrix (Reg2 × (ECQ2 → Eb)) (Reg2 × (ECQ2 → Eb)) ℂ) :
    Matrix ((Fin 7 → F2) × EnvE2 Eb) ((Fin 7 → F2) × EnvE2 Eb) ℂ :=
  N.submatrix (blkEquiv2 Eb) (blkEquiv2 Eb)

theorem esl_blkOp2 {Eb : Type} (N : Matrix (Reg2 × (ECQ2 → Eb)) (Reg2 × (ECQ2 → Eb)) ℂ)
    (a b a' b' : Fin 7 → F2) (r r' : Rg) (x x' : XQ → F2) (e e' : ECQ2 → Eb) :
    esl ((a, b, r, x), e) ((a', b', r', x'), e') (blkOp2 N) =
      vsl a b a' b' (rslR r r' (xsl x x' (esl e e' N))) :=
  rfl

theorem xsl_add (x x' : XQ → F2) (M N : Matrix Reg2 Reg2 ℂ) :
    xsl x x' (M + N) = xsl x x' M + xsl x x' N := by
  ext
  rfl

theorem xsl_smul (x x' : XQ → F2) (c : ℂ) (M : Matrix Reg2 Reg2 ℂ) :
    xsl x x' (c • M) = c • xsl x x' M := by
  ext
  rfl

/-- **The hypothesis of `Stab.steaneEC_envExt_isECb` for the gadget with verified ancillas**:
for every realization with block-local faults on at most one location (any location, preparations
included), the slices of every Kraus operator of the gadget between configurations of the ancillas,
the records, the verification qubits and the environments are combinations of Kraus operators of
`steaneEC` with as many faulty locations. -/
theorem esl_ftGad_mem_steaneECOps {Eb : Type} [Fintype Eb] [DecidableEq Eb] {F : Finset ℕ}
    (R : FTReal Eb F) (hF1 : F.card ≤ 1) (p : R.gad.idx) (u u' : EnvE2 Eb) :
    esl u u' (blkOp2 (R.gad.op p)) ∈ Submodule.span ℂ (Stab.steaneECOps F.card) := by
  obtain ⟨⟨a, b, r, x⟩, e⟩ := u
  obtain ⟨⟨a', b', r', x'⟩, e'⟩ := u'
  rw [esl_blkOp2]
  have h := esl_ftGad_mem R p e e'
  generalize esl e e' (R.gad.op p) = M at h
  induction h using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨Y, hY, rfl⟩ := hy
    exact ftSl_mem hF1 hY a b a' b' r r' x x'
  | zero =>
    have : vsl a b a' b' (rslR r r' (xsl x x' 0)) = 0 := by ext; rfl
    rw [this]
    exact Submodule.zero_mem _
  | add y z _ _ hy hz =>
    rw [xsl_add, rslR_add, vsl_add]
    exact Submodule.add_mem _ hy hz
  | smul c y _ hy =>
    rw [xsl_smul, rslR_smul, vsl_smul]
    exact Submodule.smul_mem _ c hy

/-- **Theorem 12.5 for the Steane EC gadget with fault-tolerant (verified) ancilla preparation,
written as channel locations of the level below, under the plain location count** (Definitions
10.2, 10.3, 10.17, 10.18, `t = 1`): every Kraus operator of every realization with block-local
faults confined to `F` satisfies the decoded ECRP and ECCP of the Steane code, with the ancillas,
the records, the verification qubits and the environments in the syndrome register, with the fault
count `#F` — a faulty preparation counts as one fault. -/
theorem ftGad_isECb {κ : Type} [Fintype κ] [DecidableEq κ] {Fr : Steane713.code.Frame (Fin 1) κ}
    {z : Fr.toLogicalFrame.ZeroState} (hMin : Fr.IsMinWeight) {Eb : Type} [Fintype Eb]
    [DecidableEq Eb] (e₀ : EnvE2 Eb) {F : Finset ℕ} (R : FTReal Eb F) (p : R.gad.idx) :
    ((Stab.blockCode Fr z).envExt (EnvE2 Eb) e₀).IsECb 1 (blkOp2 (R.gad.op p)) F.card := by
  by_cases hF : F.card ≤ 1
  · exact Stab.steaneEC_envExt_isECb hMin e₀ fun u u' => esl_ftGad_mem_steaneECOps R hF p u u'
  · exact isECb_of_lt _ (t := 1) (by omega) _

/-! ### The ideal locations act on their qubits; a realization exists -/

/-- **The ideal channels of the verified preparation act on the qubits of their locations.** -/
theorem vGate_local {l : ℕ} (hl : l < 38) (k : (vGate l).idx) :
    ManyBody.IsSupportedOn ((vGate l).op k) (vSupp l) := by
  by_cases hp : l < 3
  · obtain ⟨c, rfl⟩ : ∃ c : Fin 3, l = c.val := ⟨⟨l, hp⟩, rfl⟩
    rw [vSupp_prep]
    revert k
    rw [vGate_prep]
    intro k
    exact kr_isSupportedOn (resetV_isSupportedOn _ _ _) (ManyBody.isSupportedOn_one _)
  by_cases hc1 : l < 10
  · obtain ⟨t, rfl⟩ : ∃ t, l = 3 + t := ⟨l - 3, by omega⟩
    rw [vSupp_cxB (by omega)]
    revert k
    rw [vGate_cxB (by omega)]
    intro k
    exact cxOp_isSupportedOn _ _ _
  by_cases hc2 : l < 17
  · obtain ⟨t, rfl⟩ : ∃ t, l = 10 + t := ⟨l - 10, by omega⟩
    rw [vSupp_cxC (by omega)]
    revert k
    rw [vGate_cxC (by omega)]
    intro k
    exact cxOp_isSupportedOn _ _ _
  by_cases hc3 : l < 31
  · obtain ⟨t, rfl⟩ : ∃ t, l = 17 + t := ⟨l - 17, by omega⟩
    rw [vSupp_meas (by omega)]
    revert k
    rw [vGate_meas (by omega)]
    intro k
    exact isSupportedOn_zmeasOp _ _ _
  · obtain ⟨t, rfl⟩ : ∃ t, l = 31 + t := ⟨l - 31, by omega⟩
    rw [vSupp_corr (by omega)]
    revert k
    rw [vGate_corr (by omega)]
    intro k
    exact isSupportedOn_vcorrOp _

/-- **The ideal channels of the gadget act on the qubits of their locations.** -/
theorem ftGate_local {l : ℕ} (hl : l < 118) (k : (ftGate l).idx) :
    ManyBody.IsSupportedOn ((ftGate l).op k) (ftSupp l) := by
  by_cases h0 : l < 38
  · obtain ⟨t, rfl⟩ : ∃ t, l = 0 + t := ⟨l, by omega⟩
    rw [ftSupp_ver0 (by omega)]
    revert k
    rw [ftGate_ver0 (by omega)]
    intro k
    exact isSupportedOn_liftI _ (vGate_local (by omega) k)
  by_cases h1 : l < 76
  · obtain ⟨t, rfl⟩ : ∃ t, l = 38 + t := ⟨l - 38, by omega⟩
    rw [ftSupp_ver1 (by omega)]
    revert k
    rw [ftGate_ver1 (by omega)]
    intro k
    exact isSupportedOn_liftI _ (vGate_local (by omega) k)
  by_cases h2 : l < 83
  · obtain ⟨t, rfl⟩ : ∃ t, l = 76 + t := ⟨l - 76, by omega⟩
    rw [ftSupp_had (by omega)]
    revert k
    rw [ftGate_had (by omega)]
    intro k
    exact isSupportedOn_liftI _ (isSupportedOn_hOp _)
  · obtain ⟨t, rfl⟩ : ∃ t, l = 83 + t := ⟨l - 83, by omega⟩
    rw [ftSupp_ec (by omega)]
    revert k
    rw [ftGate_ec (by omega)]
    intro k
    exact isSupportedOn_liftI _ (ecGate_local (by omega) k)

/-- **The fault-free realization of the gadget** (every location its ideal channel, the
environments untouched); it is a realization with faults confined to any `F`. -/
noncomputable def idealFTReal (Eb : Type) [Fintype Eb] [DecidableEq Eb] (F : Finset ℕ) :
    FTReal Eb F where
  f l := KFam.extOne (ftGate l)
  a0 := 0
  loc_local l hl := by
    rw [Nat.zero_add]
    exact fun k => isBlockLocal_kronecker (ftGate_local hl k) (ManyBody.isSupportedOn_one _)
  loc_ideal l _ _ := by
    rw [Nat.zero_add]
    exact KFam.idealOn_extOne _

/-- **Non-vacuity**: the fault-free realization satisfies the ECRP and ECCP with no fault, for the
Steane code of the depth-one tower. -/
theorem idealFTReal_isECb (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : EnvE2 Eb)
    (p : (idealFTReal Eb ∅).gad.idx) :
    ((Stab.blockCode DepthOne.sFrame DepthOne.sZero).envExt (EnvE2 Eb) e₀).IsECb 1
      (blkOp2 ((idealFTReal Eb ∅).gad.op p)) 0 :=
  ftGad_isECb DepthOne.sFrame_isMinWeight e₀ (idealFTReal Eb ∅) p

/-- **Non-vacuity with one fault anywhere**: the ideal realization is also a realization with the
fault path `{l}` for any location `l`, faulty preparations included, and satisfies the ECRP and
ECCP with one fault. -/
theorem idealFTReal_isECb_one (Eb : Type) [Fintype Eb] [DecidableEq Eb] (e₀ : EnvE2 Eb)
    (l : ℕ) (p : (idealFTReal Eb {l}).gad.idx) :
    ((Stab.blockCode DepthOne.sFrame DepthOne.sZero).envExt (EnvE2 Eb) e₀).IsECb 1
      (blkOp2 ((idealFTReal Eb {l}).gad.op p)) 1 := by
  simpa using ftGad_isECb DepthOne.sFrame_isMinWeight e₀ (idealFTReal Eb {l}) p

end SteaneCh

end HilbertMB
