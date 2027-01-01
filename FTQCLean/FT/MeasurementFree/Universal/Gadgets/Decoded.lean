/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.ECB
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Spec

/-!
# Blocks of bits and of qubits in decoded coordinates (Section 15.3.1)

The data wires of a block carry the repetition code of seven bits or the 7-qubit code (Gottesman,
Section 15.3.1). In the decoded coordinates `(x, σ)`, the logical value and the syndrome, the
filters of both codes are diagonal, and the decoder of the repetition code relabels the words.
This file records these facts and their consequences for operators on several blocks: the entries
of a decoded operator between words of the repetition code (`MFGad.fDec_conj_apply`), and the form
of an operator that moves the logical values by a map of configurations
(`MFGad.exists_eq_sum_permM_projOn`).

## Main statements

* `MFGad.exists_bad_of_repWt`, `MFGad.repWt_maj7_of_agree`: words within one error of a repeated
  bit.
* `MFGad.one_kronecker_fFilt_eq_diagonal`, `MFGad.one_kronecker_repCode_filt`,
  `MFGad.one_kronecker_sCodeF_filt`: the filters are diagonal.
* `MFGad.fDec_conj_apply`, `MFGad.exists_eq_sum_permM_projOn`.
* `MFGad.isGab_sCodeF`: the gadget properties of the Steane code, with one logical wire.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290), Definitions 10.10, 10.11, 10.17, 10.18.
-/

open Finset Matrix
open scoped Kronecker

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

/-! ### Words of the repetition code -/

set_option maxRecDepth 20000 in
/-- A syndrome of the repetition code of weight at most one is that of a word differing from a
repeated word in at most the bit `i₀`. -/
theorem exists_of_repWt_le_one : ∀ s : Fin 6 → F2, repWt s ≤ 1 →
    ∃ i₀ : Fin 7, ∀ i : Fin 6, i.succ ≠ i₀ → s i = if i₀ = 0 then 1 else 0 := by
  decide

/-- **A word of syndrome weight at most one agrees with its majority outside one bit.** -/
theorem exists_eq_maj7_of_repWt_le_one {d : Fin 7 → F2} (h : repWt (syn7 d) ≤ 1) :
    ∃ i₀, ∀ i, i ≠ i₀ → d i = maj7 d := by
  obtain ⟨i₀, hi₀⟩ := exists_of_repWt_le_one _ h
  have key : ∀ i, i ≠ i₀ → d i = d 0 + if i₀ = 0 then 1 else 0 := by
    intro i hi
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
    · rw [ite_eq_right (Ne.symm hi), add_zero]
    · have hj : d j.succ + d 0 = _ := hi₀ j hi
      rw [← hj, add_comm (d j.succ), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]
  exact ⟨i₀, fun i hi => (key i hi).trans (maj7_eq_of_ne key).symm⟩

/-- **A word of syndrome weight at most `m ≤ 1` agrees with its majority outside at most `m`
bits.** -/
theorem exists_bad_of_repWt {d : Fin 7 → F2} {m : ℕ} (hm : m ≤ 1) (h : repWt (syn7 d) ≤ m) :
    ∃ Fd : Finset (Fin 7), Fd.card ≤ m ∧ ∀ i, i ∉ Fd → d i = maj7 d := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hm with rfl | rfl
  · have h0 := eq_of_repWt_syn7 h
    have hm : maj7 d = d 0 := by
      rw [show d = fun _ => d 0 from funext h0, maj7_const]
    exact ⟨∅, le_rfl, fun i _ => (h0 i).trans hm.symm⟩
  · obtain ⟨i₀, hi₀⟩ := exists_eq_maj7_of_repWt_le_one h
    exact ⟨{i₀}, (Finset.card_singleton i₀).le, fun i hi => hi₀ i (by simpa using hi)⟩

/-- **A word agreeing with a repeated bit `c` outside at most one bit** has syndrome weight at
most the number of exceptions, and majority `c`. -/
theorem repWt_maj7_of_agree {d : Fin 7 → F2} {c : F2} {Fo : Finset (Fin 7)} (hFo : Fo.card ≤ 1)
    (h : ∀ i, i ∉ Fo → d i = c) : repWt (syn7 d) ≤ Fo.card ∧ maj7 d = c := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hFo with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    have hd : d = fun _ => c := funext fun i => h i (Finset.notMem_empty i)
    subst hd
    exact ⟨(repWt_syn7_const c).le, maj7_const c⟩
  · obtain ⟨j₀, rfl⟩ := Finset.card_eq_one.1 h1
    have h' : ∀ i, i ≠ j₀ → d i = c := fun i hi => h i (by simpa using hi)
    exact ⟨(repWt_syn7_le_one h').trans (by simp), maj7_eq_of_ne h'⟩

/-! ### Several blocks in decoded coordinates -/

section Blocks

/-- **The filters of several blocks, each diagonal in decoded coordinates, are diagonal.** -/
theorem one_kronecker_fFilt_eq_diagonal {B Y Lb Rb : Type} [Fintype B] [DecidableEq B]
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

/-- **A sum over the configurations of blocks, with weights forcing every block but `q` to the
configuration `φ`**, is a sum over the configurations of the block `q`. -/
theorem sum_prod_update {B Y : Type} [Fintype B] [DecidableEq B] [Fintype Y] [DecidableEq Y]
    (q : B) (φ : B → Y) (g : B → Y → ℂ)
    (hg : ∀ w, w ≠ q → ∀ y, g w y = if y = φ w then 1 else 0) (F : (B → Y) → ℂ) :
    ∑ z : B → Y, (∏ w, g w (z w)) * F z = ∑ y, g q y * F (Function.update φ q y) := by
  have h1 : ∀ z : B → Y, (∏ w, g w (z w)) * F z =
      if z = Function.update φ q (z q) then g q (z q) * F z else 0 := by
    intro z
    rw [← Finset.mul_prod_erase univ _ (mem_univ q)]
    split_ifs with hz
    · have h : ∏ w ∈ univ.erase q, g w (z w) = 1 := Finset.prod_eq_one fun w hw => by
        have hw' : z w = φ w := by
          rw [congrFun hz w, Function.update_of_ne (ne_of_mem_erase hw)]
        rw [hg w (ne_of_mem_erase hw), ite_eq_left hw']
      rw [h, mul_one]
    · have : ∃ w, w ≠ q ∧ z w ≠ φ w := by
        by_contra hc
        push Not at hc
        refine hz (funext fun w => ?_)
        by_cases hw : w = q
        · subst hw
          rw [Function.update_self]
        · rw [Function.update_of_ne hw]
          exact hc w hw
      obtain ⟨w, hw, hne⟩ := this
      rw [Finset.prod_eq_zero (mem_erase.2 ⟨hw, mem_univ w⟩)
        (by rw [hg w hw, ite_eq_right hne]), mul_zero, zero_mul]
  simp only [h1]
  rw [← Finset.sum_filter]
  have hf : univ.filter (fun z : B → Y => z = Function.update φ q (z q)) =
      univ.image (Function.update φ q) := by
    ext z
    simp only [mem_filter, mem_univ, true_and, mem_image]
    constructor
    · intro hz
      exact ⟨z q, hz.symm⟩
    · rintro ⟨y, rfl⟩
      rw [Function.update_self]
  rw [hf, Finset.sum_image fun y _ y' _ h => Function.update_injective φ q h]
  simp only [Function.update_self]

/-- **The decoded entries of an operator on blocks decoded by bijections off the block `q`**:
the entries of the decoded operator of the block `q` between the configurations of the other
blocks given by the decoded registers. -/
theorem fDec_conj_apply {B Y Lb Rb : Type} [Fintype B] [DecidableEq B] [Fintype Y]
    [DecidableEq Y] [Fintype Lb] [DecidableEq Lb] [Fintype Rb] [DecidableEq Rb]
    (Q : B → BlockCode Y Lb Rb) (q : B) (φ : B → Lb × Rb → Y)
    (hφ : ∀ w, w ≠ q → ∀ x y, (Q w).D x y = if y = φ w x then 1 else 0)
    (Op : Matrix (B → Y) (B → Y) ℂ) (u' u : (B → Lb) × (B → Rb)) :
    (BlockCode.fDec Q * Op * (BlockCode.fDec Q)ᴴ) u' u =
      ((Q q).D * Matrix.of (fun y' y => Op (Function.update (fun w => φ w (u'.1 w, u'.2 w)) q y')
        (Function.update (fun w => φ w (u.1 w, u.2 w)) q y)) * (Q q).Dᴴ)
        (u'.1 q, u'.2 q) (u.1 q, u.2 q) := by
  have e1 : ∀ x z, BlockCode.fDec Q x z = ∏ w, (Q w).D (x.1 w, x.2 w) (z w) := fun _ _ => rfl
  simp only [Matrix.mul_apply, conjTranspose_apply, of_apply, e1]
  have inner : ∀ z, ∑ z', (∏ w, (Q w).D (u'.1 w, u'.2 w) (z' w)) * Op z' z =
      ∑ y', (Q q).D (u'.1 q, u'.2 q) y' *
        Op (Function.update (fun w => φ w (u'.1 w, u'.2 w)) q y') z :=
    fun z => sum_prod_update q (fun w => φ w (u'.1 w, u'.2 w))
      (fun w y => (Q w).D (u'.1 w, u'.2 w) y) (fun w hw y => hφ w hw _ y) (fun z' => Op z' z)
  simp only [inner]
  have outer := sum_prod_update q (fun w => φ w (u.1 w, u.2 w))
    (fun w y => star ((Q w).D (u.1 w, u.2 w) y))
    (fun w hw y => by rw [hφ w hw]; split_ifs <;> simp)
    (fun z => ∑ y', (Q q).D (u'.1 q, u'.2 q) y' *
      Op (Function.update (fun w => φ w (u'.1 w, u'.2 w)) q y') z)
  calc _ = ∑ z : B → Y, (∏ w, star ((Q w).D (u.1 w, u.2 w) (z w))) *
        ∑ y', (Q q).D (u'.1 q, u'.2 q) y' *
          Op (Function.update (fun w => φ w (u'.1 w, u'.2 w)) q y') z := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [star_prod, mul_comm]
    _ = _ := by
          rw [outer]
          exact Finset.sum_congr rfl fun y _ => mul_comm _ _

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **An operator on blocks that moves the logical values by `π`, acting on the blocks of `T`,
is a sum over the values of `T` of the gate `π` reading them, times operators on the
syndromes.** -/
theorem exists_eq_sum_permM_projOn {R : Type} {T : Finset W} {π : (W → F2) → W → F2}
    (hπoff : ∀ x w, w ∉ T → π x w = x w)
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

end Blocks

/-! ### The two codes of the data wires -/

section Codes

/-- The decoder of the repetition code relabels the words. -/
theorem repCode_D_apply (x : F2 × (MemTower.κS → F2)) (d : Fin 7 → F2) :
    repCode.D x d = if d = repEq.symm x then 1 else 0 := by
  change (1 : Matrix (F2 × (MemTower.κS → F2)) (F2 × (MemTower.κS → F2)) ℂ) x (repEq d) = _
  rw [Matrix.one_apply]
  exact if_congr (by rw [Equiv.eq_symm_apply]; exact eq_comm) rfl rfl

/-- A word of the repetition code decoded to `x` has majority `x.1` and syndrome `x.2`. -/
theorem maj7_syn7_repEq_symm (x : F2 × (MemTower.κS → F2)) :
    maj7 (repEq.symm x) = x.1 ∧ syn7 (repEq.symm x) = synE.symm x.2 := by
  have h : ((maj7 (repEq.symm x), synE (syn7 (repEq.symm x))) : F2 × (MemTower.κS → F2)) = x :=
    repEq.apply_symm_apply x
  refine ⟨congrArg Prod.fst h, ?_⟩
  rw [← congrArg Prod.snd h]
  exact (synE.symm_apply_apply _).symm

/-- The filters of the repetition code are diagonal in decoded coordinates. -/
theorem one_kronecker_repCode_filt (m : ℕ) :
    (1 : Matrix F2 F2 ℂ) ⊗ₖ repCode.filt m =
      diagonal fun x => if repWt (synE.symm x.2) ≤ m then 1 else 0 := by
  ext ⟨l, σ⟩ ⟨l', σ'⟩
  simp [repCode, BlockCode.ofDecoding_filt, Matrix.one_apply, diagonal_apply]
  split_ifs <;> simp_all

/-- The filters of the Steane code are diagonal in decoded coordinates. -/
theorem one_kronecker_sCodeF_filt (m : ℕ) :
    (1 : Matrix F2 F2 ℂ) ⊗ₖ MemTower.sCodeF.filt m =
      diagonal fun x => if ∃ E : Pauli (Fin 7), E.weight ≤ m ∧
        Pauli.syndrome DepthOne.sFrame.gen E = x.2 then 1 else 0 := by
  ext ⟨l, σ⟩ ⟨l', σ'⟩
  simp [MemTower.sCodeF_filt, Stab.blockCode, Pauli.syndromeFilter, Matrix.one_apply,
    diagonal_apply]
  split_ifs <;> simp_all

/-- **The gadget properties of the Steane code, with the logical register as `F2`.** -/
theorem isGab_sCodeF {t : ℕ} {U : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ}
    {N : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} {s : ℕ} (h : DepthOne.sCode.IsGab t U N s) :
    MemTower.sCodeF.IsGab t (U.submatrix MemTower.eF MemTower.eF) N s := by
  set E : F2 × (MemTower.κS → F2) ≃ (Fin 1 → F2) × (MemTower.κS → F2) :=
    Equiv.prodCongr MemTower.eF (Equiv.refl _)
  have hconj : MemTower.sCodeF.D * N * MemTower.sCodeF.Dᴴ =
      (DepthOne.sCode.D * N * DepthOne.sCode.Dᴴ).submatrix E E := by
    ext x y
    exact MemTower.mul_mul_conjTranspose_submatrix DepthOne.sCode.D N E x y
  have hfilt : ∀ m, (1 : Matrix F2 F2 ℂ) ⊗ₖ MemTower.sCodeF.filt m =
      ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ DepthOne.sCode.filt m).submatrix E E := by
    intro m
    ext ⟨x, σ⟩ ⟨x', σ'⟩
    simp only [kroneckerMap_apply, submatrix_apply, E, Equiv.prodCongr_apply, Equiv.coe_refl,
      Prod.map_apply, id_eq, Matrix.one_apply, MemTower.eF.injective.eq_iff]
    rfl
  refine ⟨fun r hr => ?_, fun r hr => ?_⟩
  · rw [hconj, hfilt, hfilt, submatrix_mul_equiv, submatrix_mul_equiv, submatrix_mul_equiv,
      h.prop r hr]
  · obtain ⟨A, hA⟩ := h.correct r hr
    refine ⟨A, ?_⟩
    rw [hconj, hfilt, submatrix_mul_equiv, hA]
    ext ⟨x, σ⟩ ⟨x', σ'⟩
    rfl

end Codes

end MFGad

end HilbertMB
