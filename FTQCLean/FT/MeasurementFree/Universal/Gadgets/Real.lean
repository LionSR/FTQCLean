/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Coh
import FTQCLean.FT.MeasurementFree.Universal.TwoCode.InitialState
/-!
# Correct gadgets, the error correction of the bits up to phases

`WGad.Correct` asks that the EC gadget of a block holding a bit satisfies the ECCP with the
logical identity. No EC gadget made of classical gates does: its locations read the bits, and a
location that is ideal up to operators diagonal in the bits it reads may apply a phase depending
on the encoded bit (Gottesman, Section 15.3.1, p. 287: phase errors on the classical data do not
matter, and the classical code does not correct them).

This file states the hypothesis that can be satisfied (`WGad.CorrectD`): the EC gadget of a
block of bits satisfies the ECRP and the ECCP up to operators diagonal in the encoded bit
(`BlockCode.IsECd`). The ideal channel of every location reads the bits it acts on
(`WLoc.clProj_mul_fam_mem_span`), so good rectangles are still correct up to the labels.

## Main definitions

* `WGad.CorrectD`: the gadgets are correct, the EC gadgets of the bits up to phases.

## Main statements

* `WGad.Correct.correctD`, `WLoc.clProj_mul_fam_mem_span`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 15.3.1 (pp. 286–290, Figures 15.4, 15.5), Definitions 10.2, 10.3, 10.5,
10.6, 10.17, 10.18, Theorems 10.4, 14.1, 14.6, eq. (14.49), Lemma 14.5.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace WGad

variable {W X : Type} [Fintype W] [DecidableEq W] [Fintype X] [DecidableEq X] (G : WGad W X)

/-- **The gadgets are correct for the codes `Wc` with at most `t` faults, the EC gadgets of
the bits up to phases** (Gottesman, Definitions 10.10, 10.11, 10.17, 10.18 with
Section 15.3.1): as `WGad.Correct`, except that the chain of the locations of the EC gadget of
a block of bits satisfies the ECRP and the ECCP up to operators diagonal in the encoded bit;
the EC gadget of a block of a qubit satisfies the ECRP and the ECCP. -/
structure CorrectD {Rb : Type} [Fintype Rb] [DecidableEq Rb] {R : Bool → Prop} (Wc : WCode X Rb R)
    (bit : W → Bool) (dom : Set (WLoc W)) (t : ℕ) : Prop where
  ec : ∀ (b : Bool) {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e₀ : X → Eb)
    (f : ℕ → KFam ((X → F2) × (X → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l < G.N, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.ec b l).supp) →
    (∀ l < G.N, l ∉ F → KFam.CohIdealOn (G.ec b l).fam (f (a0 + l))) →
    ∀ p, ((Wc.code b).envExt (X → Eb) e₀).IsECd t ((KFam.chain f a0 G.N).op p) F.card ∧
      (b = false →
        ((Wc.code b).envExt (X → Eb) e₀).IsECb t ((KFam.chain f a0 G.N).op p) F.card)
  gad : ∀ k ∈ dom, ∀ {Eb : Type} [Fintype Eb] [DecidableEq Eb] (e : W × X → Eb)
    (f : ℕ → KFam ((W × X → F2) × (W × X → Eb))) (a0 : ℕ) (F : Finset ℕ),
    (∀ l ≤ G.M, ∀ x, IsBlockLocal ((f (a0 + l)).op x) (G.gad k l).supp) →
    (∀ l ≤ G.M, l ∉ F → KFam.CohIdealOn (G.gad k l).fam (f (a0 + l))) →
    ∀ p, BlockCode.IsGaCoh (envCodes Wc.code bit e) t k.supp k.fam
      (CompiledEC.gOp ((KFam.chain f a0 (G.M + 1)).op p)) F.card

variable {G} in
/-- Correct gadgets are correct with the EC gadgets of the bits up to phases. -/
theorem Correct.correctD {Rb : Type} [Fintype Rb] [DecidableEq Rb] {R : Bool → Prop}
    {Wc : WCode X Rb R}
    {bit : W → Bool} {dom : Set (WLoc W)} {t : ℕ} (h : G.Correct Wc bit dom t) :
    G.CorrectD Wc bit dom t :=
  ⟨fun b _ _ _ e₀ f a0 F h1 h2 p =>
    ⟨(h.ec b e₀ f a0 F h1 h2 p).isECd, fun _ => h.ec b e₀ f a0 F h1 h2 p⟩, h.gad⟩

end WGad

namespace WLoc

variable {W : Type} [Fintype W] [DecidableEq W]

/-- **A projector on the values of the classical wires of `S`, times an operator whose
transitions all end in one value of these wires, is the operator or `0`**: if every nonzero
entry of `M` has a row `σ` agreeing with `v` on the bits of `S`, then `P_u M` is `M` (if `v`
agrees with `u` there) or `0`. -/
theorem clProj_mul_mem_span_of {bit : W → Bool} {S : Finset W} (u : W → F2)
    {M : Matrix (W → F2) (W → F2) ℂ} {sp : Submodule ℂ (Matrix (W → F2) (W → F2) ℂ)}
    (hM : M ∈ sp) (v : W → F2)
    (h : ∀ σ τ, M σ τ ≠ 0 → ∀ b ∈ S, bit b = true → σ b = v b) :
    BlockCode.clProj bit S u * M ∈ sp := by
  by_cases hP : ∀ b ∈ S, bit b = true → v b = u b
  · convert hM using 1
    ext σ τ
    rw [BlockCode.clProj, Matrix.diagonal_mul]
    by_cases h0 : M σ τ = 0
    · rw [h0, mul_zero]
    · rw [ite_eq_left fun b hb hbit => (h σ τ h0 b hb hbit).trans (hP b hb hbit), one_mul]
  · convert sp.zero_mem using 1
    ext σ τ
    rw [BlockCode.clProj, Matrix.diagonal_mul, Matrix.zero_apply]
    by_cases h0 : M σ τ = 0
    · rw [h0, mul_zero]
    · refine (ite_eq_right fun hp => hP fun b hb hbit => ?_).symm ▸ zero_mul _
      exact (h σ τ h0 b hb hbit).symm.trans (hp b hb hbit)

/-- **The ideal channel of a location reads the bits it acts on**: the projector on any values
of the bits of the location, after a Kraus operator of the location, is a combination of the
Kraus operators of the location (the operator itself or `0`). -/
theorem clProj_mul_fam_mem_span {bit : W → Bool} {k : WLoc W} (h : k.Ok bit) (u : W → F2)
    (g : k.fam.idx) :
    BlockCode.clProj bit k.supp u * k.fam.op g ∈ Submodule.span ℂ (Set.range k.fam.op) := by
  suffices hv : ∃ v : W → F2,
      ∀ σ τ, k.fam.op g σ τ ≠ 0 → ∀ b ∈ k.supp, bit b = true → σ b = v b by
    obtain ⟨v, hv⟩ := hv
    exact clProj_mul_mem_span_of u (Submodule.subset_span ⟨g, rfl⟩) v hv
  have hq : ∀ {S : Finset W}, (∀ w ∈ S, bit w = false) → ∀ b ∈ S, bit b = true → False :=
    fun hS b hb hbit => Bool.false_ne_true ((hS b hb).symm.trans hbit)
  cases k with
  | idle S => exact ⟨0, fun _ _ _ b hb hbit => (hq h b hb hbit).elim⟩
  | hold S =>
    refine ⟨g.val, fun σ τ h0 b hb _ => ?_⟩
    obtain ⟨h1, h2⟩ := labFam_op_ne_zero h0
    rw [← labOf_eq_iff.1 h1 b hb]
    by_contra hne
    exact h2 (Matrix.one_apply_ne fun e => hne (congrFun e b))
  | cnot a b =>
    refine ⟨0, fun _ _ _ w hw hbit => (hq (S := {a, b}) ?_ w hw hbit).elim⟩
    simp [h.2.1, h.2.2]
  | had a =>
    exact ⟨0, fun _ _ _ w hw hbit =>
      (hq (S := {a}) (fun w hw => Finset.mem_singleton.1 hw ▸ h) w hw hbit).elim⟩
  | prep S ζ => exact ⟨0, fun _ _ _ b hb hbit => (hq h.1 b hb hbit).elim⟩
  | reset c =>
    refine ⟨0, fun σ τ h0 b hb _ => ?_⟩
    have h3 := (eraseOp_ne_zero (S := {c}) (ζ := fun s => if s.val c = 0 then 1 else 0) h0).2.2
    rw [Finset.mem_singleton.1 hb]
    by_contra hne
    exact h3 (ite_eq_right (by simpa [labOf] using hne))
  | copy q c =>
    refine ⟨fun _ => g.val c + g.val q, fun σ τ h0 b hb hbit => ?_⟩
    obtain ⟨h1, h2⟩ := labFam_op_ne_zero h0
    have hb' : b = c := by
      rcases Finset.mem_insert.1 hb with rfl | hb
      · exact absurd (h.1.symm.trans hbit) Bool.false_ne_true
      · exact Finset.mem_singleton.1 hb
    subst hb'
    rw [eq_of_permM_ne_zero h2, F2.cnotMap, Function.update_self, labOf_eq_iff.1 h1 b (by simp),
      labOf_eq_iff.1 h1 q (by simp)]
  | bgate S g' =>
    change Lab S at g
    refine ⟨(g' g).val, fun σ τ h0 b hb _ => ?_⟩
    obtain ⟨h1, h2⟩ := labFam_op_ne_zero h0
    rw [eq_of_permM_ne_zero h2, bgMap, ite_eq_left (show b ∈ S from hb), h1]
  | cpauli S q a b =>
    refine ⟨g.val, fun σ τ h0 w hw hbit => ?_⟩
    obtain ⟨h1, h2⟩ := labFam_op_ne_zero h0
    have hwS : w ∈ S := by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact absurd (h.2.symm.trans hbit) Bool.false_ne_true
      · exact hw
    have hwq : w ≠ q := fun e => Bool.false_ne_true (h.2.symm.trans (e ▸ h.1 w hwS))
    rw [eq_of_ctl1_ne_zero h2 w hwq, labOf_eq_iff.1 h1 w hwS]
  | cphase c q j =>
    refine ⟨g.val, fun σ τ h0 w hw hbit => ?_⟩
    obtain ⟨h1, h2⟩ := labFam_op_ne_zero h0
    have hwS : w ∈ c.toFinset := by
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact absurd (h.2.symm.trans hbit) Bool.false_ne_true
      · exact hw
    have hwq : w ≠ q := fun e => Bool.false_ne_true (h.2.symm.trans (e ▸ h.1 w hwS))
    rw [eq_of_ctl1_ne_zero h2 w hwq, labOf_eq_iff.1 h1 w hwS]

end WLoc

end HilbertMB
