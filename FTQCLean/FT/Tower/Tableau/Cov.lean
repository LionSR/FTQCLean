/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Noiseless.LocOp
import FTQCLean.FT.Tower.Propagation

/-!
# Pauli frames through the branch operators of a fragment, and completeness

Two facts about the branch operators `Frag.locOp s` of a fragment, for every record `s` per
location.

**Pauli-frame covariance.** A Pauli operator `P_v` applied before the fragment can be moved past
it: `locOp s * P_v = c • P_{v'} * locOp (s + flipIn v 0)` for a scalar `c`, where `v'` is the
propagation `Frag.outFrame v 0` of `v` through the fragment and `Frag.flipIn v 0` the flip of the
record it causes (`Frag.locOp_mul_toMatrix`). This is the exact intertwining of
Delfosse–Paetznick (arXiv:2304.05943, Proposition 1) per location, and the reason a tracked Pauli
frame can replace a physical correction (Gottesman, Section 10.1.3).

**Completeness.** The branch operators of all records form a complete set of Kraus operators:
`∑ s, (locOp s)ᴴ * locOp s = 1` (`Frag.sum_conjTranspose_locOp_mul`): every gate is unitary and
the two projections of a measurement resolve the identity (Gottesman, eq. (6.61)).

## Main statements

* `FTQCLean.Tower.Frag.locOp_mul_toMatrix`: Pauli-frame covariance.
* `FTQCLean.Tower.Frag.sum_conjTranspose_locOp_mul`: completeness.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower

open Noiseless

theorem F2.sum_univ_eq {M : Type*} [AddCommMonoid M] (f : F2 → M) :
    ∑ b : F2, f b = f 0 + f 1 :=
  Fin.sum_univ_two f

namespace Op

variable {Q : Type} [Fintype Q] [DecidableEq Q]

/-- **A Pauli operator passes through the branch operator of one operation**, shifting the
outcome by the bit the operation records on it. -/
theorem instrMat_mul_toMatrix (o : Op Q) (b : F2) (E : Pauli Q) :
    instrMat o.instr b * Pauli.toMatrix E =
      Pauli.toMatrix (o.instr.toPauliAut E) * instrMat o.instr (b + o.bit E.toSymp) := by
  have hgate : ∀ (g : CliffordGate Q), o.instr = .gate g → ¬ o.kind.IsMeas →
      instrMat o.instr b * Pauli.toMatrix E =
        Pauli.toMatrix (o.instr.toPauliAut E) * instrMat o.instr (b + o.bit E.toSymp) := by
    intro g hg hm
    rw [Op.bit_of_not_isMeas hm, add_zero, hg]
    simp only [instrMat, CircuitInstr.toPauliAut_gate, CliffordGate.toPauliAut_apply]
    split_ifs
    · exact CliffordGate.toMatrix_mul_toMatrix g E
    · simp
  have hmpp : ∀ (M : Pauli Q), o.instr = .mpp M →
      instrMat o.instr b * Pauli.toMatrix E =
        Pauli.toMatrix (o.instr.toPauliAut E) * instrMat o.instr (b + o.bit E.toSymp) := by
    intro M hM
    have hf := (Op.form_of_instr_eq_mpp hM E.toSymp).1
    rw [hM]
    simp only [instrMat, CircuitInstr.toPauliAut_mpp, PauliAut.one_apply]
    rw [measProj_mul_toMatrix, hf]
  rcases o with ⟨k, q⟩
  cases k
  · exact hgate _ rfl (by simp [Kind.IsMeas])
  · exact hgate _ rfl (by simp [Kind.IsMeas])
  · exact hgate _ rfl (by simp [Kind.IsMeas])
  · exact hgate _ rfl (by simp [Kind.IsMeas])
  · exact hgate _ rfl (by simp [Kind.IsMeas])
  · exact hgate _ rfl (by simp [Kind.IsMeas])
  · exact hmpp _ rfl
  · exact hmpp _ rfl

/-- The two branch operators of one operation resolve the identity. -/
theorem sum_instrMat (o : Op Q) :
    ∑ b : F2, (instrMat o.instr b)ᴴ * instrMat o.instr b = 1 := by
  have hgate : ∀ (g : CliffordGate Q), o.instr = .gate g →
      ∑ b : F2, (instrMat o.instr b)ᴴ * instrMat o.instr b = 1 := by
    intro g hg
    rw [hg, F2.sum_univ_eq]
    simp only [instrMat]
    have hu := CliffordGate.toMatrix_mem_unitaryGroup g
    rw [Matrix.mem_unitaryGroup_iff'] at hu
    simp only [↓reduceIte, one_ne_zero, conjTranspose_zero, Matrix.mul_zero,
      add_zero]
    exact hu
  have hmpp : ∀ (M : Pauli Q), M.IsHermitian → o.instr = .mpp M →
      ∑ b : F2, (instrMat o.instr b)ᴴ * instrMat o.instr b = 1 := by
    intro M hM hi
    rw [hi]
    exact measProj_sum_eq_one hM
  rcases o with ⟨k, q⟩
  cases k
  · exact hgate _ rfl
  · exact hgate _ rfl
  · exact hgate _ rfl
  · exact hgate _ rfl
  · exact hgate _ rfl
  · exact hgate _ rfl
  · exact hmpp _ (Pauli.isHermitian_Z _) rfl
  · exact hmpp _ (Pauli.isHermitian_X _) rfl

end Op

namespace Frag

variable {Q : Type} [Fintype Q] [DecidableEq Q] (P : Frag Q)

/-- The product of the branch operators of the locations of a list, the first rightmost. -/
noncomputable def listOp (ls : List P.Loc) (s : P.Loc → F2) : Matrix (Q → F2) (Q → F2) ℂ :=
  (ls.map fun l => instrMat (P.op l).instr (s l)).reverse.prod

theorem listOp_cons (a : P.Loc) (ls : List P.Loc) (s : P.Loc → F2) :
    P.listOp (a :: ls) s = P.listOp ls s * instrMat (P.op a).instr (s a) := by
  simp [listOp]

theorem listOp_append_single (ls : List P.Loc) (a : P.Loc) (s : P.Loc → F2) :
    P.listOp (ls ++ [a]) s = instrMat (P.op a).instr (s a) * P.listOp ls s := by
  simp [listOp]

/-- The propagation of a Pauli operator through the locations of a list. -/
def listAut (ls : List P.Loc) (E : Pauli Q) : Pauli Q :=
  ls.foldl (fun E l => (P.op l).instr.toPauliAut E) E

theorem toSymp_listAut (ls : List P.Loc) (E : Pauli Q) :
    (P.listAut ls E).toSymp = ls.foldl (errStep P.op 0) E.toSymp := by
  induction ls generalizing E with
  | nil => rfl
  | cons a ls ih =>
    simp only [listAut, List.foldl_cons] at ih ⊢
    rw [ih]
    congr 1
    simp [errStep, Op.toSymp_instr_apply]

theorem listOp_mul_toMatrix (ls : List P.Loc) (hls : ls.Nodup) (E : Pauli Q)
    (s s' : P.Loc → F2)
    (hs : ∀ l ∈ ls, s' l = s l +
      (P.op l).bit ((ls.takeWhile (· ≠ l)).foldl (errStep P.op 0) E.toSymp)) :
    P.listOp ls s * Pauli.toMatrix E =
      Pauli.toMatrix (P.listAut ls E) * P.listOp ls s' := by
  induction ls generalizing E with
  | nil => simp [listOp, listAut]
  | cons a ls ih =>
    obtain ⟨ha, hnd⟩ := List.nodup_cons.1 hls
    rw [listOp_cons, Matrix.mul_assoc, Op.instrMat_mul_toMatrix, ← Matrix.mul_assoc,
      ih hnd _ fun l hl => ?_, listOp_cons, Matrix.mul_assoc]
    · have := hs a (List.mem_cons_self ..)
      simp only [ne_eq, not_true_eq_false, decide_false, Bool.false_eq_true,
        not_false_eq_true, List.takeWhile_cons_of_neg, List.foldl_nil] at this
      rw [this]
      rfl
    · have hla : l ≠ a := fun h => ha (h ▸ hl)
      rw [hs l (List.mem_cons_of_mem _ hl), List.takeWhile_cons_of_pos (by simpa using hla.symm),
        List.foldl_cons]
      congr 3
      simp [errStep, Op.toSymp_instr_apply]

/-- **Pauli-frame covariance**: a Pauli operator before the fragment can be moved past its branch
operator, becoming its propagation through the fragment and shifting the record by its flip. -/
theorem locOp_mul_toMatrix (v : Symp Q F2) (s : P.Loc → F2) :
    ∃ c : ℂ, P.locOp s * Pauli.toMatrix (GenPauli.ofSymp v) =
      c • (Pauli.toMatrix (GenPauli.ofSymp (P.outFrame v 0)) * P.locOp (s + P.flipIn v 0)) := by
  have h := P.listOp_mul_toMatrix P.order P.nodup (GenPauli.ofSymp v) s (s + P.flipIn v 0)
    fun l _ => by
      rw [Pi.add_apply, flipIn_eq, Pi.zero_apply, add_zero, errBefore,
        GenPauli.toSymp_ofSymp]
  set E := P.listAut P.order (GenPauli.ofSymp v)
  have hE : E = GenPauli.scalar E.phase * GenPauli.ofSymp (P.outFrame v 0) := by
    have hs : E.toSymp = P.outFrame v 0 := by
      rw [toSymp_listAut, outFrame_eq, GenPauli.toSymp_ofSymp]
    ext <;> simp [← hs]
  rw [show P.locOp s = P.listOp P.order s from rfl, h, hE, map_mul, Pauli.toMatrix,
    GenPauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_mul]
  exact ⟨_, rfl⟩

/-- The sum over records of the squared branch operators of a list, for lists without
repetition: `2 ^ (#Loc - |ls|)` times the identity. -/
theorem sum_listOp (ls : List P.Loc) (hls : ls.Nodup) :
    (2 : ℂ) ^ ls.length • ∑ s : P.Loc → F2, (P.listOp ls s)ᴴ * P.listOp ls s =
      (2 : ℂ) ^ Fintype.card P.Loc • (1 : Matrix (Q → F2) (Q → F2) ℂ) := by
  induction ls using List.reverseRecOn with
  | nil =>
    simp only [listOp, List.map_nil, List.reverse_nil, List.prod_nil, conjTranspose_one,
      Matrix.mul_one, Finset.sum_const, Finset.card_univ, Fintype.card_fun, ZMod.card,
      List.length_nil, pow_zero, one_smul]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    push_cast
    rfl
  | append_singleton ls a ih =>
    have hnd : ls.Nodup := (List.nodup_append.1 hls).1
    have ha : a ∉ ls := fun h => by
      have := (List.nodup_append.1 hls).2.2 a h a (List.mem_singleton_self a)
      exact this rfl
    -- the branch operator of `ls` does not depend on the outcome at `a`
    have hind : ∀ s (b : F2), P.listOp ls (Function.update s a b) = P.listOp ls s := by
      intro s b
      unfold listOp
      congr 2
      refine List.map_congr_left fun l hl => ?_
      rw [Function.update_of_ne (by rintro rfl; exact ha hl)]
    let G : (P.Loc → F2) → Matrix (Q → F2) (Q → F2) ℂ := fun s =>
      (P.listOp (ls ++ [a]) s)ᴴ * P.listOp (ls ++ [a]) s
    let fl : (P.Loc → F2) ≃ (P.Loc → F2) :=
      { toFun := fun s => Function.update s a (s a + 1)
        invFun := fun s => Function.update s a (s a + 1)
        left_inv := fun s => by
          funext l; by_cases h : l = a
          · subst h; simp [add_assoc, F2.add_self]
          · simp [Function.update_of_ne h]
        right_inv := fun s => by
          funext l; by_cases h : l = a
          · subst h; simp [add_assoc, F2.add_self]
          · simp [Function.update_of_ne h] }
    have hsum : ∑ s, G s = ∑ s, G (fl s) := (Fintype.sum_equiv fl _ _ fun _ => rfl).symm
    have hpair : ∀ s, G s + G (fl s) = (P.listOp ls s)ᴴ * P.listOp ls s := by
      intro s
      simp only [G, listOp_append_single, conjTranspose_mul, fl, Equiv.coe_fn_mk]
      rw [show P.listOp ls (Function.update s a (s a + 1)) = P.listOp ls s from hind _ _]
      simp only [Function.update_self, Matrix.mul_assoc]
      rw [← Matrix.mul_add, ← Matrix.mul_assoc _ _ (P.listOp ls s),
        ← Matrix.mul_assoc _ _ (P.listOp ls s), ← Matrix.add_mul]
      have h2 := Op.sum_instrMat (P.op a)
      rw [F2.sum_univ_eq] at h2
      rcases F2.eq_zero_or_eq_one (s a) with h0 | h1
      · rw [h0, zero_add, h2, Matrix.one_mul]
      · rw [h1, show (1 : F2) + 1 = 0 by decide, add_comm, h2, Matrix.one_mul]
    have h2G : (2 : ℂ) • ∑ s, G s = ∑ s, (P.listOp ls s)ᴴ * P.listOp ls s := by
      rw [two_smul]
      nth_rewrite 2 [hsum]
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun s _ => hpair s
    rw [List.length_append, List.length_singleton, pow_succ, mul_comm, ← smul_smul]
    change (2 : ℂ) • (2 : ℂ) ^ ls.length • ∑ s, G s = _
    rw [smul_comm, h2G]
    exact ih hnd

/-- **Completeness of the branch operators** of a fragment. -/
theorem sum_conjTranspose_locOp_mul :
    ∑ s : P.Loc → F2, (P.locOp s)ᴴ * P.locOp s = 1 := by
  have h := P.sum_listOp P.order P.nodup
  have hlen : P.order.length = Fintype.card P.Loc := by
    rw [← List.toFinset_card_of_nodup P.nodup]
    congr 1
    ext l
    simp [P.mem_order l]
  rw [hlen] at h
  have h2 : (2 : ℂ) ^ Fintype.card P.Loc ≠ 0 := pow_ne_zero _ two_ne_zero
  have := congrArg (fun M => ((2 : ℂ) ^ Fintype.card P.Loc)⁻¹ • M) h
  simp only [smul_smul, inv_mul_cancel₀ h2, one_smul] at this
  exact this

end Frag

end FTQCLean.Tower
