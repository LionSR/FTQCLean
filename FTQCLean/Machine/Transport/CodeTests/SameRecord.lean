/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.Dephasing.Interruption

/-!
# Record-preserving transformations of an array experiment

Circuit fragments can be substituted inside any fixed experiment
when the measured words agree and each corresponding branch operator
agrees up to sign. The reference test respects this equivalence,
including arbitrary classical processing and arbitrary Pauli corrections.
-/

open Matrix Finset Pauli FlatCircuit KrausFamily

namespace AtomArray.Transport

variable {A δ B : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {m m' n n' : FlatCircuit A}

/-- An explicit correspondence of recorded words and signed Kraus operators. -/
def SameRecord (m n : FlatCircuit A) : Prop :=
  ∃ e : (Fin m.numMeas → F2) ≃ (Fin n.numMeas → F2), ∀ r, List.ofFn r = List.ofFn (e r) ∧
    (m.branchOp r = n.branchOp (e r) ∨ m.branchOp r = -n.branchOp (e r))

namespace SameRecord

@[refl] theorem refl (m : FlatCircuit A) : SameRecord m m :=
  ⟨Equiv.refl _, fun _ => ⟨rfl, Or.inl rfl⟩⟩

@[trans] theorem trans (hm : SameRecord m m') (hn : SameRecord m' n) : SameRecord m n := by
  obtain ⟨e, he⟩ := hm
  obtain ⟨f, hf⟩ := hn
  refine ⟨e.trans f, fun r => ⟨(he r).1.trans (hf _).1, ?_⟩⟩
  rcases (he r).2 with h | h <;> rcases (hf (e r)).2 with h' | h' <;> simp [h, h']

theorem append (hm : SameRecord m m') (hn : SameRecord n n') :
    SameRecord (m ++ n) (m' ++ n') := by
  obtain ⟨e, he⟩ := hm
  obtain ⟨f, hf⟩ := hn
  refine ⟨(splitRecord m n).trans
    ((Equiv.prodCongr e f).trans (splitRecord m' n').symm), ?_⟩
  intro z
  obtain ⟨⟨r, s⟩, rfl⟩ := (splitRecord m n).symm.surjective z
  simp only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodCongr_apply, Prod.map,
    split_word, (he r).1, (hf s).1, branchOp_splitRecord_symm, true_and]
  rcases (he r).2 with h | h <;> rcases (hf s).2 with h' | h' <;> simp [h, h']

theorem empty : SameRecord [kick (0 : A → F2)] [] := by
  refine ⟨Equiv.refl _, fun _ => ⟨rfl, Or.inl ?_⟩⟩
  change 1 * toMatrix (ofZ (0 : A → F2)) = 1
  rw [GenPauli.ofZ_zero, map_one, Matrix.one_mul]

theorem pair (x y : A → F2) : SameRecord [kick x, kick y] [kick (x + y)] := by
  refine ⟨Equiv.refl _, fun _ => ⟨rfl, Or.inl ?_⟩⟩
  change 1 * toMatrix (ofZ y) * toMatrix (ofZ x) = 1 * toMatrix (ofZ (x + y))
  rw [add_comm x, GenPauli.ofZ_add, map_mul, Matrix.one_mul, Matrix.one_mul]

theorem cross (x : A → F2)
    (h : ∀ r, m.branchOp r * toMatrix (ofZ x) = toMatrix (ofZ x) * m.branchOp r ∨
      m.branchOp r * toMatrix (ofZ x) = -(toMatrix (ofZ x) * m.branchOp r)) :
    SameRecord ([kick x] ++ m) (m ++ [kick x]) := by
  let l := [kick x]
  change SameRecord (l ++ m) (m ++ l)
  refine ⟨(splitRecord l m).trans
    ((Equiv.prodComm _ _).trans (splitRecord m l).symm), ?_⟩
  intro z
  obtain ⟨⟨r, s⟩, rfl⟩ := (splitRecord l m).symm.surjective z
  have hr : List.ofFn r = [] := List.eq_nil_of_length_eq_zero (by rw [List.length_ofFn]; rfl)
  have ho : branchOp l r = toMatrix (ofZ x) := Matrix.one_mul _
  simpa only [Equiv.trans_apply, Equiv.apply_symm_apply, Equiv.prodComm_apply, Prod.swap,
    split_word, hr, List.nil_append, List.append_nil, branchOp_splitRecord_symm, ho, true_and]
    using h s

theorem score (hm : SameRecord m n) (M : B → Pauli δ) (g f : δ ↪ A) (a : A → F2)
    (s : List F2 → Outside f → B → F2) (F : List F2 → Outside f → Pauli δ) :
    wordScore M g f a s F m = wordScore M g f a s F n := by
  obtain ⟨e, he⟩ := hm
  let K := fun l => dataFamily l g f a univ
  let E : (K m).Index ≃ (K n).Index := Equiv.prodCongr
    ((Equiv.subtypeUnivEquiv (fun r => mem_univ r)).trans
      (e.trans (Equiv.subtypeUnivEquiv (fun r => mem_univ r)).symm)) (Equiv.refl _)
  simp only [wordScore, frameScore_eq, instrumentScore]
  congr 1
  rw [← E.sum_comp]
  refine sum_congr rfl fun i _ => ?_
  have hw : List.ofFn i.1.val = List.ofFn (E i).1.val := (he _).1
  rw [hw]
  have ho : (K m).op i = (K n).op (E i) ∨ (K m).op i = -(K n).op (E i) := by
    rcases (he i.1.val).2 with h | h
    · exact Or.inl (congrArg (fun X => dataOp X g f a (pad f i.2)) h)
    exact Or.inr (congrArg (fun X => dataOp X g f a (pad f i.2)) h)
  unfold K at ho
  rcases ho with h | h
  · rw [h]; rfl
  rw [h, lineWeight, hsPair_neg_right, norm_neg]
  rfl

end SameRecord

end AtomArray.Transport
