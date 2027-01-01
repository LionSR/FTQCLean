/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.ExRec.Trail
import FTQCLean.FT.Threshold.AGP.Compiled.FrameFaults

/-!
# Faults at preparations as shifts of the tape

In the CSS circuit of the shared model (`CSSTower.Circuit`) a preparation draws, in the picture
that does not see its basis, a uniform bit of the tape. A flip of the qubit there (an `X` on a
preparation of `|+⟩`, a `Z` on one of `|0⟩`) fixes the prepared state, and in the bit model it is
a shift of that bit of the tape: the run with the faults `F` and the tape shifted by those flips
(`CSSTower.Circuit.tapeShift`) is the run with the flips removed from `F`
(`CSSTower.Circuit.stripFaults`) and the tape unshifted. For a fixed `F` the shift is a bijection
of the uniform tape, so the law of the outcome is that of the faults without those flips
(`CSSTower.Circuit.lawOf_outcome_stripFaults`).

A map of uniform tapes that moves its image by one coordinate when one designated bit is flipped,
for each coordinate a different designated bit, has a uniform image
(`CSSTower.lawOf_comp_of_flip`); this is the criterion for the tape decoded from the tape of
`FT(C)` to be uniform.

For `FT(C)` the flips are taken at the preparations of the gadgets of the preparations of `C`
(`AGP.Compile.prepSel`).

## Main statements

* `CSSTower.Circuit.outcome_add_tapeShift`: the faults at preparations as a shift of the tape.
* `CSSTower.Circuit.lawOf_outcome_stripFaults`: their removal keeps the law of the outcome.
* `CSSTower.lawOf_comp_of_card_fiber`, `CSSTower.lawOf_comp_of_shift`,
  `CSSTower.lawOf_comp_of_flip`: uniform images of tapes.
* `AGP.Compile.outcome_ft_add_tapeShift`: the shift of the tape of `FT(C)` by the faults at the
  preparations of its preparation gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 10.1, Definition 10.6, Lemma 14.5; P. Aliferis, D. Gottesman and J. Preskill,
arXiv:quant-ph/0504218, §5.
-/

open Finset

namespace CSSTower

/-- **The bit of a fault absorbed by the tape** at a preparation with basis `b`: the flip in the
picture that does not see the basis (the `X` picture for `b = true`, the `Z` picture otherwise). -/
def tapeBit (b : Bool) (f : Fault) : Bool :=
  if b then f.1.1.1 else f.2.1.1

/-- A fault with the bit absorbed by the tape removed. -/
def stripTape (b : Bool) (f : Fault) : Fault :=
  if b then (((false, f.1.1.2), f.1.2), f.2) else (f.1, ((false, f.2.1.2), f.2.2))

/-- Removing the bit absorbed by the tape keeps a fault zero. -/
theorem stripTape_zero (b : Bool) : stripTape b 0 = 0 := by
  cases b <;> rfl

namespace Circuit

variable {Out : Type} (C : Circuit Out) (sel : C.L → Bool)

/-- **The shift of the tape by the faults `F`** at the selected locations: the bit of `F` there
that the tape absorbs. -/
def tapeShift (F : C.L → Fault) (l : C.L) : Bool :=
  sel l && tapeBit (C.basis l) (F l)

/-- **The faults `F` with the bits absorbed by the tape removed** at the selected locations. -/
def stripFaults (F : C.L → Fault) (l : C.L) : Fault :=
  if sel l then stripTape (C.basis l) (F l) else F l

variable {C sel}

/-- Removing the absorbed bits keeps a location free of faults. -/
theorem stripFaults_eq_zero {F : C.L → Fault} {l : C.L} (h : F l = 0) :
    C.stripFaults sel F l = 0 := by
  unfold stripFaults
  split_ifs <;> simp [h, stripTape_zero]

variable (hsel : ∀ x ∈ C.prog, sel x.1 = true → x.2.isPrep = true)
include hsel

/-- **The X picture with the tape shifted** by the faults at the selected preparations is the X
picture without those faults. -/
theorem xRun_add_tapeShift (F : C.L → Fault) (ω : C.L → Bool) :
    C.xRun F (ω + C.tapeShift sel F) = C.xRun (C.stripFaults sel F) ω := by
  refine run_congr_step (fun x hx s => ?_) 0
  obtain ⟨l, op⟩ := x
  simp only [Pi.add_apply, tapeShift, stripFaults]
  cases hl : sel l
  · simp [Bool.add_eq_xor]
  · obtain ⟨q, rfl⟩ : ∃ q, op = .prep q := by
      have h := hsel _ hx hl
      cases op <;> simp_all [Op.isPrep]
    cases C.basis l <;>
      simp [step, tapeBit, stripTape, Bool.add_eq_xor]

/-- **The Z picture with the tape shifted** by the faults at the selected preparations is the Z
picture without those faults. -/
theorem zRun_add_tapeShift (F : C.L → Fault) (ω : C.L → Bool) :
    C.zRun F (ω + C.tapeShift sel F) = C.zRun (C.stripFaults sel F) ω := by
  refine run_congr_step (fun x hx s => ?_) 0
  obtain ⟨l, op⟩ := x
  simp only [Pi.add_apply, tapeShift, stripFaults]
  cases hl : sel l
  · simp [Bool.add_eq_xor]
  · obtain ⟨q, rfl⟩ : ∃ q, op = .prep q := by
      have h := hsel _ hx hl
      cases op <;> simp_all [Op.isPrep]
    cases C.basis l <;>
      simp [step, tapeBit, stripTape, Bool.add_eq_xor]

/-- **The faults at the selected preparations are a shift of the tape**: the outcome with the
tape shifted by them is the outcome without them. -/
theorem outcome_add_tapeShift (F : C.L → Fault) (ω : C.L → Bool) :
    C.outcome F (ω + C.tapeShift sel F) = C.outcome (C.stripFaults sel F) ω := by
  unfold outcome
  congr 1
  funext l
  simp only [CSSTower.Circuit.record, xRun_add_tapeShift hsel, zRun_add_tapeShift hsel]

/-- **The faults at the selected preparations do not change the law of the outcome**: for fixed
faults the shift is a bijection of the uniform tape. -/
theorem lawOf_outcome_stripFaults [DecidableEq Out] (F : C.L → Fault) :
    lawOf (C.outcome (C.stripFaults sel F)) = lawOf (C.outcome F) := by
  have h := lawOf_comp_add (AddMonoidHom.id (C.L → Bool)) Function.surjective_id
    (C.tapeShift sel F) (C.outcome F)
  simp only [AddMonoidHom.id_apply, outcome_add_tapeShift hsel] at h
  exact h

end Circuit

/-! ### Uniform images of tapes -/

section Law

variable {α β Out : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
  [DecidableEq Out]

/-- **A map of tapes with fibers of one size has a uniform image**: the law of `g (f ω)` under
the uniform `ω` is the law of `g` under the uniform tape. -/
theorem lawOf_comp_of_card_fiber (f : (β → Bool) → (α → Bool)) {K : ℕ}
    (hK : ∀ y, #{ω | f ω = y} = K) (g : (α → Bool) → Out) :
    lawOf (fun ω => g (f ω)) = lawOf g := by
  funext x
  have hsplit : ∀ S : Finset (α → Bool), #{ω : β → Bool | f ω ∈ S} = #S * K := by
    intro S
    rw [card_eq_sum_card_fiberwise (s := {ω : β → Bool | f ω ∈ S}) (t := S) (f := f)
      (fun ω hω => by simpa using hω)]
    rw [sum_congr rfl fun y hy => ?_, sum_const, smul_eq_mul]
    rw [filter_filter, ← hK y]
    congr 1
    ext ω
    simp only [mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
    intro he
    rwa [he]
  have hall := hsplit univ
  simp only [mem_univ, filter_true_of_mem fun _ _ => trivial, card_univ, card_tape] at hall
  have hK0 : (K : ℝ) ≠ 0 := by
    have h0 : (0 : β → Bool) ∈ ({ω | f ω = f 0} : Finset (β → Bool)) := by simp
    rw [← hK (f 0)]
    exact Nat.cast_ne_zero.mpr (card_ne_zero_of_mem h0)
  unfold lawOf
  have hS := hsplit ({y | g y = x} : Finset (α → Bool))
  simp only [mem_filter, mem_univ, true_and] at hS
  have hall' : (2 : ℝ) ^ Fintype.card β = 2 ^ Fintype.card α * K := by exact_mod_cast hall
  rw [hS, hall', Nat.cast_mul]
  field_simp

/-- **A map of tapes with a shift for every coordinate has a uniform image**: if adding `T a` to the
tape flips coordinate `a` of the image and no other, the law of `g (f ω)` under the uniform `ω` is
the law of `g`. -/
theorem lawOf_comp_of_shift (f : (β → Bool) → (α → Bool)) (T : α → β → Bool)
    (hf : ∀ ω a, f (ω + T a) = f ω + Pi.single a true)
    (g : (α → Bool) → Out) : lawOf (fun ω => g (f ω)) = lawOf g := by
  have hS : ∀ (A : Finset α) ω, f (ω + ∑ a ∈ A, T a) =
      f ω + ∑ a ∈ A, Pi.single a true := by
    intro A
    induction A using Finset.induction_on with
    | empty => simp
    | insert a A ha ih =>
      intro ω
      have h : ω + (T a + ∑ x ∈ A, T x) = (ω + ∑ x ∈ A, T x) + T a := by abel
      rw [sum_insert ha, sum_insert ha, h, hf, ih]
      abel
  have hle : ∀ x y : α → Bool, #{ω | f ω = x} ≤ #{ω | f ω = y} := by
    intro x y
    set A : Finset α := {a | x a ≠ y a}
    have hy : x + ∑ a ∈ A, Pi.single a true = y := by
      funext b
      simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_pi_single, A, mem_filter, mem_univ,
        true_and]
      cases hx : x b <;> cases hy : y b <;> simp
      rfl
    refine card_le_card_of_injOn (fun ω => ω + ∑ a ∈ A, T a) ?_ ?_
    · intro ω hω
      simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hω ⊢
      rw [hS, hω, hy]
    · intro ω _ ω' _ h
      exact add_right_cancel h
  have hK : ∀ y, #{ω | f ω = y} = #{ω | f ω = 0} := fun y => le_antisymm (hle _ _) (hle _ _)
  exact lawOf_comp_of_card_fiber f hK g

/-- **A map of tapes that a designated flip moves by one coordinate has a uniform image**: if
flipping the bit `t a` of the tape flips coordinate `a` of the image and no other, the law of
`g (f ω)` under the uniform `ω` is the law of `g`. -/
theorem lawOf_comp_of_flip (f : (β → Bool) → (α → Bool)) (t : α → β)
    (hf : ∀ ω a, f (ω + Pi.single (t a) true) = f ω + Pi.single a true)
    (g : (α → Bool) → Out) : lawOf (fun ω => g (f ω)) = lawOf g :=
  lawOf_comp_of_shift f (fun a => Pi.single (t a) true) hf g

end Law

end CSSTower

namespace AGP

namespace Compile

variable {Out : Type} (C : CSSTower.Circuit Out) (zf : CSSTower.Lnk C.prog → Bool)

/-- Every location of `FT(C)` is the location of its site. -/
theorem snd_eq_siteLoc_of_mem {x : Site C.prog × CSSTower.Op (CSSTower.FQ C.prog)}
    (hx : x ∈ ftProg C.prog C.basis zf) : x.2 = siteLoc C.prog C.basis zf x.1 := by
  simp only [ftProg, List.mem_flatMap, List.mem_append, DagExRec.trailingECs] at hx
  obtain ⟨y, -, hy | ⟨q, -, hq⟩⟩ := hx
  · obtain ⟨g, -, rfl⟩ := List.mem_map.mp hy
    rfl
  · split at hq
    · obtain ⟨e, -, rfl⟩ := List.mem_map.mp hq
      rfl
    · simp at hq

/-- **The preparations of the preparation gadgets** of `FT(C)`: the sites whose faults the tape
absorbs. -/
def prepSel : Site C.prog → Bool
  | Sum.inl _ => false
  | Sum.inr ⟨j, g⟩ => C.isPrepAt j && (siteLoc C.prog C.basis zf (Sum.inr ⟨j, g⟩)).isPrep

/-- The selected sites are preparations. -/
theorem isPrep_of_prepSel : ∀ x ∈ (ft C zf).prog, prepSel C zf x.1 = true → x.2.isPrep = true := by
  intro x hx hs
  rw [snd_eq_siteLoc_of_mem C zf hx]
  obtain ⟨s, op⟩ := x
  rcases s with s | ⟨j, g⟩
  · simp [prepSel] at hs
  · simp only [prepSel, Bool.and_eq_true] at hs
    exact hs.2

/-- **The faults at the preparations of the preparation gadgets of `FT(C)` are a shift of its
tape.** -/
theorem outcome_ft_add_tapeShift (F : (ft C zf).L → CSSTower.Fault) (ω : (ft C zf).L → Bool) :
    (ft C zf).outcome F (ω + (ft C zf).tapeShift (prepSel C zf) F) =
      (ft C zf).outcome ((ft C zf).stripFaults (prepSel C zf) F) ω :=
  CSSTower.Circuit.outcome_add_tapeShift (isPrep_of_prepSel C zf) F ω

end Compile

end AGP
