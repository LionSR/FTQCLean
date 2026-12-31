/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CompileWellFormed
import FTQCLean.FT.Tower.Locality

/-!
# A `Z` error on the input of a prepared qubit is a fault at its preparation

In a well-formed fragment (`Frag.QubitWF`) the first location acting on a qubit `q` is a
preparation. A `Z` error on the input of `q` (`Symp.eZ q`) passes unchanged through the locations
before it, which do not act on `q`, and the measurements among them do not see it; so in the frame
semantics it is the same as one fault at that preparation, the image of `Z_q` under its symplectic
action (`Frag.QubitWF.exists_prep_fault`): both give the same final error and the same flip of
the record. A qubit that no location acts on keeps its input error and flips nothing
(`Frag.outFrame_flipIn_of_untouched`).

This is how the residual of a `Z`-type input error without faults is reduced to the residual of a
single fault at a preparation in the soundness of unencoding (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502: every qubit of the circuit starts as a fresh `|0⟩` ancilla).

## Main statements

* `FTQCLean.Tower.eq_sum_zAt`: an error of `Z` type is the sum of the `Z` errors on its support.
* `FTQCLean.Tower.Frag.outFrame_flipIn_of_untouched`: an untouched qubit.
* `FTQCLean.Tower.Frag.QubitWF.exists_prep_fault`: the `Z` error on the input of a well-formed
  qubit is one fault at a preparation.
-/

open Finset

namespace FTQCLean.Tower

variable {Q : Type} [DecidableEq Q]

@[simp] theorem x_zAt (q : Q) : Symp.x (Symp.eZ q : Symp Q F2) = 0 := rfl

theorem z_zAt (q : Q) : Symp.z (Symp.eZ q : Symp Q F2) = Pi.single q 1 := rfl

/-- The restriction of `Symp.eZ (ι a)` along an embedding `ι` is `Symp.eZ a`. -/
theorem comap_zAt {A : Type} [DecidableEq A] (ι : A ↪ Q) (a : A) :
    Symp.comap ι (Symp.eZ (ι a) : Symp Q F2) = Symp.eZ a := by
  refine Symp.ext_xz rfl ?_
  funext b
  simp [Symp.eZ, Symp.z, Symp.comap, Pi.single_apply, ι.injective.eq_iff]

/-- The restriction of `Symp.eZ q` to qubits other than `q` is zero. -/
theorem comap_zAt_of_ne {A : Type} (κ : A → Q) {q : Q} (h : ∀ a, κ a ≠ q) :
    Symp.comap κ (Symp.eZ q : Symp Q F2) = 0 := by
  refine Symp.ext_xz rfl ?_
  funext b
  simp [Symp.eZ, Symp.z, Symp.comap, h b]

/-- **An error of `Z` type is the sum of the `Z` errors on its support.** -/
theorem eq_sum_zAt [Fintype Q] {v : Symp Q F2} (hv : Symp.x v = 0) :
    v = ∑ q with Symp.z v q = 1, Symp.eZ q := by
  refine Symp.ext_xz ?_ ?_
  · rw [hv, map_sum]
    simp
  · rw [map_sum]
    funext i
    simp only [z_zAt, Finset.sum_apply, Pi.single_apply, sum_ite_eq, mem_filter, mem_univ,
      true_and]
    rcases F2.eq_zero_or_eq_one (Symp.z v i) with h | h <;> simp [h]

namespace Op

/-- An operation that does not act on `q` leaves `Symp.eZ q` unchanged. -/
theorem act_zAt_of_notMem (o : Op Q) {q : Q} (hq : q ∉ o.support) :
    o.act (Symp.eZ q) = Symp.eZ q := by
  have hne : ∀ i, o.qubit i ≠ q := fun i h => hq (by
    rw [support, Finset.mem_map]; exact ⟨i, Finset.mem_univ _, h⟩)
  rcases o with ⟨k, b⟩
  funext s
  cases k <;> rcases s with j | j <;>
    simp_all [act, hAct, sAct, Symp.cnotAct, Symp.eZ, Function.update_apply, Pi.single_apply]

omit [DecidableEq Q] in
/-- An operation that does not act on `q` records nothing of `Symp.eZ q`. -/
theorem bit_zAt_of_notMem [DecidableEq Q] (o : Op Q) {q : Q} (hq : q ∉ o.support) :
    o.bit (Symp.eZ q) = 0 := by
  have hne : ∀ i, o.qubit i ≠ q := fun i h => hq (by
    rw [support, Finset.mem_map]; exact ⟨i, Finset.mem_univ _, h⟩)
  rcases o with ⟨k, b⟩
  cases k <;> simp_all [bit, Symp.eZ, Symp.mk]

end Op

theorem _root_.FTQCLean.Tower.Kind.IsPrep.not_isMeas {k : Kind} (h : k.IsPrep) : ¬k.IsMeas := by
  cases k <;> simp_all [Kind.IsPrep, Kind.IsMeas]

/-! ### Folds of propagation steps -/

section Fold

variable {α : Type*} (op : α → Op Q) (F : α → Symp Q F2)

/-- Locations that do not act on `q` and carry no fault leave `Symp.eZ q` unchanged. -/
theorem foldl_errStep_zAt {q : Q} {l : List α}
    (h : ∀ a ∈ l, q ∉ (op a).support ∧ F a = 0) : l.foldl (errStep op F) (Symp.eZ q) = Symp.eZ q :=
        by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, errStep, (h a List.mem_cons_self).2, add_zero,
      Op.act_zAt_of_notMem _ (h a List.mem_cons_self).1]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

/-- Locations without faults leave the zero error zero. -/
theorem foldl_errStep_zero {l : List α} (h : ∀ a ∈ l, F a = 0) :
    l.foldl (errStep op F) 0 = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.foldl_cons, errStep, h a List.mem_cons_self, add_zero, Op.act_zero]
    exact ih fun b hb => h b (List.mem_cons_of_mem _ hb)

end Fold

namespace Frag

variable [Fintype Q] (P : Frag Q)

/-- A fragment without measurements flips no record. -/
theorem flipIn_eq_zero_of_not_isMeas (h : ∀ l, ¬ (P.op l).kind.IsMeas) (v : Symp Q F2)
    (F : P.Loc → Symp Q F2) : P.flipIn v F = 0 :=
  funext fun l => by rw [flipIn_eq, Op.bit_of_not_isMeas (h l)]; rfl

/-- **An untouched qubit**: if no location acts on `q`, the input error `Symp.eZ q` reaches the end
unchanged and flips no record. -/
theorem outFrame_flipIn_of_untouched {q : Q} (h : ∀ l, q ∉ (P.op l).support) :
    P.outFrame (Symp.eZ q) 0 = Symp.eZ q ∧ P.flipIn (Symp.eZ q) 0 = 0 := by
  refine ⟨?_, ?_⟩
  · rw [outFrame_eq]
    exact foldl_errStep_zAt P.op 0 fun a _ => ⟨h a, rfl⟩
  · funext l
    rw [flipIn_eq, errBefore, foldl_errStep_zAt P.op 0 fun a _ => ⟨h a, rfl⟩]
    simp only [Pi.zero_apply, add_zero]
    exact Op.bit_zAt_of_notMem _ (h l)

/-- **The `Z` error on the input of a well-formed qubit is one fault at a preparation** (Gottesman
`1310.2984v3`, Section 6, lines 449–502, every qubit starting as a fresh ancilla): if `q` is acted
on, the first location `L` acting on it is a preparation, and the fault at `L` that is the image
of `Z_q` under its symplectic action gives the same final error and the same flip as the input
error `Symp.eZ q`. -/
theorem QubitWF.exists_prep_fault {q : Q} (h : P.QubitWF q)
    (hq : ∃ l, q ∈ (P.op l).support) :
    ∃ L F, q ∈ (P.op L).support ∧ (P.op L).kind.IsPrep ∧ P.Adm {L} F ∧
      P.outFrame (Symp.eZ q) 0 = P.outFrame 0 F ∧ P.flipIn (Symp.eZ q) 0 = P.flip F := by
  obtain ⟨L, hL⟩ : ∃ L, P.order.find? (fun l => q ∈ (P.op l).support) = some L := by
    obtain ⟨l, hl⟩ := hq
    exact Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨l, P.mem_order l, by simpa using hl⟩)
  have hprep := h.1 L hL
  obtain ⟨hLq, pre, post, hord, hpre⟩ := List.find?_eq_some_iff_append.1 hL
  simp only [decide_eq_true_eq, Bool.not_eq_eq_eq_not, Bool.not_true, decide_eq_false_iff_not]
    at hLq hpre
  have hnd := P.nodup
  rw [hord] at hnd
  have hLpre : L ∉ pre := fun hm => (List.nodup_append.1 hnd).2.2 _ hm _ List.mem_cons_self rfl
  have hLpost : L ∉ post := (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1
  set F : P.Loc → Symp Q F2 := Pi.single L ((P.op L).act (Symp.eZ q)) with hFdef
  have hF0 : ∀ l, l ≠ L → F l = 0 := fun l hl => Pi.single_eq_of_ne hl _
  have hpre' : ∀ a ∈ pre, q ∉ (P.op a).support ∧ F a = 0 :=
    fun a ha => ⟨hpre a ha, hF0 a fun e => hLpre (e ▸ ha)⟩
  have hpost : ∀ a ∈ post, F a = 0 := fun a ha => hF0 a fun e => hLpost (e ▸ ha)
  have hstep : errStep P.op F (Symp.eZ q) L = 0 := by
    rw [errStep, hFdef, Pi.single_eq_same]
    exact ZModModule.add_self _
  -- the input error and the fault cancel
  have hout : P.outFrame (Symp.eZ q) F = 0 := by
    rw [outFrame_eq, hord, List.foldl_append, foldl_errStep_zAt _ _ hpre', List.foldl_cons,
      hstep, foldl_errStep_zero _ _ hpost]
  have hflip : P.flipIn (Symp.eZ q) F = 0 := by
    funext l
    rw [flipIn_eq, Pi.zero_apply]
    by_cases hl : l = L
    · subst hl
      exact Op.bit_of_not_isMeas hprep.not_isMeas _
    rw [hF0 l hl, add_zero, errBefore]
    obtain ⟨B, hB⟩ := List.eq_takeWhile_append_cons (P.mem_order l)
    set T := P.order.takeWhile (fun x => decide (x ≠ l))
    rw [hord] at hB
    rcases List.append_eq_append_iff.1 hB with ⟨c', hTc, hLc⟩ | ⟨a', hpa, hla⟩
    · rcases c' with _ | ⟨x, c''⟩
      · exact absurd (List.cons.inj hLc).1.symm hl
      · obtain ⟨rfl, hpc⟩ := List.cons.inj hLc
        have hc : ∀ a ∈ c'', F a = 0 := fun a ha => hpost a (by
          rw [hpc]
          exact List.mem_append.2 (Or.inl ha))
        rw [hTc, List.foldl_append, foldl_errStep_zAt P.op F hpre', List.foldl_cons, hstep,
          foldl_errStep_zero P.op F hc]
        exact Op.bit_zero _
    · have hT : ∀ a ∈ T, q ∉ (P.op a).support ∧ F a = 0 := fun a ha => hpre' a (by
        rw [hpa]
        exact List.mem_append.2 (Or.inl ha))
      rw [foldl_errStep_zAt P.op F hT]
      rcases a' with _ | ⟨x, a''⟩
      · exact absurd (List.cons.inj hla).1 hl
      · obtain rfl := (List.cons.inj hla).1
        refine Op.bit_zAt_of_notMem _ (hpre l ?_)
        rw [hpa]
        exact List.mem_append.2 (Or.inr List.mem_cons_self)
  refine ⟨L, F, hLq, hprep, ⟨fun l hl => hF0 l fun e => hl (e ▸ mem_singleton_self _),
    fun l => ?_⟩, ?_, ?_⟩
  · by_cases hl : l = L
    · subst hl
      intro y hy
      rw [hFdef, Pi.single_eq_same] at hy
      by_contra hy'
      obtain ⟨h1, h2⟩ := Op.act_apply_of_notMem _ hy' (Symp.eZ q)
      have hyq : y ≠ q := fun e => hy' (e ▸ hLq)
      refine Symp.notMem_support.2 ⟨?_, ?_⟩ hy
      · rw [h1]
        rfl
      · rw [h2]
        simp [Symp.eZ, Symp.mk, hyq]
    · rw [hF0 l hl, Symp.support_zero]
      exact empty_subset _
  · have h2 := P.outFrame_add (Symp.eZ q) 0 0 F
    rw [add_zero, zero_add, hout] at h2
    exact eq_of_sub_eq_zero (by rw [ZModModule.sub_eq_add]; exact h2.symm)
  · have h2 := P.flipIn_add (Symp.eZ q) 0 0 F
    rw [add_zero, zero_add, hflip, flipIn_zero] at h2
    exact eq_of_sub_eq_zero (by rw [ZModModule.sub_eq_add]; exact h2.symm)

end Frag

end FTQCLean.Tower
