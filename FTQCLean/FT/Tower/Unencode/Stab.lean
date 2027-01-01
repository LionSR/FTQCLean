/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Unencode.Records

/-!
# The residuals of `Z`-type input errors on one step of unencoding

Soundness of one step of unencoding (`Gadgets.Unenc.IsUnencodingSound.step`) asks that the
residual of a `Z`-type input error without faults (`OutCirc.stabTerm`), a Pauli error with `X` and
`Z` part, lie in the stabilizer space `S` of Pauli errors (Gottesman, `arXiv:1310.2984v3`,
Section 6, lines 449–502; every qubit of the circuit of every level starts as a fresh `|0⟩`, which
a `Z` error fixes). The residual is additive up to a shift of the record (`OutCirc.stabTerm_add`),
so it suffices to treat a `Z` error on one qubit of one step of unencoding. This file treats the
two ingredients that only concern one step:

* if the qubit is an ancilla of a copy of the decoding gadget, the residual is zero by the
  certificate of the decoding gadget (`Gadgets.Unenc.IsDecoding.ancX`, `ancZ`) and the additivity
  of its rules (`Gadgets.Unenc.stabTerm_step_anc`);
* a fault path with at most one location of the encoded circuit has an empty reduced fault path
  and no faulty copy (`Gadgets.Unenc.down_singleton_inl`, `Gadgets.Unenc.copies_singleton_inl`),
  since one fault on one location is not a bad truncated extended rectangle for `t ≥ 1`.

A `Z` error on another qubit is treated from soundness of the step itself
(`Gadgets.Unenc.stabTerm_step_of_not_anc`), inside the invariants of the tower with storage steps
(`Gadgets.Unenc.WaitTower.IsSound.step`, `FT/Tower/Unencode/WaitTower.lean`).

## Main statements

* `FTQCLean.FT.truncBad_eq_empty_of_card_le`: at most `t` faults leave no bad truncated extended
  rectangle.
* `FTQCLean.Tower.Gadgets.Unenc.down_empty`, `down_singleton_inl`, `copies_empty`,
  `copies_singleton_inl`: fault paths with at most one location of the encoded circuit.
* `FTQCLean.Tower.Gadgets.Unenc.stabTerm_step_anc`: the residual of a `Z` error on an ancilla of
  a copy of the decoding gadget is zero.

**Scope restriction (unencoding semantics):** the decoding gadget enters through its certificate
`Gadgets.Unenc.IsDecoding`, whose additivity holds on the set `RU` of records; the records of the
copies are assumed to lie in it. Recorded in `docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset PauliFrame CircuitMemory

namespace FT

/-- **At most `t` faults leave no bad truncated extended rectangle.** -/
theorem truncBad_eq_empty_of_card_le {Loc₁ Loc₀ : Type*} [DecidableEq Loc₁] [DecidableEq Loc₀]
    (E : Loc₀ → Finset Loc₁) {t : ℕ} (l : List Loc₀) {Φ : Finset Loc₁} (h : #Φ ≤ t) :
    truncBad E t l Φ = ∅ := by
  induction l with
  | nil => rfl
  | cons L l ih =>
    have hc := card_le_card (inter_subset_left : Φ ∩ E L ⊆ Φ)
    rw [truncBad, ih, biUnion_empty, sdiff_empty]
    split_ifs
    · omega
    · rfl

end FT

namespace FTQCLean.Tower

namespace Gadgets.Unenc

variable {G : Gadgets} (t : ℕ) (U : G.Unenc) {Out O : Type} [Fintype O] [DecidableEq O]

/-! ### Fault paths with at most one location of the encoded circuit -/

theorem down_empty (Y : OutCirc Out O) : U.down t Y ∅ = ∅ := by
  refine FT.truncBad_eq_empty_of_card_le _ _ ?_
  exact (card_eq_zero.2 (eq_empty_of_forall_notMem fun y hy =>
    notMem_empty _ (mem_preimage.1 hy))).trans_le (Nat.zero_le t)

theorem down_singleton_inl (ht : 1 ≤ t) (Y : OutCirc Out O) (x : (G.compile Y.circ).Loc) :
    U.down t Y {Sum.inl x} = ∅ := by
  refine FT.truncBad_eq_empty_of_card_le _ _ (le_trans ?_ ht)
  refine (card_le_card fun y hy => ?_).trans (card_singleton x).le
  exact mem_singleton.2 (Sum.inl_injective (mem_singleton.1 (mem_preimage.1 hy)))

theorem copies_empty (Y : OutCirc Out O) : U.copies Y ∅ = ∅ :=
  eq_empty_of_forall_notMem fun o ho => by
    classical
    obtain ⟨y, hy⟩ := (mem_filter.1 ho).2
    exact notMem_empty _ hy

theorem copies_singleton_inl (Y : OutCirc Out O) (x : (G.compile Y.circ).Loc) :
    U.copies Y {Sum.inl x} = ∅ :=
  eq_empty_of_forall_notMem fun o ho => by
    classical
    obtain ⟨y, hy⟩ := (mem_filter.1 ho).2
    exact Sum.inr_ne_inl (mem_singleton.1 hy)

/-! ### The ancillas of the copies of the decoding gadget -/

variable {U} {Y : OutCirc Out O}

/-- The input of the copy of the decoding gadget of `o'`, for the input error `Z` on the ancilla
`a` of the copy of `o`: `Z` on `a` if `o' = o`, nothing otherwise. -/
theorem comap_copyEmb_prefix_zAt (o o' : O) (a : U.UAnc) {pfx : List (U.step Y).circ.frag.Loc}
    (hpfx : ∀ c ∈ pfx, ∃ o'', o'' ≠ o' ∧ ∃ z, c = Sum.inr (o'', z)) :
    Symp.comap (U.copyEmb Y o')
        ((((G.compile Y.circ).frag.order.map Sum.inl : List (U.step Y).circ.frag.Loc) ++
          pfx).foldl (errStep (U.step Y).circ.frag.op 0) (Symp.eZ (U.copyEmb Y o (Sum.inr a)))) =
      if o' = o then Symp.eZ (Sum.inr a) else 0 := by
  have h1 : ∀ c ∈ ((G.compile Y.circ).frag.order.map Sum.inl : List (U.step Y).circ.frag.Loc),
      U.copyEmb Y o (Sum.inr a) ∉ ((U.step Y).circ.frag.op c).support ∧
        (0 : (U.step Y).circ.frag.Loc → Symp (U.step Y).circ.Q F2) c = 0 := by
    intro c hc
    obtain ⟨l, -, rfl⟩ := List.mem_map.1 hc
    exact ⟨U.copyEmb_inr_notMem_support Y o a l, rfl⟩
  have h2 : ∀ c ∈ pfx, ∀ b, U.copyEmb Y o' b ∉ ((U.step Y).circ.frag.op c).support := by
    intro c hc b
    obtain ⟨o'', ho'', z, rfl⟩ := hpfx c hc
    exact U.copyEmb_notMem_support Y ho'' z b
  have h3 : ∀ c ∈ pfx, Symp.support
      ((0 : (U.step Y).circ.frag.Loc → Symp (U.step Y).circ.Q F2) c) ⊆
        ((U.step Y).circ.frag.op c).support := fun c _ => by
    rw [Pi.zero_apply, Symp.support_zero]
    exact empty_subset _
  rw [List.foldl_append, foldl_errStep_zAt _ _ h1, comap_foldl_errStep_of_disjoint _ _ _ h2 h3]
  split_ifs with h
  · subst h
    exact comap_zAt _ _
  · refine comap_zAt_of_ne _ fun u hu => ?_
    rcases u with b | a'
    · rw [copyEmb_inl, copyEmb_inr] at hu
      exact Sum.inl_ne_inr hu
    · rw [copyEmb_inr, copyEmb_inr] at hu
      exact h (Prod.mk.inj (Sum.inr.inj hu)).1

/-- The flip of the input error `Z` on the ancilla `a` of the copy of `o` at the locations of the
encoded circuit: nothing. -/
theorem flipIn_step_zAt_anc_inl (o : O) (a : U.UAnc) (l : (G.compile Y.circ).frag.Loc) :
    (U.step Y).circ.frag.flipIn (Symp.eZ (U.copyEmb Y o (Sum.inr a))) 0 (Sum.inl l) = 0 := by
  refine (Frag.flipIn_segment (U.step Y).circ.frag (G.compile Y.circ).frag
    Function.Embedding.inl Function.Embedding.inl (U.op_inl Y) (pfx := [])
    (sfx := (((univ : Finset O).toList ×ˢ U.frag.order).map Sum.inr :
      List (U.step Y).circ.frag.Loc)) ?_ _ 0 l).trans ?_
  · rw [List.nil_append]
    rfl
  · rw [List.foldl_nil, comap_zAt_of_ne _ fun x hx => by
      rw [copyEmb_inr] at hx
      exact Sum.inl_ne_inr hx]
    have h0 : ∀ F : (G.compile Y.circ).frag.Loc → Symp (G.compile Y.circ).Q F2, (∀ y, F y = 0) →
        (G.compile Y.circ).frag.flipIn 0 F l = 0 := fun F hF => by
      obtain rfl : F = 0 := funext hF
      rw [Frag.flipIn_zero, Frag.flip_zero]
      rfl
    exact h0 _ fun _ => map_zero _

/-- The flip of the input error `Z` on the ancilla `a` of the copy of `o` at the copy of `o'`. -/
theorem flipIn_step_zAt_anc_copy (o o' : O) (a : U.UAnc) (y : U.frag.Loc) :
    (U.step Y).circ.frag.flipIn (Symp.eZ (U.copyEmb Y o (Sum.inr a))) 0 (U.locCopy Y o' y) =
      U.frag.flipIn (if o' = o then Symp.eZ (Sum.inr a) else 0) 0 y := by
  obtain ⟨pfx, sfx, hord, hother⟩ := U.exists_order_step Y o'
  rw [Frag.flipIn_segment _ U.frag _ _ (U.op_locCopy Y o') hord,
    comap_copyEmb_prefix_zAt o o' a fun c hc => hother c (List.mem_append_left _ hc)]
  congr 1

/-- The final error on the copy of `o'` of the input error `Z` on the ancilla `a` of the copy of
`o`. -/
theorem comap_outFrame_step_zAt_anc (o o' : O) (a : U.UAnc) :
    Symp.comap (U.copyEmb Y o')
        ((U.step Y).circ.frag.outFrame (Symp.eZ (U.copyEmb Y o (Sum.inr a))) 0) =
      U.frag.outFrame (if o' = o then Symp.eZ (Sum.inr a) else 0) 0 := by
  obtain ⟨pfx, sfx, hord, hother⟩ := U.exists_order_step Y o'
  have hsfx : ∀ c ∈ sfx, ∀ b, U.copyEmb Y o' b ∉ ((U.step Y).circ.frag.op c).support := by
    intro c hc b
    obtain ⟨o'', ho'', z, rfl⟩ := hother c (List.mem_append_right _ hc)
    exact U.copyEmb_notMem_support Y ho'' z b
  rw [Frag.comap_outFrame_segment _ U.frag _ _ (U.op_locCopy Y o') hord _ 0 hsfx
      fun c _ => by rw [Pi.zero_apply, Symp.support_zero]; exact empty_subset _,
    comap_copyEmb_prefix_zAt o o' a fun c hc => hother c (List.mem_append_left _ hc)]
  congr 1

theorem f2_add_add_add (A D P T w : F2) : A + (D + P + w) + (D + T + w) = A + P + T := by
  revert A D P T w
  decide

theorem f2_cancel (A B C : F2) (h : A + B = 0) : A + (C + B) + C = 0 := by
  revert A B C
  decide

/-- **The residual of a `Z` error on an ancilla of a copy of the decoding gadget is zero**
(Gottesman `1310.2984v3`, Section 6, lines 449–502), for the tracking rule of one step of
unencoding followed by any rule `fr₀` on the decoded record: only the records of the copy of `o`
are flipped, by the flip of `Z` on `a` in the decoding gadget; by additivity of the rules of the
decoding gadget at the corrected record of the copy (`hr`) the change of the rule is the rule on
that flip, which undoes the final error at the output by the certificate
(`IsDecoding.ancX`, `IsDecoding.ancZ`). -/
theorem stabTerm_step_anc {V : Submodule F2 (Symp G.B F2)} {t : ℕ}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)} (hU : U.IsDecoding V t lx lz trX trZ RU)
    (fr₀ : (Y.circ.Loc → F2) → Symp O F2) (o : O) (a : U.UAnc)
    {r : (U.step Y).circ.Loc → F2}
    (hr : (fun y => r (U.locCopy Y o y)) + U.frag.flipIn (extendInl
      ((decState (G := G) (fun l => r (Sum.inl l)) Y.circ.frag.order).1 (Y.out o))) 0 ∈ RU) :
    (U.step Y).stabTerm
      (fun r => U.frStep Y trX trZ r + fr₀ (G.decode Y.circ fun l => r (Sum.inl l)))
      (Symp.eZ (U.copyEmb Y o (Sum.inr a))) r = 0 := by
  have hinl : ∀ l, (r + (U.step Y).circ.frag.flipIn (Symp.eZ (U.copyEmb Y o (Sum.inr a))) 0)
      (Sum.inl l) = r (Sum.inl l) := fun l =>
    (congrArg (r (Sum.inl l) + ·) (flipIn_step_zAt_anc_inl o a l)).trans (add_zero _)
  have hcopy : ∀ o' y, (r + (U.step Y).circ.frag.flipIn (Symp.eZ (U.copyEmb Y o (Sum.inr a))) 0)
      (U.locCopy Y o' y) = r (U.locCopy Y o' y) +
        U.frag.flipIn (if o' = o then Symp.eZ (Sum.inr a) else 0) 0 y := fun o' y =>
    congrArg (r (U.locCopy Y o' y) + ·) (flipIn_step_zAt_anc_copy o o' a y)
  have hz : U.frag.outFrame 0 0 = 0 := by
    rw [Frag.outFrame_eq]
    exact foldl_errStep_zero _ _ fun _ _ => rfl
  have hf : U.frag.flipIn 0 0 = 0 := by rw [Frag.flipIn_zero, Frag.flip_zero]
  have hdec : decState (G := G) (fun l => (r + (U.step Y).circ.frag.flipIn
      (Symp.eZ (U.copyEmb Y o (Sum.inr a))) 0) (Sum.inl l)) Y.circ.frag.order =
      decState (G := G) (fun l => r (Sum.inl l)) Y.circ.frag.order :=
    congrArg (fun f => decState (G := G) f Y.circ.frag.order) (funext hinl)
  have hD : G.decode Y.circ (fun l => (r + (U.step Y).circ.frag.flipIn
      (Symp.eZ (U.copyEmb Y o (Sum.inr a))) 0) (Sum.inl l)) =
          G.decode Y.circ fun l => r (Sum.inl l) :=
    congrArg _ (funext hinl)
  have hshift : ∀ {tr : (U.frag.Loc → F2) → F2} {ρ c d : U.frag.Loc → F2},
      (∀ δ, tr (ρ + c + δ) = tr (ρ + c) + tr δ) →
        tr ((fun y => ρ y + d y) + c) = tr (ρ + c) + tr d := by
    intro tr ρ c d h
    rw [← h]
    congr 1
    funext y
    simp only [Pi.add_apply]
    ring
  refine Symp.ext_xz (funext fun o' => ?_) (funext fun o' => ?_)
  · have hx : Symp.x (Symp.comap (U.step Y).out
        ((U.step Y).circ.frag.outFrame (Symp.eZ (U.copyEmb Y o (Sum.inr a))) 0)) o' =
        Symp.x (U.frag.outFrame (if o' = o then Symp.eZ (Sum.inr a) else 0) 0) (Sum.inr U.out) :=
      congrArg (fun e => Symp.x e (Sum.inr U.out)) (comap_outFrame_step_zAt_anc o o' a)
    simp only [OutCirc.stabTerm, map_add, Pi.add_apply, frStep, Symp.x_mk, trackX, hcopy, hx]
    rw [hdec, hD, f2_add_add_add, map_zero, Pi.zero_apply]
    by_cases h : o' = o
    · subst h
      simp only [↓reduceIte]
      rw [hshift (hU.trX_add _ hr)]
      exact f2_cancel _ _ _ (hU.ancX a)
    · simp only [h, ↓reduceIte, hz, hf, Pi.zero_apply, add_zero, map_zero, zero_add]
      exact CharTwo.add_self_eq_zero _
  · have hzz : Symp.z (Symp.comap (U.step Y).out
        ((U.step Y).circ.frag.outFrame (Symp.eZ (U.copyEmb Y o (Sum.inr a))) 0)) o' =
        Symp.z (U.frag.outFrame (if o' = o then Symp.eZ (Sum.inr a) else 0) 0) (Sum.inr U.out) :=
      congrArg (fun e => Symp.z e (Sum.inr U.out)) (comap_outFrame_step_zAt_anc o o' a)
    simp only [OutCirc.stabTerm, map_add, Pi.add_apply, frStep, Symp.z_mk, trackZ, hcopy, hzz]
    rw [hdec, hD, f2_add_add_add, map_zero, Pi.zero_apply]
    by_cases h : o' = o
    · subst h
      simp only [↓reduceIte]
      rw [hshift (hU.trZ_add _ hr)]
      exact f2_cancel _ _ _ (hU.ancZ a)
    · simp only [h, ↓reduceIte, hz, hf, Pi.zero_apply, add_zero, map_zero, zero_add]
      exact CharTwo.add_self_eq_zero _

end Gadgets.Unenc

end FTQCLean.Tower
