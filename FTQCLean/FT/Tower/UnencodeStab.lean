/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.UnencodeRecords

/-!
# The residuals of `Z`-type input errors at every level of unencoding

Soundness of unencoding at level `n` (`Gadgets.Unenc.isUnencodingSound_lev`) asks, at every level
below `n`, that the sector of the residual of a `Z`-type input error without faults
(`OutCirc.stabTerm`) lie in the stabilizer space `S`. This file proves that hypothesis from its
instance at level `0` (Gottesman, `arXiv:1310.2984v3`, Section 6, lines 449–502; every qubit of
the circuit of every level starts as a fresh `|0⟩`, which a `Z` error fixes).

The residual is additive up to a shift of the record (`OutCirc.stabTerm_add`), so it suffices to
treat a `Z` error on one qubit `q` of the circuit of level `k + 1`, one step of unencoding applied
to the circuit of level `k`:

* if `q` is an ancilla of a copy of the decoding gadget, the residual is zero by the certificate
  of the decoding gadget (`Gadgets.Unenc.IsDecoding.ancX`, `ancZ`) and the additivity of its
  rules (`Gadgets.Unenc.stabTerm_step_anc`);
* otherwise, if `q` is acted on, the input error is one fault at the preparation of `q`
  (`Frag.QubitWF.exists_prep_fault`), which is a location of the encoded circuit; one fault on
  one location is not a bad truncated extended rectangle for `t ≥ 1`, so the bad region of this
  fault path is empty and soundness at level `k + 1` puts the sector of the residual in `S`
  (`Gadgets.Unenc.sec_stabTerm_succ_of_not_anc`); if `q` is not acted on, the residual is zero.

Soundness at level `k + 1` needs the hypothesis only below `k + 1`, so the levels are treated by
strong induction (`Gadgets.Unenc.sec_stabTerm_mem_lev`).

## Main statements

* `FTQCLean.FT.truncBad_eq_empty_of_card_le`: at most `t` faults leave no bad truncated extended
  rectangle.
* `FTQCLean.Tower.Gadgets.Unenc.stabTerm_step_anc`: the residual of a `Z` error on an ancilla of
  a copy of the decoding gadget is zero.
* `FTQCLean.Tower.Gadgets.Unenc.sec_stabTerm_mem_lev`: the stabilizer hypothesis at every level
  from its instance at level `0`.
* `FTQCLean.Tower.Gadgets.Unenc.isUnencodingSound_lev_of_base`,
  `FTQCLean.Tower.Gadgets.Unenc.ancillaQuality_lev_of_base`: soundness of unencoding and
  `CircuitMemory.AncillaQuality` at every level, with the stabilizer hypothesis at level `0` only.
* `FTQCLean.Tower.Gadgets.Unenc.ancillaQuality_lev_graphStab`: the same for the graph subspace of
  a Pauli-frame correction, which satisfies `CircuitMemory.IsPairStab`.

The record hypotheses of `Gadgets.Unenc.isUnencodingSound_lev` are discharged in these
statements by certificates on single fragments: logical gadgets with supported junk states
(`Gadgets.IsLogical`, `Gadgets.IsLogical.SupportedIn`) and the records of the decoding gadget on
encoded inputs (`Gadgets.Unenc.SupportedIn`, `FT/Tower/UnencodeRecords.lean`).

**Scope restriction (unencoding semantics):** besides the hypotheses of
`Gadgets.Unenc.isUnencodingSound_lev` other than the stabilizer and record hypotheses, the
certificates `Gadgets.IsLogical`, `Gadgets.IsLogical.SupportedIn` and
`Gadgets.Unenc.SupportedIn` are hypotheses, and the logical circuit must satisfy the stabilizer
hypothesis at level `0` (`h0`): the sector of the final error on its outputs of
a `Z`-type input error lies in `S`. For a logical circuit that is a measurement-free Clifford
preparation of the ideal output this holds for the sector of the stabilizer of its output state
(`OutCirc.comap_outFrame_mem_stateStab`); with measurements whose random outcomes affect the
outputs it can fail. Recorded in `docs/paper-gaps/gottesman_unencoding.tex`.
-/

open Finset PauliFrame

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

variable (X : OutCirc Out O)

/-- Without faults there is no logical failure at any level. -/
theorem not_fail_empty : ∀ n, ¬ U.fail t X n ∅
  | 0 => fun h => not_nonempty_empty h
  | n + 1 => fun h => not_fail_empty n (cast (congrArg (U.fail t X n)
      (down_empty t U (U.lev X n))) h)

/-- Without faults the bad region is empty at every level. -/
theorem region_empty : ∀ n, U.region t X n ∅ = ∅
  | 0 => rfl
  | n + 1 => (congrArg₂ (· ∪ ·) ((congrArg (U.region t X n) (down_empty t U (U.lev X n))).trans
      (region_empty n)) (copies_empty U (U.lev X n))).trans (empty_union _)

/-! ### The ancillas of the copies of the decoding gadget -/

variable {U} {Y : OutCirc Out O}

/-- The input of the copy of the decoding gadget of `o'`, for the input error `Z` on the ancilla
`a` of the copy of `o`: `Z` on `a` if `o' = o`, nothing otherwise. -/
theorem comap_copyEmb_prefix_zAt (o o' : O) (a : U.UAnc) {pfx : List (U.step Y).circ.frag.Loc}
    (hpfx : ∀ c ∈ pfx, ∃ o'', o'' ≠ o' ∧ ∃ z, c = Sum.inr (o'', z)) :
    Symp.comap (U.copyEmb Y o')
        ((((G.compile Y.circ).frag.order.map Sum.inl : List (U.step Y).circ.frag.Loc) ++
          pfx).foldl (errStep (U.step Y).circ.frag.op 0) (zAt (U.copyEmb Y o (Sum.inr a)))) =
      if o' = o then zAt (Sum.inr a) else 0 := by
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
    (U.step Y).circ.frag.flipIn (zAt (U.copyEmb Y o (Sum.inr a))) 0 (Sum.inl l) = 0 := by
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
    (U.step Y).circ.frag.flipIn (zAt (U.copyEmb Y o (Sum.inr a))) 0 (U.locCopy Y o' y) =
      U.frag.flipIn (if o' = o then zAt (Sum.inr a) else 0) 0 y := by
  obtain ⟨pfx, sfx, hord, hother⟩ := U.exists_order_step Y o'
  rw [Frag.flipIn_segment _ U.frag _ _ (U.op_locCopy Y o') hord,
    comap_copyEmb_prefix_zAt o o' a fun c hc => hother c (List.mem_append_left _ hc)]
  congr 1

/-- The final error on the copy of `o'` of the input error `Z` on the ancilla `a` of the copy of
`o`. -/
theorem comap_outFrame_step_zAt_anc (o o' : O) (a : U.UAnc) :
    Symp.comap (U.copyEmb Y o')
        ((U.step Y).circ.frag.outFrame (zAt (U.copyEmb Y o (Sum.inr a))) 0) =
      U.frag.outFrame (if o' = o then zAt (Sum.inr a) else 0) 0 := by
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
      (zAt (U.copyEmb Y o (Sum.inr a))) r = 0 := by
  have hinl : ∀ l, (r + (U.step Y).circ.frag.flipIn (zAt (U.copyEmb Y o (Sum.inr a))) 0)
      (Sum.inl l) = r (Sum.inl l) := fun l =>
    (congrArg (r (Sum.inl l) + ·) (flipIn_step_zAt_anc_inl o a l)).trans (add_zero _)
  have hcopy : ∀ o' y, (r + (U.step Y).circ.frag.flipIn (zAt (U.copyEmb Y o (Sum.inr a))) 0)
      (U.locCopy Y o' y) = r (U.locCopy Y o' y) +
        U.frag.flipIn (if o' = o then zAt (Sum.inr a) else 0) 0 y := fun o' y =>
    congrArg (r (U.locCopy Y o' y) + ·) (flipIn_step_zAt_anc_copy o o' a y)
  have hz : U.frag.outFrame 0 0 = 0 := by
    rw [Frag.outFrame_eq]
    exact foldl_errStep_zero _ _ fun _ _ => rfl
  have hf : U.frag.flipIn 0 0 = 0 := by rw [Frag.flipIn_zero, Frag.flip_zero]
  have hdec : decState (G := G) (fun l => (r + (U.step Y).circ.frag.flipIn
      (zAt (U.copyEmb Y o (Sum.inr a))) 0) (Sum.inl l)) Y.circ.frag.order =
      decState (G := G) (fun l => r (Sum.inl l)) Y.circ.frag.order :=
    congrArg (fun f => decState (G := G) f Y.circ.frag.order) (funext hinl)
  have hD : G.decode Y.circ (fun l => (r + (U.step Y).circ.frag.flipIn
      (zAt (U.copyEmb Y o (Sum.inr a))) 0) (Sum.inl l)) = G.decode Y.circ fun l => r (Sum.inl l) :=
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
        ((U.step Y).circ.frag.outFrame (zAt (U.copyEmb Y o (Sum.inr a))) 0)) o' =
        Symp.x (U.frag.outFrame (if o' = o then zAt (Sum.inr a) else 0) 0) (Sum.inr U.out) :=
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
        ((U.step Y).circ.frag.outFrame (zAt (U.copyEmb Y o (Sum.inr a))) 0)) o' =
        Symp.z (U.frag.outFrame (if o' = o then zAt (Sum.inr a) else 0) 0) (Sum.inr U.out) :=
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

/-! ### The other qubits of one step of unencoding -/

variable (U)

/-- **The residual of a `Z` error on a qubit that is not an ancilla of a copy of the decoding
gadget** at level `n + 1` lies in `S` when unencoding is sound there, for `t ≥ 1`. If the qubit
is acted on, its input error is one fault at its preparation (`Frag.QubitWF.exists_prep_fault`);
the decoding gadget prepares no qubit of its input block (`IsWellFormed.block_not_prep`), so the
preparation is a location of the encoded circuit, one fault there leaves the effective fault path
empty (`down_singleton_inl`), and soundness puts the residual in `S` modulo the empty region. If
the qubit is not acted on, it is not an output qubit and the residual is zero. -/
theorem sec_stabTerm_succ_of_not_anc (ht : 1 ≤ t) (hUW : U.IsWellFormed) (n : ℕ)
    (hW : (U.lev X (n + 1)).circ.frag.WellFormed)
    {fr : ((U.lev X (n + 1)).circ.Loc → F2) → Symp O F2} {sec : Symp O F2 →+ (O → F2)}
    {S : Submodule F2 (O → F2)}
    (hsound : IsUnencodingSound (U.lev X (n + 1)) fr (U.region t X (n + 1)) (U.fail t X (n + 1))
      sec S)
    {q : (U.lev X (n + 1)).circ.Q} (hq : ∀ o a, q ≠ U.copyEmb (U.lev X n) o (Sum.inr a))
    {r : (U.lev X (n + 1)).circ.Loc → F2} (hr : (U.lev X (n + 1)).circ.frag.recLaw r ≠ 0) :
    sec ((U.lev X (n + 1)).stabTerm fr (zAt q) r) ∈ S := by
  have hWq := (Frag.wellFormed_iff _).1 hW q
  by_cases htouch : ∃ l, q ∈ ((U.lev X (n + 1)).circ.frag.op l).support
  · obtain ⟨L, F, hLq, hprep, hadm, hout, hflip⟩ := Frag.QubitWF.exists_prep_fault _ hWq htouch
    rw [OutCirc.stabTerm_eq_residual _ _ hout hflip]
    rcases L with x | ⟨o, y⟩
    · have hfail : ¬ U.fail t X (n + 1) {Sum.inl x} := fun h => not_fail_empty t U X n
        (cast (congrArg (U.fail t X n) (down_singleton_inl t U ht (U.lev X n) x)) h)
      have hreg : U.region t X (n + 1) {Sum.inl x} = ∅ :=
        (congrArg₂ (· ∪ ·) ((congrArg (U.region t X n)
          (down_singleton_inl t U ht (U.lev X n) x)).trans (region_empty t U X n))
          (copies_singleton_inl U (U.lev X n) x)).trans (empty_union _)
      have h := hsound {Sum.inl x} F hadm hfail r hr
      rw [hreg] at h
      exact h.mem_of_empty
    · obtain ⟨u, hu, he⟩ := mem_support_op_inr_iff.1 hLq
      rcases u with b | a
      · exact absurd hprep (hUW.block_not_prep y b hu)
      · exact absurd he.symm (hq o a)
  · simp only [not_exists] at htouch
    obtain ⟨h1, h2⟩ := Frag.outFrame_flipIn_of_untouched _ htouch
    rw [OutCirc.stabTerm, h1, h2, add_zero,
      comap_zAt_of_ne (U.lev X (n + 1)).out fun o h => hq o U.out h.symm, zero_add,
      ZModModule.add_self, map_zero]
    exact S.zero_mem

/-! ### Every level -/

/-- **The stabilizer hypothesis of unencoding at every level from level `0`** (Gottesman
`1310.2984v3`, Section 6, lines 449–502). Under the hypotheses of `isUnencodingSound_lev` other
than the stabilizer hypothesis, with `t ≥ 1`, if the sector of the final error on the outputs of
the logical circuit of every `Z`-type input error lies in `S` (`h0`), then at every level below
`n` the sector of the residual of every `Z`-type input error without faults lies in `S`. By
strong induction on the level: the residual is additive (`OutCirc.sec_stabTerm_mem_of_zAt`), the
`Z` error on an ancilla of a copy of the decoding gadget has residual zero
(`stabTerm_step_anc`), and that on another qubit has its residual in `S` by soundness at the same
level (`sec_stabTerm_succ_of_not_anc`), which needs the hypothesis only at the levels below. -/
theorem sec_stabTerm_mem_lev {V : Submodule F2 (Symp G.B F2)}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)}
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec)
    (hU : U.IsDecoding V t lx lz trX trZ RU) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (hlaw : ∀ C : Circ Out, C.frag.WellFormed → ∀ s₀, ∑ s₁ with G.decode C s₁ = s₀,
      (G.compile C).frag.recLaw s₁ = C.frag.recLaw s₀)
    (hR : ∀ C : Circ Out, C.frag.WellFormed → ∀ s₁, (G.compile C).frag.recLaw s₁ ≠ 0 →
      G.RecordsIdeal R Rec C s₁)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ) (hRU : ∀ k < n, ∀ s : (U.lev X (k + 1)).circ.frag.Loc → F2,
      (U.lev X (k + 1)).circ.frag.recLaw s ≠ 0 → ∀ o,
        (fun y => s (U.locCopy (U.lev X k) o y)) + U.frag.flipIn (extendInl
          ((decState (G := G) (fun l => s (Sum.inl l)) (U.lev X k).circ.frag.order).1
            ((U.lev X k).out o))) 0 ∈ RU)
    {sec : Symp O F2 →+ (O → F2)}
    (hsec : ∀ e e' o, Symp.x e o = Symp.x e' o → Symp.z e o = Symp.z e' o → sec e o = sec e' o)
    {S : Submodule F2 (O → F2)} (ht : 1 ≤ t)
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      sec (Symp.comap X.out (X.circ.frag.outFrame v 0)) ∈ S) :
    ∀ k < n, ∀ v : Symp (U.lev X k).circ.Q F2, Symp.x v = 0 →
      ∀ r, (U.lev X k).circ.frag.recLaw r ≠ 0 →
        sec ((U.lev X k).stabTerm (U.frLev X trX trZ k) v r) ∈ S := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro hk v hv r hr
  refine OutCirc.sec_stabTerm_mem_of_zAt _ (fun q r hr => ?_) hv hr
  rcases k with _ | k
  · rw [OutCirc.stabTerm]
    simp only [frLev, add_zero]
    exact h0 _ (x_zAt q)
  · by_cases hq : ∃ o a, q = U.copyEmb (U.lev X k) o (Sum.inr a)
    · obtain ⟨o, a, rfl⟩ := hq
      have h := stabTerm_step_anc hU (U.frLev X trX trZ k) o a (hRU k (by omega) r hr o)
      rw [show (U.lev X (k + 1)).stabTerm (U.frLev X trX trZ (k + 1))
        (zAt (U.copyEmb (U.lev X k) o (Sum.inr a))) r = 0 from h, map_zero]
      exact S.zero_mem
    · simp only [not_exists] at hq
      exact U.sec_stabTerm_succ_of_not_anc t X ht hUW k
        (U.wellFormed_lev X hG hUW hX hXout hmeas (k + 1))
        (U.isUnencodingSound_lev t X hFT hd hlog hT hU hG hUW hX hXout hlaw hR hmeas (k + 1)
          (fun j hj => hRU j (by omega)) hsec fun j hj => ih j hj (by omega)) hq hr

/-- **Soundness of unencoding at every level, from the stabilizer hypothesis at level `0`**
(Gottesman `1310.2984v3`, Section 6, lines 449–502; FGL `1808.03821`, Lemma 5;
Aliferis–Gottesman–Preskill, `quant-ph/0504218`, §5 and §9): `isUnencodingSound_lev` with its
stabilizer hypothesis at every level replaced by `t ≥ 1` and the hypothesis `h0` on the logical
circuit (`sec_stabTerm_mem_lev`), and its record hypotheses discharged by certificates on single
fragments: noiseless simulation and code-space records of one level of encoding from logical
gadgets `H` with `H.SupportedIn R Rec` (as in `IsWellFormed.toleratesRate_iterate`), and the
records of the copies of the decoding gadget from `U.SupportedIn H RU`
(`SupportedIn.mem_lev`). -/
theorem isUnencodingSound_lev_of_base {V : Submodule F2 (Symp G.B F2)}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)}
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec)
    (hU : U.IsDecoding V t lx lz trX trZ RU) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (H : G.IsLogical) (hS : H.SupportedIn R Rec) (hUS : U.SupportedIn H RU)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ)
    {sec : Symp O F2 →+ (O → F2)}
    (hsec : ∀ e e' o, Symp.x e o = Symp.x e' o → Symp.z e o = Symp.z e' o → sec e o = sec e' o)
    {S : Submodule F2 (O → F2)} (ht : 1 ≤ t)
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      sec (Symp.comap X.out (X.circ.frag.outFrame v 0)) ∈ S) :
    IsUnencodingSound (U.lev X n) (U.frLev X trX trZ n) (U.region t X n) (U.fail t X n) sec S :=
  have hlaw := fun (C : Circ Out) (hC : C.frag.WellFormed) s₀ =>
    (H.simRel hC).sum_decode_recLaw s₀
  have hR := fun (C : Circ Out) (hC : C.frag.WellFormed) s hs => hS.recordsIdeal H hC s hs
  have hRU := fun k (_ : k < n) => hUS.mem_lev U X hG hUW hX hXout hmeas k
  U.isUnencodingSound_lev t X hFT hd hlog hT hU hG hUW hX hXout hlaw hR hmeas n hRU hsec
    (U.sec_stabTerm_mem_lev t X hFT hd hlog hT hU hG hUW hX hXout hlaw hR hmeas n hRU hsec ht h0)

open Classical in
/-- **An ancilla pair prepared and unencoded at level `n` satisfies `AncillaQuality`, from the
stabilizer hypothesis at level `0`** (link 7 of the constant-overhead chain; Gottesman
`1310.2984v3`, Section 6, lines 441–502; FGL `1808.03821`, Lemma 5): `ancillaQuality_lev` with
its stabilizer hypothesis at every level replaced by the hypothesis `h0` on the logical circuit
(`sec_stabTerm_mem_lev`; `t ≥ 1` is already a hypothesis), and its record hypotheses discharged by
logical gadgets `H` with `H.SupportedIn R Rec` and the certificate `U.SupportedIn H RU` of the
decoding gadget (`SupportedIn.mem_lev`). -/
theorem ancillaQuality_lev_of_base {Q : Type} [Fintype Q] [DecidableEq Q]
    {X : OutCirc Out (Q ⊕ Q)} {V : Submodule F2 (Symp G.B F2)}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)}
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec)
    (hU : U.IsDecoding V t lx lz trX trZ RU) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (H : G.IsLogical) (hS : H.SupportedIn R Rec) (hUS : U.SupportedIn H RU)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ)
    {sec : Symp (Q ⊕ Q) F2 →+ (Q ⊕ Q → F2)}
    (hsec : ∀ e e' o, Symp.x e o = Symp.x e' o → Symp.z e o = Symp.z e' o → sec e o = sec e' o)
    {Sp : Submodule F2 (Q ⊕ Q → F2)}
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      sec (Symp.comap X.out (X.circ.frag.outFrame v 0)) ∈ Sp)
    {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    {Φ : Ω → Finset (U.lev X n).circ.Loc}
    {F : Ω → (U.lev X n).circ.Loc → Symp (U.lev X n).circ.Q F2}
    {s : Ω → (U.lev X n).circ.Loc → F2}
    (hadm : ∀ ω, (U.lev X n).circ.frag.Adm (Φ ω) (F ω))
    (hs0 : ∀ ω, (U.lev X n).circ.frag.recLaw (s ω) = 0 → μ ω = 0) {p : ℝ} (hp : 0 ≤ p)
    (hΦ : SmallSetFlip.IsLocalStochasticSet μ Φ p) (ht : 1 ≤ t)
    (hc : G.levelRatio t p ≤ 1 / 2) :
    CircuitMemory.AncillaQuality μ Sp
      (fun ω => sec ((U.lev X n).residual (U.frLev X trX trZ n) (F ω) (s ω)))
      (fun ω => (U.unencodeGadget t X n).region (Φ ω)) (2 * Fintype.card U.frag.Loc * p)
      (Fintype.card X.circ.Loc * (p * G.levelRatio t p ^ (2 ^ n - 1))) :=
  have hlaw := fun (C : Circ Out) (hC : C.frag.WellFormed) s₀ =>
    (H.simRel hC).sum_decode_recLaw s₀
  have hR := fun (C : Circ Out) (hC : C.frag.WellFormed) s hs => hS.recordsIdeal H hC s hs
  have hRU := fun k (_ : k < n) => hUS.mem_lev U X hG hUW hX hXout hmeas k
  U.ancillaQuality_lev t hFT hd hlog hT hU hG hUW hX hXout hlaw hR hmeas n hRU hsec
    (U.sec_stabTerm_mem_lev t X hFT hd hlog hT hU hG hUW hX hXout hlaw hR hmeas n hRU hsec ht h0)
    hμ0 hadm hs0 hp hΦ ht hc

open Classical in
/-- **`AncillaQuality` and `IsPairStab` for the graph subspace of a Pauli-frame correction**
(Gottesman `1310.2984v3`, Section 6, lines 441–502): for a linear correction `L` that maps the
stabilizers `S` to themselves, the subspace `Sp = graphStab H S L` satisfies `IsPairStab` for
`L` (`CircuitMemory.isPairStab_graphStab`; `L = id` is the encoded Bell pair), and an ancilla pair
prepared and unencoded at level `n` satisfies `AncillaQuality` modulo it, under the hypotheses of
`ancillaQuality_lev_of_base` with `h0` for this subspace. -/
theorem ancillaQuality_lev_graphStab {Q : Type} [Fintype Q] [DecidableEq Q]
    {X : OutCirc Out (Q ⊕ Q)} {V : Submodule F2 (Symp G.B F2)}
    {w : (k : Kind) → Symp (Fin k.arity × G.B) F2 → Symp (Fin k.arity × G.B) F2}
    {T : (k : Kind) → Submodule F2 (Symp (Fin k.arity × G.B) F2)}
    {ideal : (k : Kind) → ((G.gate k).Loc → F2) → Symp (Fin k.arity × G.B) F2 → F2}
    {lx lz : Symp G.B F2 →ₗ[F2] F2} {R : (k : Kind) → Set ((G.gate k).Loc → F2)}
    {Rec : Set (G.ec.Loc → F2)} {trX trZ : (U.frag.Loc → F2) → F2}
    {RU : Set (U.frag.Loc → F2)}
    (hFT : G.IsFT t V w T ideal) (hd : DistGE V (2 * t + 1))
    (hlog : G.IsFrameLogical V w T ideal lx lz) (hT : G.IsTracked R Rec)
    (hU : U.IsDecoding V t lx lz trX trZ RU) (hG : G.IsWellFormed) (hUW : U.IsWellFormed)
    (hX : X.circ.frag.WellFormed) (hXout : ∀ o, ∃ L, X.out o ∈ (X.circ.frag.op L).support)
    (HL : G.IsLogical) (hS : HL.SupportedIn R Rec) (hUS : U.SupportedIn HL RU)
    (hmeas : ∀ o L, X.out o ∈ (X.circ.frag.op L).support → ¬ (X.circ.frag.op L).kind.IsMeas)
    (n : ℕ)
    {sec : Symp (Q ⊕ Q) F2 →+ (Q ⊕ Q → F2)}
    (hsec : ∀ e e' o, Symp.x e o = Symp.x e' o → Symp.z e o = Symp.z e' o → sec e o = sec e' o)
    {C : Type*} [Fintype C] {H : Matrix C Q F2} {S : Submodule F2 (Q → F2)}
    {L : (Q → F2) →ₗ[F2] (Q → F2)} (hL : ∀ x ∈ S, L x ∈ S)
    (h0 : ∀ v : Symp X.circ.Q F2, Symp.x v = 0 →
      sec (Symp.comap X.out (X.circ.frag.outFrame v 0)) ∈ CircuitMemory.graphStab H S L)
    {Ω : Type*} [Fintype Ω] {μ : Ω → ℝ} (hμ0 : ∀ ω, 0 ≤ μ ω)
    {Φ : Ω → Finset (U.lev X n).circ.Loc}
    {F : Ω → (U.lev X n).circ.Loc → Symp (U.lev X n).circ.Q F2}
    {s : Ω → (U.lev X n).circ.Loc → F2}
    (hadm : ∀ ω, (U.lev X n).circ.frag.Adm (Φ ω) (F ω))
    (hs0 : ∀ ω, (U.lev X n).circ.frag.recLaw (s ω) = 0 → μ ω = 0) {p : ℝ} (hp : 0 ≤ p)
    (hΦ : SmallSetFlip.IsLocalStochasticSet μ Φ p) (ht : 1 ≤ t)
    (hc : G.levelRatio t p ≤ 1 / 2) :
    CircuitMemory.AncillaQuality μ (CircuitMemory.graphStab H S L)
        (fun ω => sec ((U.lev X n).residual (U.frLev X trX trZ n) (F ω) (s ω)))
        (fun ω => (U.unencodeGadget t X n).region (Φ ω)) (2 * Fintype.card U.frag.Loc * p)
        (Fintype.card X.circ.Loc * (p * G.levelRatio t p ^ (2 ^ n - 1))) ∧
      CircuitMemory.IsPairStab H S (CircuitMemory.graphStab H S L) L :=
  ⟨U.ancillaQuality_lev_of_base t hFT hd hlog hT hU hG hUW hX hXout HL hS hUS hmeas n hsec h0
    hμ0 hadm hs0 hp hΦ ht hc, CircuitMemory.isPairStab_graphStab hL⟩

end Gadgets.Unenc

end FTQCLean.Tower
