/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.StoredLevel

/-!
# The compiled levels of the AGP tower with Pauli frames

The compiled circuit of the level `k` of the AGP tower with frames is the level `k + 1` with
frames and stored records (`AGP.Compile.fC₀`), truncated and padded as the level `k + 1` itself
(`AGP.Compile.hC'`): `AGP.Compile.fC`. Its frame, placed in the blocks (`AGP.Compile.frFull`),
moves through the gadget of a location of the level `k` location by location
(`CSSTower.frPath`), and through the EC gadget of a link, followed by the correction of the
syndromes of its ancillas at its last location (`AGP.Compile.ecCorr`).

## Main definitions

* `AGP.Compile.fC`, `AGP.Compile.fView`: **the compiled level with frames** and its locations.
* `AGP.Compile.frFull`, `AGP.Compile.frBlk`: the frame placed in the blocks, and that of a block.
* `AGP.Compile.ecCorr`: the correction at the end of the EC gadget of a link of the layout.

## Main statements

* `AGP.Compile.fr_runMem_gadList`: **the frame through the gadget of a location.**
* `AGP.Compile.fr_runMem_ecList`: **the frame through the EC gadget of a link.**

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.6, Sections 12.5.2, 14.3.3; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §§5, 8.2, 8.3.
-/

open Finset

namespace AGP

namespace Compile

open CSSTower (SelectCircuit FQ Lnk SP RLoc)
open HilbertStrip HilbertMB

variable {Out : Type}

/-! ### The last location of an EC gadget -/

section ECLast

variable {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

/-- **The last site of the EC gadget of `k`**: its local location `141`, in the attempt `0`. -/
abbrev ecLastSite (k : Lnk D.prog) : SiteN D.prog M :=
  embA M 0 (DagExRec.Site.ec k 141)

theorem ecLastOf_ecLastSite (k : Lnk D.prog) :
    ecLastOf (Sum.inl (ecLastSite (M := M) k) : LN D.prog M) = some k :=
  rfl

/-- A label ending an EC gadget is the last site of that gadget. -/
theorem eq_ecLastSite_of_ecLastOf {l : LN D.prog M} {k : Lnk D.prog}
    (h : ecLastOf l = some k) : l = Sum.inl (ecLastSite k) := by
  rcases l with (⟨k', ⟨⟨e, a⟩, hpa⟩⟩ | ⟨j, p⟩) | y
  · change (if e.val = 141 then some k' else none) = some k at h
    split_ifs at h with he
    cases h
    obtain rfl : e = 141 := Fin.ext he
    have h141 : (ecAnc (141 : Fin 142)).isSome = false := by decide
    have ha : a = 0 := Fin.ext (hpa.resolve_left (by simp [h141]))
    subst ha
    rfl
  · exact absurd h (by simp [ecLastOf])
  · exact absurd h (by simp [ecLastOf])

variable {h2 : 2 ≤ D.prog.length} {B : Type} [DecidableEq B] {ι : D.Q ↪ B} {a : ℕ}
  {ha : a - 2 ≤ D.prog.length - 2} (ha2 : 2 ≤ a) (hK : 2 ≤ keepStart D zf M a)

/-- The last site of the EC gadget of a link carried by the layout is the location `(0, 141)` of
the EC gadget of that link of the layout. -/
theorem eLab_ecLastSite {k : Lnk D.prog} {κ : Layout.ULink (cutBlk D h2 ι ha)}
    (hk : linkOf D h2 ι ha k = some κ) :
    eLab D M h2 ι ha (Sum.inl (ecLastSite k)) = DagExRec.Site.ec κ (0, 141) := by
  have e : (Sum.inl (ecLastSite (M := M) k) : LN D.prog M) =
      Sum.inl (Sum.inl (k, ⟨((141 : Fin 142), (0 : Fin (M + 1))), Or.inr rfl⟩)) :=
    rfl
  rw [e]
  simp only [eLab, hk]

include ha2 in
/-- **The last site of the EC gadget of a link carried by the layout is kept.** -/
theorem exists_labK_ecLastSite {k : Lnk D.prog} {κ : Layout.ULink (cutBlk D h2 ι ha)}
    (hk : linkOf D h2 ι ha k = some κ) :
    ∃ x : Fin (keepStart D zf M a - 2 + 2), labK zf hK x = Sum.inl (ecLastSite k) := by
  have ht : D.time k.val.1 < a := by
    have := κ.val.1.isLt
    have := (linkOf_eq_some hk).1
    omega
  obtain ⟨hlt, hget⟩ := exists_getElem_time k.val.1
  have hw : D.prog[D.time k.val.1]'hlt ∈ D.prog.take a :=
    List.mem_iff_getElem.mpr ⟨D.time k.val.1, by simp; omega, by simp⟩
  have hs : (DagExRec.Site.ec k 141 : Site D.prog) ∈
      (blockProg D.prog D.basis zf (D.prog[D.time k.val.1]'hlt)).map Prod.fst :=
    (mem_blockProg_fst (List.getElem_mem hlt)).mpr hget.symm
  obtain ⟨y, hy, hys⟩ := List.mem_map.mp hs
  have hyp : y ∈ prefixProg D.prog D.basis zf a := List.mem_flatMap.mpr ⟨_, hw, hy⟩
  have hmem : (Sum.inl (ecLastSite k) : LN D.prog M) ∈
      ((prefixProg D.prog D.basis zf a).flatMap (expand M)).map Prod.fst := by
    rw [List.map_flatMap]
    refine List.mem_flatMap.mpr ⟨y, hyp, ?_⟩
    have := embA_mem_expand_fst (M := M) y 0 (fun _ => rfl)
    rwa [hys] at this
  obtain ⟨rest, hr⟩ := ftN_prog_eq_append zf M (D := D) a
  obtain ⟨z, hz, hzt⟩ := List.mem_map.mp hmem
  obtain ⟨i, hi, hiz⟩ := List.getElem_of_mem hz
  have hlen : ((prefixProg D.prog D.basis zf a).flatMap (expand M)).length =
      keepStart D zf M a := rfl
  have hi' : i < (ftN D zf M).prog.length := by
    have := (congrArg List.length hr).trans (List.length_append (as := (prefixProg D.prog D.basis
      zf a).flatMap (expand M)) (bs := rest))
    omega
  refine ⟨⟨i, by omega⟩, ?_⟩
  have e : ((ftN D zf M).prog[i]'hi' : LN D.prog M × CSSTower.Op (QN D.prog M)) =
      ((prefixProg D.prog D.basis zf a).flatMap (expand M))[i]'hi := by
    simp only [hr]
    exact List.getElem_append_left hi
  change ((ftN D zf M).prog[i]'hi').1 = _
  rw [e, hiz, hzt]

/-- **Every other kept location of the EC gadget of `k` comes before its last site.** -/
theorem lt_of_labK_ecLastSite {k : Lnk D.prog} {x y : Fin (keepStart D zf M a - 2 + 2)}
    (hy : labK zf hK y = Sum.inl (ecLastSite k)) {p}
    (hx : labK zf hK x = Sum.inl (Sum.inl (k, p))) (hne : x ≠ y) : x < y := by
  have he : p.val.1 < 141 := by
    rcases lt_or_eq_of_le (Fin.le_last p.val.1) with h | h
    · exact h
    · refine absurd (Fin.ext ?_) hne
      have hl : labK zf hK x = labK zf hK y := by
        rw [hy, hx]
        exact eq_ecLastSite_of_ecLastOf (ite_eq_left (congrArg Fin.val h))
      rw [← time_labK hK x, ← time_labK hK y, hl]
  have e1 := embA_proj (M := M) (Sum.inl (k, p) : SiteN D.prog M)
  have hlt := time_lt_of_site (zf := zf) (siteTime_ec_lt (zf := zf) (k := k) he) p.val.2
    (0 : Fin (M + 1))
  rw [show (DagExRec.Site.ec k p.val.1 : Site D.prog) =
    PSWiring.proj ecAnc (gadAnc D.prog) (Sum.inl (k, p)) from rfl] at hlt
  change (ftN D zf M).time (Sum.inl (embA M (attIdxOf (Sum.inl (k, p)))
    (PSWiring.proj ecAnc (gadAnc D.prog) (Sum.inl (k, p))))) < _ at hlt
  rw [e1, ← hx, ← hy, time_labK, time_labK] at hlt
  exact hlt

end ECLast

/-! ### The frame placed along an embedding -/

section Placed

/-- The frame update placed along an embedding, for any correction `g`. -/
theorem extSP_frLoc_map {Q B : Type} [DecidableEq Q] [DecidableEq B] (ι : Q ↪ B)
    (g : SP Q → SP Q) (i : RLoc Q) (b : Bool) (w : SP Q) :
    CSSTower.extSP ι (g (CSSTower.frLoc i b w)) 0 =
      CSSTower.extSP ι (g (CSSTower.comapSP ι (CSSTower.frLoc (i.map ι) b
        (CSSTower.extSP ι w 0)))) (CSSTower.frLoc (i.map ι) b (CSSTower.extSP ι w 0)) := by
  rw [CSSTower.frLoc_map, CSSTower.comapSP_extSP, CSSTower.comapSP_extSP,
    CSSTower.extSP_extSP, CSSTower.extSP_extSP]

variable (D : SelectCircuit Out) (zf : Lnk D.prog → Bool) (M : ℕ)
  (h2 : 2 ≤ (ftN D zf M).prog.length) {B : Type} [DecidableEq B] (ι : (ftN D zf M).Q ↪ B)

/-- **The update of the frame, placed along an embedding**: the frame moved through the location
moved along the embedding, then corrected on the image of the embedding. -/
theorem extSP_fUpd (x : Fin ((ftN D zf M).prog.length - 2 + 2)) (m : FMem D zf M)
    (o : ((ftN D zf M).routedCM (Out := Out) h2).O x) :
    CSSTower.extSP ι (fUpd D zf M h2 x m o).2.1 0 =
      CSSTower.extSP ι (corrOf ((ftN D zf M).locAt h2 x).1 (CSSTower.comapSP ι
        (CSSTower.frLoc ((fLoc D zf M h2 x m).map ι) (fBit D zf M h2 x o)
          (CSSTower.extSP ι m.2.1 0))))
        (CSSTower.frLoc ((fLoc D zf M h2 x m).map ι) (fBit D zf M h2 x o)
          (CSSTower.extSP ι m.2.1 0)) :=
  extSP_frLoc_map ι (corrOf ((ftN D zf M).locAt h2 x).1) _ _ m.2.1

end Placed

/-! ### The compiled levels with frames -/

section Tower

variable {C : CSSTower.Circuit Out} (h2 : 2 ≤ (towerSel C 0).prog.length)

variable (C) in
/-- The memory of the compiled level `k` with frames. -/
abbrev FM (k : ℕ) : Type :=
  FMem (towerSel C k) (fun _ => true) 2

/-- **The compiled level `k` with frames**: the level `k + 1` with frames and stored records,
truncated and padded as `hC' h2 k`. -/
noncomputable def fC (k : ℕ) :
    CMCircuit (towerKeep C k - 2) (Blk C (k + 1) → F2) (FM C k) Out :=
  (((fC₀ (towerSel C k) (fun _ => true) 2 (two_le_length_towerSel h2 (k + 1))).trunc
    (towerCut C (k + 1) - 2) (towerCut_sub_le C (k + 1))).pad (ιk C (k + 1))).trunc
    (towerKeep C k - 2) (towerKeep_sub_le C k)

/-- **The compiled level with frames is `hC' h2 k` with another memory.** -/
theorem reMem_fC (k : ℕ) :
    (hC' h2 k).reMem (fC h2 k).gate (fC h2 k).gate_proj (fC h2 k).upd (fC h2 k).m0
      (fC h2 k).read = fC h2 k :=
  rfl

/-- **The locations of the compiled level with frames.** -/
noncomputable def fView (k : ℕ) : (fC h2 k).RView :=
  (((fView₀ (towerSel C k) (fun _ => true) 2 (two_le_length_towerSel h2 (k + 1))).trunc
    (towerCut_sub_le C (k + 1))).pad (ιk C (k + 1))).trunc (towerKeep_sub_le C k)

/-- The label of the level `k + 1` at a location of the compiled level `k`. -/
noncomputable def labF (k : ℕ) (x : Fin (towerKeep C k - 2 + 2)) :
    LN (towerSel C k).prog 2 :=
  labK (fun _ => true) (two_le_towerKeep C h2 k) x

/-- **The Pauli frame of the compiled level `k`, placed in the blocks.** -/
noncomputable def frFull (k : ℕ) (m : FM C k) : SP (Blk C (k + 1)) :=
  CSSTower.extSP (ιk C (k + 1)) m.2.1 0

/-- The frame of the block `b` of the level `k`. -/
def frBlk (k : ℕ) (v : SP (Blk C (k + 1))) (b : Blk C k) : SP (Wk C k) :=
  (fun w => v.1 ((b, w) : Blk C k × Wk C k), fun w => v.2 ((b, w) : Blk C k × Wk C k))

/-- The correction after the location `x`, placed in the blocks. -/
noncomputable def corrAt (k : ℕ) (x : Fin (towerKeep C k - 2 + 2)) (v : SP (Blk C (k + 1))) :
    SP (Blk C (k + 1)) :=
  CSSTower.extSP (ιk C (k + 1)) (corrOf (labF h2 k x) (CSSTower.comapSP (ιk C (k + 1)) v)) v

open Classical in
/-- **The correction at the end of the EC gadget of the link `κ` of the layout**, placed in the
blocks: that of the link of the level `k` it carries (`ecCorrQ`), none if it carries none. -/
noncomputable def ecCorr (k : ℕ) (κ : Layout.ULink (hBlk h2 k)) (v : SP (Blk C (k + 1))) :
    SP (Blk C (k + 1)) :=
  if h : ∃ k', linkOf (towerSel C k) (two_le_length_towerSel h2 k) (ιk C k)
      (towerCut_sub_le C k) k' = some κ then
    CSSTower.extSP (ιk C (k + 1)) (ecCorrQ h.choose (CSSTower.comapSP (ιk C (k + 1)) v)) v
  else v

/-- **The frame after one location of the compiled level.** -/
theorem frFull_upd (k : ℕ) (x : Fin (towerKeep C k - 2 + 2)) (m : FM C k)
    (o : (fC h2 k).O x) :
    frFull k ((fC h2 k).upd x m o) =
      corrAt h2 k x (CSSTower.frLoc ((fView h2 k).loc x m) ((fView h2 k).bit x o)
        (frFull k m)) :=
  extSP_fUpd (towerSel C k) (fun _ => true) 2 (two_le_length_towerSel h2 (k + 1)) (ιk C (k + 1))
    _ m o

theorem corrAt_of_none (k : ℕ) {x : Fin (towerKeep C k - 2 + 2)}
    (hx : ecLastOf (labF h2 k x) = none) (v : SP (Blk C (k + 1))) : corrAt h2 k x v = v := by
  unfold corrAt corrOf
  rw [hx]
  exact CSSTower.extSP_comapSP _ v

/-- The frame through locations ending no EC gadget. -/
theorem frFull_runMem_of_forall (k : ℕ) : ∀ (l : List (Fin (towerKeep C k - 2 + 2))) (m : FM C k)
    (o : (fC h2 k).OPath l), (∀ x ∈ l, ecLastOf (labF h2 k x) = none) →
    frFull k ((fC h2 k).runMem l m o) =
      CSSTower.frPath ((fView h2 k).path l m o o) (frFull k m)
  | [], _, _, _ => rfl
  | x :: l, m, o, hl => by
    change frFull k ((fC h2 k).runMem l ((fC h2 k).upd x m o.1) o.2) =
      CSSTower.frPath (((fView h2 k).loc x m, (fView h2 k).bit x o.1) ::
        (fView h2 k).path l ((fC h2 k).upd x m o.1) o.2 o.2) (frFull k m)
    rw [frFull_runMem_of_forall k l _ _ fun y hy => hl y (List.mem_cons_of_mem _ hy),
      CSSTower.frPath_cons, frFull_upd, corrAt_of_none h2 k (hl x List.mem_cons_self)]

/-- The frame through locations in time order ending at most the EC gadget ended at the last
one, `x₀`. -/
theorem frFull_runMem_of_last (k : ℕ) (x₀ : Fin (towerKeep C k - 2 + 2)) :
    ∀ (l : List (Fin (towerKeep C k - 2 + 2))) (m : FM C k) (o : (fC h2 k).OPath l),
    l.Pairwise (· < ·) → (∀ x ∈ l, x ≤ x₀) →
    (∀ x ∈ l, x ≠ x₀ → ecLastOf (labF h2 k x) = none) → x₀ ∈ l →
    frFull k ((fC h2 k).runMem l m o) =
      corrAt h2 k x₀ (CSSTower.frPath ((fView h2 k).path l m o o) (frFull k m))
  | [], _, _, _, _, _, h => absurd h List.not_mem_nil
  | x :: l, m, o, hp, hle, hn, h0 => by
    change frFull k ((fC h2 k).runMem l ((fC h2 k).upd x m o.1) o.2) =
      corrAt h2 k x₀ (CSSTower.frPath (((fView h2 k).loc x m, (fView h2 k).bit x o.1) ::
        (fView h2 k).path l ((fC h2 k).upd x m o.1) o.2 o.2) (frFull k m))
    rw [CSSTower.frPath_cons]
    by_cases hx : x = x₀
    · subst hx
      cases l with
      | nil => exact frFull_upd h2 k x m o.1
      | cons y l =>
        have h1 := List.rel_of_pairwise_cons hp List.mem_cons_self
        exact absurd (hle y (List.mem_cons_of_mem _ List.mem_cons_self)) (not_le.mpr h1)
    · rw [frFull_runMem_of_last k x₀ l _ _ hp.of_cons
        (fun y hy => hle y (List.mem_cons_of_mem _ hy))
        (fun y hy => hn y (List.mem_cons_of_mem _ hy))
        ((List.mem_cons.mp h0).resolve_left (Ne.symm hx)),
        frFull_upd, corrAt_of_none h2 k (hn x List.mem_cons_self hx)]

/-- A location of the gadget of a location of the level `k` ends no EC gadget. -/
theorem ecLastOf_of_isGad (k : ℕ) {x : Fin (towerKeep C k - 2 + 2)}
    {j : Fin (towerCut C k - 2 + 2)} (h : HilbertMB.Compile.IsGad (hE h2 k) x j) :
    ecLastOf (labF h2 k x) = none := by
  obtain ⟨a', he⟩ := h
  obtain ⟨t, ht, -, hcase⟩ := eKeep_cases (ι := ιk C k) (cutLinks_towerSel h2 k)
    (two_le_towerCut C h2 k) (two_le_towerKeep C h2 k) x
  rcases hcase with ⟨k', p, κ', rfl, -, he'⟩ | ⟨j', p, -, rfl, -⟩
  · exact absurd (he'.symm.trans he) (DagExRec.Site.ec_ne_gad _ _ _ _)
  · change ecLastOf (labK _ _ x) = none
    rw [ht]
    rfl

/-- **The frame through the gadget of a location of the level `k`**: its locations in turn. -/
theorem fr_runMem_gadList (k : ℕ) (j : Fin (towerCut C k - 2 + 2)) (m : FM C k)
    (o : (fC h2 k).OPath (HilbertMB.Compile.gadList (hE h2 k) j)) :
    frFull k ((fC h2 k).runMem (HilbertMB.Compile.gadList (hE h2 k) j) m o) =
      CSSTower.frPath ((fView h2 k).path (HilbertMB.Compile.gadList (hE h2 k) j) m o o)
        (frFull k m) :=
  frFull_runMem_of_forall h2 k _ m o fun _ hx =>
    ecLastOf_of_isGad h2 k (by
      have h' := (List.mem_filter.mp hx).2
      rw [decide_eq_true_eq] at h'
      exact h')

/-- **The frame through the EC gadget of a link of the layout**: its locations in turn, then the
correction of the syndromes of its ancillas (`ecCorr`). -/
theorem fr_runMem_ecList (k : ℕ) (κ : Layout.ULink (hBlk h2 k)) (m : FM C k)
    (o : (fC h2 k).OPath (HilbertMB.Compile.ecList (hE h2 k) κ)) :
    frFull k ((fC h2 k).runMem (HilbertMB.Compile.ecList (hE h2 k) κ) m o) =
      ecCorr h2 k κ (CSSTower.frPath ((fView h2 k).path (HilbertMB.Compile.ecList (hE h2 k) κ)
        m o o) (frFull k m)) := by
  have hmem : ∀ x ∈ HilbertMB.Compile.ecList (hE h2 k) κ,
      ∃ k' p, labF h2 k x = Sum.inl (Sum.inl (k', p)) ∧
        linkOf (towerSel C k) (two_le_length_towerSel h2 k) (ιk C k) (towerCut_sub_le C k) k' =
          some κ := fun x hx =>
    exists_of_isEC (cutLinks_towerSel h2 k) (two_le_towerCut C h2 k) (two_le_towerKeep C h2 k)
      (by
        have h' := (List.mem_filter.mp hx).2
        rw [decide_eq_true_eq] at h'
        exact h')
  unfold ecCorr
  split_ifs with h
  · obtain ⟨x₀, hx₀⟩ : ∃ x₀ : Fin (towerKeep C k - 2 + 2),
        labK (fun _ => true) (two_le_towerKeep C h2 k) x₀ = Sum.inl (ecLastSite h.choose) :=
      exists_labK_ecLastSite (zf := fun _ => true) (M := 2) (two_le_towerCut C h2 k)
        (two_le_towerKeep C h2 k) h.choose_spec
    have hx₀' : labF h2 k x₀ = Sum.inl (ecLastSite h.choose) := hx₀
    have hsame : ∀ x ∈ HilbertMB.Compile.ecList (hE h2 k) κ, ∃ p,
        labF h2 k x = Sum.inl (Sum.inl (h.choose, p)) := fun x hx => by
      obtain ⟨k', p, hp, hk'⟩ := hmem x hx
      obtain rfl := linkOf_injective hk' h.choose_spec
      exact ⟨p, hp⟩
    have hx₀m : x₀ ∈ HilbertMB.Compile.ecList (hE h2 k) κ := by
      refine List.mem_filter.mpr ⟨List.mem_finRange _, decide_eq_true ⟨(0, 141), ?_⟩⟩
      change eLab _ _ _ _ _ (labK _ _ x₀) = _
      rw [hx₀]
      exact eLab_ecLastSite h.choose_spec
    have hlt : ∀ x ∈ HilbertMB.Compile.ecList (hE h2 k) κ, x ≠ x₀ → x < x₀ := fun x hx hne => by
      obtain ⟨p, hp⟩ := hsame x hx
      exact lt_of_labK_ecLastSite (two_le_towerKeep C h2 k) hx₀ hp hne
    rw [frFull_runMem_of_last h2 k x₀ _ m o
      ((List.pairwise_lt_finRange _).filter _)
      (fun x hx => by
        by_cases hne : x = x₀
        · exact hne.le
        · exact (hlt x hx hne).le)
      (fun x hx hne => by
        cases hc : ecLastOf (labF h2 k x) with
        | none => rfl
        | some k'' =>
          refine absurd ?_ (hlt x hx hne).ne
          have e1 := eq_ecLastSite_of_ecLastOf hc
          obtain ⟨p, hp⟩ := hsame x hx
          have e2 : k'' = h.choose := by
            rw [hp] at hc
            change (if p.val.1.val = 141 then some h.choose else none) = some k'' at hc
            by_cases h141 : p.val.1.val = 141
            · rw [ite_eq_left h141] at hc
              exact (Option.some.inj hc).symm
            · rw [ite_eq_right h141] at hc
              exact absurd hc (by simp)
          subst e2
          have hl : labF h2 k x = labF h2 k x₀ := by rw [hx₀', e1]
          exact Fin.ext ((time_labK _ x).symm.trans ((congrArg _ hl).trans (time_labK _ x₀))))
      hx₀m]
    unfold corrAt corrOf
    rw [hx₀']
    rfl
  · have hnil : ∀ x ∈ HilbertMB.Compile.ecList (hE h2 k) κ, ecLastOf (labF h2 k x) = none :=
      fun x hx => absurd (let ⟨k', _, _, hk'⟩ := hmem x hx; ⟨k', hk'⟩) h
    exact frFull_runMem_of_forall h2 k _ m o hnil

end Tower

end Compile

end AGP
