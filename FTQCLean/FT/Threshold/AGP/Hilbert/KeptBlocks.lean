/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Hilbert.KeptSites
import FTQCLean.FT.Threshold.AGP.FixedChoices.IsoProg
import FTQCLean.FT.Threshold.AGP.Attempts.SwitchFirst

/-!
# The blocks and EC gadgets of the locations kept by the compiled level

The fields of `HilbertMB.SegLevel` on the layout, for the locations of the level `k + 1` kept by
the compiled level `k` (`AGP.Compile.eKeep`). The blocks of the level `k` on which a kept
location acts are the owners of its qubits over all the attempts (`AGP.Compile.fbK`).

A site of the EC gadget of a link acts only on qubits owned by the qubit of the link. A site of
the gadget of a location acts only on qubits of that location or routed into it
(`AGP.Compile.OwnCand`, `AGP.Compile.ownCand_of_mem_candK`). A lifted choice of `D` routes its
attempts into the gadget of the next use of its slot, never into an EC gadget
(`AGP.Compile.exists_gad_of_nextUse_lift`). The EC gadget of a link is a consecutive piece of
`FT(D)` (`AGP.Compile.exists_ftProg_eq_ecProg`), so the EC gadgets of two links leaving one
location do not interleave.

## Main statements

* `AGP.Compile.seg_mono_eKeep`, `AGP.Compile.blk_sub_fbK`, `AGP.Compile.fb_ec_fbK`,
  `AGP.Compile.fb_gad_fbK`, `AGP.Compile.ec_last_eKeep`, `AGP.Compile.ec_sep_eKeep`: the layout
  fields of `HilbertMB.SegLevel`.
* `AGP.Compile.hE`, `AGP.Compile.hFb` and `AGP.Compile.hE_seg_mono`, `AGP.Compile.hE_blk_sub`,
  `AGP.Compile.hE_fb_ec`, `AGP.Compile.hE_fb_gad`, `AGP.Compile.hE_ec_last`,
  `AGP.Compile.hE_ec_sep`: the same for the levels of the tower.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.5, 10.6, 14.1, Section 14.4.2; P. Aliferis, D. Gottesman and
J. Preskill, arXiv:quant-ph/0504218, §§5, 8.3.
-/

open Finset

namespace AGP

namespace Compile

open CSSTower (SelectCircuit FQ Lnk)
open HilbertStrip HilbertMB

variable {Out : Type}

/-! ### The owners of the qubits of a site -/

section Own

variable (D : SelectCircuit Out)

/-- **The blocks owning the qubits of a site of `FT(D)`**: the qubit of the link for a site of
an EC gadget, a qubit of the location for a site of a gadget. -/
def OwnAt : Site D.prog → D.Q → Prop
  | Sum.inl (k, _) => fun o => o = k.val.2
  | Sum.inr ⟨j, _⟩ => fun o => o ∈ (opOf D j).supp

variable {D}

theorem ownBN_ecBlk (k : Lnk D.prog) (n : ℕ) : ownBN D (ecBlk k.val.2 k n) = k.val.2 := by
  rcases n with _ | _ | _ | _ | _ | _ | n <;> rfl

theorem ownBN_gadBlk (j : D.L) (b : Bool) (n : ℕ) :
    ownBN D (gadBlk j b (opOf D j) n) ∈ (opOf D j).supp := by
  have h0 := opQ0_mem_supp (opOf D j)
  have hg : ownBN D (CSSTower.gb j 0) = opQ0 (opOf D j) := rfl
  generalize opOf D j = op at h0 hg ⊢
  cases op with
  | prep q =>
    by_cases hn : n = 0
    · simp [gadBlk, hn, ownBN, CSSTower.Op.supp]
    · simp only [gadBlk, hn, ↓reduceIte, hg]
      exact h0
  | cnot a c h =>
    simp only [gadBlk]
    split_ifs <;> simp [ownBN, CSSTower.Op.supp]
  | meas q => simp [gadBlk, ownBN, CSSTower.Op.supp]
  | wait q => simp [gadBlk, ownBN, CSSTower.Op.supp]

theorem ownBN_gadBlkAt (j : D.L) (n : ℕ) :
    ownBN D (gadBlkAt D.prog D.basis j n) ∈ (opOf D j).supp := by
  rw [gadBlkAt_of_lookup D.basis (lookup_eq_of_mem D.nodup (opOf_mem D j))]
  exact ownBN_gadBlk j _ n

/-- **The qubits of a site of `FT(D)` belong to the blocks owning the site.** -/
theorem ownAt_of_mem_supp (zf : Lnk D.prog → Bool) {s : Site D.prog} {q : FQ D.prog}
    (hq : q ∈ (siteLoc D.prog D.basis zf s).supp) : OwnAt D s (ownBN D q.1) := by
  obtain ⟨n, -, rfl⟩ := (mem_supp_place _ _).mp hq
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · exact ownBN_ecBlk k (n / 7)
  · exact ownBN_gadBlkAt j (n / 7)

end Own

/-! ### The owners of the qubits of a location of `FT(D)` with attempts -/

section OwnN

variable {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

/-- **The blocks a site of `FT(D)` may act on through its candidates**: the qubit of the link for
a site of an EC gadget, a qubit of the location or a qubit routed into it for a site of a
gadget. -/
def OwnCand (D : SelectCircuit Out) : Site D.prog → D.Q → Prop
  | Sum.inl (k, _) => fun o => o = k.val.2
  | Sum.inr ⟨j, _⟩ => fun o => o ∈ (opOf D j).supp ∨ ∃ p ∈ D.candMoves j, o = p.1 ∨ o = p.2

theorem ownCand_of_ownAt {s : Site D.prog} {o : D.Q} (h : OwnAt D s o) : OwnCand D s o := by
  rcases s with ⟨k, e⟩ | ⟨j, g⟩
  · exact h
  · exact Or.inl h

/-- **The qubits of a location of `FT(D)` with attempts** belong to the blocks owning its site. -/
theorem ownAt_of_mem_ftN {t : SiteN D.prog M} {op : CSSTower.Op (QN D.prog M)}
    (hz : (Sum.inl t, op) ∈ (ftN D zf M).prog) {q : QN D.prog M} (hq : q ∈ op.supp) :
    OwnAt D (PSWiring.proj ecAnc (gadAnc D.prog) t) (ownQN D M q) := by
  rcases mem_ftN_prog.mp hz with ⟨s, -, h⟩ | ⟨s, x, a, -, h⟩ | ⟨x, a, i, h⟩
  · obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    rw [Sum.inl_injective h1, proj_embA]
    rw [CSSTower.Op.supp_map] at hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact ownAt_of_mem_supp zf hq'
  · obtain ⟨h1, rfl⟩ := Prod.mk.inj h
    rw [Sum.inl_injective h1, proj_embA]
    rw [CSSTower.Op.supp_map] at hq
    obtain ⟨q', hq', rfl⟩ := List.mem_map.mp hq
    exact ownAt_of_mem_supp zf hq'
  · cases (Prod.mk.inj h).1

/-- The next use of a slot of a lifted choice is a site of the gadget of the next use of its
qubit in `D`. -/
theorem exists_gad_of_nextUse_lift {x : D.L × CSSTower.Op D.Q} {s : Site D.prog}
    (h : IsLast zf x s) {a : D.Q} {j : D.L}
    (hj : BitTower.nextUse (CSSTower.skel D.prog) x.1 a = some j)
    (hjw : (j, CSSTower.Op.wait a) ∈ D.prog) (i : Fin 7) :
    ∃ g, BitTower.nextUse (CSSTower.skel (ftN D zf M).prog)
      (Sum.inl (embA M 0 s) : LN D.prog M) (Sum.inl (Sum.inl a, i)) =
        some (Sum.inl (embA M 0 (DagExRec.Site.gad j g))) := by
  obtain ⟨w, hwp, hw, hww, hlt, hmin, -⟩ := nextUse_lift h hj hjw i
  have hm := mem_plain (zf := zf) (M := M) hw
  rw [hww] at hm
  have hnu : BitTower.nextUse (CSSTower.skel (ftN D zf M).prog)
      (Sum.inl (embA M 0 s) : LN D.prog M) (Sum.inl (Sum.inl a, i)) =
        some (Sum.inl (embA M 0 w)) := by
    refine CSSTower.Circuit.nextUse_eq_some_iff.mpr ⟨time_lt_of_site hlt _ _,
      ⟨_, hm, mem_supp_inl.mpr (List.mem_singleton_self _)⟩, fun z hz hq hz' => ?_⟩
    obtain ⟨s', hs', hq', rfl⟩ := use_inl hz hq
    refine time_le_of_site (hmin s' hs' hq' ?_) _
    by_contra hle
    exact absurd (time_le_of_site (M := M) (not_lt.mp hle) 0) (not_le.mpr hz')
  rcases w with ⟨k, e⟩ | ⟨j', g⟩
  · exfalso
    have hl := lookup_eq_of_mem D.nodup hjw
    obtain ⟨g, -, hq, -, -⟩ := exists_gad (β := D.basis) (zf := zf) hl
      (a := a) (by simp [CSSTower.Op.supp]) i
    have hs := h.spec
    have hsg : siteTime zf s < siteTime zf (DagExRec.Site.gad j g) := by
      refine siteTime_lt_of_parent ?_
      rw [hs.1]
      exact (CSSTower.Circuit.nextUse_eq_some_iff.mp hj).1
    have hg0 : instOf D.prog (DagExRec.Site.gad j g) = none := by
      refine (instOf_gad_eq_none hl).mpr fun hp => ?_
      simp [CSSTower.Op.isPrep] at hp
    have h1 : siteTime zf (DagExRec.Site.ec k e) ≤ siteTime zf (DagExRec.Site.gad j g) :=
      hmin _ hg0 hq hsg
    have h2 : siteTime zf (DagExRec.Site.gad j g) < siteTime zf (DagExRec.Site.ec k e) :=
      siteTime_lt_of_gad_ec (zf := zf) g hwp e
    omega
  · obtain rfl : j' = j := hwp
    exact ⟨g, hnu⟩

end OwnN

section OwnMoves

variable {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

/-- **The qubits moved into a location of `FT(D)` with attempts** belong to the blocks its site
may act on. -/
theorem ownCand_of_mem_candMoves (hS : D.IsSwitched) {t : SiteN D.prog M}
    {p : QN D.prog M × QN D.prog M} (hp : p ∈ (ftN D zf M).candMoves (Sum.inl t)) :
    OwnCand D (PSWiring.proj ecAnc (gadAnc D.prog) t) (ownQN D M p.1) ∧
      OwnCand D (PSWiring.proj ecAnc (gadAnc D.prog) t) (ownQN D M p.2) := by
  obtain ⟨x', -, hx', hnu⟩ := (SelectCircuit.mem_candMoves _).1 hp
  obtain ⟨g, hg, i, hpi⟩ := (SelectCircuit.mem_allMovesAt _).1 hx'
  obtain ⟨-, ⟨op, hop, hq⟩, -⟩ := CSSTower.Circuit.nextUse_eq_some_iff.mp hnu
  have h1 := ownCand_of_ownAt (ownAt_of_mem_ftN hop hq)
  refine ⟨h1, ?_⟩
  rcases sel_cases hg with ⟨x, -, rfl⟩ | ⟨x, s, hs, hxs, g₀, h₀, rfl⟩
  · obtain ⟨ht, ht'⟩ := List.of_mem_zip hpi
    obtain ⟨m, e⟩ := mem_slot_attSel.mp ht
    obtain ⟨m', e'⟩ := mem_blk_attSel.mp ht'
    have ho : ownQN D M p.2 = ownQN D M p.1 := by
      rw [e, e']
      rcases x with ⟨k, h⟩ | ⟨j, u⟩ <;> rfl
    rw [ho]
    exact h1
  · obtain ⟨q, q', hqq, m, rfl⟩ := mem_zip_liftSel ((hS x hs.1 g₀ h₀).1 i) hpi
    obtain ⟨j, hj, hjw⟩ := (hS x hs.1 g₀ h₀).2.2.2 q (List.of_mem_zip hqq).1
    obtain ⟨g', hg'⟩ := exists_gad_of_nextUse_lift (M := M) hs hj hjw m
    rw [hxs] at hnu
    have ht : t = embA M 0 (DagExRec.Site.gad j g') :=
      Sum.inl_injective (Option.some_injective _ (hnu.symm.trans hg'))
    subst ht
    rw [proj_embA]
    exact Or.inr ⟨(q, q'), (SelectCircuit.mem_candMoves _).2
      ⟨x, hs.1, (SelectCircuit.mem_allMovesAt _).2 ⟨g₀, h₀, i, hqq⟩, hj⟩, Or.inr rfl⟩

end OwnMoves

/-! ### The EC gadget of a link is one piece of `FT(D)` -/

section Contig

variable {D : SelectCircuit Out} {zf : Lnk D.prog → Bool}

variable (zf) in
/-- **The EC gadget of a link is a consecutive piece of `FT(D)`.** -/
theorem exists_ftProg_eq_ecProg (k : Lnk D.prog) : ∃ A B, ftProg D.prog D.basis zf =
    A ++ (ecProg D.prog D.basis zf k ++ B) := by
  obtain ⟨op, hop, hq⟩ := CSSTower.Circuit.mem_outs_iff.mp k.property.1
  obtain ⟨P₁, P₂, hP⟩ := List.append_of_mem hop
  obtain ⟨Q₁, Q₂, hQ⟩ := List.append_of_mem hq
  have hl : BitTower.IsLink (CSSTower.skel D.prog) (k.val.1, k.val.2) := k.property
  refine ⟨P₁.flatMap (blockProg D.prog D.basis zf) ++ gadProg D.prog D.basis zf k.val.1 ++
    Q₁.flatMap (fun q => if h : BitTower.IsLink (CSSTower.skel D.prog) (k.val.1, q) then
      ecProg D.prog D.basis zf ⟨(k.val.1, q), h⟩ else []),
    Q₂.flatMap (fun q => if h : BitTower.IsLink (CSSTower.skel D.prog) (k.val.1, q) then
      ecProg D.prog D.basis zf ⟨(k.val.1, q), h⟩ else []) ++
    P₂.flatMap (blockProg D.prog D.basis zf), ?_⟩
  have e : D.prog.flatMap (blockProg D.prog D.basis zf) =
      (P₁ ++ (k.val.1, op) :: P₂).flatMap (blockProg D.prog D.basis zf) :=
    congrArg (List.flatMap (blockProg D.prog D.basis zf)) hP
  rw [ftProg_eq_flatMap, e, List.flatMap_append, List.flatMap_cons, blockProg,
    DagExRec.trailingECs, hQ, List.flatMap_append, List.flatMap_cons]
  dsimp only
  rw [dite_eq_left hl]
  simp only [List.append_assoc]

/-- **A site between two sites of the EC gadget of a link is a site of that gadget.** -/
theorem eq_ec_of_siteTime_between {k : Lnk D.prog} {e₁ e₂ : Fin 142} {s : Site D.prog}
    (h₁ : siteTime zf (DagExRec.Site.ec k e₁) ≤ siteTime zf s)
    (h₂ : siteTime zf s ≤ siteTime zf (DagExRec.Site.ec k e₂)) :
    ∃ e, s = DagExRec.Site.ec k e := by
  obtain ⟨A, B, hAB⟩ := exists_ftProg_eq_ecProg zf k
  have hnd := nodup_ftProgD (zf := zf)
  rw [hAB, List.map_append, List.nodup_append] at hnd
  have hC : ∀ e, (DagExRec.Site.ec k e : Site D.prog) ∈
      (ecProg D.prog D.basis zf k).map Prod.fst := fun e => by
    simp [ecProg]
  have hnotA : ∀ e, (DagExRec.Site.ec k e : Site D.prog) ∉ A.map Prod.fst := fun e h =>
    hnd.2.2 _ h _ (by rw [List.map_append]; exact List.mem_append_left _ (hC e)) rfl
  have ht : ∀ e, A.length ≤ siteTime zf (DagExRec.Site.ec k e) ∧
      siteTime zf (DagExRec.Site.ec k e) < A.length + (ecProg D.prog D.basis zf k).length := by
    intro e
    change A.length ≤ BitTower.lpos (ftProg D.prog D.basis zf) _ ∧
      BitTower.lpos (ftProg D.prog D.basis zf) _ < _
    rw [hAB, BitTower.lpos_append_of_notMem (hnotA e)]
    obtain ⟨h1, h2⟩ := BitTower.lpos_append_of_mem (B := B) (hC e)
    omega
  by_contra hne
  have hsC : s ∉ (ecProg D.prog D.basis zf k).map Prod.fst := by
    intro h
    simp only [ecProg, List.map_map, List.mem_map, List.mem_finRange, true_and,
      Function.comp_apply] at h
    obtain ⟨e, rfl⟩ := h
    exact hne ⟨e, rfl⟩
  have hs : siteTime zf s = BitTower.lpos (A ++ (ecProg D.prog D.basis zf k ++ B)) s := by
    change BitTower.lpos (ftProg D.prog D.basis zf) _ = _
    rw [hAB]
  by_cases hsA : s ∈ A.map Prod.fst
  · have := (BitTower.lpos_append_of_mem (B := ecProg D.prog D.basis zf k ++ B) hsA).2
    rw [(BitTower.lpos_append_of_mem hsA).1] at hs
    have := (ht e₁).1
    omega
  · rw [BitTower.lpos_append_of_notMem hsA, BitTower.lpos_append_of_notMem hsC] at hs
    have := (ht e₂).2
    omega

end Contig

/-! ### The layout of the kept locations -/

section LayoutFacts

variable {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ} {h2 : 2 ≤ D.prog.length}
  {B : Type} [DecidableEq B] {ι : D.Q ↪ B} {a : ℕ} {ha : a - 2 ≤ D.prog.length - 2}
  (hc : CutLinks D h2 ha) (ha2 : 2 ≤ a) (hK : 2 ≤ keepStart D zf M a)

variable (D h2 ι ha) in
/-- **The layout of the first `a` locations of `D`**, with their qubits over all the attempts. -/
noncomputable abbrev cutΛ : Layout (a - 2) B (Layout.ULink (cutBlk D h2 ι ha)) :=
  Layout.ofUses (cutBlk D h2 ι ha)

include hc ha2 in
/-- **The site of a kept location**: a site of the EC gadget of a link carried by the layout, or
a site of the gadget of one of the first `a` locations. -/
theorem eKeep_cases (x : Fin (keepStart D zf M a - 2 + 2)) :
    ∃ t, labK zf hK x = Sum.inl t ∧
      D.time (parent (PSWiring.proj ecAnc (gadAnc D.prog) t)) < a ∧
      ((∃ k p κ, t = Sum.inl (k, p) ∧ linkOf D h2 ι ha k = some κ ∧
          eKeep D zf M h2 ι ha hc ha2 hK x = DagExRec.Site.ec κ (p.val.2, p.val.1)) ∨
        ∃ j p, ∃ h : D.time j < a - 2 + 2, t = Sum.inr ⟨j, p⟩ ∧
          eKeep D zf M h2 ι ha hc ha2 hK x =
            DagExRec.Site.gad (⟨_, h⟩ : Fin (a - 2 + 2))
              (p.val.2, Fin.castLE (gadLen_le _) p.val.1)) := by
  obtain ⟨t, ht, hkt, htime⟩ := exists_kept (zf := zf) (ι := ι) hc ha2 (x := x.val) (by omega)
    (lt_length_of_lt_keepStart x.isLt hK)
  have hx : labK zf hK x = Sum.inl t := ht
  refine ⟨t, hx, htime, ?_⟩
  rw [eKeep_apply, hx]
  rcases t with ⟨k, p⟩ | ⟨j, p⟩
  · obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.mp hkt
    refine Or.inl ⟨k, p, κ, rfl, hκ, ?_⟩
    simp only [eLab, hκ]
  · exact Or.inr ⟨j, p, hkt, rfl, dite_eq_left hkt⟩

theorem val_prod_ofUses {n : ℕ} {blk : Fin (n + 2) → Finset B} (κ : Layout.ULink blk) :
    ((Layout.ofUses blk).W.prod κ) = κ.val.1 :=
  rfl

/-- The time step of a site of `FT(D)` with attempts orders the time steps of the kept
locations. -/
theorem siteTime_le_of_le {x y : Fin (keepStart D zf M a - 2 + 2)} {t t' : SiteN D.prog M}
    (hx : labK zf hK x = Sum.inl t) (hy : labK zf hK y = Sum.inl t') (h : x ≤ y) :
    siteTime zf (PSWiring.proj ecAnc (gadAnc D.prog) t) ≤
      siteTime zf (PSWiring.proj ecAnc (gadAnc D.prog) t') := by
  have h1 := time_labK hK x
  have h2 := time_labK hK y
  rw [hx, ← embA_proj t] at h1
  rw [hy, ← embA_proj t'] at h2
  exact site_le_of_time (by rw [h1, h2]; exact h)

variable (ι) in
include hc ha2 in
/-- **The segments of the kept locations are in time order.** -/
theorem seg_mono_eKeep (x y : Fin (keepStart D zf M a - 2 + 2)) (h : x ≤ y) :
    HilbertMB.Compile.segOf (eKeep D zf M h2 ι ha hc ha2 hK) (cutΛ D h2 ι ha) x ≤
      HilbertMB.Compile.segOf (eKeep D zf M h2 ι ha hc ha2 hK) (cutΛ D h2 ι ha) y := by
  have key : ∀ z, ∃ t, labK zf hK z = Sum.inl t ∧
      (HilbertMB.Compile.segOf (eKeep D zf M h2 ι ha hc ha2 hK) (cutΛ D h2 ι ha) z).val =
        D.time (parent (PSWiring.proj ecAnc (gadAnc D.prog) t)) := by
    intro z
    obtain ⟨t, ht, -, hcase⟩ := eKeep_cases (ι := ι) hc ha2 hK z
    refine ⟨t, ht, ?_⟩
    rcases hcase with ⟨k, p, κ, rfl, hκ, he⟩ | ⟨j, p, hj, rfl, he⟩
    · simp only [HilbertMB.Compile.segOf, he, DagExRec.Site.ec, val_prod_ofUses]
      exact (linkOf_eq_some hκ).1
    · simp only [HilbertMB.Compile.segOf, he, DagExRec.Site.gad]
      rfl
  obtain ⟨t, hx, ex⟩ := key x
  obtain ⟨t', hy, ey⟩ := key y
  rw [Fin.le_iff_val_le_val, ex, ey]
  exact parent_le_of_siteTime (siteTime_le_of_le hK hx hy h)

end LayoutFacts

/-! ### The blocks of the kept locations -/

section KeptBlocks

variable {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ}

theorem keepStart_le_length (a : ℕ) : keepStart D zf M a ≤ (ftN D zf M).prog.length :=
  (keepStart_le_phStart a).trans phStart_le_length

theorem two_le_length_ftN {a : ℕ} (hK : 2 ≤ keepStart D zf M a) :
    2 ≤ (ftN D zf M).prog.length :=
  hK.trans (keepStart_le_length a)

theorem keepStart_sub_le (a : ℕ) :
    keepStart D zf M a - 2 ≤ (ftN D zf M).prog.length - 2 :=
  Nat.sub_le_sub_right (keepStart_le_length a) 2

variable {h2 : 2 ≤ D.prog.length} {B : Type} [DecidableEq B] {ι : D.Q ↪ B} {a : ℕ}
  {ha : a - 2 ≤ D.prog.length - 2} (hc : CutLinks D h2 ha) (ha2 : 2 ≤ a)
  (hK : 2 ≤ keepStart D zf M a)

variable (zf M) in
/-- **The qubits of a kept location of `FT(D)` with attempts**, over all the attempts. -/
noncomputable def candK (hK : 2 ≤ keepStart D zf M a) (x : Fin (keepStart D zf M a - 2 + 2)) :
    Finset (QN D.prog M) :=
  (ftN D zf M).candBlk (two_le_length_ftN hK) (CMCircuit.truncEmb (keepStart_sub_le a) x)

variable (zf M ι) in
/-- **The blocks of the compiled level on which a kept location acts**: the blocks owning its
qubits over all the attempts. -/
noncomputable def fbK (hK : 2 ≤ keepStart D zf M a) (x : Fin (keepStart D zf M a - 2 + 2)) :
    Finset B :=
  (candK zf M hK x).image fun q => ι (ownQN D M q)

omit [DecidableEq B] in
theorem mem_ftN_of_labK {x : Fin (keepStart D zf M a - 2 + 2)} {t : SiteN D.prog M}
    (hx : labK zf hK x = Sum.inl t) :
    (Sum.inl t, ((ftN D zf M).locAt (two_le_length_ftN hK)
      (CMCircuit.truncEmb (keepStart_sub_le a) x)).2) ∈ (ftN D zf M).prog := by
  have h := List.getElem_mem (l := (ftN D zf M).prog)
    (lt_length_of_lt_keepStart x.isLt hK)
  have e : (ftN D zf M).prog[x.val]'(lt_length_of_lt_keepStart x.isLt hK) =
      (Sum.inl t, ((ftN D zf M).locAt (two_le_length_ftN hK)
        (CMCircuit.truncEmb (keepStart_sub_le a) x)).2) :=
    Prod.ext hx rfl
  rwa [e] at h

omit [DecidableEq B] in
/-- **The qubits of a kept location belong to the blocks its site may act on.** -/
theorem ownCand_of_mem_candK (hS : D.IsSwitched) {x : Fin (keepStart D zf M a - 2 + 2)}
    {t : SiteN D.prog M} (hx : labK zf hK x = Sum.inl t) {q : QN D.prog M}
    (hq : q ∈ candK zf M hK x) :
    OwnCand D (PSWiring.proj ecAnc (gadAnc D.prog) t) (ownQN D M q) := by
  rcases ((ftN D zf M).mem_candBlk _).1 hq with hq | ⟨p, hp, hqp⟩
  · exact ownCand_of_ownAt (ownAt_of_mem_ftN (mem_ftN_of_labK hK hx) hq)
  · have hl : ((ftN D zf M).locAt (two_le_length_ftN hK)
        (CMCircuit.truncEmb (keepStart_sub_le a) x)).1 = Sum.inl t := hx
    rw [hl] at hp
    obtain ⟨h1, h2⟩ := ownCand_of_mem_candMoves hS hp
    rcases hqp with rfl | rfl
    exacts [h1, h2]

omit [DecidableEq B] in
theorem opQ0_mem_candK (x : Fin (keepStart D zf M a - 2 + 2)) :
    opQ0 ((ftN D zf M).locAt (two_le_length_ftN hK)
      (CMCircuit.truncEmb (keepStart_sub_le a) x)).2 ∈ candK zf M hK x :=
  ((ftN D zf M).mem_candBlk _).2 (Or.inl (opQ0_mem_supp _))

/-- **A kept location acts on the systems of the blocks `fbK`.** -/
theorem blk_sub_fbK (x : Fin (keepStart D zf M a - 2 + 2)) :
    ∀ p ∈ (candK zf M hK x).map (liftEmb D ι M), p.1 ∈ fbK zf M ι hK x := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := Finset.mem_map.1 hp
  exact Finset.mem_image_of_mem _ hq

include hc ha2 in
/-- **A location of the EC gadget of a link acts on the block of the link.** -/
theorem fb_ec_fbK (hS : D.IsSwitched) (x : Fin (keepStart D zf M a - 2 + 2))
    (κ : Layout.ULink (cutBlk D h2 ι ha))
    (h : HilbertMB.Compile.IsEC (eKeep D zf M h2 ι ha hc ha2 hK) x κ) :
    fbK zf M ι hK x = {(cutΛ D h2 ι ha).lblk κ} := by
  obtain ⟨a', he⟩ := h
  obtain ⟨t, ht, -, hcase⟩ := eKeep_cases (ι := ι) hc ha2 hK x
  rcases hcase with ⟨k, p, κ', rfl, hκ, he'⟩ | ⟨j, p, hj, rfl, he'⟩
  · obtain rfl := (DagExRec.Site.ec_injective2 (he'.symm.trans he)).1
    have hlb : (cutΛ D h2 ι ha).lblk κ' = ι k.val.2 := (linkOf_eq_some hκ).2
    rw [hlb]
    ext b
    simp only [fbK, Finset.mem_image, Finset.mem_singleton]
    constructor
    · rintro ⟨q, hq, rfl⟩
      have := ownCand_of_mem_candK hK hS ht hq
      exact congrArg ι this
    · rintro rfl
      refine ⟨_, opQ0_mem_candK hK x, ?_⟩
      have := ownCand_of_mem_candK hK hS ht (opQ0_mem_candK hK x)
      exact congrArg ι this
  · exact absurd (he'.symm.trans he) (DagExRec.Site.ec_ne_gad _ _ _ _).symm

include hc ha2 in
/-- **A location of the gadget of a location acts on blocks of that location.** -/
theorem fb_gad_fbK (hS : D.IsSwitched) (x : Fin (keepStart D zf M a - 2 + 2))
    (j : Fin (a - 2 + 2))
    (h : HilbertMB.Compile.IsGad (eKeep D zf M h2 ι ha hc ha2 hK) x j) :
    fbK zf M ι hK x ⊆ (cutΛ D h2 ι ha).blk j := by
  obtain ⟨a', he⟩ := h
  obtain ⟨t, ht, -, hcase⟩ := eKeep_cases (ι := ι) hc ha2 hK x
  rcases hcase with ⟨k, p, κ', rfl, hκ, he'⟩ | ⟨j', p, hj, rfl, he'⟩
  · exact absurd (he'.symm.trans he) (DagExRec.Site.ec_ne_gad _ _ _ _)
  · have hjj : (⟨_, hj⟩ : Fin (a - 2 + 2)) = j :=
      (Sigma.mk.inj_iff.1 (Sum.inr_injective (he'.symm.trans he))).1
    subst hjj
    intro b hb
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hb
    refine Finset.mem_map_of_mem ι (mem_candBlk_time hj ?_)
    rcases ownCand_of_mem_candK hK hS ht hq with h1 | h1
    · exact Or.inl ⟨_, opOf_mem D j', h1⟩
    · exact Or.inr h1

end KeptBlocks

/-! ### The EC gadgets of the kept locations -/

section KeptEC

variable {D : SelectCircuit Out} {zf : Lnk D.prog → Bool} {M : ℕ} {h2 : 2 ≤ D.prog.length}
  {B : Type} [DecidableEq B] {ι : D.Q ↪ B} {a : ℕ} {ha : a - 2 ≤ D.prog.length - 2}
  (hc : CutLinks D h2 ha) (ha2 : 2 ≤ a) (hK : 2 ≤ keepStart D zf M a)

include hc ha2 in
/-- A kept location of the EC gadget of a link of the layout is a copy of a site of the EC gadget
of the link of `D` it carries. -/
theorem exists_of_isEC {x : Fin (keepStart D zf M a - 2 + 2)}
    {κ : Layout.ULink (cutBlk D h2 ι ha)}
    (h : HilbertMB.Compile.IsEC (eKeep D zf M h2 ι ha hc ha2 hK) x κ) :
    ∃ k p, labK zf hK x = Sum.inl (Sum.inl (k, p)) ∧ linkOf D h2 ι ha k = some κ := by
  obtain ⟨a', he⟩ := h
  obtain ⟨t, ht, -, hcase⟩ := eKeep_cases (ι := ι) hc ha2 hK x
  rcases hcase with ⟨k, p, κ', rfl, hκ, he'⟩ | ⟨j, p, hj, rfl, he'⟩
  · obtain rfl := (DagExRec.Site.ec_injective2 (he'.symm.trans he)).1
    exact ⟨k, p, ht, hκ⟩
  · exact absurd (he'.symm.trans he) (DagExRec.Site.ec_ne_gad _ _ _ _).symm

include hc ha2 in
/-- **The EC gadgets of two links leaving one location do not interleave.** -/
theorem ec_sep_eKeep (x y z : Fin (keepStart D zf M a - 2 + 2))
    (κ κ' : Layout.ULink (cutBlk D h2 ι ha))
    (hx : HilbertMB.Compile.IsEC (eKeep D zf M h2 ι ha hc ha2 hK) x κ)
    (hy : HilbertMB.Compile.IsEC (eKeep D zf M h2 ι ha hc ha2 hK) y κ')
    (hz : HilbertMB.Compile.IsEC (eKeep D zf M h2 ι ha hc ha2 hK) z κ)
    (hxy : x < y) (hyz : y < z) : κ = κ' := by
  obtain ⟨k₁, p₁, h₁, hκ₁⟩ := exists_of_isEC hc ha2 hK hx
  obtain ⟨k₂, p₂, h₂, hκ₂⟩ := exists_of_isEC hc ha2 hK hy
  obtain ⟨k₃, p₃, h₃, hκ₃⟩ := exists_of_isEC hc ha2 hK hz
  obtain rfl := linkOf_injective hκ₃ hκ₁
  obtain ⟨e, he⟩ := eq_ec_of_siteTime_between (zf := zf)
    (siteTime_le_of_le hK h₁ h₂ hxy.le) (siteTime_le_of_le hK h₂ h₃ hyz.le)
  obtain rfl := (DagExRec.Site.ec_injective2 he).1
  exact Option.some_injective _ (hκ₁.symm.trans hκ₂)

include hc ha2 in
/-- **After the first location of the EC gadget of a link, the rest of its segment outside this
EC gadget acts on other blocks.** -/
theorem ec_last_eKeep (hS : D.IsSwitched) (x y : Fin (keepStart D zf M a - 2 + 2))
    (κ : Layout.ULink (cutBlk D h2 ι ha))
    (hx : HilbertMB.Compile.IsEC (eKeep D zf M h2 ι ha hc ha2 hK) x κ) (hxy : x < y)
    (hy : HilbertMB.Compile.segOf (eKeep D zf M h2 ι ha hc ha2 hK) (cutΛ D h2 ι ha) y =
      (cutΛ D h2 ι ha).W.prod κ)
    (hyk : ¬ HilbertMB.Compile.IsEC (eKeep D zf M h2 ι ha hc ha2 hK) y κ) :
    (cutΛ D h2 ι ha).lblk κ ∉ fbK zf M ι hK y := by
  obtain ⟨k, p, h₁, hκ⟩ := exists_of_isEC hc ha2 hK hx
  obtain ⟨t, ht, -, hcase⟩ := eKeep_cases (ι := ι) hc ha2 hK y
  rcases hcase with ⟨k₂, p₂, κ₂, rfl, hκ₂, he⟩ | ⟨j, p₂, hj, rfl, he⟩
  · rw [fb_ec_fbK hc ha2 hK hS y κ₂ ⟨_, he⟩, Finset.mem_singleton]
    intro hl
    have hs : HilbertMB.Compile.segOf (eKeep D zf M h2 ι ha hc ha2 hK) (cutΛ D h2 ι ha) y =
        κ₂.val.1 := by
      simp only [HilbertMB.Compile.segOf, he, DagExRec.Site.ec, val_prod_ofUses]
    rw [hs, val_prod_ofUses] at hy
    have : κ₂ = κ := Subtype.ext (Prod.ext hy hl.symm)
    exact hyk ⟨_, this ▸ he⟩
  · have hs : HilbertMB.Compile.segOf (eKeep D zf M h2 ι ha hc ha2 hK) (cutΛ D h2 ι ha) y =
        ⟨_, hj⟩ := by
      simp only [HilbertMB.Compile.segOf, he, DagExRec.Site.gad]
    rw [hs, val_prod_ofUses] at hy
    have htj : D.time j = D.time k.val.1 := (congrArg Fin.val hy).trans (linkOf_eq_some hκ).1
    have hkj : k.val.1 = j := CSSTower.Circuit.eq_of_time_eq htj.symm
    have h1 : siteTime zf (DagExRec.Site.ec k p.val.1) ≤
        siteTime zf (DagExRec.Site.gad j p₂.val.1) :=
      siteTime_le_of_le hK h₁ ht hxy.le
    have h2 := siteTime_lt_of_gad_ec (zf := zf) p₂.val.1 hkj p.val.1
    omega

end KeptEC

/-! ### The levels of the tower -/

section Tower

variable {C : CSSTower.Circuit Out} (h2 : 2 ≤ (towerSel C 0).prog.length)

/-- **The links of the first `towerCut C k` locations of every level enter later ones**, over
all the attempts: at the level `0` every location is kept, and at the level `k + 1` a link
entering a placeholder is routed into the next use of its slot. -/
theorem cutLinks_towerSel :
    ∀ k, CutLinks (towerSel C k) (two_le_length_towerSel h2 k) (towerCut_sub_le C k)
  | 0 => cutLinks_length le_rfl
  | k + 1 => cutLinks_ftN (zf := fun _ => true) (M := 2)
      (isSwitched_switchFirst_towerSel C k).1 _ _ (two_le_towerCut C h2 (k + 1))

/-- **The site of the level `k` of each location of the level `k + 1`** before the gadgets of
the placeholders of the level `k`: the location `(i, e)` of the EC gadget of the link of the
layout `hΛ h2 k` carrying its link, or the location `(i, g)` of the gadget of its location, for
the site `e` or `g` in the attempt `i`. -/
noncomputable def hE (k : ℕ) : Fin (towerKeep C k - 2 + 2) ↪
    HilbertMB.Site (towerCut C k - 2) (Layout.ULink (hBlk h2 k)) (Fin 3 × Fin 142)
      (Fin 3 × Fin 57) :=
  eKeep (towerSel C k) (fun _ => true) 2 (two_le_length_towerSel h2 k) (ιk C k)
    (towerCut_sub_le C k) (cutLinks_towerSel h2 k) (two_le_towerCut C h2 k)
    (two_le_towerKeep C h2 k)

/-- **The blocks of the level `k` on which a location of the level `k + 1` acts**: the blocks
owning its qubits over all the attempts. -/
noncomputable def hFb (k : ℕ) (x : Fin (towerKeep C k - 2 + 2)) : Finset (Blk C k) :=
  fbK (fun _ => true) 2 (ιk C k) (two_le_towerKeep C h2 k) x

theorem hBlk'_eq (k : ℕ) (x : Fin (towerKeep C k - 2 + 2)) :
    hBlk' h2 k x = (candK (fun _ => true) 2 (two_le_towerKeep C h2 k) x).map
      (liftEmb (towerSel C k) (ιk C k) 2) :=
  rfl

/-- The segments of the locations of the level `k + 1` are in time order. -/
theorem hE_seg_mono (k : ℕ) (x y : Fin (towerKeep C k - 2 + 2)) (h : x ≤ y) :
    HilbertMB.Compile.segOf (hE h2 k) (hΛ h2 k) x ≤
      HilbertMB.Compile.segOf (hE h2 k) (hΛ h2 k) y :=
  seg_mono_eKeep (ιk C k) _ _ _ x y h

/-- A location of the level `k + 1` acts on systems of the blocks `hFb`. -/
theorem hE_blk_sub (k : ℕ) (x : Fin (towerKeep C k - 2 + 2)) :
    ∀ p ∈ hBlk' h2 k x, p.1 ∈ hFb h2 k x :=
  blk_sub_fbK _ x

/-- A location of the EC gadget of a link acts on the block of the link. -/
theorem hE_fb_ec (k : ℕ) (x : Fin (towerKeep C k - 2 + 2)) (κ : Layout.ULink (hBlk h2 k))
    (h : HilbertMB.Compile.IsEC (hE h2 k) x κ) : hFb h2 k x = {(hΛ h2 k).lblk κ} :=
  fb_ec_fbK _ _ _ (isSwitched_switchFirst_towerSel C k).1 x κ h

/-- A location of the gadget of a location acts on blocks of that location. -/
theorem hE_fb_gad (k : ℕ) (x : Fin (towerKeep C k - 2 + 2)) (j : Fin (towerCut C k - 2 + 2))
    (h : HilbertMB.Compile.IsGad (hE h2 k) x j) : hFb h2 k x ⊆ (hΛ h2 k).blk j :=
  fb_gad_fbK _ _ _ (isSwitched_switchFirst_towerSel C k).1 x j h

/-- After the first location of the EC gadget of a link, the rest of its segment outside this
EC gadget acts on other blocks. -/
theorem hE_ec_last (k : ℕ) (x y : Fin (towerKeep C k - 2 + 2)) (κ : Layout.ULink (hBlk h2 k))
    (hx : HilbertMB.Compile.IsEC (hE h2 k) x κ) (hxy : x < y)
    (hy : HilbertMB.Compile.segOf (hE h2 k) (hΛ h2 k) y = (hΛ h2 k).W.prod κ)
    (hyk : ¬ HilbertMB.Compile.IsEC (hE h2 k) y κ) : (hΛ h2 k).lblk κ ∉ hFb h2 k y :=
  ec_last_eKeep _ _ _ (isSwitched_switchFirst_towerSel C k).1 x y κ hx hxy hy hyk

/-- The EC gadgets of two links leaving one location do not interleave. -/
theorem hE_ec_sep (k : ℕ) (x y z : Fin (towerKeep C k - 2 + 2))
    (κ κ' : Layout.ULink (hBlk h2 k)) (hx : HilbertMB.Compile.IsEC (hE h2 k) x κ)
    (hy : HilbertMB.Compile.IsEC (hE h2 k) y κ') (hz : HilbertMB.Compile.IsEC (hE h2 k) z κ)
    (hxy : x < y) (hyz : y < z) : κ = κ' :=
  ec_sep_eKeep _ _ _ x y z κ κ' hx hy hz hxy hyz

end Tower

end Compile

end AGP
