/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelPlace

/-!
# Acceptance of the used innermost attempt at a good site

At the innermost level of the level `k + 1` model over `X`, the placed fault (`Gadgets.placeK`)
is a fault of the level `1` model over `Y = G.compile^[k] X`, that is of `selModelE` over `Y`
(`Gadgets.ofSelE`). The frame simulation with a bad set `Bad` of locations of `Y`
(`Gadgets.hframe_of_isFTPostE_bad`) needs the used attempt of every preparation outside `Bad` to
be accepted, and the used attempt of the verified ancillas of every error correction followed by
a location outside `Bad`. With `Bad` the locations whose used copy is a bad copy
(`Gadgets.usedBad`), this holds: a rejected used attempt means that every attempt of its site
has a fault (`Gadgets.siteEx_of_not_slotAcc`), and these `m + 1 ≥ t + 1` faults lie in the
extended rectangle of copies of the used copy of the owner of the site, and in that of no later
copy, so the used copy of the owner is bad (`Gadgets.mem_usedBad_of_siteEx`, the copy analogue
of `Gadgets.mem_truncBad_of_siteEx`).

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`, through
`Gadgets.selBelow_of_prev`; documented in `docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9; Gottesman, *Surviving as a
Quantum Computer in a Classical World*, Section 13.1 and Section 14.5.2.

## Main statements

* `FTQCLean.Tower.Gadgets.mem_usedBad_of_siteEx`: the owner of an exhausted site has a bad used
  copy.
* `FTQCLean.Tower.Gadgets.slotAcc_used_of_notMem_usedBad`,
  `FTQCLean.Tower.Gadgets.ecSlotAcc_used_of_nextGood`: the used attempts at good sites are
  accepted.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

/-- **Every list is ordered by its own order**: an element of a list comes before every element
after it. -/
theorem List.pairwise_after {α : Type*} : ∀ l : List α, l.Pairwise (_root_.FT.After l)
  | [] => List.Pairwise.nil
  | c :: l => List.pairwise_cons.2 ⟨fun b hb => ⟨[], l, rfl, hb⟩,
      (List.pairwise_after l).imp fun ⟨a, b, hab, hb⟩ => ⟨c :: a, b, by simp [hab], hb⟩⟩

namespace Gadgets

variable {G : Gadgets} {Out : Type} {R : G.SelRules} {m : ℕ}

/-! ### Copies of the attempts -/

section Copies

variable {k : ℕ} {X : Circ Out}

theorem ofSelE_fst (z : G.SelLocE (G.compile^[k] X) m R.sel) :
    (ofSelE (R := R) z).val.1 = G.selProjE (G.compile^[k] X) m R.sel z := by
  rcases z with x | ⟨x, i⟩ <;> rfl

/-- The copy of the level `k + 1` model of a location of `selModelE` over `X` encoded `k`
times. -/
noncomputable abbrev cpyK (F : G.SLoc R m (k + 1) X → Symp (G.compile^[k + 1] X).Q F2)
    (z : G.SelLocE (G.compile^[k] X) m R.sel) : G.SLoc R m (k + 1) X :=
  liftK k X F (ofSelE z)

theorem cpyK_fst (F : G.SLoc R m (k + 1) X → Symp (G.compile^[k + 1] X).Q F2)
    (z : G.SelLocE (G.compile^[k] X) m R.sel) :
    (cpyK F z).val.1 = G.outerEnc k X (G.selProjE (G.compile^[k] X) m R.sel z) := by
  rcases z with x | ⟨x, i⟩ <;> rfl

theorem cpyK_snd (F : G.SLoc R m (k + 1) X → Symp (G.compile^[k + 1] X).Q F2)
    (z : G.SelLocE (G.compile^[k] X) m R.sel) :
    (cpyK F z).val.2 = Fin.snoc (usedIdxK k X F (G.selProjE (G.compile^[k] X) m R.sel z).1)
      (G.attIdx (G.compile^[k] X) m R.sel z) := by
  rcases z with x | ⟨x, i⟩ <;> rfl

/-- **The copy of an attempt lies in the extended rectangle of copies** of the used copy of a
location whose extended rectangle contains the attempt, with the attempt itself below the
outer used attempts. -/
theorem mem_selCopyExRec_cpyK_iff (F : G.SLoc R m (k + 1) X → Symp (G.compile^[k + 1] X).Q F2)
    (z : G.SelLocE (G.compile^[k] X) m R.sel) (y : G.SLoc R m k X) :
    cpyK F z ∈ G.selCopyExRec m R k X y ↔
      G.selProjE (G.compile^[k] X) m R.sel z ∈ G.exRec (G.compile^[k] X) y.val.1 ∧
        SelCompat G m R k X (G.selProjE (G.compile^[k] X) m R.sel z).1 y.val.1
          (usedIdxK k X F (G.selProjE (G.compile^[k] X) m R.sel z).1) y.val.2 := by
  classical
  rw [selCopyExRec, mem_filter, cpyK_fst, cpyK_snd, Fin.init_snoc, innerEnc_outerEnc]
  exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩

end Copies

/-! ### The order of the copies -/

variable (G R m) in
/-- **The copies come in the order of their locations.** -/
theorem copyOrder_pairwise (k : ℕ) (X : Circ Out) :
    (G.copyOrder m R k X).Pairwise fun a b => b.val.1 ∉ (G.compile^[k] X).frag.pre a.val.1 := by
  classical
  refine List.pairwise_flatMap.2 ⟨fun L _ => ?_, ?_⟩
  · refine (nodup_toList _).imp_of_mem fun ha hb _ => ?_
    rw [mem_toList, mem_filter] at ha hb
    rw [ha.2, hb.2]
    exact (G.compile^[k] X).frag.not_mem_pre L
  · refine (List.pairwise_after _).imp fun hab a ha b hb => ?_
    rw [mem_toList, mem_filter] at ha hb
    rw [ha.2, hb.2]
    exact ((G.compile^[k] X).frag.not_mem_pre_of_after hab).2

/-! ### The owner of an exhausted site -/

variable {k : ℕ} {X : Circ Out}

/-- The locations of a site lie below the selected slots of its owner. -/
theorem selBelow_of_owns (hG : G.IsWellFormed)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e) (hX : X.frag.WellFormed)
    {x : G.EncLoc (G.compile^[k] X)} {L' : (G.compile^[k] X).Loc}
    (h : Owns L' x) : SelBelow G R k X x.1 L' := by
  rcases x with ⟨L, g | ⟨j, e⟩⟩
  · obtain rfl : L = L' := h
    exact selBelow_refl G R k X L
  · exact G.selBelow_of_prev R hG hanc hfirst k X hX L' _ L h.1 h.2

/-- **The owner of an exhausted site has a bad used copy** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7 and §9: the extended rectangle of a selected site contains all of its
attempts). If every attempt of the site of a location of `X` encoded `k` times has a fault of the
placed fault, the used copy of the owner of the site is a bad copy: the copies of these `m + 1`
faults lie in its extended rectangle of copies and in that of no later copy.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`; see the module
docstring. -/
theorem mem_usedBad_of_siteEx (hG : G.IsWellFormed)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e) (hX : X.frag.WellFormed)
    {t : ℕ} (htm : t ≤ m) {Φ : Finset (G.SLoc R m (k + 1) X)}
    {F : G.SLoc R m (k + 1) X → Symp (G.compile^[k + 1] X).Q F2} (hF : ∀ y ∉ Φ, F y = 0)
    {x : G.EncLoc (G.compile^[k] X)}
    (h : SiteEx (univ.filter fun z => placeK G R m k X F (ofSelE z) ≠ 0) x)
    {L' : (G.compile^[k] X).Loc} (hL' : Owns L' x) :
    L' ∈ G.usedBad m R t k X Φ F := by
  classical
  obtain ⟨f, hfΦ, hfi, hfo⟩ := exists_attempts_of_siteEx h
  have hy : usedCopyK F L' ∈ G.copyOrder m R k X :=
    List.mem_flatMap.2 ⟨L', (G.compile^[k] X).frag.mem_order L',
      mem_toList.2 (mem_filter.2 ⟨mem_univ _, rfl⟩)⟩
  have hinj : Function.Injective fun i => cpyK F (f i) := fun i i' hii' => by
    have h1 := congrArg (fun w : G.SLoc R m (k + 1) X => w.val.2 (Fin.last k)) hii'
    simp only [cpyK_snd, Fin.snoc_last, hfi] at h1
    exact h1
  refine mem_filter.2 ⟨mem_univ _, _root_.FT.mem_truncBad_of_later _ t
    (G.copyOrder_nodup m R k X) hy (S := univ.image fun i => cpyK F (f i)) ?_ ?_ ?_⟩
  · intro w hw
    obtain ⟨i, -, rfl⟩ := mem_image.1 hw
    refine mem_inter.2 ⟨?_, (mem_selCopyExRec_cpyK_iff F (f i) _).2
      ⟨owns_mem_exRec (hfo i L' hL'), selCompat_usedIdxK G m R k X F _ L'⟩⟩
    have h1 := (mem_filter.1 (hfΦ i)).2
    rw [placeK_ne_zero_iff] at h1
    by_contra h2
    exact h1 (hF _ h2)
  · intro y'' hafter
    refine disjoint_left.2 fun w hw hw'' => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 hw
    obtain ⟨hE, hc⟩ := (mem_selCopyExRec_cpyK_iff F (f i) y'').1 hw''
    have hR : y''.val.1 ∉ (G.compile^[k] X).frag.pre L' := by
      obtain ⟨a, b, hab, hb⟩ := hafter
      have hp := G.copyOrder_pairwise R m k X
      rw [hab] at hp
      exact (List.pairwise_cons.1 (List.pairwise_append.1 hp).2.1).1 y'' hb
    have hown := hfo i L' hL'
    have hL'' : y''.val.1 = L' := (eq_or_mem_pre_of_owns hE hown).resolve_right hR
    have heq := eq_usedIdxK G m R k X F _ y''.val.1 y''.val.2 y''.property
      (hL'' ▸ selBelow_of_owns hG hanc hfirst hX hown) hc
    have hy'' : y'' = usedCopyK F L' := by
      refine Subtype.ext (Prod.ext hL'' ?_)
      rw [heq]
      change usedIdxK k X F y''.val.1 = usedIdxK k X F L'
      rw [hL'']
    obtain ⟨a, b, hab, hb⟩ := hafter
    have hnd := hab ▸ G.copyOrder_nodup m R k X
    exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 (hy'' ▸ hb)
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    omega

/-! ### Acceptance at the good sites -/

/-- **The used attempt of a preparation outside the bad set is accepted** (Gottesman,
Section 14.5.2): at a preparation of `X` encoded `k` times whose used copy is not bad, the used
innermost attempt of the placed fault passes the acceptance rule.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`; see the module
docstring. -/
theorem slotAcc_used_of_notMem_usedBad (hG : G.IsWellFormed)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e) (hX : X.frag.WellFormed)
    (hacc0 : ∀ k, k.IsPrep → R.acc k 0 = true) {t : ℕ} (htm : t ≤ m)
    {Φ : Finset (G.SLoc R m (k + 1) X)}
    {F : G.SLoc R m (k + 1) X → Symp (G.compile^[k + 1] X).Q F2} (hF : ∀ y ∉ Φ, F y = 0)
    {L : (G.compile^[k] X).Loc} (hL : L ∉ G.usedBad m R t k X Φ F)
    (hp : ((G.compile^[k] X).frag.op L).kind.IsPrep) :
    SlotAcc R.acc ⟨L, hp⟩ fun g => placeK G R m k X F (ofSelE
      (attE G (G.compile^[k] X) m R.sel ⟨L, .inl g⟩ hp
        (PrepGadget.select (SlotAcc R.acc ⟨L, hp⟩) fun i g =>
          placeK G R m k X F (ofSelE (attE G (G.compile^[k] X) m R.sel ⟨L, .inl g⟩ hp i))))) := by
  classical
  by_contra hna
  have hex := siteEx_of_not_slotAcc R.acc hacc0
    (Φ := univ.filter fun z => placeK G R m k X F (ofSelE z) ≠ 0)
    (F := fun z => placeK G R m k X F (ofSelE z))
    (fun z hz => by
      by_contra h
      exact hz (mem_filter.2 ⟨mem_univ _, h⟩)) hp hna
  obtain ⟨g, -⟩ := hex 0
  exact hL (mem_usedBad_of_siteEx hG hanc hfirst hX htm hF (x := ⟨L, .inl g⟩) ⟨hp, hex⟩ rfl)

/-- **The used verified ancillas of an error correction followed by a good location are
accepted** (Gottesman, Section 13.1 and Section 14.5.2).

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`; see the module
docstring. -/
theorem ecSlotAcc_used_of_nextGood (hG : G.IsWellFormed)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e) (hX : X.frag.WellFormed)
    (hacc0 : R.ecAcc 0 = true) {t : ℕ} (htm : t ≤ m)
    {Φ : Finset (G.SLoc R m (k + 1) X)}
    {F : G.SLoc R m (k + 1) X → Symp (G.compile^[k + 1] X).Q F2} (hF : ∀ y ∉ Φ, F y = 0)
    {L : (G.compile^[k] X).Loc} {j : Fin ((G.compile^[k] X).frag.op L).kind.outArity}
    (hj : NextGood (G.usedBad m R t k X Φ F) L j) :
    ECSlotAcc R.ecAcc L j fun a => placeK G R m k X F (ofSelE
      (attE G (G.compile^[k] X) m R.sel ⟨L, .inr (j, a.val)⟩ a.property
        (PrepGadget.select (ECSlotAcc R.ecAcc L j) fun i a =>
          placeK G R m k X F (ofSelE
            (attE G (G.compile^[k] X) m R.sel ⟨L, .inr (j, a.val)⟩ a.property i))))) := by
  classical
  by_contra hna
  have hex := siteEx_of_not_ecSlotAcc R.ecAcc hacc0
    (Φ := univ.filter fun z => placeK G R m k X F (ofSelE z) ≠ 0)
    (F := fun z => placeK G R m k X F (ofSelE z))
    (fun z hz => by
      by_contra h
      exact hz (mem_filter.2 ⟨mem_univ _, h⟩)) hna
  obtain ⟨a, -⟩ := hex 0
  obtain ⟨L', hL', hq, hprev⟩ := hj
  exact hL' (mem_usedBad_of_siteEx hG hanc hfirst hX htm hF (x := ⟨L, .inr (j, a.val)⟩)
    ⟨hex, L', hq, hprev⟩ ⟨hq, hprev⟩)

end Gadgets

end FTQCLean.Tower
