/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelGoodAcc
import FTQCLean.FT.Tower.Unencode.ZInput

/-!
# Exhausted sites in an arbitrary copy

The level `k + 1` model over `X` places, at every location `z` of `X` encoded `k` times, one copy
`(z, α z)` of the level `k` model, for an assignment `α` of admissible outer attempt indices that
agree below common selected sites (`Gadgets.IsCopyAssign`); the used attempts are one such
assignment (`Gadgets.isCopyAssign_usedIdxK`), and so is every assignment of the discarded
attempts at a site. In every such placement, the owner `L'` of an exhausted innermost site has a
bad copy `(L', α L')` (`Gadgets.mem_selCopyBad_of_siteEx`): the `m + 1 ≥ t + 1` faults of the
site lie in the extended rectangle of copies of `(L', α L')` and in that of no later copy. This is
the confinement half of the simulation of a copy: the frame simulation of the innermost level in
the placement `α` sees only good sites away from the bad copies.

The frame simulation shifts the decoded record by the flip `flipIn v F₀` of an input error `v`
of `Z` type and the simulated fault `F₀`. On fault-free records this is a fault-free record plus
the flip of `F₀` alone (`Gadgets.exists_recLaw_add_flip_of_flipIn`), since the ideal record law
is invariant under the flip of an input error of `Z` type (`Frag.recLaw_add_flipIn`); this is the
form of the decoded-record hypothesis of `Gadgets.siteAcc_prep_succ_iff` and
`Gadgets.siteAcc_ec_succ_iff`.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`, through
`Gadgets.selBelow_of_prev`; documented in `docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §5, §7 and §9; Gottesman, *Surviving as
a Quantum Computer in a Classical World*, Section 13.1, Section 14.5.2 and Lemma 14.5.

## Main statements

* `FTQCLean.Tower.Gadgets.mem_selCopyBad_of_siteEx`: the owner of an exhausted site has a bad
  copy, in every placement.
* `FTQCLean.Tower.Gadgets.exists_recLaw_add_flip_of_flipIn`: a frame shift of a fault-free
  record is a fault-free record plus the flip of the simulated fault.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

namespace Gadgets

variable {G : Gadgets} {Out : Type} {R : G.SelRules} {m : ℕ}

/-! ### Frame shifts of fault-free records -/

/-- **A frame shift of a fault-free record** (Aliferis–Gottesman–Preskill, quant-ph/0504218v3,
§5): for an input error `v` of `Z` type, the record `s + flipIn v F₀` of a fault-free record `s`
is the fault-free record `s + flipIn v 0` plus the flip of `F₀`. -/
theorem exists_recLaw_add_flip_of_flipIn {Q : Type} [Fintype Q] [DecidableEq Q] {P : Frag Q}
    {v : Symp Q F2} (hv : Symp.x v = 0) (F₀ : P.Loc → Symp Q F2) {s : P.Loc → F2}
    (hs : P.recLaw s ≠ 0) : ∃ s', P.recLaw s' ≠ 0 ∧ s + P.flipIn v F₀ = s' + P.flip F₀ :=
  ⟨s + P.flipIn v 0, by rwa [P.recLaw_add_flipIn hv], by
    rw [P.flipIn_eq_add_flip, add_assoc]⟩

/-! ### Uniqueness of compatible indices -/

variable (G m R) in
/-- **Indices compatible with one copy below the selected slots of a location are equal.** -/
theorem eq_of_selCompat : ∀ (k : ℕ) (X : Circ Out) (L₀ L : (G.compile^[k] X).Loc)
    (b a a' : Fin k → Fin (m + 1)), AttOK G R m k X L a → AttOK G R m k X L a' →
    SelBelow G R k X L₀ L → SelCompat G m R k X L₀ L b a → SelCompat G m R k X L₀ L b a' →
    a = a'
  | 0, _, _, _, _, _, _, _, _, _, _, _ => funext fun i => Fin.elim0 i
  | k + 1, X, L₀, L, b, a, a', ha, ha', hb, hc, hc' => by
    have h₀ : a 0 = a' 0 := by
      by_cases hs : IsSelSlot G X R.sel (slotAt G k X L)
      · obtain ⟨hs₀, hsite⟩ := hb.1 hs
        exact (hc.1 hs₀ hs hsite).symm.trans (hc'.1 hs₀ hs hsite)
      · have e1 : a 0 = 0 := by
          by_contra h
          exact hs (ha.1 h)
        have e2 : a' 0 = 0 := by
          by_contra h
          exact hs (ha'.1 h)
        rw [e1, e2]
    have ht := eq_of_selCompat k (G.compile X) L₀ L (Fin.tail b) (Fin.tail a) (Fin.tail a')
      ha.2 ha'.2 hb.2 hc.2 hc'.2
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail a', h₀, ht]

/-! ### Placements of copies -/

variable (G m R) in
/-- **An assignment of copies**: admissible outer attempt indices at every location of `X`
encoded `k` times, agreeing below common selected sites (Gottesman, Section 14.5.2: one attempt
is placed per site). -/
structure IsCopyAssign (k : ℕ) (X : Circ Out) (α : (G.compile^[k] X).Loc → Fin k → Fin (m + 1)) :
    Prop where
  attOK : ∀ L, AttOK G R m k X L (α L)
  compat : ∀ L₀ L, SelCompat G m R k X L₀ L (α L₀) (α L)

/-- The used attempts are an assignment of copies. -/
theorem isCopyAssign_usedIdxK {k : ℕ} {X : Circ Out}
    (F : G.SLoc R m (k + 1) X → Symp (G.compile^[k + 1] X).Q F2) :
    IsCopyAssign G R m k X (usedIdxK k X F) :=
  ⟨attOK_usedIdxK k X F, selCompat_usedIdxK G m R k X F⟩

variable {k : ℕ} {X : Circ Out} {α : (G.compile^[k] X).Loc → Fin k → Fin (m + 1)}

/-- The copy `(L, α L)` of a location. -/
def IsCopyAssign.copy (hα : IsCopyAssign G R m k X α) (L : (G.compile^[k] X).Loc) :
    G.SLoc R m k X :=
  ⟨(L, α L), hα.attOK L⟩

/-- **The copy of a location of the level `1` model** in the placement `α`. -/
noncomputable def IsCopyAssign.lift (hα : IsCopyAssign G R m k X α)
    (w : G.SLoc R m 1 (G.compile^[k] X)) :
    G.SLoc R m (k + 1) X :=
  ⟨(G.outerEnc k X w.val.1, Fin.snoc (α w.val.1.1) (w.val.2 0)),
    attOK_snoc G R m k X w.val.1 _ _ (hα.attOK w.val.1.1) w.property.1⟩

/-- The copy of a location of `selModelE` over `X` encoded `k` times in the placement `α`. -/
noncomputable abbrev IsCopyAssign.cpy (hα : IsCopyAssign G R m k X α)
    (z : G.SelLocE (G.compile^[k] X) m R.sel) :
    G.SLoc R m (k + 1) X :=
  hα.lift (ofSelE z)

theorem IsCopyAssign.cpy_fst (hα : IsCopyAssign G R m k X α)
    (z : G.SelLocE (G.compile^[k] X) m R.sel) :
    (hα.cpy z).val.1 = G.outerEnc k X (G.selProjE (G.compile^[k] X) m R.sel z) := by
  rcases z with x | ⟨x, i⟩ <;> rfl

theorem IsCopyAssign.cpy_snd (hα : IsCopyAssign G R m k X α)
    (z : G.SelLocE (G.compile^[k] X) m R.sel) :
    (hα.cpy z).val.2 = Fin.snoc (α (G.selProjE (G.compile^[k] X) m R.sel z).1)
      (G.attIdx (G.compile^[k] X) m R.sel z) := by
  rcases z with x | ⟨x, i⟩ <;> rfl

/-- The faulty locations of `selModelE` in the placement `α`. -/
noncomputable def IsCopyAssign.path (hα : IsCopyAssign G R m k X α)
    (Φ : Finset (G.SLoc R m (k + 1) X)) :
    Finset (G.SelLocE (G.compile^[k] X) m R.sel) :=
  univ.filter fun z => hα.cpy z ∈ Φ

/-- **The owner of an exhausted site has a bad copy**, in every placement (Aliferis–Gottesman–
Preskill, quant-ph/0504218v3, §7 and §9: the extended rectangle of a selected site contains all of
its attempts). If every attempt of an innermost site has a faulty copy in the placement `α`, the
copy `(L', α L')` of the owner `L'` of the site is bad: the `m + 1` faulty copies lie in its
extended rectangle of copies and in that of no later copy.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`; see the module
docstring. -/
theorem mem_selCopyBad_of_siteEx (hG : G.IsWellFormed)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e) (hX : X.frag.WellFormed)
    (hα : IsCopyAssign G R m k X α) {t : ℕ} (htm : t ≤ m) {Φ : Finset (G.SLoc R m (k + 1) X)}
    {x : G.EncLoc (G.compile^[k] X)} (h : SiteEx (hα.path Φ) x)
    {L' : (G.compile^[k] X).Loc} (hL' : Owns L' x) :
    hα.copy L' ∈ G.selCopyBad m R t k X Φ := by
  classical
  obtain ⟨f, hfΦ, hfi, hfo⟩ := exists_attempts_of_siteEx h
  have hy : hα.copy L' ∈ G.copyOrder m R k X :=
    List.mem_flatMap.2 ⟨L', (G.compile^[k] X).frag.mem_order L',
      mem_toList.2 (mem_filter.2 ⟨mem_univ _, rfl⟩)⟩
  have hinj : Function.Injective fun i => hα.cpy (f i) := fun i i' hii' => by
    have h1 := congrArg (fun w : G.SLoc R m (k + 1) X => w.val.2 (Fin.last k)) hii'
    simp only [IsCopyAssign.cpy_snd, Fin.snoc_last, hfi] at h1
    exact h1
  refine _root_.FT.mem_truncBad_of_later _ t (G.copyOrder_nodup m R k X) hy
    (S := univ.image fun i => hα.cpy (f i)) ?_ ?_ ?_
  · intro w hw
    obtain ⟨i, -, rfl⟩ := mem_image.1 hw
    refine mem_inter.2 ⟨(mem_filter.1 (hfΦ i)).2, mem_filter.2 ⟨mem_univ _, ?_, ?_⟩⟩
    · rw [IsCopyAssign.cpy_fst, innerEnc_outerEnc]
      exact owns_mem_exRec (hfo i L' hL')
    · rw [IsCopyAssign.cpy_fst, IsCopyAssign.cpy_snd, Fin.init_snoc, innerEnc_outerEnc]
      exact hα.compat _ L'
  · intro y'' hafter
    refine disjoint_left.2 fun w hw hw'' => ?_
    obtain ⟨i, -, rfl⟩ := mem_image.1 hw
    obtain ⟨-, hE, hc⟩ := mem_filter.1 hw''
    rw [IsCopyAssign.cpy_fst, innerEnc_outerEnc] at hE
    rw [IsCopyAssign.cpy_fst, IsCopyAssign.cpy_snd, Fin.init_snoc, innerEnc_outerEnc] at hc
    have hR : y''.val.1 ∉ (G.compile^[k] X).frag.pre L' := by
      obtain ⟨a, b, hab, hb⟩ := hafter
      have hp := G.copyOrder_pairwise R m k X
      rw [hab] at hp
      exact (List.pairwise_cons.1 (List.pairwise_append.1 hp).2.1).1 y'' hb
    have hown := hfo i L' hL'
    have hL'' : y''.val.1 = L' := (eq_or_mem_pre_of_owns hE hown).resolve_right hR
    have hbelow := selBelow_of_owns hG hanc hfirst hX hown
    have heq : y''.val.2 = α L' := by
      have h2 := hα.compat (G.selProjE (G.compile^[k] X) m R.sel (f i)).1 L'
      rw [← hL''] at h2 hbelow ⊢
      exact eq_of_selCompat G R m k X _ _ _ _ _ y''.property (hα.attOK _) hbelow hc h2
    have hy'' : y'' = hα.copy L' := Subtype.ext (Prod.ext hL'' heq)
    obtain ⟨a, b, hab, hb⟩ := hafter
    have hnd := hab ▸ G.copyOrder_nodup m R k X
    exact (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 (hy'' ▸ hb)
  · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
    omega

end Gadgets

end FTQCLean.Tower
