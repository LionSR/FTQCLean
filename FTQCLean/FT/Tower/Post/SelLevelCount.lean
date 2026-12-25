/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.CountLater
import FTQCLean.FT.Tower.Post.SelLevelBad

/-!
# The count of a good exRec for the used attempts

In the level `k + 1` model `Gadgets.selLevel` over `X`, the effective fault on `X` encoded
`k + 1` times is, at every location `z`, the fault of one copy of `z`: the copy with the attempt
used at every level (`Gadgets.usedCopy`, `Gadgets.effT_eq_usedCopy`). Its attempt indices at the
`k` outer levels depend on the location of `X` encoded `k` times above `z` only
(`Gadgets.init_usedIdx`): they form the *used copy* of that location in the level `k` model
(`Gadgets.usedCopyK`).

**The bad copies.** The extended rectangle of a copy `(L, a)` of the level `k` model consists of
the copies `(w, b)` with `w` in the extended rectangle of `L` in the innermost encoding whose
outer indices agree with `a` at every level where both locations lie below selected slots of the
same site (`Gadgets.SelCompat`, `Gadgets.selCopyExRec`); its bad copies are the truncation of the
fault path along these rectangles in time order (`Gadgets.selCopyBad`), a function of the fault
path. The used copies of all locations agree in this sense (`Gadgets.selCompat_usedIdxK`), so the
used faults of the extended rectangle of `L` lie in the extended rectangle of the used copy of
`L`. Agreement is required below common *selected* slots only: the unselected locations of an
error correction carry the index `0`, while the selected ones of the same site carry the used
attempt, and both lie in the extended rectangles of the following locations, so agreement below
every common site would leave used faults outside the extended rectangle of the used copy.

**The count** (`Gadgets.countGood_usedBad`). Let `Bad` be the set of locations whose used copy is
bad. A location outside `Bad` has, among the faults counted in its good exRec, at most `t`
(`Gadgets.CountGood`), the hypothesis of the frame simulation `Gadgets.hframe_of_isFTPostE_bad`.
The proof needs one structural property of the gadgets: a location before a location `L` on a
common qubit lies below a selected slot of a site at every level where `L` does
(`Gadgets.SelBelow`). Attempts act on fresh qubits (Gottesman, Section 14.5.2): a verified
ancilla is prepared on new qubits, so every location preceding one of its locations on a qubit
belongs to the same attempt. With this property, a used fault in the extended rectangle of a
copy of `L'` forces that copy to be the used copy of `L'` (`Gadgets.eq_usedIdxK`), so the
truncation of the used copy of `L` removes only the exRecs of later locations of `Bad`.

**Scope restriction (attempts on fresh qubits):** the property `Gadgets.SelBelow` of the
previous locations is a hypothesis (`hprev`), not derived from the gadgets; documented in
`docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9 (the extended rectangle of a
selected site contains all of its attempts); Gottesman, *Surviving as a Quantum Computer in a
Classical World*, Section 14.5.2 and Procedure 14.1.

## Main definitions

* `FTQCLean.Tower.Gadgets.usedIdx`, `FTQCLean.Tower.Gadgets.usedCopy`: the copy used at a
  location of the level `k` model.
* `FTQCLean.Tower.Gadgets.usedIdxK`, `FTQCLean.Tower.Gadgets.usedCopyK`: the used copy one level
  down.
* `FTQCLean.Tower.Gadgets.SelCompat`, `FTQCLean.Tower.Gadgets.selCopyExRec`,
  `FTQCLean.Tower.Gadgets.selCopyBad`: the bad copies.
* `FTQCLean.Tower.Gadgets.SelBelow`: a location below the selected slots of another.

## Main statements

* `FTQCLean.Tower.Gadgets.effT_eq_usedCopy`: the effective fault is the fault of the used copy.
* `FTQCLean.Tower.Gadgets.exists_disjoint_witness_selCopyBad`,
  `FTQCLean.Tower.Gadgets.card_selCopyExRec_le`: witnesses and size of the bad copies.
* `FTQCLean.Tower.Gadgets.countGood_usedBad`: the count of a good exRec for the used attempts.
* `FTQCLean.Tower.Gadgets.levelReduces_selLevel_succ_of_simSel`: the step from level `k + 1` to
  level `k` from the simulation of these bad copies (`Gadgets.SimSelBad`).
-/

open Finset

noncomputable section

namespace FTQCLean.Tower

namespace Gadgets

variable (G : Gadgets) {Out : Type}

/-! ### Levels of encoding -/

/-- The inverse of `Gadgets.innerEnc`: a location of the encoding of `X` encoded `k` times as a
location of `X` encoded `k + 1` times. -/
def outerEnc : (k : ℕ) → (X : Circ Out) → G.EncLoc (G.compile^[k] X) →
    (G.compile^[k + 1] X).Loc
  | 0, _, x => x
  | k + 1, X, x => outerEnc k (G.compile X) x

theorem innerEnc_outerEnc : ∀ (k : ℕ) (X : Circ Out) (x : G.EncLoc (G.compile^[k] X)),
    G.innerEnc k X (G.outerEnc k X x) = x
  | 0, _, _ => rfl
  | k + 1, X, x => innerEnc_outerEnc k (G.compile X) x

/-- The ancestor in `X` is the ancestor of the location one level up. -/
theorem topLoc_innerEnc : ∀ (k : ℕ) (X : Circ Out) (z : (G.compile^[k + 1] X).Loc),
    topLoc G k X (G.innerEnc k X z).1 = topLoc G (k + 1) X z
  | 0, _, _ => rfl
  | k + 1, X, z => congrArg Sigma.fst (topLoc_innerEnc k (G.compile X) z)

variable (m : ℕ) (R : G.SelRules)

/-- **Agreement of attempt indices below common selected sites**: the indices `a₁` of `z₁` and
`a₂` of `z₂` agree at every level at which the ancestors of `z₁` and `z₂` are selected slots of
the same site (Gottesman, Section 14.5.2: one attempt is used per site). -/
def SelCompat : (k : ℕ) → (X : Circ Out) → (G.compile^[k] X).Loc → (G.compile^[k] X).Loc →
    (Fin k → Fin (m + 1)) → (Fin k → Fin (m + 1)) → Prop
  | 0, _, _, _, _, _ => True
  | k + 1, X, z₁, z₂, a₁, a₂ =>
    (IsSelSlot G X R.sel (slotAt G k X z₁) → IsSelSlot G X R.sel (slotAt G k X z₂) →
      siteOf G X (slotAt G k X z₁) = siteOf G X (slotAt G k X z₂) → a₁ 0 = a₂ 0) ∧
      SelCompat k (G.compile X) z₁ z₂ (Fin.tail a₁) (Fin.tail a₂)

/-- **A location below the selected slots of another**: at every level at which the ancestor
of `z` is a selected slot, the ancestor of `z₀` is a selected slot of the same site. -/
def SelBelow : (k : ℕ) → (X : Circ Out) → (G.compile^[k] X).Loc → (G.compile^[k] X).Loc → Prop
  | 0, _, _, _ => True
  | k + 1, X, z₀, z =>
    (IsSelSlot G X R.sel (slotAt G k X z) → IsSelSlot G X R.sel (slotAt G k X z₀) ∧
      siteOf G X (slotAt G k X z₀) = siteOf G X (slotAt G k X z)) ∧
      SelBelow k (G.compile X) z₀ z

theorem selBelow_refl : ∀ (k : ℕ) (X : Circ Out) (z : (G.compile^[k] X).Loc),
    SelBelow G R k X z z
  | 0, _, _ => trivial
  | k + 1, X, z => ⟨fun h => ⟨h, rfl⟩, selBelow_refl k (G.compile X) z⟩

/-! ### The bad copies -/

open Classical in
/-- **The extended rectangle of copies** of a copy `(L, a)` of the level `k` model: the
locations of the level `k + 1` model in the extended rectangle of `L` in the innermost encoding,
with outer indices that agree with `a` below common selected sites (Aliferis–Gottesman–Preskill,
§7 and §9). -/
def selCopyExRec (k : ℕ) (X : Circ Out) (y : G.SLoc R m k X) : Finset (G.SLoc R m (k + 1) X) :=
  univ.filter fun w => G.innerEnc k X w.val.1 ∈ G.exRec (G.compile^[k] X) y.val.1 ∧
    SelCompat G m R k X (G.innerEnc k X w.val.1).1 y.val.1 (Fin.init w.val.2) y.val.2

/-- **The bad copies** of a fault path `Φ` of the level `k + 1` model: the truncation of `Φ`
along the extended rectangles of copies, in time order (Trivedi, NAT3045 (2026), Part 3, §1.3).
They depend on the fault path only. -/
def selCopyBad (t k : ℕ) (X : Circ Out) (Φ : Finset (G.SLoc R m (k + 1) X)) :
    Finset (G.SLoc R m k X) :=
  _root_.FT.truncBad (G.selCopyExRec m R k X) t (G.copyOrder m R k X) Φ

/-- Without faults no copy is bad. -/
theorem selCopyBad_empty (t k : ℕ) (X : Circ Out) : G.selCopyBad m R t k X ∅ = ∅ :=
  _root_.FT.truncBad_empty _ _ _

/-- **The bad copies have pairwise disjoint witnesses**: sets of `t + 1` faults of the fault
path, each inside the extended rectangle of copies of its copy. -/
theorem exists_disjoint_witness_selCopyBad (t k : ℕ) (X : Circ Out)
    (Φ : Finset (G.SLoc R m (k + 1) X)) :
    ∃ g : G.SLoc R m k X → Finset (G.SLoc R m (k + 1) X),
      (∀ y ∈ G.selCopyBad m R t k X Φ, g y ∈ (G.selCopyExRec m R k X y).powersetCard (t + 1) ∧
        g y ⊆ Φ) ∧
      ∀ y ∈ G.selCopyBad m R t k X Φ, ∀ y' ∈ G.selCopyBad m R t k X Φ, y ≠ y' →
        Disjoint (g y) (g y') :=
  _root_.FT.exists_disjoint_witness_truncBad _ t _ (G.copyOrder_nodup m R k X) Φ

/-- **The size of an extended rectangle of copies**: at most `(m + 1) ^ (k + 1)` copies of each
location of the extended rectangle. -/
theorem card_selCopyExRec_le (k : ℕ) (X : Circ Out) (y : G.SLoc R m k X) :
    #(G.selCopyExRec m R k X y) ≤ (m + 1) ^ (k + 1) * G.exRecBound := by
  classical
  have hinj : Set.InjOn (fun w : G.SLoc R m (k + 1) X => (G.innerEnc k X w.val.1, w.val.2))
      (G.selCopyExRec m R k X y) := by
    intro w _ w' _ h
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (G.innerEnc_injective k X h.1) h.2)
  have hmaps : Set.MapsTo (fun w : G.SLoc R m (k + 1) X => (G.innerEnc k X w.val.1, w.val.2))
      (G.selCopyExRec m R k X y) ((G.exRec (G.compile^[k] X) y.val.1 ×ˢ
        (univ : Finset (Fin (k + 1) → Fin (m + 1))) : Finset _) : Set _) := by
    intro w hw
    rw [mem_coe, selCopyExRec, mem_filter] at hw
    exact mem_coe.2 (mem_product.2 ⟨hw.2.1, mem_univ _⟩)
  refine (card_le_card_of_injOn _ hmaps hinj).trans ?_
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left _ (G.card_exRec_le _ _)

/-! ### The used attempts -/

variable {G m R}

/-- **The attempt indices used at a location** of the level `k` model under the fault `F`: at
the outermost level the attempt used at the site of its slot (`0` off the selected slots), then
the indices used at the inner levels under the fault with the used attempts placed. -/
def usedIdx : (k : ℕ) → (C : Circ Out) → (G.SLoc R m k C → Symp (G.compile^[k] C).Q F2) →
    (G.compile^[k] C).Loc → Fin k → Fin (m + 1)
  | 0, _, _, _ => Fin.elim0
  | k + 1, C, F, z => Fin.cons (α := fun _ => Fin (m + 1))
      (if IsSelSlot G C R.sel (slotAt G k C z) then
        useAt (effT G R m k (G.compile C)) F (siteOf G C (slotAt G k C z)) else 0)
      (usedIdx k (G.compile C) (placeUsed (effT G R m k (G.compile C)) F) z)

theorem attOK_usedIdx : ∀ (k : ℕ) (C : Circ Out)
    (F : G.SLoc R m k C → Symp (G.compile^[k] C).Q F2) (z : (G.compile^[k] C).Loc),
    AttOK G R m k C z (usedIdx k C F z)
  | 0, _, _, _ => trivial
  | k + 1, C, F, z => by
    refine ⟨fun h => ?_, ?_⟩
    · simp only [usedIdx, Fin.cons_zero] at h
      split_ifs at h with h'
      · exact h'
      · exact absurd rfl h
    · simp only [usedIdx, Fin.tail_cons]
      exact attOK_usedIdx k (G.compile C) _ z

/-- **The used copy of a location**: the copy with the used attempt at every level. -/
def usedCopy {k : ℕ} {C : Circ Out} (F : G.SLoc R m k C → Symp (G.compile^[k] C).Q F2)
    (z : (G.compile^[k] C).Loc) : G.SLoc R m k C :=
  ⟨(z, usedIdx k C F z), attOK_usedIdx k C F z⟩

/-- **The effective fault is the fault of the used copy** (Gottesman, Section 14.5.2). -/
theorem effT_eq_usedCopy : ∀ (k : ℕ) (C : Circ Out)
    (F : G.SLoc R m k C → Symp (G.compile^[k] C).Q F2) (z : (G.compile^[k] C).Loc),
    effT G R m k C F z = F (usedCopy F z)
  | 0, _, _, _ => rfl
  | k + 1, C, F, z => by
    exact effT_eq_usedCopy k (G.compile C) _ z

/-- **The used copy one level down**: the attempt indices, at the `k` outer levels, used under
a fault `F` of the level `k + 1` model at the locations below a location of `X` encoded `k`
times. -/
def usedIdxK : (k : ℕ) → (C : Circ Out) →
    (G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2) →
    (G.compile^[k] C).Loc → Fin k → Fin (m + 1)
  | 0, _, _, _ => Fin.elim0
  | k + 1, C, F, L => Fin.cons (α := fun _ => Fin (m + 1))
      (if IsSelSlot G C R.sel (slotAt G k C L) then
        useAt (effT G R m (k + 1) (G.compile C)) F (siteOf G C (slotAt G k C L)) else 0)
      (usedIdxK k (G.compile C) (placeUsed (effT G R m (k + 1) (G.compile C)) F) L)

theorem attOK_usedIdxK : ∀ (k : ℕ) (C : Circ Out)
    (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2) (L : (G.compile^[k] C).Loc),
    AttOK G R m k C L (usedIdxK k C F L)
  | 0, _, _, _ => trivial
  | k + 1, C, F, L => by
    refine ⟨fun h => ?_, ?_⟩
    · simp only [usedIdxK, Fin.cons_zero] at h
      split_ifs at h with h'
      · exact h'
      · exact absurd rfl h
    · simp only [usedIdxK, Fin.tail_cons]
      exact attOK_usedIdxK k (G.compile C) _ L

/-- The used copy of a location of the level `k` model, under a fault of the level `k + 1`
model. -/
def usedCopyK {k : ℕ} {C : Circ Out}
    (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2)
    (L : (G.compile^[k] C).Loc) : G.SLoc R m k C :=
  ⟨(L, usedIdxK k C F L), attOK_usedIdxK k C F L⟩

/-- **The outer used indices depend on the location one level down only.** -/
theorem init_usedIdx : ∀ (k : ℕ) (C : Circ Out)
    (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2)
    (z : (G.compile^[k + 1] C).Loc),
    Fin.init (usedIdx (k + 1) C F z) = usedIdxK k C F (G.innerEnc k C z).1
  | 0, _, _, _ => funext fun i => Fin.elim0 i
  | k + 1, C, F, z => by
    have ih := init_usedIdx k (G.compile C) (placeUsed (effT G R m (k + 1) (G.compile C)) F) z
    have hs : slotAt G (k + 1) C z = slotAt G k C (G.innerEnc (k + 1) C z).1 :=
      (topLoc_innerEnc G k (G.compile C) z).symm
    funext i
    refine Fin.cases ?_ (fun i => ?_) i
    · simp only [Fin.init, Fin.castSucc_zero, usedIdx, usedIdxK, Fin.cons_zero, hs]
    · simp only [Fin.init, ← Fin.succ_castSucc, usedIdx, usedIdxK, Fin.cons_succ]
      exact congrFun ih i

variable (G m R)

/-- **The used copies agree below common selected sites.** -/
theorem selCompat_usedIdxK : ∀ (k : ℕ) (C : Circ Out)
    (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2) (L₁ L₂ : (G.compile^[k] C).Loc),
    SelCompat G m R k C L₁ L₂ (usedIdxK k C F L₁) (usedIdxK k C F L₂)
  | 0, _, _, _, _ => trivial
  | k + 1, C, F, L₁, L₂ => by
    refine ⟨fun h₁ h₂ hs => ?_, ?_⟩
    · simp only [usedIdxK, Fin.cons_zero, h₁, h₂, hs, ↓reduceIte]
    · simp only [usedIdxK, Fin.tail_cons]
      exact selCompat_usedIdxK k (G.compile C) _ L₁ L₂

/-- **A copy agreeing with the used copy of a location below its selected slots is the used
copy.** -/
theorem eq_usedIdxK : ∀ (k : ℕ) (C : Circ Out)
    (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2) (L₀ L : (G.compile^[k] C).Loc)
    (a : Fin k → Fin (m + 1)), AttOK G R m k C L a → SelBelow G R k C L₀ L →
    SelCompat G m R k C L₀ L (usedIdxK k C F L₀) a → a = usedIdxK k C F L
  | 0, _, _, _, _, _, _, _, _ => funext fun i => Fin.elim0 i
  | k + 1, C, F, L₀, L, a, ha, hb, hc => by
    have h₀ : a 0 = usedIdxK (k + 1) C F L 0 := by
      by_cases hs : IsSelSlot G C R.sel (slotAt G k C L)
      · obtain ⟨hs₀, hsite⟩ := hb.1 hs
        rw [← hc.1 hs₀ hs hsite]
        simp only [usedIdxK, Fin.cons_zero, hs₀, hs, hsite, ↓reduceIte]
      · simp only [usedIdxK, Fin.cons_zero, hs, ↓reduceIte]
        by_contra h
        exact hs (ha.1 h)
    have ht : Fin.tail a = Fin.tail (usedIdxK (k + 1) C F L) := by
      have h2 := hc.2
      simp only [usedIdxK, Fin.tail_cons] at h2 ⊢
      exact eq_usedIdxK k (G.compile C) _ L₀ L (Fin.tail a) ha.2 hb.2 h2
    rw [← Fin.cons_self_tail a, ← Fin.cons_self_tail (usedIdxK (k + 1) C F L), h₀, ht]

/-! ### The count -/

variable {G m R}

/-- A location of an extended rectangle lies below the selected slots of the rectangle, if the
previous locations on every qubit do. -/
theorem selBelow_of_mem_exRec {k : ℕ} {X : Circ Out}
    (hprev : ∀ (L : (G.compile^[k] X).Loc) (q : (G.compile^[k] X).Q) (L₀ : (G.compile^[k] X).Loc),
      q ∈ ((G.compile^[k] X).frag.op L).support → (G.compile^[k] X).frag.prev L q = some L₀ →
        SelBelow G R k X L₀ L)
    {L : (G.compile^[k] X).Loc} {x : G.EncLoc (G.compile^[k] X)}
    (hx : x ∈ G.exRec (G.compile^[k] X) L) : SelBelow G R k X x.1 L := by
  rcases mem_union.1 hx with hx | hx
  · obtain ⟨_, -, rfl⟩ := mem_image.1 hx
    exact selBelow_refl G R k X L
  · obtain ⟨j, -, hx⟩ := mem_biUnion.1 hx
    obtain ⟨L₀, hL₀, hx⟩ := mem_lead.1 hx
    rw [fst_of_mem_ecOn hx]
    exact hprev L _ L₀ (mem_map_of_mem _ (mem_univ j)) hL₀

variable (G m R) in
open Classical in
/-- **The locations whose used copy is bad**, for a fault `F` of the level `k + 1` model on the
fault path `Φ`. -/
def usedBad (t k : ℕ) (X : Circ Out) (Φ : Finset (G.SLoc R m (k + 1) X))
    (F : G.SLoc R m (k + 1) X → Symp (G.compile^[k + 1] X).Q F2) :
    Finset (G.compile^[k] X).Loc :=
  univ.filter fun L => usedCopyK F L ∈ G.selCopyBad m R t k X Φ

/-- **The count of a good exRec for the used attempts** (Aliferis–Gottesman–Preskill,
quant-ph/0504218v3, §7 and §9; Gottesman, Procedure 14.1 with Section 14.5.2). Let `F₁` be a
fault on the innermost encoding of `X` encoded `k` times whose faulty locations come from used
copies in the fault path `Φ` (`hF₁`). Then at every location whose used copy is not bad, the
faults of the leading error corrections, the gate fragment and the trailing error corrections
followed by a location whose used copy is not bad number at most `t`.

**Scope restriction (attempts on fresh qubits):** `hprev`, see the module docstring and
`docs/paper-gaps/agp05_postselected_preparation.tex`. -/
theorem countGood_usedBad {t k : ℕ} {X : Circ Out} {Φ : Finset (G.SLoc R m (k + 1) X)}
    (F : G.SLoc R m (k + 1) X → Symp (G.compile^[k + 1] X).Q F2)
    (hprev : ∀ (L : (G.compile^[k] X).Loc) (q : (G.compile^[k] X).Q) (L₀ : (G.compile^[k] X).Loc),
      q ∈ ((G.compile^[k] X).frag.op L).support → (G.compile^[k] X).frag.prev L q = some L₀ →
        SelBelow G R k X L₀ L)
    (F₁ : G.EncLoc (G.compile^[k] X) → Symp (G.EncQ (G.compile^[k] X)) F2)
    (hF₁ : ∀ z, F₁ (G.innerEnc k X z) ≠ 0 → usedCopy F z ∈ Φ) :
    CountGood t F₁ (G.usedBad m R t k X Φ F) := by
  classical
  intro L hL
  have hy : usedCopyK F L ∉ G.selCopyBad m R t k X Φ := by
    simpa [usedBad] using hL
  obtain ⟨B, hB⟩ := (G.compile^[k] X).frag.order_eq_pre L
  let c : (G.compile^[k] X).Loc → List (G.SLoc R m k X) := fun L' =>
    (univ.filter fun y : G.SLoc R m k X => y.val.1 = L').toList
  have hcm : ∀ L' y, y ∈ c L' → y.val.1 = L' := fun L' y h => by
    simpa [c] using h
  have hyc : usedCopyK F L ∈ c L := by simp [c, usedCopyK]
  obtain ⟨c₁, c₂, hc⟩ := List.append_of_mem hyc
  have hord : G.copyOrder m R k X =
      (((G.compile^[k] X).frag.pre L).flatMap c ++ c₁) ++ usedCopyK F L :: (c₂ ++ B.flatMap c) := by
    rw [copyOrder, hB, List.flatMap_append, List.flatMap_cons]
    change _ ++ (c L ++ _) = _
    rw [hc]
    simp only [List.append_assoc, List.cons_append]
    rfl
  have hnd := hord ▸ G.copyOrder_nodup m R k X
  have hyA : usedCopyK F L ∉ (((G.compile^[k] X).frag.pre L).flatMap c ++ c₁) := fun h =>
    (List.nodup_append.1 hnd).2.2 _ h _ List.mem_cons_self rfl
  have hcount : #(Φ ∩ (G.selCopyExRec m R k X (usedCopyK F L) \
      (_root_.FT.truncBad (G.selCopyExRec m R k X) t (c₂ ++ B.flatMap c) Φ).biUnion
        (G.selCopyExRec m R k X))) ≤ t := by
    have h := hy
    rw [selCopyBad, hord, FT.mem_truncBad_append hyA, FT.mem_truncBad_cons] at h
    push Not at h
    have := h.1 rfl
    omega
  have hlater : ∀ y' ∈ _root_.FT.truncBad (G.selCopyExRec m R k X) t (c₂ ++ B.flatMap c) Φ,
      y' ∈ G.selCopyBad m R t k X Φ ∧ y' ≠ usedCopyK F L ∧ (y'.val.1 = L ∨ y'.val.1 ∈ B) := by
    intro y' hy'
    have hm : y' ∈ c₂ ++ B.flatMap c :=
      List.mem_toFinset.1 (_root_.FT.truncBad_subset _ _ _ _ hy')
    have hA : y' ∉ (((G.compile^[k] X).frag.pre L).flatMap c ++ c₁) := fun h =>
      (List.nodup_append.1 hnd).2.2 _ h _ (List.mem_cons_of_mem _ hm) rfl
    have hne : y' ≠ usedCopyK F L := fun h =>
      (List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).1 (h ▸ hm)
    refine ⟨?_, hne, ?_⟩
    · rw [selCopyBad, hord, FT.mem_truncBad_append hA, FT.mem_truncBad_cons]
      exact Or.inr hy'
    · rcases List.mem_append.1 hm with h | h
      · exact Or.inl (hcm L y' (hc ▸ List.mem_append_right _ (List.mem_cons_of_mem _ h)))
      · obtain ⟨L'', hL'', h⟩ := List.mem_flatMap.1 h
        exact Or.inr (hcm L'' y' h ▸ hL'')
  let D := B.toFinset.filter (· ∈ G.usedBad m R t k X Φ F)
  refine count_le_of_later F₁ (Φ := univ.filter fun x => F₁ x ≠ 0)
    (fun x hx => by simpa using hx) hB (D := D)
    (fun L' h => by
      rw [mem_filter, List.mem_toFinset] at h
      exact h) ?_
  refine le_trans ?_ hcount
  refine card_le_card_of_injOn (fun x => usedCopy F (G.outerEnc k X x)) ?_ ?_
  · intro x hx
    rw [mem_coe, mem_inter, mem_filter, mem_sdiff] at hx
    obtain ⟨⟨-, hF⟩, hxE, hxD⟩ := hx
    have hxz : G.innerEnc k X (G.outerEnc k X x) = x := G.innerEnc_outerEnc k X x
    have hcomp : ∀ y' : G.SLoc R m k X,
        usedCopy F (G.outerEnc k X x) ∈ G.selCopyExRec m R k X y' ↔
          x ∈ G.exRec (G.compile^[k] X) y'.val.1 ∧
            SelCompat G m R k X x.1 y'.val.1 (usedIdxK k X F x.1) y'.val.2 := by
      intro y'
      rw [selCopyExRec, mem_filter]
      change (_ ∧ G.innerEnc k X (G.outerEnc k X x) ∈ _ ∧
        SelCompat G m R k X (G.innerEnc k X (G.outerEnc k X x)).1 y'.val.1
          (Fin.init (usedIdx (k + 1) X F (G.outerEnc k X x))) y'.val.2) ↔ _
      rw [init_usedIdx, hxz]
      exact ⟨fun h => h.2, fun h => ⟨mem_univ _, h⟩⟩
    refine mem_coe.2 (mem_inter.2 ⟨hF₁ _ (by rw [hxz]; exact hF), mem_sdiff.2
      ⟨(hcomp _).2 ⟨hxE, selCompat_usedIdxK G m R k X F x.1 L⟩, fun hm => ?_⟩⟩)
    obtain ⟨y', hy', hxy'⟩ := mem_biUnion.1 hm
    obtain ⟨hbad', hne', hL'⟩ := hlater y' hy'
    obtain ⟨hxE', hc'⟩ := (hcomp y').1 hxy'
    have heq := eq_usedIdxK G m R k X F x.1 y'.val.1 y'.val.2 y'.property
      (selBelow_of_mem_exRec hprev hxE') hc'
    have hy'eq : y' = usedCopyK F y'.val.1 := Subtype.ext (Prod.ext rfl heq)
    rcases hL' with h | h
    · exact hne' (by rw [hy'eq, h])
    · refine hxD (mem_biUnion.2 ⟨y'.val.1, mem_filter.2 ⟨List.mem_toFinset.2 h, ?_⟩, hxE'⟩)
      refine mem_filter.2 ⟨mem_univ _, ?_⟩
      rw [← hy'eq]
      exact hbad'
  · intro x _ x' _ h
    have h1 : G.outerEnc k X x = G.outerEnc k X x' := congrArg (fun w => w.val.1) h
    rw [← G.innerEnc_outerEnc k X x, ← G.innerEnc_outerEnc k X x', h1]

/-! ### The level reduction from the simulation -/

section Reduction

variable (G m R) [Fintype Out] [DecidableEq Out] (t k : ℕ) (X : Circ Out)

/-- **The simulation of the bad copies**: every realization of the level `k + 1` model confined
to `Φ` has the outcome distribution of a realization of the level `k` model confined to the bad
copies of `Φ` (the field `sim` of a level reduction). -/
def SimSelBad : Prop :=
  ∀ {Φ : Finset (G.SLoc R m (k + 1) X)} (r : (selLevel G R m (k + 1) X).Real Φ),
    ∃ r' : (selLevel G R m k X).Real (G.selCopyBad m R t k X Φ),
      (selLevel G R m k X).out r' = (selLevel G R m (k + 1) X).out r

/-- **The step from level `k + 1` to level `k`** (Gottesman, Theorem 14.6 and eq. (14.54)):
from the simulation of the bad copies, noise of rate `q` on the level `k + 1` model is simulated
by noise of rate `C((m + 1) ^ (k + 1) A, t + 1) q ^ (t + 1)` on the level `k` model.

**Scope restriction (simulation of the bad copies as a hypothesis):** see
`docs/paper-gaps/agp05_postselected_preparation.tex`. -/
theorem levelReduces_selLevel_succ_of_simSel (I : Type*) [Fintype I]
    (hsim : G.SimSelBad m R t k X) {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (selLevel G R m (k + 1) X) (selLevel G R m k X) q
      ((((m + 1) ^ (k + 1) * G.exRecBound).choose (t + 1) : ℕ) * q ^ (t + 1)) :=
  ({ bad := G.selCopyBad m R t k X
     malignant := fun y => (G.selCopyExRec m R k X y).powersetCard (t + 1)
     sim := hsim
     exists_disjoint_witness := G.exists_disjoint_witness_selCopyBad m R t k X } :
    LevelReduction (selLevel G R m (k + 1) X) (selLevel G R m k X)).levelReduces_choose
      (G.selCopyExRec m R k X) (fun _ => subset_rfl) (G.card_selCopyExRec_le m R k X) hq

end Reduction

end Gadgets

end FTQCLean.Tower
