/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.FrameBad
import FTQCLean.FT.Tower.Post.SelLevel

/-!
# The bad copies of the level `k` model

The step from level `k + 1` to level `k` of the model with repeat-until-success ancillas at
every level (`Gadgets.selLevel`) simulates the innermost level of encoding. A location of the
level `k` model is a copy `(L, a)` of a location `L` of `C` encoded `k` times, with an attempt
index `a j` at every level `j < k`. Its *extended rectangle of copies* (`Gadgets.copyExRec`) is
the set of locations `(x, b)` of the level `k + 1` model whose location `x` lies in the extended
rectangle of `L` in the innermost encoding, and whose outer indices agree with `a` at every level
where the location `L_x` of `x` above and `L` lie below the same site (`Gadgets.Compat`): those
are the copies of the extended rectangle that can be combined with the copy `(L, a)` in one
realization of the attempts.

The bad copies of a fault path `Φ` (`Gadgets.selBad`) are the bad truncated extended rectangles
of copies, the copies taken in the time order of their locations (`Gadgets.copyOrder`). They are
a function of the fault path alone, and they have pairwise disjoint witnesses of `t + 1` faults
of `Φ` in their extended rectangles of copies (`Gadgets.exists_disjoint_witness_selBad`). An
extended rectangle of copies has at most `(m + 1) ^ (k + 1) A` locations, `A` the bound on the
extended rectangles (`Gadgets.card_copyExRec_le`).

Source: Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9 (the extended rectangle of a
selected site contains all of its attempts); Gottesman, *Surviving as a Quantum Computer in a
Classical World*, Section 14.5.2 and Procedure 14.1; Trivedi, NAT3045 (2026), Part 3, §1.3
(truncated extended rectangles).

## Main definitions

* `FTQCLean.Tower.Gadgets.innerEnc`: a location of `C` encoded `k + 1` times as a location of the
  encoding of `C` encoded `k` times.
* `FTQCLean.Tower.Gadgets.Compat`: agreement of attempt indices below common sites.
* `FTQCLean.Tower.Gadgets.copyExRec`, `FTQCLean.Tower.Gadgets.copyOrder`,
  `FTQCLean.Tower.Gadgets.selBad`.

## Main statements

* `FTQCLean.Tower.Gadgets.exists_disjoint_witness_selBad`: disjoint witnesses of the bad copies.
* `FTQCLean.Tower.Gadgets.card_copyExRec_le`: the size of an extended rectangle of copies.
-/

open Finset

noncomputable section

namespace FTQCLean.Tower

namespace Gadgets

variable (G : Gadgets) {Out : Type}

/-- **A location of `X` encoded `k + 1` times as a location of the encoding of `X` encoded `k`
times**: the two circuits `G.compile^[k] (G.compile X)` and `G.compile (G.compile^[k] X)` are
equal, and the location is read through this equality. -/
def innerEnc : (k : ℕ) → (X : Circ Out) → (G.compile^[k + 1] X).Loc →
    G.EncLoc (G.compile^[k] X)
  | 0, _, z => z
  | k + 1, X, z => innerEnc k (G.compile X) z

theorem innerEnc_injective : ∀ (k : ℕ) (X : Circ Out), Function.Injective (G.innerEnc k X)
  | 0, _ => fun _ _ h => h
  | k + 1, X => innerEnc_injective k (G.compile X)

variable (m : ℕ)

/-- **Agreement of attempt indices below common sites**: the indices `a₁` of a location `z₁` and
`a₂` of a location `z₂` of `X` encoded `k` times agree at every level `j < k` at which the
ancestors of `z₁` and `z₂` lie in the same site (Gottesman, Section 14.5.2: one attempt is used
per site). -/
def Compat : (k : ℕ) → (X : Circ Out) → (G.compile^[k] X).Loc → (G.compile^[k] X).Loc →
    (Fin k → Fin (m + 1)) → (Fin k → Fin (m + 1)) → Prop
  | 0, _, _, _, _, _ => True
  | k + 1, X, z₁, z₂, a₁, a₂ =>
    (siteOf G X (slotAt G k X z₁) = siteOf G X (slotAt G k X z₂) → a₁ 0 = a₂ 0) ∧
      Compat k (G.compile X) z₁ z₂ (Fin.tail a₁) (Fin.tail a₂)

open Classical in
/-- Agreement of attempt indices is decidable. -/
instance decCompat (k : ℕ) (X : Circ Out) (z₁ z₂ : (G.compile^[k] X).Loc)
    (a₁ a₂ : Fin k → Fin (m + 1)) : Decidable (Compat G m k X z₁ z₂ a₁ a₂) :=
  Classical.dec _

variable (R : G.SelRules)

open Classical in
/-- **The extended rectangle of copies** of a copy `(L, a)` of the level `k` model: the
locations of the level `k + 1` model in the extended rectangle of `L` in the innermost encoding,
with outer indices that agree with `a` below common sites (Aliferis–Gottesman–Preskill, §7 and
§9). -/
def copyExRec (k : ℕ) (X : Circ Out) (y : G.SLoc R m k X) : Finset (G.SLoc R m (k + 1) X) :=
  univ.filter fun w => G.innerEnc k X w.1.1 ∈ G.exRec (G.compile^[k] X) y.1.1 ∧
    Compat G m k X (G.innerEnc k X w.1.1).1 y.1.1 (Fin.init w.1.2) y.1.2

open Classical in
/-- **The copies in time order**: the copies of the locations of `X` encoded `k` times, in the
time order of their locations. -/
def copyOrder (k : ℕ) (X : Circ Out) : List (G.SLoc R m k X) :=
  (G.compile^[k] X).frag.order.flatMap fun L =>
    (univ.filter fun y : G.SLoc R m k X => y.1.1 = L).toList

theorem copyOrder_nodup (k : ℕ) (X : Circ Out) : (G.copyOrder m R k X).Nodup := by
  classical
  refine List.nodup_flatMap.2 ⟨fun _ _ => nodup_toList _, ?_⟩
  refine (G.compile^[k] X).frag.nodup.imp fun {L L'} hne => ?_
  refine List.disjoint_left.2 fun y hy hy' => hne ?_
  rw [mem_toList, mem_filter] at hy hy'
  exact hy.2.symm.trans hy'.2

/-- **The bad copies** of a fault path `Φ` of the level `k + 1` model: the copies whose
truncated extended rectangle of copies holds at least `t + 1` faults of `Φ`, truncated by the
later bad copies (Trivedi, NAT3045 (2026), Part 3, §1.3). They depend on the fault path only. -/
def selBad (t k : ℕ) (X : Circ Out) (Φ : Finset (G.SLoc R m (k + 1) X)) :
    Finset (G.SLoc R m k X) :=
  _root_.FT.truncBad (G.copyExRec m R k X) t (G.copyOrder m R k X) Φ

/-- Without faults no copy is bad. -/
theorem selBad_empty (t k : ℕ) (X : Circ Out) : G.selBad m R t k X ∅ = ∅ :=
  _root_.FT.truncBad_empty _ _ _

/-- **The bad copies have pairwise disjoint witnesses**: sets of `t + 1` faults of the fault
path, each inside the extended rectangle of copies of its copy. -/
theorem exists_disjoint_witness_selBad (t k : ℕ) (X : Circ Out)
    (Φ : Finset (G.SLoc R m (k + 1) X)) :
    ∃ g : G.SLoc R m k X → Finset (G.SLoc R m (k + 1) X),
      (∀ y ∈ G.selBad m R t k X Φ, g y ∈ (G.copyExRec m R k X y).powersetCard (t + 1) ∧
        g y ⊆ Φ) ∧
      ∀ y ∈ G.selBad m R t k X Φ, ∀ y' ∈ G.selBad m R t k X Φ, y ≠ y' →
        Disjoint (g y) (g y') :=
  _root_.FT.exists_disjoint_witness_truncBad _ t _ (G.copyOrder_nodup m R k X) Φ

/-- **The size of an extended rectangle of copies**: at most `(m + 1) ^ (k + 1)` copies of each
location of the extended rectangle. -/
theorem card_copyExRec_le (k : ℕ) (X : Circ Out) (y : G.SLoc R m k X) :
    #(G.copyExRec m R k X y) ≤ (m + 1) ^ (k + 1) * G.exRecBound := by
  classical
  have hinj : Set.InjOn (fun w : G.SLoc R m (k + 1) X => (G.innerEnc k X w.1.1, w.1.2))
      (G.copyExRec m R k X y) := by
    intro w _ w' _ h
    simp only [Prod.mk.injEq] at h
    exact Subtype.ext (Prod.ext (G.innerEnc_injective k X h.1) h.2)
  have hmaps : Set.MapsTo (fun w : G.SLoc R m (k + 1) X => (G.innerEnc k X w.1.1, w.1.2))
      (G.copyExRec m R k X y) ((G.exRec (G.compile^[k] X) y.1.1 ×ˢ
        (univ : Finset (Fin (k + 1) → Fin (m + 1))) : Finset _) : Set _) := by
    intro w hw
    rw [mem_coe, copyExRec, mem_filter] at hw
    exact mem_coe.2 (mem_product.2 ⟨hw.2.1, mem_univ _⟩)
  refine (card_le_card_of_injOn _ hmaps hinj).trans ?_
  rw [card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, mul_comm]
  exact Nat.mul_le_mul_left _ (G.card_exRec_le _ _)

end Gadgets

end FTQCLean.Tower
