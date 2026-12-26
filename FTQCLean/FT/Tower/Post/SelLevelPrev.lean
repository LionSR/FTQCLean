/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelCount
import FTQCLean.FT.Tower.Post.AttemptBlockEC

/-!
# Attempts act on fresh qubits at every level

The count of a good exRec for the used attempts (`Gadgets.countGood_usedBad`) assumes that a
location preceding a location `L` on a qubit of `L` lies below a selected slot of the same site
at every level at which `L` does (`Gadgets.SelBelow`). This file derives that property from the
blocks of the attempts (Gottesman, Section 13.1 and Section 14.5.2: an ancilla is prepared on
fresh qubits). The attempt of a preparation of `X` is a block of `G.compile X` on fresh qubits
(`Gadgets.prepBlock`), and so is the attempt of the verified ancillas of an error correction
(`Gadgets.ecBlock`, under the scope restriction that the selected locations of error correction
act on ancillas only and come first); a block encoded `n` more times is a block whose locations
are those below its locations (`Gadgets.Block.iter`, `Gadgets.Block.exists_iter_loc_iff`). A
location of a block on fresh qubits is preceded on its qubits only by locations of the block
(`Frag.Block.exists_loc_of_prev`).

**Scope restriction (ancilla-only verified preparation):** the hypotheses `hanc` and `hfirst`
on the selected locations of error correction, as in `Gadgets.siteAcc_ec_iff`; documented in
`docs/paper-gaps/agp05_postselected_preparation.tex`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1 and
Section 14.5.2; Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7.

## Main statements

* `FTQCLean.Tower.Frag.Block.exists_loc_of_prev`: the previous location on a qubit of a location
  of a block lies in the block.
* `FTQCLean.Tower.Gadgets.Block.exists_iter_loc_iff`: the locations of a block encoded `n` times.
* `FTQCLean.Tower.Gadgets.selBelow_of_prev`: the previous locations lie below the same selected
  slots, at every level.
* `FTQCLean.Tower.Gadgets.countGood_usedBad_of_wellFormed`: the count of a good exRec for the
  used attempts, without the hypothesis on the previous locations.
-/

open Finset

namespace FTQCLean.Tower

namespace Frag

variable {Q QB : Type} [DecidableEq Q] [Fintype QB] {P : Frag Q} {B : Frag QB}

/-- **A block on fresh qubits is preceded only by itself**: the previous location, on a qubit of
a location of the block, lies in the block. -/
theorem Block.exists_loc_of_prev (H : P.Block B) {L L₀ : P.Loc} {q : Q} (hL : ∃ b, H.loc b = L)
    (hq : q ∈ (P.op L).support) (hp : P.prev L q = some L₀) : ∃ b, H.loc b = L₀ := by
  classical
  by_contra hn
  push Not at hn
  obtain ⟨hpre, hq₀⟩ := P.prev_eq_some hp
  have hd := P.pairwise_of_mem_pre H.fresh hpre hn hL
  obtain ⟨b, rfl⟩ := hL
  rw [H.op_loc, Op.support_map] at hq
  obtain ⟨q', -, rfl⟩ := mem_map.1 hq
  exact disjoint_left.1 hd hq₀ (mem_map_of_mem _ (mem_univ q'))

end Frag

namespace Gadgets

variable (G : Gadgets)

/-- **The locations of a block encoded `n` times** are the locations whose ancestor lies in the
block. -/
theorem Block.exists_iter_loc_iff {Out Out' : Type} : ∀ (n : ℕ) {X : Circ Out} {Y : Circ Out'}
    (H : X.frag.Block Y.frag) (z : (G.compile^[n] X).Loc),
    (∃ w, (Block.iter G n H).loc w = z) ↔ ∃ y, H.loc y = topLoc G n X z
  | 0, _, _, _, _ => Iff.rfl
  | n + 1, X, _, H, z =>
    (exists_iter_loc_iff n (Block.compile G H) z).trans
      (Block.mem_range_encLoc G H (topLoc G n (G.compile X) z))

variable {Out : Type} (R : G.SelRules)

/-- **The previous locations lie below the same selected slots** (Gottesman, Section 13.1 and
Section 14.5.2: attempts act on fresh qubits): in a well-formed circuit encoded `k` times, the
previous location `L₀` on a qubit of a location `L` lies, at every level at which `L` lies below a
selected slot, below a selected slot of the same site.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`; see the module
docstring. -/
theorem selBelow_of_prev (hG : G.IsWellFormed)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e) :
    ∀ (k : ℕ) (X : Circ Out), X.frag.WellFormed →
      ∀ (L : (G.compile^[k] X).Loc) (q : (G.compile^[k] X).Q) (L₀ : (G.compile^[k] X).Loc),
        q ∈ ((G.compile^[k] X).frag.op L).support → (G.compile^[k] X).frag.prev L q = some L₀ →
          SelBelow G R k X L₀ L
  | 0, _, _, _, _, _, _, _ => trivial
  | k + 1, X, hX, L, q, L₀, hq, hp => by
    refine ⟨fun hs => ?_, selBelow_of_prev hG hanc hfirst k (G.compile X)
      (hG.wellFormed_compile hX) L q L₀ hq hp⟩
    rcases hx : slotAt G k X L with ⟨M, g | ⟨j, e⟩⟩
    · rw [hx] at hs
      have hM : (X.frag.op M).kind.IsPrep := hs
      let H := Block.iter G k (G.prepBlock hX M hM)
      have hin : ∃ w, H.loc w = L :=
        (Block.exists_iter_loc_iff G k (G.prepBlock hX M hM) L).2 ⟨g, hx.symm⟩
      obtain ⟨g₀, hg₀⟩ :=
        (Block.exists_iter_loc_iff G k (G.prepBlock hX M hM) L₀).1
          (H.exists_loc_of_prev hin hq hp)
      change (⟨M, .inl g₀⟩ : G.EncLoc X) = slotAt G k X L₀ at hg₀
      rw [← hg₀]
      exact ⟨hM, rfl⟩
    · rw [hx] at hs
      have he : R.sel e := hs
      let H := G.ecBlockIter R.sel hanc hfirst M j k
      have hin : ∃ w, H.loc w = L :=
        (Block.exists_iter_loc_iff G k (Y := (G.selAnc R.sel hanc).circ)
          (G.ecBlock R.sel hanc hfirst M j) L).2
          ⟨⟨e, he⟩, hx.symm⟩
      obtain ⟨e₀, he₀⟩ :=
        (Block.exists_iter_loc_iff G k (Y := (G.selAnc R.sel hanc).circ)
          (G.ecBlock R.sel hanc hfirst M j) L₀).1
          (H.exists_loc_of_prev hin hq hp)
      change (⟨M, .inr (j, e₀.val)⟩ : G.EncLoc X) = slotAt G k X L₀ at he₀
      rw [← he₀]
      exact ⟨e₀.property, rfl⟩

/-- **The count of a good exRec for the used attempts, unconditionally** (Aliferis–Gottesman–
Preskill, quant-ph/0504218v3, §7 and §9; Gottesman, Procedure 14.1 with Section 14.5.2):
`Gadgets.countGood_usedBad` with the property of the previous locations from the blocks of the
attempts.

**Scope restriction (ancilla-only verified preparation):** `hanc`, `hfirst`; see the module
docstring. -/
theorem countGood_usedBad_of_wellFormed (hG : G.IsWellFormed)
    (hanc : ∀ e, R.sel e → ∀ j, ((G.ec.op e).qubit j).isRight)
    (hfirst : G.ec.order.Pairwise fun e e' => R.sel e' → R.sel e) {m t k : ℕ} {X : Circ Out}
    (hX : X.frag.WellFormed) {Φ : Finset (G.SLoc R m (k + 1) X)}
    (F : G.SLoc R m (k + 1) X → Symp (G.compile^[k + 1] X).Q F2)
    (F₁ : G.EncLoc (G.compile^[k] X) → Symp (G.EncQ (G.compile^[k] X)) F2)
    (hF₁ : ∀ z, F₁ (G.innerEnc k X z) ≠ 0 → usedCopy F z ∈ Φ) :
    CountGood t F₁ (G.usedBad m R t k X Φ F) :=
  countGood_usedBad F (G.selBelow_of_prev R hG hanc hfirst k X hX) F₁ hF₁

end Gadgets

end FTQCLean.Tower
