/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Post.SelLevelPrev

/-!
# The innermost level of the level `k + 1` model

The effective fault of the level `k + 1` model over `X` (`Gadgets.effT`) is computed from the
outermost level inwards: the used attempt is placed at every site of `X`, then at every site of
`G.compile X`, and so on. After the `k` outer levels, what remains is a fault of the level `1`
model over `X` encoded `k` times (`Gadgets.placeK`), whose effective fault gives the outcome
distribution of the level `k + 1` model (`Gadgets.out_effT_placeK`). This places the innermost
level of encoding in `G.compile (G.compile^[k] X)`, the encoding of a circuit, where the
one-level frame simulation applies, although `G.compile^[k + 1] X` and that circuit are equal
only propositionally.

The fault of the level `1` model at a location `w` (a location of the innermost encoding and an
innermost attempt index) is the fault of the level `k + 1` model at the copy with the used
attempts at the `k` outer levels and the index of `w` innermost (`Gadgets.liftK`,
`Gadgets.placeK_ne_zero_iff`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 14.5.2;
Aliferis–Gottesman–Preskill, quant-ph/0504218v3, §7 and §9.

## Main definitions

* `FTQCLean.Tower.Gadgets.placeK`: the fault of the level `1` model after the outer levels.
* `FTQCLean.Tower.Gadgets.liftK`: the copy of the level `k + 1` model of a location of the level
  `1` model.

## Main statements

* `FTQCLean.Tower.Gadgets.out_effT_placeK`: the outcome distribution through the innermost level.
* `FTQCLean.Tower.Gadgets.placeK_ne_zero_iff`: the fault at a location of the level `1` model.
* `FTQCLean.Tower.Gadgets.exists_selLevelOne_real_of_succ`: a realization of the level `1` model
  with the outcome distribution of a realization of the level `k + 1` model.
-/

open Finset

noncomputable section

namespace FTQCLean.Tower

namespace Gadgets

variable {G : Gadgets} {Out : Type} {R : G.SelRules} {m : ℕ}

variable (G) in
/-- The ancestor of a location read one level up. -/
theorem topLoc_outerEnc (k : ℕ) (X : Circ Out) (x : G.EncLoc (G.compile^[k] X)) :
    topLoc G (k + 1) X (G.outerEnc k X x) = topLoc G k X x.1 := by
  rw [← topLoc_innerEnc, innerEnc_outerEnc]

variable (G R m) in
/-- **The fault of the level `1` model after the outer levels**: the used attempts placed at
the sites of the `k` outer levels, from the outermost one inwards. -/
def placeK : (k : ℕ) → (C : Circ Out) →
    (G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2) →
    G.SLoc R m 1 (G.compile^[k] C) → Symp (G.compile^[1] (G.compile^[k] C)).Q F2
  | 0, _, F => F
  | k + 1, C, F => placeK k (G.compile C) (placeUsed (effT G R m (k + 1) (G.compile C)) F)

/-- **The outcome distribution through the innermost level**: the effective fault of the level
`k + 1` model is the effective fault of the level `1` model under the placed fault. -/
theorem out_effT_placeK [DecidableEq Out] : ∀ (k : ℕ) (C : Circ Out)
    (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2),
    (G.compile^[k + 1] C).out (effT G R m (k + 1) C F) =
      (G.compile^[1] (G.compile^[k] C)).out
        (effT G R m 1 (G.compile^[k] C) (placeK G R m k C F))
  | 0, _, _ => rfl
  | k + 1, C, _ => out_effT_placeK k (G.compile C) _

variable (G R m) in
/-- Admissible indices of a location one level up: the outer indices of the location below, and
an innermost index that is `0` unless the location is a selected slot. -/
theorem attOK_snoc : ∀ (k : ℕ) (C : Circ Out) (x : G.EncLoc (G.compile^[k] C))
    (a : Fin k → Fin (m + 1)) (b : Fin (m + 1)), AttOK G R m k C x.1 a →
    (b ≠ 0 → IsSelSlot G (G.compile^[k] C) R.sel x) →
    AttOK G R m (k + 1) C (G.outerEnc k C x) (Fin.snoc a b)
  | 0, _, _, a, b, _, hb => by
    refine ⟨fun h => hb ?_, trivial⟩
    have hs : (Fin.snoc a b : Fin 1 → Fin (m + 1)) 0 = b := rfl
    rwa [hs] at h
  | k + 1, C, x, a, b, ha, hb => by
    rw [← Fin.cons_self_tail a, ← Fin.cons_snoc_eq_snoc_cons]
    refine ⟨fun h => ?_, ?_⟩
    · rw [Fin.cons_zero] at h
      have ht := topLoc_outerEnc G k (G.compile C) x
      change IsSelSlot G C R.sel (topLoc G (k + 1) (G.compile C) (G.outerEnc k (G.compile C) x))
      rw [ht]
      exact ha.1 h
    · rw [Fin.tail_cons]
      exact attOK_snoc k (G.compile C) x (Fin.tail a) b ha.2 hb

/-- **The copy of a location of the level `1` model**: the location of the level `k + 1` model
with the used attempts at the `k` outer levels and the index of the location innermost. -/
def liftK (k : ℕ) (C : Circ Out) (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2)
    (w : G.SLoc R m 1 (G.compile^[k] C)) : G.SLoc R m (k + 1) C :=
  ⟨(G.outerEnc k C w.val.1, Fin.snoc (usedIdxK k C F w.val.1.1) (w.val.2 0)),
    attOK_snoc G R m k C w.val.1 _ _ (attOK_usedIdxK k C F w.val.1.1) w.property.1⟩

/-- **The fault of the level `1` model** at a location is the fault of the level `k + 1` model at
its copy. -/
theorem placeK_ne_zero_iff : ∀ (k : ℕ) (C : Circ Out)
    (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2)
    (w : G.SLoc R m 1 (G.compile^[k] C)),
    placeK G R m k C F w ≠ 0 ↔ F (liftK k C F w) ≠ 0
  | 0, _, F, w => by
    have hw : liftK 0 _ F w = w := by
      refine Subtype.ext (Prod.ext rfl (funext fun i => ?_))
      rw [Fin.fin_one_eq_zero i]
      rfl
    rw [hw]
    rfl
  | k + 1, C, F, w => by
    refine (placeK_ne_zero_iff k (G.compile C) _ w).trans ?_
    have hw : liftLoc (liftK k (G.compile C) (placeUsed (effT G R m (k + 1) (G.compile C)) F) w)
        (if IsSelSlot G C R.sel (slotOf (liftK k (G.compile C)
          (placeUsed (effT G R m (k + 1) (G.compile C)) F) w)) then
          useAt (effT G R m (k + 1) (G.compile C)) F (siteOf G C (slotOf (liftK k (G.compile C)
            (placeUsed (effT G R m (k + 1) (G.compile C)) F) w))) else 0)
        (fun h => by split_ifs at h with h' <;> [exact h'; exact absurd rfl h]) =
        liftK (k + 1) C F w := by
      have hs : slotOf (liftK k (G.compile C) (placeUsed (effT G R m (k + 1) (G.compile C)) F) w)
          = slotAt G k C w.val.1.1 := topLoc_outerEnc G k (G.compile C) w.val.1
      refine Subtype.ext (Prod.ext rfl ?_)
      change Fin.cons (α := fun _ => Fin (m + 1)) _ (Fin.snoc _ _) = Fin.snoc _ _
      rw [hs, Fin.cons_snoc_eq_snoc_cons]
      rfl
    change F (liftLoc _ _ _) ≠ 0 ↔ _
    rw [hw]

/-- The placed fault acts on the qubits of its locations. -/
theorem support_placeK : ∀ (k : ℕ) (C : Circ Out)
    (F : G.SLoc R m (k + 1) C → Symp (G.compile^[k + 1] C).Q F2),
    (∀ y, Symp.support (F y) ⊆ ((G.compile^[k + 1] C).frag.op y.val.1).support) →
    ∀ w, Symp.support (placeK G R m k C F w) ⊆
      ((G.compile^[1] (G.compile^[k] C)).frag.op w.val.1).support
  | 0, _, _, hF, w => hF w
  | k + 1, C, F, hF, w => support_placeK k (G.compile C) _ (fun y => by
      unfold placeUsed
      exact hF _) w

variable [Fintype Out] [DecidableEq Out]

/-- **A realization of the level `1` model over `X` encoded `k` times** with the outcome
distribution of a realization of the level `k + 1` model over `X`: its fault is the placed
fault, on its own support. -/
theorem exists_selLevelOne_real_of_succ {k : ℕ} {C : Circ Out} {Φ : Finset (G.SLoc R m (k + 1) C)}
    (r : (selLevel G R m (k + 1) C).Real Φ) :
    ∃ r₁ : (selLevel G R m 1 (G.compile^[k] C)).Real
        (univ.filter fun w => placeK G R m k C r.val w ≠ 0),
      r₁.val = placeK G R m k C r.val ∧
        (selLevel G R m 1 (G.compile^[k] C)).out r₁ = (selLevel G R m (k + 1) C).out r :=
  ⟨⟨placeK G R m k C r.val, fun w hw => by
    by_contra h
    exact hw (mem_filter.2 ⟨mem_univ _, h⟩), support_placeK k C r.val r.property.2⟩, rfl,
    (out_effT_placeK k C r.val).symm⟩

end Gadgets

end FTQCLean.Tower
