/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Gadgets.SingleFault

/-!
# Tracking rules that read records through syndromes

The classical rules of a gadget (the tracked frame after a gate or after error correction, and
the readout of a measurement) usually have one form: the frame tracked into the fragment is
propagated through the fault-free fragment, and the record, read as the record of the tracked
frame plus the physical error, enters through an additive part (for instance the parity of an
outcome string) and a correction that depends on the record only through its syndromes (the
detector values and the decoded classes), vanishing at the trivial syndrome. Such a rule is a
`SynRule`.

For rules of this form `Gadgets.IsTracked R Rec` holds (`Gadgets.isTracked_of_synRule`) for every
pair of sets of records on which the syndromes vanish: covariance under the input frame is the
frame calculus, and additivity at a record with trivial syndromes holds because the correction
only sees the syndrome of the other summand. The largest such sets are the records with trivial
syndromes (`Gadgets.synRecords`, `Gadgets.synRecordsEC`).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 10.2 (the
frame of the ideal decoder, Definition 10.8); Aliferis–Gottesman–Preskill, quant-ph/0504218, §3.

## Main definitions

* `FTQCLean.Tower.SynRule`: a rule `r ↦ lin r + corr (syn r)` with `corr 0 = 0`.
* `FTQCLean.Tower.Gadgets.synRecords`, `FTQCLean.Tower.Gadgets.synRecordsEC`: the records with
  trivial syndromes.

## Main statements

* `FTQCLean.Tower.SynRule.eval_add`: a rule is additive at a record with trivial syndrome.
* `FTQCLean.Tower.Gadgets.isTracked_of_synRule`: rules read through syndromes track Pauli frames.
-/

open Finset PauliFrame

namespace FTQCLean.Tower

/-! ### Rules read through syndromes -/

/-- **A rule read through a syndrome**: a record `r` gives `lin r + corr (syn r)`, for an
additive part `lin`, an additive syndrome map `syn` and a correction `corr` of the syndrome that
vanishes at the trivial syndrome. -/
structure SynRule (M S N : Type*) [AddCommGroup M] [AddCommGroup S] [AddCommGroup N] where
  /-- The additive part of the rule. -/
  lin : M →+ N
  /-- The syndrome of a record. -/
  syn : M →+ S
  /-- The correction computed from the syndrome. -/
  corr : S → N
  corr_zero : corr 0 = 0

namespace SynRule

variable {M S N : Type*} [AddCommGroup M] [AddCommGroup S] [AddCommGroup N] (ρ : SynRule M S N)

/-- The value of the rule on a record. -/
def eval (m : M) : N := ρ.lin m + ρ.corr (ρ.syn m)

@[simp] theorem eval_zero : ρ.eval 0 = 0 := by
  rw [eval, map_zero, map_zero, ρ.corr_zero, add_zero]

/-- At a record with trivial syndrome a rule is its linear part. -/
theorem eval_of_syn_eq_zero {m : M} (h : ρ.syn m = 0) : ρ.eval m = ρ.lin m := by
  rw [eval, h, ρ.corr_zero, add_zero]

/-- **A rule read through a syndrome is additive at a record with trivial syndrome.** -/
theorem eval_add {s₀ : M} (h : ρ.syn s₀ = 0) (δ : M) : ρ.eval (s₀ + δ) = ρ.eval s₀ + ρ.eval δ := by
  simp only [eval, map_add, h, zero_add, ρ.corr_zero, add_zero]
  abel

variable {M' : Type*} [AddCommGroup M']

/-- The rule read after the additive map `f` of records. -/
def comp (f : M' →+ M) : SynRule M' S N where
  lin := ρ.lin.comp f
  syn := ρ.syn.comp f
  corr := ρ.corr
  corr_zero := ρ.corr_zero

@[simp] theorem eval_comp (f : M' →+ M) (m : M') : (ρ.comp f).eval m = ρ.eval (f m) := rfl

/-- The rule with its syndrome in the first factor of `S × S'`. -/
def inl (S' : Type*) [AddCommGroup S'] : SynRule M (S × S') N where
  lin := ρ.lin
  syn := (AddMonoidHom.inl S S').comp ρ.syn
  corr u := ρ.corr u.1
  corr_zero := ρ.corr_zero

@[simp] theorem eval_inl (S' : Type*) [AddCommGroup S'] (m : M) : (ρ.inl S').eval m = ρ.eval m :=
  rfl

/-- The rule with its syndrome in the second factor of `S' × S`. -/
def inr (S' : Type*) [AddCommGroup S'] : SynRule M (S' × S) N where
  lin := ρ.lin
  syn := (AddMonoidHom.inr S' S).comp ρ.syn
  corr u := ρ.corr u.2
  corr_zero := ρ.corr_zero

@[simp] theorem eval_inr (S' : Type*) [AddCommGroup S'] (m : M) : (ρ.inr S').eval m = ρ.eval m :=
  rfl

/-- The rule that reads nothing. -/
instance : Zero (SynRule M S N) := ⟨⟨0, 0, 0, rfl⟩⟩

@[simp] theorem eval_zero_rule (m : M) : (0 : SynRule M S N).eval m = 0 := by
  change (0 : M →+ N) m + (0 : S → N) ((0 : M →+ S) m) = 0
  simp

end SynRule

/-! ### Tracking -/

namespace Gadgets

variable (G : Gadgets) {S S' : Kind → Type} [∀ k, AddCommGroup (S k)] [∀ k, AddCommGroup (S' k)]
  {SE : Type} [AddCommGroup SE]

/-- The records of the gate fragment of `k` with trivial syndromes: those of the gate rule, and
those of the readout for a measurement. -/
def synRecords (ρ : ∀ k, SynRule ((G.gate k).Loc → F2) (S k) (Symp (Fin k.arity × G.B) F2))
    (ρm : ∀ k, SynRule ((G.gate k).Loc → F2) (S' k) F2) (k : Kind) : Set ((G.gate k).Loc → F2) :=
  {s | (ρ k).syn s = 0 ∧ (k.IsMeas → (ρm k).syn s = 0)}

/-- The records of error correction with trivial syndromes. -/
def synRecordsEC (ρe : SynRule (G.ec.Loc → F2) SE (Symp G.B F2)) : Set (G.ec.Loc → F2) :=
  {s | ρe.syn s = 0}

/-- **Rules read through syndromes track Pauli frames.** If the gate rules, the readout of the
measurements and the error-correction rule propagate the input frame through the fault-free
fragment and read the record, corrected by the flip of the input frame, through the rules
`ρ k`, `ρm k` and `ρe`, then they track Pauli frames at every pair of sets of records with
trivial syndromes. -/
theorem isTracked_of_synRule
    (ρ : ∀ k, SynRule ((G.gate k).Loc → F2) (S k) (Symp (Fin k.arity × G.B) F2))
    (ρm : ∀ k, SynRule ((G.gate k).Loc → F2) (S' k) F2)
    (ρe : SynRule (G.ec.Loc → F2) SE (Symp G.B F2))
    (htrack : ∀ k f r, G.track k f r = restrictInl ((G.gate k).outFrame (extendInl f) 0) +
      (ρ k).eval (r + (G.gate k).flipIn (extendInl f) 0))
    (hec : ∀ f r, G.ecTrack f r = restrictInl (G.ec.outFrame (extendInl f) 0) +
      ρe.eval (r + G.ec.flipIn (extendInl f) 0))
    (hread : ∀ k, k.IsMeas → ∀ f r,
      G.readout k f r = (ρm k).eval (r + (G.gate k).flipIn (extendInl f) 0))
    {R : (k : Kind) → Set ((G.gate k).Loc → F2)} {Rec : Set (G.ec.Loc → F2)}
    (hR : ∀ k, R k ⊆ G.synRecords ρ ρm k) (hRec : Rec ⊆ G.synRecordsEC ρe) :
    G.IsTracked R Rec := by
  have ht0 : ∀ k r, G.track k 0 r = (ρ k).eval r := fun k r => by
    rw [htrack, extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero, restrictInl_zero,
      zero_add, add_zero]
  have he0 : ∀ r, G.ecTrack 0 r = ρe.eval r := fun r => by
    rw [hec, extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero, restrictInl_zero,
      zero_add, add_zero]
  have hr0 : ∀ k (hk : k.IsMeas) r, G.readout k 0 r = (ρm k).eval r := fun k hk r => by
    rw [hread k hk, extendInl_zero, Frag.flipIn_zero_zero, add_zero]
  refine ⟨fun k f r => ?_, fun k s₀ hs δ => ?_, fun f r => ?_, fun s₀ hs δ => ?_,
    fun k hk f r => ?_, fun k hk s₀ hs δ => ?_⟩
  · rw [ht0, htrack]
  · rw [ht0, ht0, ht0]; exact (ρ k).eval_add (hR k hs).1 δ
  · rw [he0, hec]
  · rw [he0, he0, he0]; exact ρe.eval_add (hRec hs) δ
  · rw [hr0 k hk, hread k hk]
  · rw [hr0 k hk, hr0 k hk, hr0 k hk]; exact (ρm k).eval_add ((hR k hs).2 hk) δ

/-- The records with trivial syndromes are the largest sets of the form of
`Gadgets.isTracked_of_synRule`. -/
theorem isTracked_synRecords
    (ρ : ∀ k, SynRule ((G.gate k).Loc → F2) (S k) (Symp (Fin k.arity × G.B) F2))
    (ρm : ∀ k, SynRule ((G.gate k).Loc → F2) (S' k) F2)
    (ρe : SynRule (G.ec.Loc → F2) SE (Symp G.B F2))
    (htrack : ∀ k f r, G.track k f r = restrictInl ((G.gate k).outFrame (extendInl f) 0) +
      (ρ k).eval (r + (G.gate k).flipIn (extendInl f) 0))
    (hec : ∀ f r, G.ecTrack f r = restrictInl (G.ec.outFrame (extendInl f) 0) +
      ρe.eval (r + G.ec.flipIn (extendInl f) 0))
    (hread : ∀ k, k.IsMeas → ∀ f r,
      G.readout k f r = (ρm k).eval (r + (G.gate k).flipIn (extendInl f) 0)) :
    G.IsTracked (G.synRecords ρ ρm) (G.synRecordsEC ρe) :=
  G.isTracked_of_synRule ρ ρm ρe htrack hec hread (fun _ => le_rfl) le_rfl

end Gadgets

end FTQCLean.Tower
