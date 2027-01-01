/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.ExtractionRegister

/-!
# Blocks before their preparation

The computation of `ConstantOverheadProtocol.constant_overhead_universal_law` lists all blocks from
the first round on, but it prepares them one after the other. Before its preparation a block does
not exist: it has no faults, and there are no check outcomes.

## Main statements

* `ConstantOverheadProtocol.outP_eq_zero`, `ConstantOverheadProtocol.outB_eq_zero`: if a block has
  no faults up to a round and was not teleported, its check outcomes in the model are zero. So the
  controller knows them without a measurement.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 5–7.
-/

open Finset PauliFrame PauliFrame.ECCircuit ConstantOverheadCircuit ConstantOverheadCSS
  ConstantOverheadMemory

namespace ConstantOverheadProtocol

variable {Q A B : Type*} {S T : ℕ}

/-- The round of a location of the extraction circuits; the readout comes after the last round. -/
def locRound : SecLoc Q A B S T → ℕ
  | .inl (_, _, t) => t
  | .inr (.inl (_, _, t)) => t
  | .inr (.inr (.inl (_, _, t))) => t
  | .inr (.inr (.inr (.inl (_, _, t)))) => t
  | .inr (.inr (.inr (.inr (.inl (_, _, t))))) => t
  | .inr (.inr (.inr (.inr (.inr _)))) => T

/-- The round of a virtual flip. -/
def extRound : ExtLoc Q A S T → ℕ
  | .inl (_, _, t) => t
  | .inr (.inl (_, t)) => t
  | .inr (.inr _) => T

theorem locRound_swapLoc (l : SecLoc Q A B S T) : locRound (swapLoc l) = locRound l := by
  rcases l with x | x | x | x | x | q <;> rfl

variable [Fintype Q] [DecidableEq Q] [DecidableEq A]

/-- An error spreads only to flips in its round. -/
theorem extRound_of_mem_img {HA : Matrix A Q F2} {τA : A → Q → Fin S} {HB : Matrix B Q F2}
    {τB : B → Q → Fin S} {l : SecLoc Q A B S T} {v : ExtLoc Q A S T}
    (h : v ∈ img HA τA HB τB l) : extRound v = locRound l := by
  rcases l with ⟨q, k, t⟩ | ⟨j, k, t⟩ | ⟨j, k, t⟩ | ⟨j, q, t⟩ | ⟨j, q, t⟩ | q <;>
    simp only [img] at h
  · rw [mem_singleton.1 h]; rfl
  · rw [mem_singleton.1 h]; rfl
  · obtain ⟨q, -, rfl⟩ := mem_hookSet.1 h
    rfl
  · split_ifs at h
    · rcases mem_insert.1 h with rfl | h
      · rfl
      · rw [mem_singleton.1 h]; rfl
    · exact absurd h (notMem_empty _)
  · split_ifs at h
    · rcases mem_insert.1 h with rfl | h
      · rfl
      · obtain ⟨q, -, rfl⟩ := mem_hookSet.1 h
        rfl
    · exact absurd h (notMem_empty _)
  · rw [mem_singleton.1 h]; rfl

/-- Without errors up to the round `t` there are no flips up to this round. -/
theorem secVec_eq_zero [Fintype A] [Fintype B] {HA : Matrix A Q F2} {τA : A → Q → Fin S}
    {HB : Matrix B Q F2} {τB : B → Q → Fin S} {f : SecLoc Q A B S T → F2 × F2} {t : ℕ}
    (hf : ∀ l, locRound l ≤ t → f l = 0) {v : ExtLoc Q A S T} (hv : extRound v ≤ t) :
    secVec HA τA HB τB f v = 0 := by
  refine sum_eq_zero fun l _ => ?_
  by_contra h
  obtain ⟨h1, h2⟩ := mem_img_of_coef_ne_zero h
  exact h2 (hf l (extRound_of_mem_img h1 ▸ hv))

omit [DecidableEq Q] [DecidableEq A] in
/-- Without flips up to the round `t` the outcomes of this round are zero. -/
theorem roundOut_eq_zero {D : ℕ} (H : Matrix A Q F2) (τ : A → Q → Fin S)
    {x : ExtLoc Q A S D → F2} {t : Fin D} (hx : ∀ v, extRound v ≤ t.val → x v = 0) (s : ℕ)
    {d₀ : Q → F2} (hd : d₀ = 0) :
    (roundOut H τ x t fun q => d₀ q + ∑ r : Fin D with s ≤ r.val ∧ r.val < t.val,
      roundFlip x q r) = 0 := by
  subst hd
  funext j
  have h1 : ∀ q (r : Fin D), r.val < t.val → roundFlip x q r = 0 := fun q r hr =>
    sum_eq_zero fun k _ => hx _ hr.le
  rw [roundOut, hx (.inr (.inl (j, t))) le_rfl, add_zero]
  refine sum_eq_zero fun q _ => ?_
  rw [Pi.zero_apply, zero_add, sum_eq_zero fun r hr => h1 q r (mem_filter.1 hr).2.2,
    sum_eq_zero fun k _ => hx (.inl (q, k, t)) le_rfl, add_zero, mul_zero]

section Outcomes

variable {β Q Cp Cb Op Ob : Type} [Fintype Q] [DecidableEq Q] [Fintype Cp] [DecidableEq Cp]
  [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob] {S D : ℕ}
  (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S) {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
  {e : RegLoc β Q Cp Cb S D → Pauli2} {t : Fin D} {b : β}

omit [Fintype Q] [DecidableEq Q] [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] in
theorem startErr_zero (c : Pauli2 → F2) : startErr e c b 0 = 0 := by
  funext q
  simp [startErr]

theorem start_eq_zero {b : β} : ∀ {t : ℕ}, (∀ s < t, ¬ act s b) → start act b t = 0
  | 0, _ => rfl
  | t + 1, h => by
    rw [start, ite_eq_right (h t (Nat.lt_succ_self t))]
    exact start_eq_zero fun s hs => h s (hs.trans (Nat.lt_succ_self t))

omit [DecidableEq Cb] in
/-- **Before its preparation a block has trivial outcomes** of the `X`-type checks: if the block `b`
has no faults up to the round `t` and no earlier step teleports it. -/
theorem outP_eq_zero (ha : ∀ s < t.val, ¬ act s b)
    (he : ∀ l, locRound l ≤ t.val → e (.inl (b, l)) = 0) : outP Pp τp Pb τb act e t b = 0 := by
  rw [outP, start_eq_zero ha]
  refine roundOut_eq_zero Pp.H τp (fun v hv => secVec_eq_zero (fun l hl => ?_) hv) 0
    (startErr_zero _)
  rw [phaseErr, he l hl]
  rfl

omit [DecidableEq Cp] in
/-- **Before its preparation a block has trivial outcomes** of the `Z`-type checks. -/
theorem outB_eq_zero (ha : ∀ s < t.val, ¬ act s b)
    (he : ∀ l, locRound l ≤ t.val → e (.inl (b, l)) = 0) : outB Pp τp Pb τb act e t b = 0 := by
  rw [outB, start_eq_zero ha]
  refine roundOut_eq_zero Pb.H τb (fun v hv => secVec_eq_zero (fun l hl => ?_) hv) 0
    (startErr_zero _)
  rw [bitErr, he _ ((locRound_swapLoc l).le.trans hl)]
  rfl

end Outcomes

end ConstantOverheadProtocol
