/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Run.UnitSpread

/-!
# Direct experiments from a finite self-recursive Definition 20 library
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.Network.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target PhysicalClock

variable {W : SetUp Q} {ε : ℝ}

open SupportedChannel

-- A raw basis output cannot be treated as stable on an arbitrary bad block.
example {a b : Q} (hab : a ≠ b) :
    ¬ StableTest (⊤ : Space Q one one) (Matrix.fiberProj (oneBasis Q) a) := by
  let x := (oneBasis Q).symm a
  let y := (oneBasis Q).symm b
  have hx : oneBasis Q x = a := Equiv.apply_symm_apply _ _
  have hy : oneBasis Q y = b := Equiv.apply_symm_apply _ _
  intro h
  have hh := h (Broken one) (by intro _ _ _ _; exact Submodule.mem_top)
    (show (1 : Act Q one one) ∈ (⊤ : Space Q one one) from Submodule.mem_top)
    (Allows.broken Scalar (fun i => Matrix.single (x i) (y i) (1 : ℂ)))
  rw [bank_single, Matrix.mul_one, Matrix.mul_one] at hh
  have e := congrArg (fun M : Act Q one one => M x y) hh
  simp [Matrix.fiberProj, Matrix.mul_diagonal, hx, hy, hab.symm] at e

-- The discard replaces terminal waits at the exact same addresses.
example (u : Net (alphabet W).clocked J A B) (h : WaitTail u) :
    ∃ v : Released u, v.net.events = u.events ∧ v.net.ticks = u.ticks := by
  obtain ⟨v⟩ := Released.exists_of_tail h
  exact ⟨v, v.events, v.ticks⟩

-- Only physically occupied gate labels can contribute to the law.
example [Fintype J] [DecidableEq J] [DecidableEq (sites m r J)]
    (z : Rows G (sites m r J) A B) (F : Finset z.net.Live) (j : sites m r J)
    (hj : j ∉ z.net.events) :
    flatten m r (marks (pull (rowLocation z) F)) j = false := by
  rw [← row_marked, Rows.flags, decide_eq_false_iff_not]
  intro he
  obtain ⟨a, _, rfl⟩ := mem_map.mp he
  exact hj (List.mem_toFinset.mp a.property)

variable (h : Definition20 (alphabet W) W S q 1) (hf : W.letters.Finite)
    (hk : 0 < k) (hq : 2 * k ≤ q)

-- Check the proof on arbitrary encoded inputs and a circuit that can discard.
example (u : Net (alphabet W).clocked J A B)
    (a : J → Labels (h.native hf hq).slots r) (ha : ∀ j, Labels.Sparse k (a j))
    (d : Hardware (alphabet W).clocked (sites (h.native hf hq).slots r J)) :
    (decodedRun h.code h.recovery (h.native hf hq).book u a d).map = u.ideal.map := by
  let _ := h.universal.alphabet_size
  exact h.corrects.replaced_channel h.range (by omega : k ≤ q)
    (h.native_compatible hf hq).localRule (source_completed u) ha d

-- Numbering is internal. Hardware and the readout function may come later.
example [Nonempty B] (u : Net (alphabet W).clocked J start B)
    (ht : u.Timed) (hε : 0 < ε) :
    let D := h.native hf hq
    let z := h.protect hf hk hq u ht ε
    0 < D.rate ∧ z.level = depth k (Release.volume u) (precision ε) ∧
    D.budget.Holds u z.rows.net u.space ε ∧
    ∀ (O : Type) [Fintype O] [DecidableEq O] (f : Wire B Q → O)
      (Ω : Type) [Fintype Ω] (law : FaultRecordLaw z.rows.net.Live Ω),
    (∀ i, law.rates i ≤ D.rate) → ∀ d : ∀ F, Ω → z.rows.Strategy F,
    let out := z.rows.law z.blank (f ∘ z.vote) law d
    IsProbDist out ∧ Entrance.variation out (u.expected f) ≤ ε := by
  have hs := h.protect_spec hf hk hq u ht hε
  exact ⟨(h.native hf hq).rate_pos, h.protect_level hf hk hq u ht ε, hs.cost,
    fun _ _ _ f _ _ => hs.recorded f⟩

end

end FTQCLean.AharonovBenOr.Network.ComputationCode
