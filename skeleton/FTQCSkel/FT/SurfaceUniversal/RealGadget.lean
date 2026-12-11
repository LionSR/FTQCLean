/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SurfaceUniversal.WordThreshold

/-!
# Gadgets: complete noisy instruments realizing one instruction

A `Gadget enc K p β` is what a noisy physical operation must provide in order to stand for one
instruction with Kraus family `K` in a `Realization`: fault slots, records with a recorded bit,
one operator for every set of faulty slots and every record, such that

* for every fault set the operators form a complete Kraus family on the whole physical space;
* outside a failure event, witnessed by fault sets of weight at most `β`, the operator acts on
  encoded states as a multiple of the encoded Kraus operator of the recorded bit.

Nothing is asked about the multiple. `Gadget.sum_normSq_scalar_le` derives the unbiasedness
that a `Realization` needs from completeness alone: every Kraus operator of an instruction is
zero or attains norm one (`LInstr.kraus_eq_zero_or_unit`), so the squared multiples of the good
records with a given bit sum to at most one. This is why the scalar hidden in `Step.law` is
never needed.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World*, 2026 draft,
Section 17.3.5 and Theorem 10.4 (the gadgets are those of Sections 17.3.2 to 17.3.4).
-/

open Finset Matrix

namespace SurfaceComputation

variable {κ : Type} [Fintype κ] [DecidableEq κ]

-- SKEL unit=g17.su4_gadget size=M route=cases on the instruction; a basis state or an X eigenstate
/-- **Every Kraus operator of an instruction is zero or attains norm one**: either it vanishes
or it maps some unit vector to a unit vector. -/
theorem LInstr.kraus_eq_zero_or_unit (I : LInstr κ) (b : F2) :
    I.kraus b = 0 ∨
      ∃ φ : (κ → F2) → ℂ, vecNormSq φ = 1 ∧ vecNormSq (I.kraus b *ᵥ φ) = 1 := by
  sorry

/-- **A gadget for the Kraus family `K`** through the encoding `enc`, under faults of strength
`p`, with failure weight `β`. For every set `F` of faulty slots the operators `op F r` over the
records `r` are a complete Kraus family; unless the gadget fails, `op F r` acts on encoded
states as a multiple of the encoded `K (bit r)`; the failure event is witnessed by sets of
faulty slots with weight enumerator at most `β`. -/
structure Gadget {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
    (enc : (W → ℂ) →ₗ[ℂ] (V → ℂ)) (K : F2 → Matrix W W ℂ) (p β : ℝ) where
  /-- The fault slots of the gadget. -/
  Slot : Type
  /-- The records of the gadget. -/
  Rec : Type
  /-- The slots are finitely many. -/
  [fintypeSlot : Fintype Slot]
  /-- Equality of slots is decidable. -/
  [decEqSlot : DecidableEq Slot]
  /-- The records are finitely many. -/
  [fintypeRec : Fintype Rec]
  /-- Equality of records is decidable. -/
  [decEqRec : DecidableEq Rec]
  /-- The recorded bit. -/
  bit : Rec → F2
  /-- The operator applied when the slots of `F` are faulty and the record is `r`. -/
  op : Finset Slot → Rec → Matrix V V ℂ
  /-- For every fault set the operators are a complete Kraus family. -/
  complete : ∀ (F : Finset Slot) (ψ : V → ℂ), ∑ r, vecNormSq (op F r *ᵥ ψ) = vecNormSq ψ
  /-- The failure event. -/
  fails : Finset Slot × Rec → Prop
  /-- The failure event is witnessed by sets of faulty slots of weight at most `β`. -/
  witnessed : Witnessed (fun θ : Finset Slot × Rec => θ.1) (fun _ => p) Finset.univ fails β
  /-- The law: unless the gadget fails, it acts on encoded states as a multiple of the encoded
  Kraus operator of the recorded bit. -/
  law : ∀ F r, ¬ fails (F, r) →
    ∃ c : ℂ, ∀ φ : W → ℂ, op F r *ᵥ enc φ = c • enc (K (bit r) *ᵥ φ)

attribute [instance] Gadget.fintypeSlot Gadget.decEqSlot Gadget.fintypeRec Gadget.decEqRec

namespace Gadget

variable {W V : Type} [Fintype W] [Fintype V] [DecidableEq V]
  {enc : (W → ℂ) →ₗ[ℂ] (V → ℂ)} {K : F2 → Matrix W W ℂ} {p β : ℝ}

open Classical in
/-- **The scalar of a gadget** on the fault set `F` and the record `r`: a multiple as in the
law when the gadget does not fail and the Kraus operator of the recorded bit is not zero, and
zero otherwise. -/
noncomputable def scalar (g : Gadget enc K p β) (F : Finset g.Slot) (r : g.Rec) : ℂ :=
  if h : ¬ g.fails (F, r) ∧ K (g.bit r) ≠ 0 then Classical.choose (g.law F r h.1) else 0

-- SKEL unit=g17.su4_gadget size=S route=unfold; when K (bit r) = 0 both sides vanish
/-- The scalar satisfies the law of the gadget. -/
theorem scalar_spec (g : Gadget enc K p β) (F : Finset g.Slot) (r : g.Rec)
    (h : ¬ g.fails (F, r)) (φ : W → ℂ) :
    g.op F r *ᵥ enc φ = g.scalar F r • enc (K (g.bit r) *ᵥ φ) := by
  sorry

open Classical in
-- SKEL unit=g17.su4_gadget size=M route=completeness on enc φ₀, φ₀ a unit vector kept by K l
/-- **Unbiasedness from completeness.** If the encoding preserves the norm and every `K b` is
zero or attains norm one, then for every fault set and every bit the squared scalars of the
records with that bit on which the gadget does not fail sum to at most one. -/
theorem sum_normSq_scalar_le (g : Gadget enc K p β)
    (henc : ∀ φ, vecNormSq (enc φ) = vecNormSq φ)
    (hK : ∀ b, K b = 0 ∨ ∃ φ : W → ℂ, vecNormSq φ = 1 ∧ vecNormSq (K b *ᵥ φ) = 1)
    (F : Finset g.Slot) (l : F2) :
    ∑ r with g.bit r = l ∧ ¬ g.fails (F, r), Complex.normSq (g.scalar F r) ≤ 1 := by
  sorry

-- SKEL unit=g17.su4_gadget size=S route=Witnessed.bot or the empty bad family; β ≥ 0 is needed
/-- The event that never happens is witnessed with any nonnegative weight. -/
theorem witnessed_false {Ω Loc : Type} (path : Ω → Finset Loc) (ρ : Loc → ℝ)
    (R : Finset Loc) {b : ℝ} (hb : 0 ≤ b) : Witnessed path ρ R (fun _ => False) b := by
  sorry

/-- **The gadget that does nothing**, for a Kraus family whose operator of the bit `0` is the
identity: no slot, one record, the identity operator. It realizes `skip` and the measurements
`Z_i Z_i`, `X_i X_i` of the identity. -/
def trivial [DecidableEq W] (hK : K 0 = 1) (hβ : 0 ≤ β) : Gadget enc K p β where
  Slot := Empty
  Rec := Unit
  bit _ := 0
  op _ _ := 1
  complete F ψ := by simp
  fails _ := False
  witnessed := witnessed_false _ _ _ hβ
  law F r _ := ⟨1, fun φ => by rw [hK, Matrix.one_mulVec, Matrix.one_mulVec, one_smul]⟩

end Gadget

end SurfaceComputation
