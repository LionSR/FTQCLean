/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.Placed

/-!
# A round of the circuit and a round of the model

The places of the blocks in the register of the factory outputs, and the comparison of one round.

## Main statements

* `ConstantOverheadProtocol.homeO_injective`: different qubits of the blocks have different places.
* `ConstantOverheadProtocol.round_eq`: the known corrections of the new blocks and then a round with
  the own errors act like a round of the model, where the errors of the new blocks belong to the
  round.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 3–7. The source does not state these lemmas.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule MTower
  CSSTower DistillTower

namespace ConstantOverheadProtocol

section Homes

variable {β Q : Type} {D a : ℕ} {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]

/-- The outputs of all factories. -/
abbrev OutReg (act : ℕ → β → Prop) (Q : Type) (D a : ℕ) : Type :=
  Σ x : (Fin D × Fin a) ⊕ β, FacReg act Q D a x

/-- **The place of a qubit of a block** before the step `n` in the register of the outputs, as in
`home`. -/
def homeO (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (ctrl : ℕ → Fin a) :
    ℕ → β × Q → OutReg act Q D a
  | 0, (b, q) => ⟨.inr b, q⟩
  | n + 1, (b, q) => if h : n < D ∧ act n b
      then ⟨.inl (⟨n, h.1⟩, ctrl n), ((1, ⟨b, h.2⟩, q) : Fin 2 × ActReg act Q n)⟩
      else homeO act ctrl n (b, q)

theorem homeO_lt (ctrl : ℕ → Fin a) {n : ℕ} {x : β × Q} {t : Fin D} {i : Fin a}
    (h : (homeO act ctrl n x).1 = .inl (t, i)) : t.val < n := by
  induction n with
  | zero => cases h
  | succ n ih =>
    obtain ⟨b, q⟩ := x
    rw [homeO] at h
    split_ifs at h with h1
    · cases h
      exact Nat.lt_succ_self n
    · exact (ih h).trans (Nat.lt_succ_self n)

theorem homeO_injective (ctrl : ℕ → Fin a) (n : ℕ) :
    Function.Injective (homeO (Q := Q) (D := D) act ctrl n) := by
  induction n with
  | zero =>
    rintro ⟨b, q⟩ ⟨b', q'⟩ h
    cases h
    rfl
  | succ n ih =>
    rintro ⟨b, q⟩ ⟨b', q'⟩ h
    rw [homeO, homeO] at h
    split_ifs at h with h1 h2 h2
    · cases h
      rfl
    · exact absurd (homeO_lt ctrl (congrArg Sigma.fst h).symm) (lt_irrefl n)
    · exact absurd (homeO_lt ctrl (congrArg Sigma.fst h)) (lt_irrefl n)
    · exact ih h

theorem homeO_unborn {pt : β → ℕ} (hact : ∀ t b, act t b → pt b < t + 1) (ctrl : ℕ → Fin a)
    {n : ℕ} {b : β} (h : n ≤ pt b) (q : Q) :
    homeO (D := D) act ctrl n (b, q) = ⟨.inr b, q⟩ := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [homeO, dite_eq_right fun h1 => absurd (hact n b h1.2) (by omega), ih (by omega)]

end Homes

section RoundStep

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob] {S D : ℕ}

/-- The Pauli operator `v b` on the blocks `b` that are delivered at the start of the round `n`. -/
noncomputable def newPauli (pt : β → ℕ) (n : ℕ) (v : β → Q → F2 × F2) :
    Matrix (Born pt (n + 1) × Q → F2) (Born pt (n + 1) × Q → F2) ℂ :=
  pmat (fun x => if pt x.1 = n then (v x.1 x.2).1 else 0)
    fun x => if pt x.1 = n then (v x.1 x.2).2 else 0

theorem newPauli_mulVec_deliver (pt : β → ℕ) (n : ℕ) (v : β → Q → F2 × F2)
    (χ : β → (Q → F2) → ℂ) (ψ : (Born pt n × Q → F2) → ℂ) :
    newPauli pt n v *ᵥ deliver χ pt n ψ =
      deliver (fun b => pmat (fun q => (v b q).1) (fun q => (v b q).2) *ᵥ χ b) pt n ψ := by
  funext d
  have h1 : ∀ (s : Finset (Born pt (n + 1))) (f : Born pt (n + 1) → F2),
      F2.sign ℂ (∑ b ∈ s, f b) = ∏ b ∈ s, F2.sign ℂ (f b) := fun s f => by
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => rw [sum_insert ha, prod_insert ha, F2.sign_add, ih]
  rw [newPauli, pmat_mulVec_apply, deliver, deliver, ← mul_assoc, dotProduct,
    Fintype.sum_prod_type, h1, ← prod_mul_distrib]
  refine congrArg₂ _ (prod_congr rfl fun b _ => ?_) (congrArg ψ (funext fun x => ?_))
  · by_cases hb : pt b = n
    · simp only [hb, ite_true, Pi.add_apply]
      rw [pmat_mulVec_apply]
      rfl
    · simp [hb]
  · simp [x.1.property.ne]

/-- Two Pauli operators with the sum `w + v` after `w` are `v`, up to a phase. -/
theorem newPauli_mul (pt : β → ℕ) (n : ℕ) (w v : β → Q → F2 × F2) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ newPauli pt n w * newPauli pt n (fun b q => w b q + v b q) =
      c • newPauli pt n v := by
  refine ⟨_, F2.norm_sign _, (CSSTower.pmat_mul_pmat _ _ _ _).trans (congrArg _ ?_)⟩
  refine congrArg₂ pmat ?_ ?_ <;> funext x <;> simp only [Pi.add_apply] <;> split_ifs <;>
    simp [← add_assoc, CharTwo.add_self_eq_zero]

/-- **A round of the circuit is a round of the model.** The blocks delivered in the round have the
error `v` and the known correction `w`. The circuit applies `w` and then the round with the own
errors `e`. In the model the errors `v` belong to the errors `e'` of the round. -/
theorem round_eq (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
    (τb : Cb → Q → Fin S) (pt : β → ℕ) (t : Fin D) {e e' : RegLoc β Q Cp Cb S D → Pauli2}
    {F G F' G' : ℕ → Pauli (Wire (β × Q) (β × Cp) (β × Cb))}
    (hFG : RoundFaults (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H) (blockSched β τb)
      (regErr e) t F G)
    (hFG' : RoundFaults (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H) (blockSched β τb)
      (regErr e') t F' G') (w v : β → Q → F2 × F2)
    (he : ∀ b l, roundOf l = t.val → e' (.inl (b, l)) = e (.inl (b, l)) +
      ∑ q, if pt b = t ∧ l = .inl (q, 0, t) then (v b q, 0) else 0) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ mX mZ χ ψ,
      (matOf (extractionRound (blockMat _ Pp.H) (blockSched _ τp) (blockMat _ Pb.H)
          (blockSched _ τb) (fun k => blkPauli Subtype.val 0 (F k))
          (fun k => blkPauli Subtype.val 0 (G k)) mX mZ) * newPauli pt t w) *ᵥ
        deliver (fun b => pmat (fun q => (w b q + v b q).1) (fun q => (w b q + v b q).2) *ᵥ χ b)
          pt t ψ =
      c • extractionRound (blockMat _ Pp.H) (blockSched _ τp) (blockMat _ Pb.H)
          (blockSched _ τb) (fun k => blkPauli Subtype.val 0 (F' k))
          (fun k => blkPauli Subtype.val 0 (G' k)) mX mZ
          (deliver χ pt t ψ : (Born pt (t + 1) × Q → F2) → ℂ) := by
  have hd : ∀ (b : β) (q : Q) (k : Fin (S + 1)), e' (.inl (b, .inl (q, k, t))) =
      e (.inl (b, .inl (q, k, t))) + if k = 0 ∧ pt b = t then (v b q, 0) else 0 := by
    intro b q k
    rw [he b _ rfl]
    refine congrArg _ ?_
    split_ifs with h
    · obtain ⟨rfl, h⟩ := h
      rw [sum_eq_single q (fun q' _ hq => ite_eq_right fun h' => hq (by
        simpa using h'.2.symm)) (by simp)]
      simp [h]
    · refine sum_eq_zero fun q' _ => ite_eq_right fun h' => h ⟨?_, h'.1⟩
      have := h'.2
      simp only [Sum.inl.injEq, Prod.mk.injEq] at this
      exact this.2.1
  have ho : ∀ (b : β) l, roundOf l = t.val → (∀ q k, l ≠ .inl (q, k, t)) →
      e' (.inl (b, l)) = e (.inl (b, l)) := by
    intro b l h1 hl
    rw [he b l h1, sum_eq_zero fun q _ => ite_eq_right fun h => hl _ _ h.2, add_zero]
  have h1 b j k := ho b (.inr (.inl (j, k, t))) rfl (by simp)
  have h2 b j k := ho b (.inr (.inr (.inl (j, k, t)))) rfl (by simp)
  have h3 b j k := ho b (.inr (.inr (.inr (.inl (j, k, t))))) rfl (by simp)
  have h4 b j k := ho b (.inr (.inr (.inr (.inr (.inl (j, k, t)))))) rfl (by simp)
  have hi : ∀ k : Fin (S + 1), (blkPauli (Subtype.val : Born pt (t + 1) → β) 0 (F' k)).toSymp =
      (blkPauli Subtype.val 0 (F k)).toSymp + if k = 0 then
        Symp.mk (Sum.elim (fun x : Born pt (t + 1) × Q =>
            if pt x.1 = t then (v x.1 x.2).1 else 0) 0)
          (Sum.elim (fun x => if pt x.1 = t then (v x.1 x.2).2 else 0) 0) else 0 := fun k => by
    have hx : (F k).x = _ := congrArg Symp.x (hFG.idle k)
    have hz : (F k).z = _ := congrArg Symp.z (hFG.idle k)
    have hx' : (F' k).x = _ := congrArg Symp.x (hFG'.idle k)
    have hz' : (F' k).z = _ := congrArg Symp.z (hFG'.idle k)
    refine sympExt ?_ ?_
    · change onBlkWire _ (F' k).x = onBlkWire _ (F k).x + _
      rw [hx, hx']
      funext y
      rcases y with ⟨c, y⟩ | ⟨c, y⟩ | ⟨c, y⟩ <;> by_cases hk : k = 0 <;>
        by_cases hc : pt c = t <;>
        simp [onBlkWire, onBlk, wireSymp, idleStep, bitErr, regErr, blockOf, swapLoc, hd, h1, h2,
          hk, hc]
    · change onBlkWire _ (F' k).z = onBlkWire _ (F k).z + _
      rw [hz, hz']
      funext y
      rcases y with ⟨c, y⟩ | ⟨c, y⟩ | ⟨c, y⟩ <;> by_cases hk : k = 0 <;>
        by_cases hc : pt c = t <;>
        simp [onBlkWire, onBlk, wireSymp, idleStep, phaseErr, regErr, blockOf, hd, h1, h2, hk, hc]
  have hg : ∀ k < S, (blkPauli (Subtype.val : Born pt (t + 1) → β) 0 (G' k)).toSymp =
      (blkPauli Subtype.val 0 (G k)).toSymp := fun k hk => by
    have hx : (G k).toSymp = (G' k).toSymp := by
      rw [hFG.gate k hk, hFG'.gate k hk]
      refine sympExt ?_ ?_ <;> funext y <;> rcases y with ⟨c, y⟩ | ⟨c, y⟩ | ⟨c, y⟩ <;>
        simp [wireSymp, gateStep, bitErr, phaseErr, regErr, blockOf, swapLoc, h3, h4]
    exact congrArg₂ (fun x z => (blkPauli Subtype.val 0 ⟨x, z, 0⟩).toSymp)
      (congrArg Symp.x hx).symm (congrArg Symp.z hx).symm
  obtain ⟨c1, hc1, h1⟩ := newPauli_mul pt t w v
  obtain ⟨c2, hc2, h2⟩ := extractionRound_dataErr (blockMat (Born pt (t + 1)) Pp.H)
    (blockSched _ τp) (blockMat _ Pb.H) (blockSched _ τb)
    (F := fun k => blkPauli Subtype.val 0 (F k)) (G := fun k => blkPauli Subtype.val 0 (G k))
    (F' := fun k => blkPauli Subtype.val 0 (F' k)) (G' := fun k => blkPauli Subtype.val 0 (G' k))
    (fun x => if pt x.1 = t then (v x.1 x.2).1 else 0)
    (fun x => if pt x.1 = t then (v x.1 x.2).2 else 0) (hi 0)
    (fun k hk => (hi ⟨k + 1, Nat.succ_lt_succ hk⟩).trans (by simp [Fin.ext_iff])) hg
  refine ⟨c1 * c2⁻¹, by simp [hc1, hc2], fun mX mZ χ ψ => ?_⟩
  have hc : c2 ≠ 0 := fun h => by simp [h] at hc2
  rw [← newPauli_mulVec_deliver pt t (fun b q => w b q + v b q), ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ (newPauli pt t w), h1, Matrix.smul_mulVec, Matrix.mulVec_smul,
    matOf_mulVec (extractionRound_add _ _ _ _ _ _ _ _) (extractionRound_smul _ _ _ _ _ _ _ _),
    h2, smul_smul, mul_assoc, inv_mul_cancel₀ hc, mul_one]
  rfl

end RoundStep

end ConstantOverheadProtocol
