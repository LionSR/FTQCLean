/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.Branches

/-!
# The outcomes of a round depend only on the errors up to the round

The errors of a computation by teleportations are a function on its locations. Here every location
of the extraction rounds gets its round (`ConstantOverheadCSS.roundOf`). The faults, the outcomes
and the decoder's estimate of a step do not depend on the errors at locations of later rounds.
This is used for errors that depend on earlier outcomes.

## Main statements

* `ConstantOverheadCSS.secVec_congr`: the flips of a round depend only on the errors of this round.
* `ConstantOverheadProtocol.outP_congr`, `ConstantOverheadProtocol.outB_congr`,
  `ConstantOverheadProtocol.histEst_congr`: the outcomes and the estimate.
* `ConstantOverheadCSS.RoundFaults.congr`: the faults of a round.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 2 and 5.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule

namespace ConstantOverheadCSS

variable {Q A B : Type*} {S T : ℕ}

/-- The round of a location. The final readout comes after all `T` rounds. -/
def roundOf : SecLoc Q A B S T → ℕ
  | .inl (_, _, t) => t
  | .inr (.inl (_, _, t)) => t
  | .inr (.inr (.inl (_, _, t))) => t
  | .inr (.inr (.inr (.inl (_, _, t)))) => t
  | .inr (.inr (.inr (.inr (.inl (_, _, t))))) => t
  | .inr (.inr (.inr (.inr (.inr _)))) => T

theorem roundOf_swapLoc (l : SecLoc Q A B S T) : roundOf (swapLoc l) = roundOf l := by
  rcases l with x | x | x | x | x | q <;> rfl

variable [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] [Fintype B]

omit [Fintype A] [Fintype B] in
private theorem roundOf_eq {HA : Matrix A Q F2} {τA : A → Q → Fin S} {HB : Matrix B Q F2}
    {τB : B → Q → Fin S} {l : SecLoc Q A B S T} {v : ExtLoc Q A S T} {t : Fin T}
    (h : v ∈ img HA τA HB τB l)
    (hv : (∃ q k, v = .inl (q, k, t)) ∨ ∃ j, v = .inr (.inl (j, t))) : roundOf l = t := by
  rcases l with ⟨q, k, t'⟩ | ⟨j, k, t'⟩ | ⟨j, k, t'⟩ | ⟨j, q, t'⟩ | ⟨j, q, t'⟩ | q <;>
    rcases hv with ⟨q', k', rfl⟩ | ⟨j', rfl⟩ <;> simp only [img] at h <;> (try split_ifs at h) <;>
    simp [mem_hookSet, roundOf] at h ⊢ <;> grind

/-- **The flips of a round** depend only on the errors at the locations of this round. -/
theorem secVec_congr (HA : Matrix A Q F2) (τA : A → Q → Fin S) (HB : Matrix B Q F2)
    (τB : B → Q → Fin S) {f f' : SecLoc Q A B S T → F2 × F2} {t : Fin T}
    (h : ∀ l, roundOf l = t → f l = f' l) :
    (∀ q k, secVec HA τA HB τB f (.inl (q, k, t)) = secVec HA τA HB τB f' (.inl (q, k, t))) ∧
      ∀ j, secVec HA τA HB τB f (.inr (.inl (j, t))) =
        secVec HA τA HB τB f' (.inr (.inl (j, t))) := by
  have key : ∀ v, ((∃ q k, v = .inl (q, k, t)) ∨ ∃ j, v = .inr (.inl (j, t))) →
      secVec HA τA HB τB f v = secVec HA τA HB τB f' v := fun v hv =>
    sum_congr rfl fun l _ => by
      by_cases hl : roundOf l = t
      · rw [h l hl]
      · have h0 : ∀ a, coef HA τA HB τB l v a = 0 := fun a => by
          by_contra hne
          exact hl (roundOf_eq (mem_img_of_coef_ne_zero hne).1 hv)
        rw [h0, h0]
  exact ⟨fun q k => key _ (.inl ⟨q, k, rfl⟩), fun j => key _ (.inr ⟨j, rfl⟩)⟩

end ConstantOverheadCSS

namespace ConstantOverheadCSS

/-- The faults of a round depend only on the errors at its locations. -/
theorem RoundFaults.congr {Q Cp Cb : Type*} [Fintype Q] [Fintype Cp] [Fintype Cb] {S T : ℕ}
    {HX : Matrix Cp Q F2} {τX : Cp → Q → Fin S} {HZ : Matrix Cb Q F2} {τZ : Cb → Q → Fin S}
    {e e' : CSSLoc Q Cp Cb S T → Pauli2} {t : Fin T} {F G : ℕ → Pauli (Wire Q Cp Cb)}
    (h : ∀ l, roundOf l = t → e l = e' l) (hF : RoundFaults HX τX HZ τZ e t F G) :
    RoundFaults HX τX HZ τZ e' t F G := by
  have h1 : ∀ l, roundOf l = t → phaseErr e l = phaseErr e' l := fun l hl => by
    simp only [phaseErr, h l hl]
  have h2 : ∀ l, roundOf l = t → bitErr e l = bitErr e' l := fun l hl => by
    simp only [bitErr, h (swapLoc l) ((roundOf_swapLoc l).trans hl)]
  refine ⟨fun k => (hF.idle k).trans ?_, fun k hk => (hF.gate k hk).trans ?_⟩
  · simp only [idleStep, h1 (.inl (_, _, t)) rfl, h2 (.inl (_, _, t)) rfl,
      h1 (.inr (.inl (_, _, t))) rfl, h2 (.inr (.inl (_, _, t))) rfl,
      h1 (.inr (.inr (.inl (_, _, t)))) rfl, h2 (.inr (.inr (.inl (_, _, t)))) rfl]
  · simp only [gateStep, h1 (.inr (.inr (.inr (.inl (_, _, t))))) rfl,
      h2 (.inr (.inr (.inr (.inl (_, _, t))))) rfl,
      h1 (.inr (.inr (.inr (.inr (.inl (_, _, t)))))) rfl,
      h2 (.inr (.inr (.inr (.inr (.inl (_, _, t)))))) rfl]

end ConstantOverheadCSS

namespace ConstantOverheadProtocol

section Congr

variable {β Q Cp Cb Op Ob : Type} {S D : ℕ}

theorem roundOf_blockOf (l : CSSLoc (β × Q) (β × Cp) (β × Cb) S D) :
    roundOf (blockOf l).2 = roundOf l := by
  rcases l with ⟨⟨b, q⟩, k, t⟩ | ⟨⟨b, q⟩, k, t⟩ | ⟨⟨b, q⟩, k, t⟩ | ⟨⟨b, j⟩, ⟨b', q⟩, t⟩ |
    ⟨⟨b, j⟩, ⟨b', q⟩, t⟩ | ⟨b, q⟩ <;> rfl

/-- The errors `e` and `e'` agree on the block `b` up to the round `t`: at the locations of these
rounds and at the outputs of the steps before `t`. -/
def AgreeUpTo (e e' : RegLoc β Q Cp Cb S D → Pauli2) (b : β) (t : ℕ) : Prop :=
  (∀ l, roundOf l ≤ t → e (.inl (b, l)) = e' (.inl (b, l))) ∧
    ∀ (i : Fin D) q, i.val < t → e (.inr (.inl (b, i, q))) = e' (.inr (.inl (b, i, q)))

theorem AgreeUpTo.mono {e e' : RegLoc β Q Cp Cb S D → Pauli2} {b : β} {t t' : ℕ}
    (h : AgreeUpTo e e' b t) (ht : t' ≤ t) : AgreeUpTo e e' b t' :=
  ⟨fun l hl => h.1 l (hl.trans ht), fun i q hi => h.2 i q (hi.trans_le ht)⟩

theorem AgreeUpTo.startErr {e e' : RegLoc β Q Cp Cb S D → Pauli2} {b : β} {t s : ℕ}
    (h : AgreeUpTo e e' b t) (hs : s ≤ t) (c : Pauli2 → F2) :
    startErr e c b s = startErr e' c b s := by
  funext q
  unfold ConstantOverheadMemory.startErr
  split_ifs with h0
  · rw [h.2 _ q (by change s - 1 < t; omega)]
  · rfl

variable [Fintype Q] [DecidableEq Q] [Fintype Cp] [DecidableEq Cp] [Fintype Cb]
  [DecidableEq Cb] [Fintype Op] [Fintype Ob] (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S)
  (Pb : DistProblem Cb Ob Q) (τb : Cb → Q → Fin S) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]

omit [DecidableEq Cb] in
/-- The outcomes of the `X`-type checks depend only on the errors up to their round. -/
theorem outP_congr {e e' : RegLoc β Q Cp Cb S D → Pauli2} {b : β} {t : Fin D}
    (h : AgreeUpTo e e' b t) : outP Pp τp Pb τb act e t b = outP Pp τp Pb τb act e' t b := by
  have h1 := fun (r : Fin D) (hr : r.val ≤ t.val) => secVec_congr Pp.H τp Pb.H τb (t := r)
    (f := phaseErr fun l => e (.inl (b, l))) (f' := phaseErr fun l => e' (.inl (b, l)))
    fun l hl => by simp only [phaseErr, h.1 l (hl.trans_le hr)]
  funext j
  have h2 : ∀ q, ∑ r : Fin D with start act b t ≤ r.val ∧ r.val < t.val,
      roundFlip (phaseVec Pp.H τp Pb.H τb fun l => e (.inl (b, l))) q r =
      ∑ r : Fin D with start act b t ≤ r.val ∧ r.val < t.val,
        roundFlip (phaseVec Pp.H τp Pb.H τb fun l => e' (.inl (b, l))) q r := fun q =>
    sum_congr rfl fun r hr => sum_congr rfl fun k _ => (h1 r (mem_filter.1 hr).2.2.le).1 q k
  unfold outP roundOut
  simp only [h2, h.startErr (start_le act b t)]
  simp only [phaseVec, (h1 t le_rfl).1, (h1 t le_rfl).2]

omit [DecidableEq Cp] in
/-- The outcomes of the `Z`-type checks depend only on the errors up to their round. -/
theorem outB_congr {e e' : RegLoc β Q Cp Cb S D → Pauli2} {b : β} {t : Fin D}
    (h : AgreeUpTo e e' b t) : outB Pp τp Pb τb act e t b = outB Pp τp Pb τb act e' t b := by
  have h1 := fun (r : Fin D) (hr : r.val ≤ t.val) => secVec_congr Pb.H τb Pp.H τp (t := r)
    (f := bitErr fun l => e (.inl (b, l))) (f' := bitErr fun l => e' (.inl (b, l)))
    fun l hl => by
      simp only [bitErr, h.1 (swapLoc l) ((roundOf_swapLoc l).trans_le (hl.trans_le hr))]
  funext j
  have h2 : ∀ q, ∑ r : Fin D with start act b t ≤ r.val ∧ r.val < t.val,
      roundFlip (bitSecVec Pp.H τp Pb.H τb fun l => e (.inl (b, l))) q r =
      ∑ r : Fin D with start act b t ≤ r.val ∧ r.val < t.val,
        roundFlip (bitSecVec Pp.H τp Pb.H τb fun l => e' (.inl (b, l))) q r := fun q =>
    sum_congr rfl fun r hr => sum_congr rfl fun k _ => (h1 r (mem_filter.1 hr).2.2.le).1 q k
  unfold outB roundOut
  simp only [h2, h.startErr (start_le act b t)]
  simp only [bitSecVec, (h1 t le_rfl).1, (h1 t le_rfl).2]

variable (decP : ∀ T, Decoder (spacetime Pp T)) (decB : ∀ T, Decoder (spacetime Pb T))

/-- The estimate of a step depends only on the errors up to its round and on the Bell record. -/
theorem histEst_congr {e e' : RegLoc β Q Cp Cb S D → Pauli2} {b : β} {t : ℕ} (ht : t < D)
    (h : AgreeUpTo e e' b t) (mx mz : Q → F2) :
    histEst Pp τp Pb τb decP decB e b (start act b t) (t + 1 - start act b t)
        (start_add_le act b ht) mx mz =
      histEst Pp τp Pb τb decP decB e' b (start act b t) (t + 1 - start act b t)
        (start_add_le act b ht) mx mz := by
  have hi : ∀ i : Fin (t + 1 - start act b t), start act b t + i ≤ t := fun i => by omega
  have h1 : measured Pb.H τb (bitWin Pp.H τp Pb.H τb e b (start act b t) _
      (start_add_le act b ht)) = measured Pb.H τb (bitWin Pp.H τp Pb.H τb e' b (start act b t) _
        (start_add_le act b ht)) := funext fun i => by
    rw [measured_bitWin Pp τp Pb τb act e b _ i (hi i),
      measured_bitWin Pp τp Pb τb act e' b _ i (hi i)]
    exact outB_congr Pp τp Pb τb act (h.mono (hi i))
  have h2 : measured Pp.H τp (phaseWin Pp.H τp Pb.H τb e b (start act b t) _
      (start_add_le act b ht)) = measured Pp.H τp (phaseWin Pp.H τp Pb.H τb e' b (start act b t) _
        (start_add_le act b ht)) := funext fun i => by
    rw [measured_phaseWin Pp τp Pb τb act e b _ i (hi i),
      measured_phaseWin Pp τp Pb τb act e' b _ i (hi i)]
    exact outP_congr Pp τp Pb τb act (h.mono (hi i))
  rw [histEst, histEst, h1, h2]

end Congr

end ConstantOverheadProtocol
