/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.CircuitLaw.ExtractionCircuit
import FTQCLean.FT.ConstantOverhead.Protocol.Readout

/-!
# The computation with its extraction circuits

`constant_overhead_teleported_output` describes the rounds of syndrome extraction by their Pauli
errors and outcomes. This file puts the circuits of
`FTQCLean.FT.ConstantOverhead.CircuitLaw.ExtractionCircuit` in their place, on all blocks of the
register.

* `blockMat`, `blockSched`: the checks and the schedule on every block;
  `isMeasuringCSS_block`: a schedule that measures the checks of a block measures those of the
  register. `blockFrame_roundFrame`: the Pauli frame of a round is that of every block.
* `outP`, `outB`: the outcomes of the rounds. `measured_phaseWin`, `measured_bitWin`,
  `measured_finalWin`: the decoders of the teleportations and of the final readout get these
  outcomes.
* `circRun`: the computation with its extraction circuits. `circRun_eq`: if no decoding fails, the
  outcomes of the circuits are determined, and the state is that of the model `regRun`.
* `constant_overhead_circuit_output`: **the constant-overhead theorem for the output distribution
  of the computation with its extraction circuits**.

The faults are Pauli operators, and the statements hold on every branch of the teleportations. The
teleportations are the circuits of `FTQCLean.FT.ConstantOverhead.Protocol.Teleport`. The factories
of their ancillas remain a hypothesis.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 3–7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory ExtractionSchedule

namespace ConstantOverheadProtocol

section Blocks

variable {β Q A B : Type*} {S T : ℕ}

/-- The checks `H` on every block. -/
def blockMat (β : Type*) [DecidableEq β] (H : Matrix A Q F2) : Matrix (β × A) (β × Q) F2 :=
  fun x y => if y.1 = x.1 then H x.2 y.2 else 0

/-- The schedule `τ` on every block. -/
def blockSched (β : Type*) (τ : A → Q → Fin S) : β × A → β × Q → Fin S := fun x y => τ x.2 y.2

/-- The block of a location and the location in the block. A gate location belongs to the block
of its check. -/
def blockOf : SecLoc (β × Q) (β × A) (β × B) S T → β × SecLoc Q A B S T
  | .inl ((b, q), k, t) => (b, .inl (q, k, t))
  | .inr (.inl ((b, j), k, t)) => (b, .inr (.inl (j, k, t)))
  | .inr (.inr (.inl ((b, i), k, t))) => (b, .inr (.inr (.inl (i, k, t))))
  | .inr (.inr (.inr (.inl ((b, j), (_, q), t)))) => (b, .inr (.inr (.inr (.inl (j, q, t)))))
  | .inr (.inr (.inr (.inr (.inl ((b, i), (_, q), t))))) =>
      (b, .inr (.inr (.inr (.inr (.inl (i, q, t))))))
  | .inr (.inr (.inr (.inr (.inr (b, q))))) => (b, .inr (.inr (.inr (.inr (.inr q)))))

variable [DecidableEq β]

theorem blockMat_ne_zero {K : Type*} {H : Matrix K Q F2} {x : β × K} {y : β × Q} :
    blockMat β H x y ≠ 0 ↔ y.1 = x.1 ∧ H x.2 y.2 ≠ 0 := by
  unfold blockMat
  split_ifs with hb <;> simp [hb]

/-- A measuring schedule on every block is a measuring schedule of the register. -/
theorem isMeasuringCSS_block [Fintype β] [Fintype Q] {HX : Matrix A Q F2} {τX : A → Q → Fin S}
    {HZ : Matrix B Q F2} {τZ : B → Q → Fin S} (h : IsMeasuringCSS HX HZ τX τZ) :
    IsMeasuringCSS (blockMat β HX) (blockMat β HZ) (blockSched β τX) (blockSched β τZ) := by
  obtain ⟨⟨⟨x1, x2⟩, ⟨z1, z2⟩, xz⟩, he⟩ := h
  refine ⟨⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro j q q' h1 h2 h3
    rw [blockMat_ne_zero] at h1 h2
    exact Prod.ext (h1.1.trans h2.1.symm) (x1 _ _ _ h1.2 h2.2 h3)
  · intro q j j' h1 h2 h3
    rw [blockMat_ne_zero] at h1 h2
    exact Prod.ext (h1.1.symm.trans h2.1) (x2 _ _ _ h1.2 h2.2 h3)
  · intro j q q' h1 h2 h3
    rw [blockMat_ne_zero] at h1 h2
    exact Prod.ext (h1.1.trans h2.1.symm) (z1 _ _ _ h1.2 h2.2 h3)
  · intro q j j' h1 h2 h3
    rw [blockMat_ne_zero] at h1 h2
    exact Prod.ext (h1.1.symm.trans h2.1) (z2 _ _ _ h1.2 h2.2 h3)
  · intro q i j h1 h2
    rw [blockMat_ne_zero] at h1 h2
    exact xz _ _ _ h1.2 h2.2
  · rintro ⟨b, i⟩ ⟨b', j⟩
    by_cases hb : b' = b
    · subst hb
      convert he i j using 1
      refine (card_bij (fun q _ => (b', q)) (fun q hq => ?_) (fun q _ q' _ hq => ?_)
        fun y hy => ?_).symm
      · simp only [mem_filter, mem_univ, true_and, blockMat_ne_zero] at hq ⊢
        exact ⟨hq.1, hq.2.1, hq.2.2⟩
      · exact (Prod.ext_iff.1 hq).2
      · simp only [mem_filter, mem_univ, true_and, blockMat_ne_zero] at hy
        exact ⟨y.2, by simpa using ⟨hy.1.2, hy.2.1.2, hy.2.2⟩, Prod.ext hy.1.1.symm rfl⟩
    · rw [filter_eq_empty_iff.2, card_empty]
      · exact Even.zero
      · rintro y - ⟨h1, h2, -⟩
        rw [blockMat_ne_zero] at h1 h2
        exact hb (h2.1.symm.trans h1.1)

section Sums

variable [Fintype β]

theorem sum_blockMat_col {K : Type*} [Fintype K] (H : Matrix K Q F2) (b : β) (q : Q)
    (p : β × K → Prop) [DecidablePred p] (f : β × K → F2) :
    (∑ x, if blockMat β H x (b, q) ≠ 0 ∧ p x then f x else 0) =
      ∑ j, if H j q ≠ 0 ∧ p (b, j) then f (b, j) else 0 := by
  rw [Fintype.sum_prod_type]
  refine (Fintype.sum_eq_single b fun b' hb' => sum_eq_zero fun j _ => ite_eq_right fun h =>
    hb' (blockMat_ne_zero.1 h.1).1.symm).trans ?_
  simp [blockMat_ne_zero]

theorem sum_blockMat_row {K : Type*} [Fintype Q] (H : Matrix K Q F2) (b : β) (j : K)
    (p : β × Q → Prop) [DecidablePred p] (f : β × Q → F2) :
    (∑ y, if blockMat β H (b, j) y ≠ 0 ∧ p y then f y else 0) =
      ∑ q, if H j q ≠ 0 ∧ p (b, q) then f (b, q) else 0 := by
  rw [Fintype.sum_prod_type]
  refine (Fintype.sum_eq_single b fun b' hb' => sum_eq_zero fun j _ => ite_eq_right fun h =>
    hb' (blockMat_ne_zero.1 h.1).1).trans ?_
  simp [blockMat_ne_zero]

end Sums

/-- The part of a frame of the register on the block `b`. -/
def blockFrame (f : SecFrame (β × Q) (β × A) (β × B)) (b : β) : SecFrame Q A B :=
  ⟨fun q => f.d (b, q), fun j => f.a (b, j), fun i => f.b (b, i)⟩

variable [Fintype β] [Fintype Q] [Fintype A] [Fintype B]

/-- **The Pauli frame of a round on all blocks** is that of every block. -/
theorem blockFrame_roundFrame (HA : Matrix A Q F2) (τA : A → Q → Fin S) (HB : Matrix B Q F2)
    (τB : B → Q → Fin S) (e : β → SecLoc Q A B S T → F2 × F2) (t : Fin T) (d₀ : β × Q → F2)
    (n : ℕ) (h : n < S + 1) (b : β) :
    blockFrame (roundFrame (blockMat β HA) (blockSched β τA) (blockMat β HB) (blockSched β τB)
      (fun l => e (blockOf l).1 (blockOf l).2) t d₀ n h) b =
      roundFrame HA τA HB τB (e b) t (fun q => d₀ (b, q)) n h := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [roundFrame, roundFrame, ← ih (Nat.lt_of_succ_lt h)]
    refine SecFrame.ext ?_ ?_ ?_ <;> funext x <;>
      simp only [blockFrame, idleStep, gateStep, sum_blockMat_col, sum_blockMat_row] <;> rfl

end Blocks

section Outcomes

variable {Q A B : Type*} [Fintype Q] [DecidableEq Q] [Fintype A] [DecidableEq A] [Fintype B]
  {S D : ℕ}

/-- The outcome of the check `j` in the round `t` of a history, when the data have the error `d₀`
at the beginning of the round. -/
def roundOut (H : Matrix A Q F2) (τ : A → Q → Fin S) (x : ExtLoc Q A S D → F2) (t : Fin D)
    (d₀ : Q → F2) (j : A) : F2 :=
  (∑ q, H j q * (d₀ q + ∑ k with k.val ≤ (τ j q).val, x (.inl (q, k, t)))) + x (.inr (.inl (j, t)))

/-- The errors on the measured ancillas at the end of a round. -/
theorem roundFrame_a_eq_roundOut (HA : Matrix A Q F2) (τA : A → Q → Fin S) (HB : Matrix B Q F2)
    (τB : B → Q → Fin S) (e : SecLoc Q A B S D → F2 × F2) (t : Fin D) (d₀ : Q → F2) :
    (roundFrame HA τA HB τB e t d₀ S (Nat.lt_succ_self S)).a =
      roundOut HA τA (secVec HA τA HB τB e) t d₀ := by
  funext j
  rw [roundFrame_a_last, roundOut]

/-- The errors on the data at the end of a round. -/
theorem roundFrame_d_eq_roundFlip (HA : Matrix A Q F2) (τA : A → Q → Fin S) (HB : Matrix B Q F2)
    (τB : B → Q → Fin S) (e : SecLoc Q A B S D → F2 × F2) (t : Fin D) (d₀ : Q → F2) (q : Q) :
    (roundFrame HA τA HB τB e t d₀ S (Nat.lt_succ_self S)).d q =
      d₀ q + roundFlip (secVec HA τA HB τB e) q t := by
  rw [roundFrame_d, roundFlip, filter_true_of_mem fun k _ => Nat.le_of_lt_succ k.isLt]

omit [DecidableEq Q] [Fintype A] [DecidableEq A] in
/-- **The outcomes of a window** are those of its rounds, whose data have the error at the beginning
of the window and the errors of its earlier rounds. -/
theorem measured_winVec {s T : ℕ} (h : s + T ≤ D) (H : Matrix A Q F2) (τ : A → Q → Fin S)
    (x : ExtLoc Q A S D → F2) (o m : Q → F2) (i : Fin T) (j : A) :
    measured H τ (winVec h x o m) i j = roundOut H τ x ⟨s + i, by omega⟩
      (fun q => o q + ∑ r : Fin D with s ≤ r.val ∧ r.val < s + i, roundFlip x q r) j := by
  rw [measured, roundOut]
  congr 1
  refine sum_congr rfl fun q _ => congrArg _ ?_
  have h1 : dataBefore (winVec h x o m) i q = (if 0 < i.val then o q else 0) +
      ∑ r : Fin D with s ≤ r.val ∧ r.val < s + i, roundFlip x q r := by
    simp only [dataBefore, roundFlip_winVec, sum_add_distrib]
    rw [add_comm]
    congr 1
    · by_cases hi : 0 < i.val
      · rw [ite_eq_left hi, sum_eq_single (⟨0, i.pos⟩ : Fin T)
          (fun k _ hk => ite_eq_right fun h0 => hk (Fin.ext h0))
          fun h0 => absurd (mem_filter.2 ⟨mem_univ (⟨0, i.pos⟩ : Fin T), hi⟩) h0]
        simp
      · rw [ite_eq_right hi]
        exact sum_eq_zero fun k hk => absurd (mem_filter.1 hk).2 (by omega)
    · refine sum_bij (fun (k : Fin T) _ => (⟨s + k, by omega⟩ : Fin D)) (fun k hk => ?_)
        (fun k _ k' _ hkk => ?_) (fun r hr => ?_) fun _ _ => rfl
      · have := (mem_filter.1 hk).2
        exact mem_filter.2 ⟨mem_univ _, by simp, by simpa using this⟩
      · have := congrArg Fin.val hkk
        exact Fin.ext (by simpa using this)
      · obtain ⟨h3, h4⟩ := (mem_filter.1 hr).2
        exact ⟨⟨r.val - s, by omega⟩, mem_filter.2 ⟨mem_univ _, by simp; omega⟩,
          Fin.ext (by simp; omega)⟩
  have h2 : (∑ k : Fin (S + 1) with k.val ≤ (τ j q).val,
      if i.val = 0 ∧ k.val = 0 then o q else 0) = if 0 < i.val then 0 else o q := by
    by_cases hi : i.val = 0
    · rw [sum_eq_single (0 : Fin (S + 1))
        (fun k _ hk => ite_eq_right fun h0 => hk (Fin.ext h0.2)) (by simp)]
      simp [hi]
    · simp [hi, Nat.pos_of_ne_zero hi]
  rw [h1]
  simp only [winVec, sum_add_distrib]
  rw [h2]
  split_ifs <;> ring

end Outcomes

/-! ## The computation with its extraction circuits -/

section Run

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob] {S D : ℕ}

variable (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S)

/-- **The outcomes of the `X`-type checks** of the block `b` in the round `t`: the errors on the
data are those since the last teleportation of the block. -/
def outP (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (e : RegLoc β Q Cp Cb S D → Pauli2)
    (t : Fin D) (b : β) : Cp → F2 :=
  roundOut Pp.H τp (phaseVec Pp.H τp Pb.H τb fun l => e (.inl (b, l))) t
    fun q => startErr e (fun P => P.1.2) b (start act b t) q +
      ∑ r : Fin D with start act b t ≤ r.val ∧ r.val < t.val,
        roundFlip (phaseVec Pp.H τp Pb.H τb fun l => e (.inl (b, l))) q r

/-- **The outcomes of the `Z`-type checks** of the block `b` in the round `t`. -/
def outB (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (e : RegLoc β Q Cp Cb S D → Pauli2)
    (t : Fin D) (b : β) : Cb → F2 :=
  roundOut Pb.H τb (bitSecVec Pp.H τp Pb.H τb fun l => e (.inl (b, l))) t
    fun q => startErr e (fun P => P.1.1) b (start act b t) q +
      ∑ r : Fin D with start act b t ≤ r.val ∧ r.val < t.val,
        roundFlip (bitSecVec Pp.H τp Pb.H τb fun l => e (.inl (b, l))) q r

omit [Fintype β] [DecidableEq β] in
/-- The last teleportation before a round of a window is that before the window. -/
theorem start_add_eq (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (b : β) {t i : ℕ}
    (hi : start act b t + i ≤ t) : start act b (start act b t + i) = start act b t := by
  induction t with
  | zero =>
    obtain rfl : i = 0 := by simpa [start] using hi
    rfl
  | succ t ih =>
    by_cases h : act t b
    · have h1 : start act b (t + 1) = t + 1 := ite_eq_left h
      rw [h1] at hi ⊢
      obtain rfl : i = 0 := by omega
      exact h1
    · have h1 : start act b (t + 1) = start act b t := ite_eq_right h
      rw [h1] at hi ⊢
      by_cases h2 : start act b t + i = t + 1
      · rw [h2, h1]
      · exact ih (by omega)

omit [Fintype β] [DecidableEq β] [DecidableEq Cb] in
/-- **The controller decodes the outcomes of the circuit**: the outcomes that `histEst` and
`decodeOut` give to the decoders are `outP` and `outB`, for every window. -/
theorem measured_phaseWin (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    (e : RegLoc β Q Cp Cb S D → Pauli2) (b : β) {t T : ℕ} (h : start act b t + T ≤ D) (i : Fin T)
    (hi : start act b t + i ≤ t) :
    measured Pp.H τp (phaseWin Pp.H τp Pb.H τb e b (start act b t) T h) i =
      outP Pp τp Pb τb act e ⟨start act b t + i, by omega⟩ b := by
  funext j
  rw [phaseWin, measured_winVec, outP]
  simp only [start_add_eq act b hi]

omit [Fintype β] [DecidableEq β] [DecidableEq Cp] in
theorem measured_bitWin (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    (e : RegLoc β Q Cp Cb S D → Pauli2) (b : β) {t T : ℕ} (h : start act b t + T ≤ D) (i : Fin T)
    (hi : start act b t + i ≤ t) :
    measured Pb.H τb (bitWin Pp.H τp Pb.H τb e b (start act b t) T h) i =
      outB Pp τp Pb τb act e ⟨start act b t + i, by omega⟩ b := by
  funext j
  rw [bitWin, measured_winVec, outB]
  simp only [start_add_eq act b hi]

omit [Fintype β] [DecidableEq β] [DecidableEq Cp] in
theorem measured_finalWin (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    (e : RegLoc β Q Cp Cb S D → Pauli2) (b : β) (i : Fin (D - start act b D)) :
    measured Pb.H τb (finalWin Pp τp Pb τb act e b) i =
      outB Pp τp Pb τb act e ⟨start act b D + i, by omega⟩ b := by
  funext j
  rw [finalWin, measured_winVec, outB]
  simp only [start_add_eq act b (show start act b D + i.val ≤ D by omega)]

/-- **The computation with its circuits**: in step `t` a noisy extraction round on all blocks, with
the fault operators `F t`, `G t` and the outcomes `mP t`, `mB t`, and then the teleportations. -/
noncomputable def circRun (C : CSSCode Q) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    (steps : ∀ t, Step ({b // act t b} × Q))
    (F G : ℕ → ℕ → Pauli (Wire (β × Q) (β × Cp) (β × Cb))) (mP : ℕ → β × Cp → F2)
    (mB : ℕ → β × Cb → F2) (Ψ₀ : (β × Q → F2) → ℂ) : ℕ → (β × Q → F2) → ℂ
  | 0 => Ψ₀
  | t + 1 => onPart (blockSplit Q (act t))
      ((steps t).apply (blockCSS {b // act t b} C).toStabCode)
      (extractionRound (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H) (blockSched β τb)
        (F t) (G t) (mP t) (mB t) (circRun C act steps F G mP mB Ψ₀ t))

/-- The errors of the extraction circuits of all blocks. -/
def regErr (e : RegLoc β Q Cp Cb S D → Pauli2) :
    CSSLoc (β × Q) (β × Cp) (β × Cb) S D → Pauli2 := fun l => e (.inl (blockOf l))

variable {Pp τp Pb τb}

omit [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q] [Fintype Cp] [DecidableEq Cp]
  [Fintype Cb] [DecidableEq Cb] in
theorem bitErr_regErr (e : RegLoc β Q Cp Cb S D → Pauli2) : bitErr (regErr e) =
    fun l => bitErr (fun l' => e (.inl ((blockOf l).1, l'))) (blockOf l).2 := by
  funext l
  rcases l with ⟨⟨b, q⟩, k, t⟩ | ⟨⟨b, q⟩, k, t⟩ | ⟨⟨b, q⟩, k, t⟩ | ⟨⟨b, j⟩, ⟨b', q⟩, t⟩ |
    ⟨⟨b, j⟩, ⟨b', q⟩, t⟩ | ⟨b, q⟩ <;> rfl

theorem exists_unit_of_toSymp_eq {W : Type*} [Fintype W] [DecidableEq W] {P R : Pauli W}
    (h : P.toSymp = R.toSymp) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ Pauli.toMatrix R = c • Pauli.toMatrix P := by
  obtain ⟨a, rfl⟩ := GenPauli.toSymp_eq_iff.1 h
  refine ⟨Complex.I ^ a.val, by simp, ?_⟩
  rw [map_mul, Pauli.toMatrix_scalar, Matrix.smul_mul, Matrix.one_mul]

/-- **A noisy extraction round on all blocks**, on a code state with the error `v`: the errors on
the data grow by `roundErr`, and the outcomes are determined. -/
theorem extractionRound_block {C : CSSCode Q} (hC : IsCodeOf C Pp Pb)
    (hτ : IsMeasuringCSS Pp.H Pb.H τp τb) {e : RegLoc β Q Cp Cb S D → Pauli2} {t : Fin D}
    {F G : ℕ → Pauli (Wire (β × Q) (β × Cp) (β × Cb))}
    (hFG : RoundFaults (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H) (blockSched β τb)
      (regErr e) t F G) (v : Symp (β × Q) F2) {χ : (β × Q → F2) → ℂ}
    (hχ : χ ∈ (blockCSS β C).toStabCode.codeSpace) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ mP mB, extractionRound (blockMat β Pp.H) (blockSched β τp)
        (blockMat β Pb.H) (blockSched β τb) F G mP mB
        (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ) =
      if (∀ b, (fun j => mP (b, j)) = roundOut Pp.H τp (phaseVec Pp.H τp Pb.H τb
            fun l => e (.inl (b, l))) t fun q => Symp.z v (b, q)) ∧
          ∀ b, (fun j => mB (b, j)) = roundOut Pb.H τb (bitSecVec Pp.H τp Pb.H τb
            fun l => e (.inl (b, l))) t fun q => Symp.x v (b, q) then
        c • (Pauli.toMatrix (GenPauli.ofSymp (roundErr Pp τp Pb τb e t)) *ᵥ
          (Pauli.toMatrix (GenPauli.ofSymp v) *ᵥ χ)) else 0 := by
  have hz := fun b => blockFrame_roundFrame Pp.H τp Pb.H τb
    (fun b => phaseErr fun l => e (.inl (b, l))) t (Symp.z v) S (Nat.lt_succ_self S) b
  have hx := fun b => blockFrame_roundFrame Pb.H τb Pp.H τp
    (fun b => bitErr fun l => e (.inl (b, l))) t (Symp.x v) S (Nat.lt_succ_self S) b
  rw [← bitErr_regErr e] at hx
  change ∀ b, blockFrame (roundFrame _ _ _ _ (phaseErr (regErr e)) _ _ _ _) b = _ at hz
  obtain ⟨c, hc, h⟩ := extractionRound_eq (isMeasuringCSS_block (β := β) hτ)
    (C := blockCSS β C) (fun i => mem_blockCSS_X.2 fun b => blockRow_mem hC.rowp i.1 b i.2)
    (fun j => mem_blockCSS_Z.2 fun b => blockRow_mem hC.rowb j.1 b j.2) hFG v hχ
  set gz := roundFrame (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H) (blockSched β τb)
    (phaseErr (regErr e)) t (Symp.z v) S (Nat.lt_succ_self S)
  set gx := roundFrame (blockMat β Pb.H) (blockSched β τb) (blockMat β Pp.H) (blockSched β τp)
    (bitErr (regErr e)) t (Symp.x v) S (Nat.lt_succ_self S)
  have hsymp : (GenPauli.ofSymp (roundErr Pp τp Pb τb e t) * GenPauli.ofSymp v :
      Pauli (β × Q)).toSymp = (GenPauli.ofSymp (Symp.mk gx.d gz.d) : Pauli (β × Q)).toSymp := by
    rw [GenPauli.toSymp_mul, GenPauli.toSymp_ofSymp, GenPauli.toSymp_ofSymp,
      GenPauli.toSymp_ofSymp, roundErr, dite_eq_left t.isLt]
    refine sympExt ?_ ?_ <;> funext ⟨b, q⟩
    · refine Eq.trans ?_ (congrFun (congrArg SecFrame.d (hx b)) q).symm
      rw [roundFrame_d_eq_roundFlip, add_comm]
      rfl
    · refine Eq.trans ?_ (congrFun (congrArg SecFrame.d (hz b)) q).symm
      rw [roundFrame_d_eq_roundFlip, add_comm]
      rfl
  obtain ⟨u, hu, hR⟩ := exists_unit_of_toSymp_eq hsymp
  refine ⟨c * u, by rw [norm_mul, hc, hu, one_mul], fun mP mB => ?_⟩
  have h1 : mP = gz.a ↔ ∀ b, (fun j => mP (b, j)) = roundOut Pp.H τp (phaseVec Pp.H τp Pb.H τb
      fun l => e (.inl (b, l))) t fun q => Symp.z v (b, q) := by
    have h2 : ∀ b, (fun j => gz.a (b, j)) = roundOut Pp.H τp (phaseVec Pp.H τp Pb.H τb
        fun l => e (.inl (b, l))) t fun q => Symp.z v (b, q) := fun b =>
      (congrArg SecFrame.a (hz b)).trans (roundFrame_a_eq_roundOut _ _ _ _ _ _ _)
    simp only [← h2, funext_iff, Prod.forall]
  have h3 : mB = gx.a ↔ ∀ b, (fun j => mB (b, j)) = roundOut Pb.H τb (bitSecVec Pp.H τp Pb.H τb
      fun l => e (.inl (b, l))) t fun q => Symp.x v (b, q) := by
    have h2 : ∀ b, (fun j => gx.a (b, j)) = roundOut Pb.H τb (bitSecVec Pp.H τp Pb.H τb
        fun l => e (.inl (b, l))) t fun q => Symp.x v (b, q) := fun b =>
      (congrArg SecFrame.a (hx b)).trans (roundFrame_a_eq_roundOut _ _ _ _ _ _ _)
    simp only [← h2, funext_iff, Prod.forall]
  rw [h]
  refine if_congr (and_congr h1 h3) ?_ rfl
  rw [hR, toMatrix_mulVec_toMatrix, Matrix.smul_mulVec, smul_smul]

/-- **The computation with its circuits is the computation of the model** (Gottesman
`1310.2984v3`, Sections 3–7). If the noise makes no decoding fail, the outcomes of the extraction
circuits are determined on every branch of the teleportations: they are `outP` and `outB`, which
the controller decodes (`measured_phaseWin`, `measured_bitWin`). On these outcomes the state of
the register is that of `regRun`, where every round is a Pauli error, up to a phase. -/
theorem circRun_eq {C : CSSCode Q} (hC : IsCodeOf C Pp Pb)
    (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    {decP : ∀ T, Decoder (spacetime Pp T)} {decB : ∀ T, Decoder (spacetime Pb T)}
    {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)] {e : RegLoc β Q Cp Cb S D → Pauli2}
    {steps : ∀ t, Step ({b // act t b} × Q)} (hf : Follows Pp τp Pb τb decP decB act e steps)
    (hgood : ¬ RunFail Pp τp Pb τb decP decB act e)
    (hU : ∀ t, ∀ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace,
      (steps t).U *ᵥ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace)
    (hF : ∀ t, FaultSupports (steps t).G (steps t).Mx (steps t).Mz (steps t).Cf)
    {F G : ℕ → ℕ → Pauli (Wire (β × Q) (β × Cp) (β × Cb))}
    (hFG : ∀ t : Fin D, RoundFaults (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H)
      (blockSched β τb) (regErr e) t (F t) (G t))
    {Ψ₀ : (β × Q → F2) → ℂ} (hΨ₀ : Ψ₀ ∈ (blockCSS β C).toStabCode.codeSpace) {n : ℕ}
    (hn : n ≤ D) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ mP mB, circRun Pp τp Pb τb C act steps F G mP mB Ψ₀ n =
      if ∀ t : Fin D, t.val < n → ∀ b,
          (fun j => mP t (b, j)) = outP Pp τp Pb τb act e t b ∧
            (fun j => mB t (b, j)) = outB Pp τp Pb τb act e t b then
        c • regRun (regSteps C Pp τp Pb τb act e steps) Ψ₀ n else 0 := by
  have hK : ∀ t (c : ℂ) χ, (steps t).apply (blockCSS {b // act t b} C).toStabCode (c • χ) =
      c • (steps t).apply (blockCSS {b // act t b} C).toStabCode χ := fun t c χ => by
    rw [Step.apply, Step.apply, Matrix.mulVec_smul, teleBranch_smul]
  have hP := fun t => onPart_smul (blockSplit Q (act t)) (hK t)
  have hP0 : ∀ t, onPart (blockSplit Q (act t))
      ((steps t).apply (blockCSS {b // act t b} C).toStabCode) 0 = 0 := fun t => by
    have := hP t 0 0
    rwa [zero_smul, zero_smul] at this
  have hE0 : ∀ t mP mB, extractionRound (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H)
      (blockSched β τb) (F t) (G t) mP mB 0 = 0 := fun t mP mB => by
    have := extractionRound_smul (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H)
      (blockSched β τb) (F t) (G t) mP mB 0 0
    rwa [zero_smul, zero_smul] at this
  induction n with
  | zero => exact ⟨1, norm_one, fun mP mB => by simp [circRun, regRun]⟩
  | succ n ih =>
    obtain ⟨c, hc, ih⟩ := ih (Nat.le_of_succ_le hn)
    obtain ⟨z, hz, hrun⟩ := regRun_of_not_runFail hC hf hgood hU hF hΨ₀ (Nat.le_of_succ_le hn)
    have hstep : regRun (regSteps C Pp τp Pb τb act e steps) Ψ₀ (n + 1) =
        onPart (blockSplit Q (act n)) ((steps n).apply (blockCSS {b // act n b} C).toStabCode)
          (Pauli.toMatrix (GenPauli.ofSymp (roundErr Pp τp Pb τb e n)) *ᵥ
            regRun (regSteps C Pp τp Pb τb act e steps) Ψ₀ n) := rfl
    by_cases h0 : z = 0
    · rw [h0, zero_smul] at hrun
      refine ⟨1, norm_one, fun mP mB => ?_⟩
      rw [hstep, circRun, ih, hrun, smul_zero, ite_self, hE0, mulVec_zero, hP0, smul_zero,
        ite_self]
    obtain ⟨c', hc', hround⟩ := extractionRound_block hC hτ (hFG ⟨n, hn⟩)
      (regFrame (regSteps C Pp τp Pb τb act e steps) n) (hz h0).2
    refine ⟨c * c', by rw [norm_mul, hc, hc', one_mul], fun mP mB => ?_⟩
    have hoP : ∀ b, (roundOut Pp.H τp (phaseVec Pp.H τp Pb.H τb fun l => e (.inl (b, l)))
        ⟨n, hn⟩ fun q => Symp.z (regFrame (regSteps C Pp τp Pb τb act e steps) n) (b, q)) =
        outP Pp τp Pb τb act e ⟨n, hn⟩ b := fun b =>
      congrArg _ (funext fun q => (regFrame_apply hf b q (Nat.le_of_succ_le hn)).2)
    have hoB : ∀ b, (roundOut Pb.H τb (bitSecVec Pp.H τp Pb.H τb fun l => e (.inl (b, l)))
        ⟨n, hn⟩ fun q => Symp.x (regFrame (regSteps C Pp τp Pb τb act e steps) n) (b, q)) =
        outB Pp τp Pb τb act e ⟨n, hn⟩ b := fun b =>
      congrArg _ (funext fun q => (regFrame_apply hf b q (Nat.le_of_succ_le hn)).1)
    simp only [hoP, hoB, ← forall_and] at hround
    have hcond : (∀ t : Fin D, t.val < n + 1 → ∀ b,
        (fun j => mP t (b, j)) = outP Pp τp Pb τb act e t b ∧
          (fun j => mB t (b, j)) = outB Pp τp Pb τb act e t b) ↔
        (∀ t : Fin D, t.val < n → ∀ b,
          (fun j => mP t (b, j)) = outP Pp τp Pb τb act e t b ∧
            (fun j => mB t (b, j)) = outB Pp τp Pb τb act e t b) ∧
        ∀ b, (fun j => mP n (b, j)) = outP Pp τp Pb τb act e ⟨n, hn⟩ b ∧
          (fun j => mB n (b, j)) = outB Pp τp Pb τb act e ⟨n, hn⟩ b := by
      refine ⟨fun h => ⟨fun t ht => h t (Nat.lt_succ_of_lt ht), h ⟨n, hn⟩ (Nat.lt_succ_self n)⟩,
        fun h t ht => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with h1 | h1
      · exact h.1 t h1
      · obtain rfl : t = ⟨n, hn⟩ := Fin.ext h1
        exact h.2
    rw [circRun, ih, hstep]
    by_cases h1 : ∀ t : Fin D, t.val < n → ∀ b,
        (fun j => mP t (b, j)) = outP Pp τp Pb τb act e t b ∧
          (fun j => mB t (b, j)) = outB Pp τp Pb τb act e t b
    · rw [ite_eq_left h1, hrun, smul_smul, extractionRound_smul, hround]
      by_cases h2 : ∀ b, (fun j => mP n (b, j)) = outP Pp τp Pb τb act e ⟨n, hn⟩ b ∧
          (fun j => mB n (b, j)) = outB Pp τp Pb τb act e ⟨n, hn⟩ b
      · rw [ite_eq_left h2, ite_eq_left (hcond.2 ⟨h1, h2⟩), hP, hP, Matrix.mulVec_smul, hP,
          smul_smul, smul_smul]
        congr 1
        ring
      · rw [ite_eq_right h2, ite_eq_right fun h => h2 (hcond.1 h).2, smul_zero, hP0]
    · rw [ite_eq_right h1, ite_eq_right fun h => h1 (hcond.1 h).1, hE0, hP0]

variable (Pp τp Pb τb) in
/-- **The output of the computation with its circuits is exact under the noise `e`**: as
`ExactOutput`, for the state of `circRun`, all Pauli faults of the extraction circuits with the
errors `e` and all their outcomes `mP`, `mB`. The outcomes `outP`, `outB` have probability one on
every branch of the teleportations, all others probability zero. -/
def CircuitExactOutput (C : CSSCode Q) (decP : ∀ T, Decoder (spacetime Pp T))
    (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    (e : RegLoc β Q Cp Cb S D → Pauli2) : Prop :=
  ∀ steps : ∀ t, Step ({b // act t b} × Q), Follows Pp τp Pb τb decP decB act e steps →
    (∀ t, ∀ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace,
      (steps t).U *ᵥ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace) →
    (∀ t, FaultSupports (steps t).G (steps t).Mx (steps t).Mz (steps t).Cf) →
    ∀ F G : ℕ → ℕ → Pauli (Wire (β × Q) (β × Cp) (β × Cb)),
      (∀ t : Fin D, RoundFaults (blockMat β Pp.H) (blockSched β τp) (blockMat β Pb.H)
        (blockSched β τb) (regErr e) t (F t) (G t)) →
    ∀ Ψ₀ ∈ (blockCSS β C).toStabCode.codeSpace, ∃ z : ℂ,
      (z ≠ 0 → ∀ t < D, (steps t).out ∈ Symp.dual (blockCSS {b // act t b} C).toStabCode.hat) ∧
      ∀ {V : Type} [DecidableEq V] (g : (β × Q → F2) → V),
        (∀ y, ∀ c ∈ (blockCSS β C).C_X, g (y + c) = g y) → ∀ v mP mB,
        ∑ y with g (decodeOut Pp τp Pb τb decB act e y) = v,
            ‖circRun Pp τp Pb τb C act steps F G mP mB Ψ₀ D
              (y + fun x => outErr Pp τp Pb τb e x.1 x.2)‖ ^ 2 =
          if ∀ t : Fin D, ∀ b, (fun j => mP t (b, j)) = outP Pp τp Pb τb act e t b ∧
              (fun j => mB t (b, j)) = outB Pp τp Pb τb act e t b then
            ‖z‖ ^ 2 * ∑ y with g y = v,
              ‖regIdeal (regSteps C Pp τp Pb τb act e steps) Ψ₀ D y‖ ^ 2 else 0

/-- The output of the circuits is exact when no window fails, the last ones included. -/
theorem circuitExactOutput_of_good {C : CSSCode Q} (hC : IsCodeOf C Pp Pb)
    (hτ : IsMeasuringCSS Pp.H Pb.H τp τb)
    {decP : ∀ T, Decoder (spacetime Pp T)} {decB : ∀ T, Decoder (spacetime Pb T)}
    {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)] {e : RegLoc β Q Cp Cb S D → Pauli2}
    (hrun : ¬ RunFail Pp τp Pb τb decP decB act e)
    (hgood : ∀ b, ¬ FinalFail Pp τp Pb τb decB act e b) (hlast : ∀ b, start act b D < D) :
    CircuitExactOutput Pp τp Pb τb C decP decB act e := by
  intro steps hf hU hF F G hFG Ψ₀ hΨ₀
  obtain ⟨z, hz0, hz⟩ := exactOutput_of_good hC hrun hgood hlast steps hf hU hF Ψ₀ hΨ₀
  obtain ⟨c, hc, h⟩ := circRun_eq hC hτ hf hrun hU hF hFG hΨ₀ le_rfl
  refine ⟨z, hz0, fun {V} _ g hg v mP mB => ?_⟩
  rw [h]
  simp only [Fin.is_lt, true_implies]
  split_ifs
  · simp only [Pi.smul_apply, norm_smul, hc, one_mul]
    exact hz g hg v
  · simp

omit [DecidableEq Q] [DecidableEq Cp] [DecidableEq Cb] in
/-- Every noise `e` is realized by Pauli faults of the circuits: the hypothesis on the faults in
`CircuitExactOutput` is not empty. -/
theorem exists_roundFaults (HX : Matrix Cp Q F2) (τX : Cp → Q → Fin S) (HZ : Matrix Cb Q F2)
    (τZ : Cb → Q → Fin S) (e : CSSLoc Q Cp Cb S D → Pauli2) :
    ∃ F G : ℕ → ℕ → Pauli (Wire Q Cp Cb),
      ∀ t : Fin D, RoundFaults HX τX HZ τZ e t (F t) (G t) := by
  refine ⟨fun t k => if h : t < D ∧ k < S + 1 then GenPauli.ofSymp (wireSymp
      (idleStep (bitErr e) ⟨t, h.1⟩ ⟨k, h.2⟩ ⟨0, 0, 0⟩)
      (idleStep (phaseErr e) ⟨t, h.1⟩ ⟨k, h.2⟩ ⟨0, 0, 0⟩)) else 1,
    fun t k => if h : t < D then GenPauli.ofSymp (wireSymp
      (gateStep HZ τZ HX τX (bitErr e) ⟨t, h⟩ k ⟨0, 0, 0⟩)
      (gateStep HX τX HZ τZ (phaseErr e) ⟨t, h⟩ k ⟨0, 0, 0⟩)) else 1,
    fun t => ⟨fun k => ?_, fun k _ => ?_⟩⟩
  · beta_reduce
    rw [dite_eq_left (And.intro t.isLt k.isLt), GenPauli.toSymp_ofSymp]
  · beta_reduce
    rw [dite_eq_left t.isLt, GenPauli.toSymp_ofSymp]

end Run

section Overhead

variable (F : CSSLDPCFamily)

/-- **Measuring schedules exist** for every block of a CSS LDPC family with codes, at every depth
`S ≥ 2 max r c`, `S > 0`. -/
theorem exists_isMeasuringCSS_of_isCodeOf {m : ℕ} {C : CSSCode (F.Q m)}
    (hC : IsCodeOf C (F.Pp m) (F.Pb m)) {S : ℕ} (hS : 0 < S) (hrc : 2 * max F.r F.c ≤ S) :
    ∃ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S),
      IsMeasuringCSS (F.Pp m).H (F.Pb m).H τp τb := by
  have hXZ : (F.Pp m).H * (F.Pb m).Hᵀ = 0 := by
    ext i j
    have h := LinearCode.mem_dual.1 (C.orth (hC.rowp i)) _ (hC.rowb j)
    rw [dotProduct_comm] at h
    exact h
  rcases Nat.eq_zero_or_pos (max F.r F.c) with h0 | h0
  · obtain ⟨hr, hc⟩ : F.r = 0 ∧ F.c = 0 := by omega
    have hz : ∀ i q, (F.Pp m).H i q = 0 := fun i q => by
      have h := hammingNorm_eq_zero.1 (Nat.le_zero.1 ((F.hrowp m i).trans hr.le))
      exact congrFun h q
    have hz' : ∀ i q, (F.Pb m).H i q = 0 := fun i q => by
      have h := hammingNorm_eq_zero.1 (Nat.le_zero.1 ((F.hrowb m i).trans hr.le))
      exact congrFun h q
    exact ⟨fun _ _ => ⟨0, hS⟩, fun _ _ => ⟨0, hS⟩,
      ⟨⟨fun i q _ h => absurd (hz i q) h, fun q i _ h => absurd (hz i q) h⟩,
        ⟨fun i q _ h => absurd (hz' i q) h, fun q i _ h => absurd (hz' i q) h⟩,
        fun q i _ h => absurd (hz i q) h⟩, fun i j => by simp [hz]⟩
  · exact F.exists_isMeasuringCSS m hXZ h0 (le_max_left _ _) (le_max_right _ _) hrc

open scoped Classical in
/-- **Gottesman's constant-overhead theorem for a computation with extraction circuits** (Gottesman
`1310.2984v3`, Main Theorem, Sections 3–7). As `constant_overhead_teleported_output`, and the
syndrome extraction is a circuit: fresh ancillas, one `CNOT` for every nonzero entry of the checks,
with a schedule that measures them (`IsMeasuringCSS`; it exists for
`S ≥ 2 max r c`, see `exists_isMeasuringCSS_of_isCodeOf`), Pauli faults at all locations, and
measurements of the ancillas, whose outcomes the controller decodes. The factories remain a
hypothesis: their size, and the errors of the ancillas that they deliver. -/
theorem constant_overhead_circuit_output {C : ∀ m, CSSCode (F.Q m)}
    (hC : ∀ m, IsCodeOf (C m) (F.Pp m) (F.Pb m)) (S κ : ℕ) {α β A Cf b a ε η p : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) (hβ : 0 ≤ β) (hA : 0 ≤ A) (hCf : 0 ≤ Cf) (hb : 0 ≤ b)
    (hαb : α * b < 1) (ha : 0 ≤ a)
    (hε0 : 0 < ε) (hε1 : ε ≤ 1) (hη : 0 < η) (hp0 : 0 ≤ p) (hp : p < histThreshold F S) :
    ∃ W₀ : ℕ, ∀ W D : ℕ, W₀ ≤ W → (D : ℝ) ≤ A * (W : ℝ) ^ β →
      ∃ m : ℕ, F.k m ≤ W ∧ (W : ℝ) ^ α < F.n m ∧ (F.n m : ℝ) ≤ F.γ * (W : ℝ) ^ α ∧
        ((F.spacetimeFamily 0).physQubits κ m W : ℝ) +
            2 * facQubits Cf b a (F.n m) (ancTarget ε (2 * (D + 1) ^ 2)) ≤ (κ / F.R + η) * W ∧
        ∀ (τp : F.Cp m → F.Q m → Fin S) (τb : F.Cb m → F.Q m → Fin S)
          (decP : ∀ T, Decoder (spacetime (F.Pp m) T))
          (decB : ∀ T, Decoder (spacetime (F.Pb m) T)),
          IsMeasuringCSS (F.Pp m).H (F.Pb m).H τp τb →
          (∀ T, (decP T).IsClusterHalving) → (∀ T, (decB T).IsClusterHalving) →
        ∀ act : ℕ → Fin ((F.spacetimeFamily 0).numBlocks m W) → Prop,
          (∀ t, #(univ.filter (act t)) ≤ 2) → 0 < D → (∀ b, ¬ act (D - 1) b) →
        ∀ {w : Finset (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
            (F.Cb m) S D) → ℝ} {δ : ℝ},
          IsNearLS w (fun _ => p) δ → δ ≤ 2 * D * ancTarget ε (2 * (D + 1) ^ 2) →
        ∀ {adv : Finset (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
            (F.Cb m) S D) → (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
            (F.Cb m) S D → Pauli2) → ℝ},
          (∀ ω e, 0 ≤ adv ω e) → (∀ ω, ∑ e, adv ω e = 1) →
          ∑ ω, ∑ e, (if ¬ CircuitExactOutput (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
            (regRealize ω e) then w ω * adv ω e else 0) ≤ ε := by
  obtain ⟨W₀, hW₀⟩ := constant_overhead_decoding F S κ hα0 hα1 hβ hA hCf hb hαb ha hε0 hε1 hη hp0 hp
  refine ⟨W₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hn1, hn2, hspace, h⟩ := hW₀ W D hW hD
  exact ⟨m, hk, hn1, hn2, hspace, fun τp τb decP decB hτ hdP hdB act hact hDpos hlast w δ hw hδ
    adv ha0 ha1 => (sum_event_le hw.nonneg ha0 fun e hR hE =>
      circuitExactOutput_of_good (hC m) hτ hR hE (start_lt_of_last hDpos hlast)).trans
        (h τp τb decP decB hdP hdB act hact hw hδ ha0 ha1)⟩

end Overhead

end ConstantOverheadProtocol
