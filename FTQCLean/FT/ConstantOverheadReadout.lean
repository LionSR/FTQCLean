/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverheadProtocol

/-!
# Constant-overhead fault tolerance: the final readout and the output distribution

`FTQCLean.FT.ConstantOverheadProtocol` computes the state of the register after `D` steps of noisy
memory and teleported gates. At the end all blocks are measured in the `Z` basis. This measurement
is the transversal readout that closes the last window of every block, so it is decoded like the
Bell measurements. This file proves that the decoded outcomes then have the distribution of the
ideal computation.

* `finalWin`, `FinalFail`, `prob_finalFail_le`: the last window of a block and the probability that
  its decoding fails.
* `decodeOut`: the corrected outcome of the final measurement.
* `sum_decodeOut_eq`: if no window fails, every logical function of the corrected outcome has the
  distribution of the ideal computation, on every branch of the earlier measurements.
* `AnyFail`, `constant_overhead_decoding`: all windows are decoded except with probability `ε`.
* `constant_overhead_teleported`: **constant overhead**, for every `CSSLDPCFamily` with codes
  (`IsCodeOf`), at the block size of `exists_block_size`. Soundness of the teleported gates and the
  decoding of the waiting blocks are proved, not assumed.
* `constant_overhead_teleported_output`: **the constant-overhead theorem for the output
  distribution**. `FTQCLean.FT.ConstantOverheadExtractionRegister` proves it with the extraction
  circuits in place of their Pauli errors.

The gates of the last step would leave no round for the last window, so the last step is a round
without gates. A measurement in another basis is a gate before the `Z` measurement.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
`arXiv:1310.2984v3`, Sections 3–7.
-/

open Finset Matrix PauliFrame PauliFrame.ECCircuit ConstantOverhead ConstantOverheadCircuit
  ConstantOverheadCSS ConstantOverheadTeleport ConstantOverheadMemory

namespace ConstantOverheadProtocol

section Readout

variable {β Q Cp Cb Op Ob : Type} [Fintype β] [DecidableEq β] [Fintype Q] [DecidableEq Q]
  [Fintype Cp] [DecidableEq Cp] [Fintype Cb] [DecidableEq Cb] [Fintype Op] [Fintype Ob] {S D : ℕ}

omit [Fintype β] [DecidableEq β] in
theorem start_add_sub (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (b : β) (D : ℕ) :
    start act b D + (D - start act b D) = D := by
  have := start_le act b D
  omega

variable (Pp : DistProblem Cp Op Q) (τp : Cp → Q → Fin S) (Pb : DistProblem Cb Ob Q)
  (τb : Cb → Q → Fin S)

/-- The flips of the final `Z` measurement of the block `b`. -/
def outErr (e : RegLoc β Q Cp Cb S D → Pauli2) (b : β) (q : Q) : F2 :=
  bitSecVec Pp.H τp Pb.H τb (fun l => e (.inl (b, l))) (.inr (.inr q))

/-- **The bit flips of the last window** of the block `b`, from its last teleportation to the final
measurement. -/
def finalWin (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    (e : RegLoc β Q Cp Cb S D → Pauli2) (b : β) : ExtLoc Q Cb S (D - start act b D) → F2 :=
  winVec (start_add_sub act b D).le (bitSecVec Pp.H τp Pb.H τb fun l => e (.inl (b, l)))
    (startErr e (fun P => P.1.1) b (start act b D)) (outErr Pp τp Pb τb e b)

/-- The decoding of the final measurement of the block `b` fails. -/
def FinalFail (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop)
    [∀ t, DecidablePred (act t)] (e : RegLoc β Q Cp Cb S D → Pauli2) (b : β) : Prop :=
  Pb.L *ᵥ readout (finalWin Pp τp Pb τb act e b) + stL Pb.L (D - start act b D) *ᵥ
    (decB _).decode (physDet Pb.H τb (finalWin Pp τp Pb τb act e b)) ≠ 0

instance (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop)
    [∀ t, DecidablePred (act t)] (e : RegLoc β Q Cp Cb S D → Pauli2) (b : β) :
    Decidable (FinalFail Pp τp Pb τb decB act e b) := by
  unfold FinalFail; infer_instance

omit [Fintype β] in
/-- The flipped bits of the last window are in the spreads of the faulty locations. -/
theorem support_finalWin_subset (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (b : β)
    (ω : Finset (RegLoc β Q Cp Cb S D)) (e : RegLoc β Q Cp Cb S D → Pauli2) :
    F2.support (bitVec Pb.H τb (finalWin Pp τp Pb τb act (regRealize ω e) b)) ⊆
      eventFaultPath (winSpread (bitSpread Pp.H τp Pb.H τb) b (start act b D)
        (D - start act b D) (start_add_sub act b D).le) ω := by
  have hω : ∀ l, regRealize ω e l ≠ 0 → l ∈ ω := fun l hl => by
    by_contra hn
    exact hl (ite_eq_right hn)
  have key : ∀ y : Bit Q Cb (D - start act b D), shiftBit (start_add_sub act b D).le y ∈
      F2.support (bitVec Pb.H τb (bitSecVec Pp.H τp Pb.H τb fun l => regRealize ω e (.inl (b, l))))
      → y ∈ eventFaultPath (winSpread (bitSpread Pp.H τp Pb.H τb) b (start act b D)
        (D - start act b D) (start_add_sub act b D).le) ω := by
    intro y h1
    obtain ⟨l, hl, hly⟩ := mem_eventFaultPath.1 (support_bit_subset Pp.H τp Pb.H τb _ h1)
    exact mem_eventFaultPath.2 ⟨.inl (b, l), hω _ (mem_filter.1 hl).2, by simpa [winSpread]⟩
  intro y hy
  rcases mem_support_bitVec_winVec _ hy with h1 | ⟨q, rfl, h1⟩ | ⟨q, rfl, h1⟩
  · exact key y h1
  · unfold startErr at h1
    split_ifs at h1 with hs
    · refine mem_eventFaultPath.2 ⟨_, hω _ fun h0 => h1 (by rw [h0]; rfl), ?_⟩
      simp only [winSpread]
      rw [ite_eq_left (by simp; omega)]
      exact mem_singleton_self _
    · exact absurd rfl h1
  · refine key _ ?_
    rw [F2.mem_support]
    have hlast : ¬ start act b D + (D - start act b D) < D := by
      rw [start_add_sub]; exact lt_irrefl D
    simpa [shiftBit, bitVec, hlast, outErr] using h1

variable {Pp τp Pb τb}

/-- **The final measurement of one block** is decoded except with the Peierls probability. -/
theorem prob_finalFail_le {decB : ∀ T, Decoder (spacetime Pb T)}
    (hdecB : ∀ T, (decB T).IsClusterHalving) {r c d : ℕ}
    (hrowp : ∀ j, hammingNorm (Pp.H.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Pp.H.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Pb.H.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Pb.H.col q) ≤ c)
    (hdb : Pb.DistGE d) (hd1 : 1 ≤ d) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    {w : Finset (RegLoc β Q Cp Cb S D) → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ => p)
    {κ : Finset (RegLoc β Q Cp Cb S D) → (RegLoc β Q Cp Cb S D → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hp1 : ((secK r c S + 2 : ℕ) : ℝ) * p ≤ 1)
    (hr : spRate (secK r c S + 2) (secM r c) p < peierlsThreshold ((r + 1) * max c 2)) (b : β) :
    ∑ ω, ∑ e, (if FinalFail Pp τp Pb τb decB act (regRealize ω e) b
        then w ω * κ ω e else 0) ≤
      peierlsBlockFail (Fintype.card (Bit Q Cb D)) ((r + 1) * max c 2) d
        (spRate (secK r c S + 2) (secM r c) p) := by
  have hq0 := spRate_nonneg (secK r c S + 2) (secM r c) hp0
  have hΔ : 1 ≤ (r + 1) * max c 2 :=
    Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega))
  have h := prob_logicalFail_of_spread_le Pb τb (hdecB (D - start act b D)) hrowb hcolb hdb hd1 hw
    hκ0 hκ1 (fun ω e => finalWin Pp τp Pb τb act (regRealize ω e) b)
    (winSpread (bitSpread Pp.H τp Pb.H τb) b (start act b D) _ (start_add_sub act b D).le)
    (fun ω e => support_finalWin_subset Pp τp Pb τb act b ω e) (secM_pos r c)
    (card_winSpread_le (secM_pos r c) (card_bitSpread_le hrowp hcolb τp τb) b _)
    (card_filter_mem_winSpread_le (card_filter_bitSpread_le hrowp hcolp hrowb hcolb τp τb) b _)
    hp0 hp1 ((peierlsRatio_lt_one_iff hΔ hq0).2 hr)
  exact h.trans (peierlsBlockFail_mono_vol (d := d)
    (card_bit_mono (Q := Q) (C := Cb) (Nat.sub_le D (start act b D))) hΔ hq0 hr)

variable (Pp τp Pb τb) in
/-- **The corrected outcome** of the final measurement: the outcome `y` plus, on every block, the
estimate of its flips from the syndromes of the last window and the syndrome of `y`. The noise `e`
enters only through the outcomes of the extraction rounds (`measured_finalWin`). -/
def decodeOut (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop)
    [∀ t, DecidablePred (act t)] (e : RegLoc β Q Cp Cb S D → Pauli2) (y : β × Q → F2) :
    β × Q → F2 := fun x =>
  y x + totalData (D - start act x.1 D) ((decB _).decode
    (detOf (measured Pb.H τb (finalWin Pp τp Pb τb act e x.1))
      (Pb.H *ᵥ fun q => y (x.1, q)))) x.2

private theorem f2_cases : ∀ a : F2, a = 0 ∨ a = 1 := by decide

omit [Fintype Cb] [DecidableEq Cb] in
/-- A state of the code space has amplitude only on strings with trivial `Z` syndromes. -/
theorem mulVec_eq_zero_of_mem_codeSpace {C : CSSCode Q} {H : Matrix Cb Q F2}
    (hH : ∀ j, H j ∈ C.C_Z) {Ψ : (β × Q → F2) → ℂ}
    (hΨ : Ψ ∈ (blockCSS β C).toStabCode.codeSpace) {y : β × Q → F2} (hy : Ψ y ≠ 0) (b : β) :
    H *ᵥ (fun q => y (b, q)) = 0 := by
  funext j
  set v : β × Q → F2 := fun x => if x.1 = b then H j x.2 else 0 with hv
  have hmem : (GenPauli.ofSymp (Symp.mk 0 v) : Pauli (β × Q)) ∈ (blockCSS β C).toStabCode := by
    refine ⟨?_, ?_, rfl⟩
    · exact (blockCSS β C).C_X.zero_mem
    · exact mem_blockCSS_Z.2 fun b' => blockRow_mem hH b b' j
  have h1 := congrFun (hΨ _ hmem) y
  rw [toMatrix_mulVec_apply] at h1
  have h2 : v ⬝ᵥ y = (H *ᵥ fun q => y (b, q)) j := by
    simp only [hv, dotProduct, mulVec, Fintype.sum_prod_type, ite_mul, zero_mul]
    rw [Fintype.sum_eq_single b fun b' hb' => by simp [hb']]
    simp
  simp only [GenPauli.ofSymp_x, GenPauli.ofSymp_z, GenPauli.ofSymp_phase, Symp.x_mk, Symp.z_mk,
    add_zero, h2, AddChar.map_zero_eq_one, one_mul] at h1
  have h3 : sgn ((H *ᵥ fun q => y (b, q)) j) = 1 := mul_right_cancel₀ hy (h1.trans (one_mul _).symm)
  rcases f2_cases ((H *ᵥ fun q => y (b, q)) j) with h0 | h0
  · exact h0
  · rw [h0, sgn_one] at h3
    norm_num at h3

/-- **The corrected outcome is the ideal one up to an `X` stabilizer** when no last window fails:
for the outcome `y + m + x(f)`, where `y` is a string of a code state, `f` the final error of the
register and `m` the flips of the measurement. -/
theorem decodeOut_eq {C : CSSCode Q} (hC : IsCodeOf C Pp Pb)
    {decP : ∀ T, Decoder (spacetime Pp T)} {decB : ∀ T, Decoder (spacetime Pb T)}
    {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)] {e : RegLoc β Q Cp Cb S D → Pauli2}
    {steps : ∀ t, Step ({b // act t b} × Q)} (hf : Follows Pp τp Pb τb decP decB act e steps)
    (hgood : ∀ b, ¬ FinalFail Pp τp Pb τb decB act e b) (hlast : ∀ b, start act b D < D)
    {y : β × Q → F2} (hy : ∀ b, Pb.H *ᵥ (fun q => y (b, q)) = 0) :
    ∃ c ∈ (blockCSS β C).C_X, decodeOut Pp τp Pb τb decB act e
      (y + ((fun x => outErr Pp τp Pb τb e x.1 x.2) +
        Symp.x (regFrame (regSteps C Pp τp Pb τb act e steps) D))) = y + c := by
  set f := Symp.x (regFrame (regSteps C Pp τp Pb τb act e steps) D) with hfdef
  have hr : ∀ b, (fun q => outErr Pp τp Pb τb e b q + f (b, q)) =
      readout (finalWin Pp τp Pb τb act e b) := by
    intro b
    funext q
    rw [finalWin, readout_winVec _ (Nat.sub_pos_of_lt (hlast b)), hfdef,
      (regFrame_apply hf b q le_rfl).1]
    simp only [start_add_sub]
    ring
  refine ⟨fun x => readout (finalWin Pp τp Pb τb act e x.1) x.2 +
    totalData (D - start act x.1 D) ((decB _).decode
      (physDet Pb.H τb (finalWin Pp τp Pb τb act e x.1))) x.2, mem_blockCSS_X.2 fun b => ?_, ?_⟩
  · have hg := not_not.1 (hgood b)
    rw [stL_mulVec, ← mulVec_add] at hg
    exact hC.kerb _ hg
  · funext x
    have hs : (Pb.H *ᵥ fun q =>
        (y + ((fun x : β × Q => outErr Pp τp Pb τb e x.1 x.2) + f)) (x.1, q)) =
        Pb.H *ᵥ readout (finalWin Pp τp Pb τb act e x.1) := by
      rw [← hr x.1]
      have h1 : (fun q => (y + ((fun x : β × Q => outErr Pp τp Pb τb e x.1 x.2) + f)) (x.1, q)) =
          (fun q => y (x.1, q)) + fun q => outErr Pp τp Pb τb e x.1 q + f (x.1, q) := rfl
      rw [h1, mulVec_add, hy, zero_add]
    rw [decodeOut, hs, ← physDet_eq_detOf]
    have h2 := congrFun (hr x.1) x.2
    simp only [Pi.add_apply] at h2 ⊢
    rw [h2, add_assoc]

omit [DecidableEq β] [DecidableEq Q] in
theorem norm_sgn (a : F2) : ‖sgn a‖ = 1 := by
  rcases f2_cases a with h | h <;> simp [h, sgn_one]

/-- **The corrected outcomes have the ideal distribution**: for a logical function `g` of the
outcomes (constant on the cosets of the `X` stabilizers), the final measurement of the state
`z • P(f) Φ`, with flips `m`, gives `g = v` with `|z| ^ 2` times the probability in the state
`Φ`. -/
theorem sum_decodeOut_eq {C : CSSCode Q} (hC : IsCodeOf C Pp Pb)
    {decP : ∀ T, Decoder (spacetime Pp T)} {decB : ∀ T, Decoder (spacetime Pb T)}
    {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)] {e : RegLoc β Q Cp Cb S D → Pauli2}
    {steps : ∀ t, Step ({b // act t b} × Q)} (hf : Follows Pp τp Pb τb decP decB act e steps)
    (hgood : ∀ b, ¬ FinalFail Pp τp Pb τb decB act e b) (hlast : ∀ b, start act b D < D)
    {Φ : (β × Q → F2) → ℂ} (hΦ : Φ ∈ (blockCSS β C).toStabCode.codeSpace) (z : ℂ) {V : Type*}
    [DecidableEq V] {g : (β × Q → F2) → V}
    (hg : ∀ y, ∀ c ∈ (blockCSS β C).C_X, g (y + c) = g y) (v : V) :
    ∑ y with g (decodeOut Pp τp Pb τb decB act e y) = v,
        ‖(z • (Pauli.toMatrix (GenPauli.ofSymp
          (regFrame (regSteps C Pp τp Pb τb act e steps) D)) *ᵥ Φ))
            (y + fun x => outErr Pp τp Pb τb e x.1 x.2)‖ ^ 2 =
      ‖z‖ ^ 2 * ∑ y with g y = v, ‖Φ y‖ ^ 2 := by
  set f := regFrame (regSteps C Pp τp Pb τb act e steps) D with hfdef
  set m : β × Q → F2 := fun x => outErr Pp τp Pb τb e x.1 x.2 with hm
  rw [sum_filter, sum_filter, mul_sum,
    ← Equiv.sum_comp (Equiv.addRight (m + Symp.x f))]
  refine sum_congr rfl fun y _ => ?_
  have hamp : (z • (Pauli.toMatrix (GenPauli.ofSymp f) *ᵥ Φ)) (y + (m + Symp.x f) + m) =
      z * (sgn (Symp.z f ⬝ᵥ y) * Φ y) := by
    have h1 : y + (m + Symp.x f) + m + Symp.x f = y := by
      rw [show y + (m + Symp.x f) + m + Symp.x f =
        y + ((m + Symp.x f) + (m + Symp.x f)) by abel, F2.vec_add_self, add_zero]
    rw [Pi.smul_apply, smul_eq_mul, toMatrix_mulVec_apply]
    simp only [GenPauli.ofSymp_x, GenPauli.ofSymp_z, GenPauli.ofSymp_phase,
      AddChar.map_zero_eq_one, one_mul, h1]
  rw [Equiv.coe_addRight, hamp, norm_mul, norm_mul, norm_sgn, one_mul, mul_pow]
  by_cases hy : Φ y = 0
  · simp [hy]
  · obtain ⟨c, hc, hdec⟩ := decodeOut_eq hC hf hgood hlast
      fun b => mulVec_eq_zero_of_mem_codeSpace hC.rowb hΦ hy b
    rw [hdec, hg y c hc]
    split_ifs <;> simp

variable (Pp τp Pb τb) in
/-- **The output of the computation is exact under the noise `e`**: for all teleportations that
follow `e` and the decoders (as in `Exact`) and every initial code state, on every branch of the
earlier measurements, every logical function `g` of the corrected outcomes of the final `Z`
measurement has the distribution of the ideal computation. The outcome is `y` with the probability
of `y + m` in the state of the register, `m` the flips of the measurement; `‖z‖ ^ 2` is the weight
of the branch. If it is not zero, the decoded Bell outcomes are logical operators. -/
def ExactOutput (C : CSSCode Q) (decP : ∀ T, Decoder (spacetime Pp T))
    (decB : ∀ T, Decoder (spacetime Pb T)) (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)]
    (e : RegLoc β Q Cp Cb S D → Pauli2) : Prop :=
  ∀ steps : ∀ t, Step ({b // act t b} × Q), Follows Pp τp Pb τb decP decB act e steps →
    (∀ t, ∀ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace,
      (steps t).U *ᵥ χ ∈ (blockCSS {b // act t b} C).toStabCode.codeSpace) →
    (∀ t, FaultSupports (steps t).G (steps t).Mx (steps t).Mz (steps t).Cf) →
    ∀ Ψ₀ ∈ (blockCSS β C).toStabCode.codeSpace, ∃ z : ℂ,
      (z ≠ 0 → ∀ t < D, (steps t).out ∈ Symp.dual (blockCSS {b // act t b} C).toStabCode.hat) ∧
      ∀ {V : Type} [DecidableEq V] (g : (β × Q → F2) → V),
        (∀ y, ∀ c ∈ (blockCSS β C).C_X, g (y + c) = g y) → ∀ v : V,
        ∑ y with g (decodeOut Pp τp Pb τb decB act e y) = v,
            ‖regRun (regSteps C Pp τp Pb τb act e steps) Ψ₀ D
              (y + fun x => outErr Pp τp Pb τb e x.1 x.2)‖ ^ 2 =
          ‖z‖ ^ 2 * ∑ y with g y = v, ‖regIdeal (regSteps C Pp τp Pb τb act e steps) Ψ₀ D y‖ ^ 2

/-- The output is exact when no window fails, the last ones included. -/
theorem exactOutput_of_good {C : CSSCode Q} (hC : IsCodeOf C Pp Pb)
    {decP : ∀ T, Decoder (spacetime Pp T)} {decB : ∀ T, Decoder (spacetime Pb T)}
    {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)] {e : RegLoc β Q Cp Cb S D → Pauli2}
    (hrun : ¬ RunFail Pp τp Pb τb decP decB act e)
    (hgood : ∀ b, ¬ FinalFail Pp τp Pb τb decB act e b) (hlast : ∀ b, start act b D < D) :
    ExactOutput Pp τp Pb τb C decP decB act e := by
  intro steps hf hU hF Ψ₀ hΨ₀
  obtain ⟨z, hz, h⟩ := regRun_of_not_runFail hC hf hrun hU hF hΨ₀ le_rfl
  refine ⟨z, fun h0 => (hz h0).1, fun {V} _ g hg v => ?_⟩
  rw [h]
  by_cases h0 : z = 0
  · simp [h0]
  · exact sum_decodeOut_eq hC hf hgood hlast (hz h0).2 z hg v

variable (Pp τp Pb τb) in
/-- **The decoding of a window fails**: of one before a teleportation or of a last one. -/
def AnyFail (decP : ∀ T, Decoder (spacetime Pp T)) (decB : ∀ T, Decoder (spacetime Pb T))
    (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] (e : RegLoc β Q Cp Cb S D → Pauli2) : Prop :=
  RunFail Pp τp Pb τb decP decB act e ∨ ∃ b, FinalFail Pp τp Pb τb decB act e b

open scoped Classical in
/-- **All windows are decoded, the last ones included**, except with probability
`N (Peierls_p + Peierls_b) + |β| Peierls_b + δ`. -/
theorem prob_anyFail_le {decP : ∀ T, Decoder (spacetime Pp T)}
    (hdecP : ∀ T, (decP T).IsClusterHalving) {decB : ∀ T, Decoder (spacetime Pb T)}
    (hdecB : ∀ T, (decB T).IsClusterHalving) {r c d : ℕ}
    (hrowp : ∀ j, hammingNorm (Pp.H.row j) ≤ r) (hcolp : ∀ q, hammingNorm (Pp.H.col q) ≤ c)
    (hrowb : ∀ j, hammingNorm (Pb.H.row j) ≤ r) (hcolb : ∀ q, hammingNorm (Pb.H.col q) ≤ c)
    (hdp : Pp.DistGE d) (hdb : Pb.DistGE d) (hd1 : 1 ≤ d)
    (act : ℕ → β → Prop) [∀ t, DecidablePred (act t)] {N : ℕ}
    (hN : #(univ.filter fun x : Fin D × β => act x.1 x.2) ≤ N)
    {w : Finset (RegLoc β Q Cp Cb S D) → ℝ} {p δ : ℝ} (hw : IsNearLS w (fun _ => p) δ)
    {κ : Finset (RegLoc β Q Cp Cb S D) → (RegLoc β Q Cp Cb S D → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) (hκ1 : ∀ ω, ∑ e, κ ω e = 1) (hp0 : 0 ≤ p)
    (hp1 : ((secK r c S + 2 : ℕ) : ℝ) * p ≤ 1)
    (hr : spRate (secK r c S + 2) (secM r c) p < peierlsThreshold ((r + 1) * max c 2)) :
    ∑ ω, ∑ e, (if AnyFail Pp τp Pb τb decP decB act (regRealize ω e) then w ω * κ ω e else 0) ≤
      N * (peierlsBlockFail (Fintype.card (Bit Q Cp D)) ((r + 1) * max c 2) d
          (spRate (secK r c S + 2) (secM r c) p) +
        peierlsBlockFail (Fintype.card (Bit Q Cb D)) ((r + 1) * max c 2) d
          (spRate (secK r c S + 2) (secM r c) p)) +
        Fintype.card β * peierlsBlockFail (Fintype.card (Bit Q Cb D)) ((r + 1) * max c 2) d
          (spRate (secK r c S + 2) (secM r c) p) + δ := by
  obtain ⟨v, δ', hv, hδ0, hδ, hwv⟩ := hw.dom
  have h1 := prob_runFail_le Pp τp Pb τb hdecP hdecB hrowp hcolp hrowb hcolb hdp hdb hd1 act hN
    (isNearLS_of_isLocalStochastic hv le_rfl) hκ0 hκ1 hp0 hp1 hr
  rw [add_zero] at h1
  have h2 := fun b => prob_finalFail_le (Pp := Pp) (τp := τp) (τb := τb) hdecB hrowp hcolp hrowb
    hcolb hdb hd1 act hv hκ0 hκ1 hp0 hp1 hr b
  have h3 := sum_le_sum fun b (_ : b ∈ (univ : Finset β)) => h2 b
  rw [sum_const, card_univ, nsmul_eq_mul, sum_comm, sum_congr rfl fun ω _ => sum_comm] at h3
  have hvκ : ∀ ω e, 0 ≤ v ω * κ ω e := fun ω e => mul_nonneg (hv.nonneg ω) (hκ0 ω e)
  refine le_trans ?_ (add_le_add (add_le_add h1 h3) hδ)
  have h4 : ∑ ω, δ' ω = ∑ ω, ∑ e, δ' ω * κ ω e := by simp only [← mul_sum, hκ1, mul_one]
  rw [h4, ← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun ω _ => ?_
  rw [← sum_add_distrib, ← sum_add_distrib]
  refine sum_le_sum fun e _ => ?_
  have hd := mul_nonneg (hδ0 ω) (hκ0 ω e)
  have hle := mul_le_mul_of_nonneg_right (hwv ω) (hκ0 ω e)
  have hnn : ∀ b ∈ (univ : Finset β), 0 ≤ (if FinalFail Pp τp Pb τb decB act (regRealize ω e) b
      then v ω * κ ω e else 0) := fun b _ => by split_ifs; exacts [hvκ ω e, le_rfl]
  have hs := sum_nonneg hnn
  by_cases hR : RunFail Pp τp Pb τb decP decB act (regRealize ω e)
  · rw [ite_eq_left (c := AnyFail Pp τp Pb τb decP decB act (regRealize ω e))
      (Or.inl hR), ite_eq_left hR]
    linarith
  · rw [ite_eq_right hR]
    by_cases hE : ∃ b, FinalFail Pp τp Pb τb decB act (regRealize ω e) b
    · rw [ite_eq_left (c := AnyFail Pp τp Pb τb decP decB act (regRealize ω e))
        (Or.inr hE)]
      obtain ⟨b, hb⟩ := hE
      have := single_le_sum hnn (mem_univ b)
      rw [ite_eq_left hb] at this
      linarith
    · rw [ite_eq_right (c := AnyFail Pp τp Pb τb decP decB act (regRealize ω e))
        (not_or.2 ⟨hR, hE⟩)]
      linarith

open scoped Classical in
/-- The probability of an event that needs a failed window is at most that of a failed window. -/
theorem sum_event_le {decP : ∀ T, Decoder (spacetime Pp T)} {decB : ∀ T, Decoder (spacetime Pb T)}
    {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)]
    {w : Finset (RegLoc β Q Cp Cb S D) → ℝ} (hw : ∀ ω, 0 ≤ w ω)
    {κ : Finset (RegLoc β Q Cp Cb S D) → (RegLoc β Q Cp Cb S D → Pauli2) → ℝ}
    (hκ0 : ∀ ω e, 0 ≤ κ ω e) {E : (RegLoc β Q Cp Cb S D → Pauli2) → Prop}
    (hE : ∀ e, ¬ RunFail Pp τp Pb τb decP decB act e →
      (∀ b, ¬ FinalFail Pp τp Pb τb decB act e b) → E e) :
    ∑ ω, ∑ e, (if ¬ E (regRealize ω e) then w ω * κ ω e else 0) ≤
      ∑ ω, ∑ e, (if AnyFail Pp τp Pb τb decP decB act (regRealize ω e)
        then w ω * κ ω e else 0) := by
  refine sum_le_sum fun ω _ => sum_le_sum fun e _ => ?_
  have h0 := mul_nonneg (hw ω) (hκ0 ω e)
  by_cases h : AnyFail Pp τp Pb τb decP decB act (regRealize ω e)
  · rw [ite_eq_left h]
    split_ifs
    · exact h0
    · exact le_rfl
  · obtain ⟨h1, h2⟩ := not_or.1 h
    rw [ite_eq_right h, ite_eq_right (not_not.2 (hE _ h1 fun b hb => h2 ⟨b, hb⟩))]

omit [Fintype β] [DecidableEq β] in
/-- After a last step without gates every block has a last window with at least one round. -/
theorem start_lt_of_last {act : ℕ → β → Prop} [∀ t, DecidablePred (act t)] (hD : 0 < D)
    (hlast : ∀ b, ¬ act (D - 1) b) (b : β) : start act b D < D := by
  obtain ⟨t, rfl⟩ : ∃ t, D = t + 1 := ⟨D - 1, by omega⟩
  have h1 := hlast b
  rw [Nat.add_sub_cancel] at h1
  rw [start, ite_eq_right h1]
  exact Nat.lt_succ_of_le (start_le act b t)

end Readout

section Overhead

variable (F : CSSLDPCFamily)

open scoped Classical in
/-- **All windows of the computation are decoded**, the last ones included, except with probability
`ε`, at the block size and with the space bound of `exists_block_size`. The hypotheses on the
factories are those of `constant_overhead_teleported`. -/
theorem constant_overhead_decoding (S κ : ℕ) {α β A Cf b a ε η p : ℝ}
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
          (∀ T, (decP T).IsClusterHalving) → (∀ T, (decB T).IsClusterHalving) →
        ∀ act : ℕ → Fin ((F.spacetimeFamily 0).numBlocks m W) → Prop,
          (∀ t, #(univ.filter (act t)) ≤ 2) →
        ∀ {w : Finset (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
            (F.Cb m) S D) → ℝ} {δ : ℝ},
          IsNearLS w (fun _ => p) δ → δ ≤ 2 * D * ancTarget ε (2 * (D + 1) ^ 2) →
        ∀ {adv : Finset (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
            (F.Cb m) S D) → (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
            (F.Cb m) S D → Pauli2) → ℝ},
          (∀ ω e, 0 ≤ adv ω e) → (∀ ω, ∑ e, adv ω e = 1) →
          ∑ ω, ∑ e, (if AnyFail (F.Pp m) τp (F.Pb m) τb decP decB act (regRealize ω e)
            then w ω * adv ω e else 0) ≤ ε := by
  obtain ⟨hlt, hK1⟩ := spRate_lt_of_lt_histThreshold F hp0 hp
  have hq0 := spRate_nonneg (secK F.r F.c S + 2) (secM F.r F.c) hp0
  obtain ⟨W₀, hW₀⟩ := exists_block_size F S κ hα0 hα1 hβ hA hCf hb hαb ha hε0 hε1 hη hp0 hp
  refine ⟨W₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hn1, hn2, hspace, hfail⟩ := hW₀ W D hW hD
  refine ⟨m, hk, hn1, hn2, hspace, fun τp τb decP decB hdP hdB act hact w δ hw hδ adv
    ha0 ha1 => ?_⟩
  have hrun := prob_anyFail_le (τp := τp) (τb := τb) hdP hdB (F.hrowp m) (F.hcolp m)
    (F.hrowb m) (F.hcolb m) (F.distp m) (F.distb m) (F.hd_pos m) act (card_active_le hact) hw ha0
    ha1 hp0 hK1 hlt
  refine hrun.trans (le_trans (add_le_add ?_ hδ) hfail)
  have hp0' := peierlsBlockFail_nonneg (Δ := F.cssΔ) (d := F.d m)
    (Nat.cast_nonneg (Fintype.card (Bit (F.Q m) (F.Cp m) D))) F.cssΔ_pos hq0 hlt
  have hB0 : (0 : ℝ) ≤ (F.spacetimeFamily 0).numBlocks m W := Nat.cast_nonneg _
  rw [Fintype.card_fin]
  push_cast
  exact (add_le_add le_rfl (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hp0') hB0)).trans
    (add_mul _ _ _).ge

open scoped Classical in
/-- **Gottesman's constant-overhead theorem with noisy memory and teleported gates** (Gottesman
`1310.2984v3`, Main Theorem, Sections 3–7). Let `F` be a CSS LDPC family of constant rate and
super-logarithmic distance, with codes `C m`. Below `histThreshold F S > 0`, all sufficiently wide
computations of width `W` with `D ≤ A W ^ β` steps have a block size `n_m ≈ W ^ α` such that

* the memory and two factories of `C_f n ^ b (log (n / ε₀)) ^ a` qubits use at most `(κ / R + η) W`
  qubits, if `α b < 1`, for ancillas of failure probability `ε₀ = ancTarget ε (2 (D + 1) ^ 2)`;
* every computation in which each step is a noisy extraction round on all blocks and the
  teleportation of a gate on at most two blocks is `Exact` except with probability `ε`. The noise
  is local stochastic of rate `p` on all locations, hooks included, with arbitrary (adversarial)
  Pauli errors, up to a complete failure of probability `δ ≤ 2 D ε₀` of some of the `2 D` ancillas.

That every teleportation is decoded, also after a long wait of its blocks, is proved. The
factories are not: their size and the quality `IsNearLS` of the ancillas are hypotheses. The
extraction rounds are modelled by the Pauli errors that they leave and by their outcomes; see
`constant_overhead_circuit_output` for the circuits. -/
theorem constant_overhead_teleported {C : ∀ m, CSSCode (F.Q m)}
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
          (∀ T, (decP T).IsClusterHalving) → (∀ T, (decB T).IsClusterHalving) →
        ∀ act : ℕ → Fin ((F.spacetimeFamily 0).numBlocks m W) → Prop,
          (∀ t, #(univ.filter (act t)) ≤ 2) →
        ∀ {w : Finset (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
            (F.Cb m) S D) → ℝ} {δ : ℝ},
          IsNearLS w (fun _ => p) δ → δ ≤ 2 * D * ancTarget ε (2 * (D + 1) ^ 2) →
        ∀ {adv : Finset (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
            (F.Cb m) S D) → (RegLoc (Fin ((F.spacetimeFamily 0).numBlocks m W)) (F.Q m) (F.Cp m)
            (F.Cb m) S D → Pauli2) → ℝ},
          (∀ ω e, 0 ≤ adv ω e) → (∀ ω, ∑ e, adv ω e = 1) →
          ∑ ω, ∑ e, (if ¬ Exact (F.Pp m) τp (F.Pb m) τb (C m) decP decB act (regRealize ω e)
            then w ω * adv ω e else 0) ≤ ε := by
  obtain ⟨W₀, hW₀⟩ := constant_overhead_decoding F S κ hα0 hα1 hβ hA hCf hb hαb ha hε0 hε1 hη hp0 hp
  refine ⟨W₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hn1, hn2, hspace, h⟩ := hW₀ W D hW hD
  exact ⟨m, hk, hn1, hn2, hspace, fun τp τb decP decB hdP hdB act hact w δ hw hδ adv ha0 ha1 =>
    (sum_event_le hw.nonneg ha0 fun e hR _ steps hf hU hF Ψ₀ hΨ₀ =>
      (regRun_of_not_runFail (hC m) hf hR hU hF hΨ₀ le_rfl).imp fun _ hz => hz.2).trans
        (h τp τb decP decB hdP hdB act hact hw hδ ha0 ha1)⟩

open scoped Classical in
/-- **Gottesman's constant-overhead theorem for the output distribution** (Gottesman
`1310.2984v3`, Main Theorem, Sections 3–7). As `constant_overhead_teleported`, and at the end all
blocks are measured in the `Z` basis with noisy measurements, after at least one round without
gates. Except with probability `ε`, every logical function of the corrected outcomes has the
distribution of the ideal computation (`ExactOutput`). The hypotheses on the factories and the model
of the extraction rounds are those of `constant_overhead_teleported`. -/
theorem constant_overhead_teleported_output {C : ∀ m, CSSCode (F.Q m)}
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
          ∑ ω, ∑ e, (if ¬ ExactOutput (F.Pp m) τp (F.Pb m) τb (C m) decP decB act
            (regRealize ω e) then w ω * adv ω e else 0) ≤ ε := by
  obtain ⟨W₀, hW₀⟩ := constant_overhead_decoding F S κ hα0 hα1 hβ hA hCf hb hαb ha hε0 hε1 hη hp0 hp
  refine ⟨W₀, fun W D hW hD => ?_⟩
  obtain ⟨m, hk, hn1, hn2, hspace, h⟩ := hW₀ W D hW hD
  exact ⟨m, hk, hn1, hn2, hspace, fun τp τb decP decB hdP hdB act hact hDpos hlast w δ hw hδ
    adv ha0 ha1 => (sum_event_le hw.nonneg ha0 fun e hR hE =>
      exactOutput_of_good (hC m) hR hE (start_lt_of_last hDpos hlast)).trans
        (h τp τb decP decB hdP hdB act hact hw hδ ha0 ha1)⟩

end Overhead

end ConstantOverheadProtocol
