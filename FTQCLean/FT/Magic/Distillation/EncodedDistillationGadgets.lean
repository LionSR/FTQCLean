/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Magic.Distillation.EncodedDistillation
import FTQCLean.FT.Gadget.Teleportation.MultiBlockTeleport
import FTQCLean.FT.Gadget.Cat.VerifiedCatProtocol
import FTQCLean.Codes.Quantum.Distillation.Hilbert

/-!
# Protocol 13.4: the twirl and steps 3–7 from component gadgets

`FTQCLean.FT.Magic.Distillation.EncodedDistillation` proves the fault tolerance of encoded
magic-state distillation (Gottesman, Protocol 13.4) in the Pauli-frame model under two hypotheses:
the twirl of Section 13.5.2 (`htwirl`: after step 2 every magic block decodes to `b • Z̄`) and steps
3–7 (`PauliFrame.DistillGadget.IsEncodedDistill`). This file derives both from component gadgets, as
far as the frame model allows.

## Results

* **The twirl in Hilbert space** (`MagicTwirl.twirlT_ketBra_xzMat`): twirling `X^x Z^z |T⟩`
  gives `(1 - q) |T⟩⟨T| + q Z|T⟩⟨T|Z` with `q = 1/2` for `x = 1` and `q = z` for `x = 0`.
* **The twirl in the frame model** (`PauliFrame.twirlOut`, `PauliFrame.twirlEC`): the logical
  `X̄` component of a block is replaced by a uniformly random `Z̄` (the dephasing branch `β`);
  `PauliFrame.sum_twirlBit` checks that the frame distribution is the Hilbert-space one. For any
  code with one logical qubit (`PauliFrame.QubitLogicals`, built from any logical frame by
  `QubitLogicals.ofCoords`) and any EC gadget with the ECRP, the hypothesis `htwirl` holds for the
  twirled EC gadget (`PauliFrame.twirlEC_htwirl`), and a fault-free preparation leaves no logical
  error (`PauliFrame.twirlEC_bit_eq_zero`).
* **Protocol 13.4 without `htwirl`**: `PauliFrame.protocol134T_decodes`,
  `PauliFrame.protocol134T_isPPP`, `PauliFrame.protocol134T_isPCP`,
  `PauliFrame.protocol134T_qrm15_isPPP_isPCP`, and for every stabilizer code with one logical
  qubit and the Shor EC gadget with verified cat states,
  `PauliFrame.protocol134T_verEC_isPPP_isPCP`.
* **Steps 3–7 from three stages** (`PauliFrame.stagesDistill`,
  `PauliFrame.stagesDistill_isEncodedDistill`): a teleportation stage transferring `Z̄` patterns
  from the magic blocks to the data blocks (`GateGadget.IsZTransfer`, steps 3–5), the
  non-destructive measurement of the `X`-type generators of the distillation code with the
  non-destructive MCP of eq. (12.30) (step 6), and a decoding stage (`DecodeGadget.IsDecode`,
  step 7) give `IsEncodedDistill`: the acceptance criterion `b ∈ C_X⊥` comes from
  `form (Z̄^{b}) (X̄^{x}) = b · x` (`PauliFrame.form_zPat_xPat`). Hence
  `PauliFrame.protocol134Stages_isPPP_isPCP`: Protocol 13.4 satisfies PPP and PCP with neither
  `htwirl` nor `IsEncodedDistill` assumed. The stage hypotheses are met by ideal stages
  (`idealTelStage_isZTransfer`, `idealSynStage_isNDMCP`, `idealDecStage_isDecode`).

## What remains

* The frame twirl is defined through the ideal decoder: the dephasing of the twirl is an average
  of its two Clifford branches (`1` and `X̄ R̄_{π/4}†`) and is not a branchwise Pauli-frame
  operation, so it cannot be obtained from the frame actions of the two Clifford gadgets; its
  justification is the Hilbert-space theorem `MagicTwirl.twirlT_ketBra_xzMat`.
* `GateGadget.IsZTransfer` for the concrete circuit of steps 3–5 (Shor-verified `|+̄⟩` of the
  concatenated code, per-block logical `CNOT`, logical `Z̄` measurement, `S̄` correction,
  `S̄†`) is not derived from the per-block gadgets: the frame model has no semantics for the
  non-Clifford `T̄` that the magic state teleports, and the frame of the stabilizer state `|+̄⟩`
  of the concatenated code is only defined modulo its stabilizer, which `T̄` does not preserve.
  Its Hilbert-space content at the logical level is
  `DistillationHilbert.teleport_ofZ` and `DistillationHilbert.teleport_error_local`.
* The non-destructive multi-block measurement of the `X`-type generators and the decoding stage
  are not instantiated with library gadgets: the library's MCP measurement gadgets
  (`PauliFrame.repeatedMeas`) are destructive, and a decoding Clifford of the distillation code
  for `PauliFrame.blockCliffordGadget` is not constructed.

## Model

The Pauli-frame model of `FTQCLean.FT.Gadget.FrameGadgets`; frames of `m` blocks are those of
`FTQCLean.FT.Gadget.Teleportation.MultiBlockTeleport` (`blkGlue`, `blkSlice`, `blockHat`). The
distillation code of the stages is indexed by `Fin m`.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 13.5.1 (Protocol 13.4 and p. 240), Section 13.5.2 (the twirl), eq. (12.30).
-/

open Finset Matrix

/-! ### Part 1: The twirl of Pauli errors on the magic state (Hilbert space) -/

namespace MagicTwirl

open GateTeleportation

/-- The probability of a `Z` error after twirling the magic state with the Pauli error
`X^x Z^z`: `1/2` when `x = 1` (an `X` or `Y` error), and `z` otherwise. -/
noncomputable def twirlQ (x z : F2) : ℝ := if x = 1 then 1 / 2 else if z = 1 then 1 else 0

theorem xzMat_mulVec_apply (x z a : F2) (v : F2 → ℂ) :
    (xzMat x z *ᵥ v) a = (-1 : ℂ) ^ (z * (a + x)).val * v (a + x) := by
  simp only [Matrix.mulVec, dotProduct, F2.sum_eq, xzMat_apply]
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one a with rfl | rfl <;>
    simp [(F2.add_self 1)]

theorem star_magicStateT_dotProduct_xzMat (x z : F2) :
    star magicStateT ⬝ᵥ (xzMat x z *ᵥ magicStateT) *
        star (star magicStateT ⬝ᵥ (xzMat x z *ᵥ magicStateT)) = ((1 - twirlQ x z : ℝ) : ℂ) := by
  have ht : tPhase ≠ 0 := tPhase_ne_zero
  have h4 := tPhase_pow_four
  have hs := invSqrt2_sq
  simp only [dotProduct, F2.sum_eq, xzMat_mulVec_apply, Pi.star_apply, RCLike.star_def]
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one z with rfl | rfl <;>
    simp only [magicStateT_zero, magicStateT_one, map_mul, map_inv₀, star_tPhase, star_invSqrt2,
      twirlQ, map_add, map_neg, map_one, (F2.add_self 1), zero_add, add_zero, mul_zero,
      mul_one, (ZMod.val_one 2), ZMod.val_zero, pow_zero, pow_one, one_mul, inv_inv] <;>
    simp
  all_goals field_simp
  all_goals ring_nf
  all_goals first
    | exact Or.inl trivial
    | (rw [show invSqrt2 ^ 4 = (invSqrt2 ^ 2) ^ 2 by ring, hs]
       first
        | (norm_num; done)
        | (rw [show tPhase ^ 8 = (tPhase ^ 4) ^ 2 by ring, h4, Complex.I_sq]; ring))

theorem star_xzMat_mulVec_dotProduct (x z : F2) (v : F2 → ℂ) :
    star (xzMat x z *ᵥ v) ⬝ᵥ (xzMat x z *ᵥ v) = star v ⬝ᵥ v := by
  simp only [dotProduct, F2.sum_eq, Pi.star_apply, xzMat_mulVec_apply]
  rcases F2.eq_zero_or_eq_one x with rfl | rfl <;> rcases F2.eq_zero_or_eq_one z with rfl | rfl <;>
    simp [(F2.add_self 1), (ZMod.val_one 2)] <;> ring

/-- **The twirl turns every Pauli error on the magic state into a stochastic `Z` error**
(Gottesman, Section 13.5.2): twirling `X^x Z^z |T⟩` by `{1, X R_{π/4}†}` gives
`(1 - q) |T⟩⟨T| + q Z|T⟩⟨T|Z` with `q = 1/2` for an `X` or `Y` error (`x = 1`) and `q = z`
otherwise. This is the Hilbert-space content of the frame-level twirl `PauliFrame.twirlOut`: a
logical `X̄` component is replaced by a uniformly random `Z̄`. -/
theorem twirlT_ketBra_xzMat (x z : F2) :
    twirlT (pureProj (xzMat x z *ᵥ magicStateT)) =
      ((1 - twirlQ x z : ℝ) : ℂ) • pureProj magicStateT +
        (twirlQ x z : ℂ) • pureProj magicStateTPerp := by
  set v := xzMat x z *ᵥ magicStateT
  have htr : (pureProj v).trace = 1 := by
    rw [pureProj, Matrix.trace_vecMulVec, dotProduct_comm, star_xzMat_mulVec_dotProduct,
      star_magicStateT_dotProduct]
  have hF : star magicStateT ⬝ᵥ (pureProj v *ᵥ magicStateT) = ((1 - twirlQ x z : ℝ) : ℂ) := by
    have hc : star v ⬝ᵥ magicStateT = star (star magicStateT ⬝ᵥ v) := by
      simp only [dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [Matrix.pureProj_mulVec, dotProduct_smul, smul_eq_mul, hc, mul_comm]
    exact star_magicStateT_dotProduct_xzMat x z
  rw [twirlT_eq_zError htr, hF, ← pureProj_magicStateTPerp]
  push_cast
  ring_nf

end MagicTwirl

/-! ### Part 2: The twirl in the Pauli-frame model; `htwirl` derived -/

namespace PauliFrame

/-- The `Z̄` bit after the twirl of a block whose logical frame has `X̄`-coordinate `a` and
`Z̄`-coordinate `c`, in the dephasing branch `β`: `β` when there is an `X̄` component, `c`
otherwise. -/
def twirlBit (a c β : F2) : F2 := if a = 1 then β else c

/-- **The frame twirl reproduces the Hilbert-space twirl**: with the dephasing branch `β`
uniform, the probability of a `Z̄` error after the frame twirl is `MagicTwirl.twirlQ a c`, the
weight of `Z|T⟩` in `MagicTwirl.twirlT_ketBra_xzMat`. -/
theorem sum_twirlBit (a c : F2) :
    (∑ β : F2, if twirlBit a c β = 1 then (1 : ℝ) else 0) / 2 = MagicTwirl.twirlQ a c := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl <;> rcases F2.eq_zero_or_eq_one c with rfl | rfl <;>
    simp [twirlBit, MagicTwirl.twirlQ]

section Twirl

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)}

/-- **One logical qubit in the frame model**: logical operators `X̄, Z̄` in the normalizer with
`form X̄ Z̄ = 1`, such that every element `n` of the normalizer is
`form n Z̄ • X̄ + form n X̄ • Z̄` modulo the stabilizer (`k = 1`). -/
structure QubitLogicals (V : Submodule F2 (Symp ι F2)) where
  /-- The logical `X̄`. -/
  Xbar : Symp ι F2
  /-- The logical `Z̄`. -/
  Zbar : Symp ι F2
  Xbar_mem : Xbar ∈ Symp.dual V
  Zbar_mem : Zbar ∈ Symp.dual V
  form_XZ : Symp.form Xbar Zbar = 1
  decomp : ∀ n ∈ Symp.dual V, n + Symp.form n Zbar • Xbar + Symp.form n Xbar • Zbar ∈ V

theorem QubitLogicals.Zbar_notMem (Q : QubitLogicals V) : Q.Zbar ∉ V := by
  intro h
  have := Q.Xbar_mem _ h
  rw [Symp.form_comm, Q.form_XZ] at this
  exact one_ne_zero this

theorem QubitLogicals.form_ZX (Q : QubitLogicals V) : Symp.form Q.Zbar Q.Xbar = 1 := by
  rw [Symp.form_comm, Q.form_XZ]

/-- The logical `X` and `Z` of one logical qubit, as symplectic vectors. -/
def unitX : Symp Unit F2 := Symp.mk 1 0

/-- The logical `Z` of one logical qubit. -/
def unitZ : Symp Unit F2 := Symp.mk 0 1

theorem form_unitX_unitZ : Symp.form unitX unitZ = 1 := by
  simp [unitX, unitZ]

theorem eq_smul_unitX_add_smul_unitZ (a : Symp Unit F2) :
    a = Symp.form a unitZ • unitX + Symp.form a unitX • unitZ := by
  have ha : a = Symp.mk (fun _ => a (Sum.inl ())) (fun _ => a (Sum.inr ())) := by
    funext s
    rcases s with ⟨⟩ | ⟨⟩ <;> rfl
  rw [ha]
  simp only [unitX, unitZ, Symp.form_mk, Symp.smul_mk, Symp.mk_add, Symp.mk_inj]
  constructor <;> funext u <;> simp [dotProduct, Pi.smul_apply]

/-- **Every code with one logical qubit gives `QubitLogicals`**: from logical coordinates
`Λ : LogicalCoords V Unit` (for instance `LogicalCoords.ofFrame L` for a logical frame `L` of a
stabilizer code), `X̄ = Λ.lift X` and `Z̄ = Λ.lift Z`. -/
def QubitLogicals.ofCoords (Λ : LogicalCoords V Unit) : QubitLogicals V where
  Xbar := Λ.lift unitX
  Zbar := Λ.lift unitZ
  Xbar_mem := Λ.lift_mem_dual _
  Zbar_mem := Λ.lift_mem_dual _
  form_XZ := by rw [Λ.form_lift, form_unitX_unitZ]
  decomp n hn := by
    have h := Λ.add_lift_mem n hn
    have hZ : Symp.form n (Λ.lift unitZ) = Symp.form (Λ.coords n) unitZ := by
      rw [form_eq_of_add_mem (Λ.lift_mem_dual unitZ) h, Λ.form_lift]
    have hX : Symp.form n (Λ.lift unitX) = Symp.form (Λ.coords n) unitX := by
      rw [form_eq_of_add_mem (Λ.lift_mem_dual unitX) h, Λ.form_lift]
    have hsmul : ∀ (c : F2) (a : Symp Unit F2), Λ.lift (c • a) = c • Λ.lift a := by
      intro c a
      rcases F2.eq_zero_or_eq_one c with rfl | rfl <;> simp
    rw [hZ, hX, ← hsmul, ← hsmul, add_assoc, ← map_add, ← eq_smul_unitX_add_smul_unitZ]
    exact h

open Classical in
/-- The logical frame returned by the ideal decoder of radius `t` (Gottesman, Definition 10.8),
`0` when the frame is not within the correction radius of a logical frame. -/
noncomputable def decodedLogical (V : Submodule F2 (Symp ι F2)) (t : ℕ) (e : Symp ι F2) :
    Symp ι F2 :=
  if h : ∃ n ∈ Symp.dual V, Decodes V t e n then h.choose else 0

theorem decodedLogical_spec (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (2 * t + 1))
    {r : ℕ} (hr : r ≤ t) {e n : Symp ι F2} (hn : n ∈ Symp.dual V) (h : Decodes V r e n) :
    decodedLogical V t e + n ∈ V := by
  have hex : ∃ n ∈ Symp.dual V, Decodes V t e n := ⟨n, hn, h.mono hr⟩
  simp only [decodedLogical, hex, ↓reduceDIte]
  exact Decodes.add_mem_of_decodes hV hd hex.choose_spec.2 h hex.choose_spec.1 hn (by omega)

/-- **The twirl of a magic-state block in the frame model** (Gottesman, Section 13.5.2): the
logical twirl `{1, X̄ R̄_{π/4}†}` replaces the `X̄` component of the logical frame by a uniformly
random `Z̄` (the dephasing branch `β`), keeping the physical errors. The decoded logical frame
`a X̄ + c Z̄` becomes `twirlBit a c β • Z̄`. This is the frame-level description of
`MagicTwirl.twirlT_ketBra_xzMat` (`sum_twirlBit`); it cannot be obtained branch by branch from
the two Clifford branches of the twirl, since the dephasing is the average of the two branches. -/
noncomputable def twirlOut (Q : QubitLogicals V) (t : ℕ) (e : Symp ι F2) (β : F2) :
    Symp ι F2 :=
  e + Symp.form (decodedLogical V t e) Q.Zbar • Q.Xbar +
    (Symp.form (decodedLogical V t e) Q.Xbar +
      twirlBit (Symp.form (decodedLogical V t e) Q.Zbar)
        (Symp.form (decodedLogical V t e) Q.Xbar) β) • Q.Zbar

/-- **The twirled block decodes to `b • Z̄`**, with as many errors as before the twirl. -/
theorem twirlOut_decodes (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (2 * t + 1))
    (Q : QubitLogicals V) {r : ℕ} (hr : r ≤ t) {e n : Symp ι F2} (hn : n ∈ Symp.dual V)
    (h : Decodes V r e n) (β : F2) :
    Decodes V r (twirlOut Q t e β)
      (twirlBit (Symp.form n Q.Zbar) (Symp.form n Q.Xbar) β • Q.Zbar) := by
  have hspec := decodedLogical_spec hV hd hr hn h
  have hZ : Symp.form (decodedLogical V t e) Q.Zbar = Symp.form n Q.Zbar :=
    form_eq_of_add_mem Q.Zbar_mem hspec
  have hX : Symp.form (decodedLogical V t e) Q.Xbar = Symp.form n Q.Xbar :=
    form_eq_of_add_mem Q.Xbar_mem hspec
  rw [twirlOut, hZ, hX]
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨f, hf, ?_⟩
  set a := Symp.form n Q.Zbar
  set c := Symp.form n Q.Xbar
  set b := twirlBit a c β
  have hdec := Q.decomp n hn
  have key : e + a • Q.Xbar + (c + b) • Q.Zbar + f + b • Q.Zbar =
      (e + f + n) + (n + a • Q.Xbar + c • Q.Zbar) := by
    rw [add_smul]
    f2_abel
  rw [key]
  exact V.add_mem hm hdec

/-- A block at the ideal logical frame `0` is unchanged by the twirl: its `Z̄` bit is `0`. -/
theorem twirlOut_decodes_zero (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (2 * t + 1))
    (Q : QubitLogicals V) {r : ℕ} (hr : r ≤ t) {e : Symp ι F2} (h : Decodes V r e 0) (β : F2) :
    Decodes V r (twirlOut Q t e β) 0 := by
  have := twirlOut_decodes hV hd Q hr (Symp.dual V).zero_mem h β
  simpa [twirlBit] using this

variable {Φ : Type*}

/-- **Step 2 of Protocol 13.4 followed by the twirl**: an EC gadget, then the twirl of
Section 13.5.2 (a branch is a branch of the EC gadget and the dephasing outcome `β`). -/
noncomputable def twirlEC (Ec : ECGadget ι Φ) (Q : QubitLogicals V) (t : ℕ) :
    ECGadget ι (Φ × F2) where
  out e φ := twirlOut Q t (Ec.out e φ.1) φ.2
  faults φ := Ec.faults φ.1

/-- **The hypothesis `htwirl` of `FTQCLean.FT.Magic.Distillation.EncodedDistillation` holds for the
twirled EC gadget**: whatever the input, an EC gadget satisfying the ECRP followed by the twirl
leaves a block at most as many errors away as the EC gadget has faults from `b • Z̄` for some bit
`b`. -/
theorem twirlEC_htwirl (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (2 * t + 1))
    (Q : QubitLogicals V) {Ec : ECGadget ι Φ} (hEc : Ec.IsECRP V t) (e : Symp ι F2)
    (φ : Φ × F2) (hφ : (twirlEC Ec Q t).faults φ ≤ t) :
    ∃ b : F2, Decodes V ((twirlEC Ec Q t).faults φ) ((twirlEC Ec Q t).out e φ) (b • Q.Zbar) := by
  obtain ⟨f, hf, hn⟩ := hEc e φ.1 hφ
  have h : Decodes V (Ec.faults φ.1) (Ec.out e φ.1) (Ec.out e φ.1 + f) :=
    ⟨f, hf, by rw [show Ec.out e φ.1 + f + (Ec.out e φ.1 + f) = 0 by f2_abel]; exact V.zero_mem⟩
  exact ⟨_, twirlOut_decodes hV hd Q hφ hn h φ.2⟩

/-- A fault-free magic preparation leaves no logical error after EC and the twirl. -/
theorem twirlEC_good (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (2 * t + 1))
    (Q : QubitLogicals V) {Ec : ECGadget ι Φ} (hEc : Ec.IsFTEC V t) {e : Symp ι F2} (he : e ∈ V)
    (φ : Φ × F2) (hφ : (twirlEC Ec Q t).faults φ ≤ t) :
    Decodes V ((twirlEC Ec Q t).faults φ) ((twirlEC Ec Q t).out e φ) 0 := by
  have h0 : Decodes V 0 e 0 := ⟨0, by simp, by simpa using he⟩
  have h := hEc.decodes hV hd (φ := φ.1) (Symp.dual V).zero_mem h0
    (by change Ec.faults φ.1 ≤ t at hφ; omega)
  exact twirlOut_decodes_zero hV hd Q hφ h φ.2

/-- The twirled block decoding to `b • Z̄` with a fault-free preparation has `b = 0`. -/
theorem twirlEC_bit_eq_zero (hV : V ≤ Symp.dual V) {t : ℕ} (hd : DistGE V (2 * t + 1))
    (Q : QubitLogicals V) {Ec : ECGadget ι Φ} (hEc : Ec.IsFTEC V t) {e : Symp ι F2} (he : e ∈ V)
    (φ : Φ × F2) (hφ : (twirlEC Ec Q t).faults φ ≤ t) {b : F2}
    (hb : Decodes V ((twirlEC Ec Q t).faults φ) ((twirlEC Ec Q t).out e φ) (b • Q.Zbar)) :
    b = 0 := by
  have h0 := twirlEC_good hV hd Q hEc he φ hφ
  have hmem := Decodes.add_mem_of_decodes hV hd hb h0 ((Symp.dual V).smul_mem b Q.Zbar_mem)
    (Symp.dual V).zero_mem (by omega)
  rcases F2.eq_zero_or_eq_one b with hb0 | hb1
  · exact hb0
  · rw [hb1, one_smul, add_zero] at hmem
    exact absurd hmem Q.Zbar_notMem

end Twirl

/-! #### Protocol 13.4 with the twirl: no `htwirl` hypothesis -/

section Protocol134T

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t : ℕ} {κ Ψ Φm Φec : Type*}
  [Fintype κ]

/-- **Protocol 13.4 with the twirl: faults in step 1 versus later steps** (Gottesman, p. 240,
and Section 13.5.2). As `PauliFrame.protocol134_decodes`, with the EC gadget of step 2 followed
by the twirl; the hypothesis `htwirl` is now derived (`twirlEC_htwirl`). -/
theorem protocol134T_decodes (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    (Q : QubitLogicals V) {P : PrepGadget ι Φm} (hP : ∀ φ, P.faults φ = 0 → P.out φ ∈ V)
    {Ec : ECGadget ι Φec} (hEc : Ec.IsFTEC V t) {D : CSSCode κ} {G : DistillGadget κ ι Ψ}
    (hG : G.IsEncodedDistill D V t Q.Zbar) {d : ℕ} (hD : D.ZDistGE d)
    (φ : {φ : P134Faults κ Φm (Φec × F2) Ψ //
      G.Accept (p134Blocks P (twirlEC Ec Q t) φ) φ.distill})
    (hlate : φ.val.laterFaults (twirlEC Ec Q t) G ≤ t) (hbad : (φ.val.faultyPreps P).card < d) :
    Decodes V (φ.val.laterFaults (twirlEC Ec Q t) G)
      ((protocol134 P (twirlEC Ec Q t) G).out φ) 0 := by
  obtain ⟨φ, hacc⟩ := φ
  change ∑ j, (twirlEC Ec Q t).faults (φ.ec j) + G.faults φ.distill ≤ t at hlate
  have hec : ∀ j, (twirlEC Ec Q t).faults (φ.ec j) ≤ t := fun j =>
    le_trans (Finset.single_le_sum (f := fun j => (twirlEC Ec Q t).faults (φ.ec j))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)) (by omega)
  choose b hb using fun j => twirlEC_htwirl hV hd Q hEc.ecrp (P.out (φ.prep j)) (φ.ec j) (hec j)
  have hb0 : ∀ j, P.faults (φ.prep j) = 0 → b j = 0 := fun j h0 =>
    twirlEC_bit_eq_zero hV hd Q hEc (hP _ h0) (φ.ec j) (hec j) (hb j)
  have hnorm : hammingNorm b < d := by
    refine lt_of_le_of_lt (Finset.card_le_card fun j hj => ?_) hbad
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, P134Faults.faultyPreps] at hj ⊢
    exact fun h0 => hj (hb0 j h0)
  obtain ⟨hiff, hout⟩ := hG (p134Blocks P (twirlEC Ec Q t) φ) b
    (fun j => (twirlEC Ec Q t).faults (φ.ec j)) φ.distill hb hlate
  exact (hout hacc).1 (hD b (hiff.1 hacc) hnorm)

theorem protocol134T_decodes_of_le (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    (Q : QubitLogicals V) {P : PrepGadget ι Φm} (hP : ∀ φ, P.faults φ = 0 → P.out φ ∈ V)
    {Ec : ECGadget ι Φec} (hEc : Ec.IsFTEC V t) {D : CSSCode κ} {G : DistillGadget κ ι Ψ}
    (hG : G.IsEncodedDistill D V t Q.Zbar) {d : ℕ} (hD : D.ZDistGE d) (htd : t < d)
    (φ : {φ : P134Faults κ Φm (Φec × F2) Ψ //
      G.Accept (p134Blocks P (twirlEC Ec Q t) φ) φ.distill})
    (hφ : (protocol134 P (twirlEC Ec Q t) G).faults φ ≤ t) :
    Decodes V ((protocol134 P (twirlEC Ec Q t) G).faults φ)
      ((protocol134 P (twirlEC Ec Q t) G).out φ) 0 := by
  have htot : (protocol134 P (twirlEC Ec Q t) G).faults φ =
      ∑ j, P.faults (φ.val.prep j) + φ.val.laterFaults (twirlEC Ec Q t) G := by
    change ∑ j, (P.faults (φ.val.prep j) + (twirlEC Ec Q t).faults (φ.val.ec j)) +
      G.faults φ.val.distill = _
    rw [Finset.sum_add_distrib, P134Faults.laterFaults]
    ring
  have hcard := φ.val.card_faultyPreps_le P
  refine (protocol134T_decodes hV hd Q hP hEc hG hD φ (by omega) (by omega)).mono ?_
  omega

/-- **PPP for encoded distillation with the twirl** (Protocol 13.4): no hypothesis on the twirl
remains. -/
theorem protocol134T_isPPP (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    (Q : QubitLogicals V) {P : PrepGadget ι Φm} (hP : ∀ φ, P.faults φ = 0 → P.out φ ∈ V)
    {Ec : ECGadget ι Φec} (hEc : Ec.IsFTEC V t) {D : CSSCode κ} {G : DistillGadget κ ι Ψ}
    (hG : G.IsEncodedDistill D V t Q.Zbar) {d : ℕ} (hD : D.ZDistGE d) (htd : t < d) :
    (protocol134 P (twirlEC Ec Q t) G).IsPPP V t := fun φ hφ =>
  (protocol134T_decodes_of_le hV hd Q hP hEc hG hD htd φ hφ).passesFilter hV
    (Symp.dual V).zero_mem

/-- **PCP for encoded distillation with the twirl** (Protocol 13.4). -/
theorem protocol134T_isPCP (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    (Q : QubitLogicals V) {P : PrepGadget ι Φm} (hP : ∀ φ, P.faults φ = 0 → P.out φ ∈ V)
    {Ec : ECGadget ι Φec} (hEc : Ec.IsFTEC V t) {D : CSSCode κ} {G : DistillGadget κ ι Ψ}
    (hG : G.IsEncodedDistill D V t Q.Zbar) {d : ℕ} (hD : D.ZDistGE d) (htd : t < d) :
    (protocol134 P (twirlEC Ec Q t) G).IsPCP V t := fun φ hφ =>
  (protocol134T_decodes_of_le hV hd Q hP hEc hG hD htd φ hφ).mono hφ

/-- **Protocol 13.4 with the 15-qubit code and the twirl** (Gottesman, p. 240): if `Q` corrects
`t ≤ 2` errors, the encoded distillation with the twirled EC gadget satisfies PPP and PCP. -/
theorem protocol134T_qrm15_isPPP_isPCP (ht : t ≤ 2) (hV : V ≤ Symp.dual V)
    (hd : DistGE V (2 * t + 1)) (Q : QubitLogicals V) {P : PrepGadget ι Φm}
    (hP : ∀ φ, P.faults φ = 0 → P.out φ ∈ V) {Ec : ECGadget ι Φec} (hEc : Ec.IsFTEC V t)
    {G : DistillGadget {x : Fin 4 → ZMod 2 // x ≠ 0} ι Ψ}
    (hG : G.IsEncodedDistill QRM15 V t Q.Zbar) :
    (protocol134 P (twirlEC Ec Q t) G).IsPPP V t ∧
      (protocol134 P (twirlEC Ec Q t) G).IsPCP V t :=
  ⟨protocol134T_isPPP hV hd Q hP hEc hG QRM15.zDistGE_three (by omega),
    protocol134T_isPCP hV hd Q hP hEc hG QRM15.zDistGE_three (by omega)⟩

end Protocol134T

/-! #### Instance: verified Shor EC on any code with one logical qubit -/

section Instance

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] {κ Ψ Φm : Type*} [Fintype κ]

/-- **Protocol 13.4 with the twirl for every stabilizer code with one logical qubit**: steps 1–2
with any exact-when-fault-free magic preparation, the Shor EC gadget with verified cat states
(`PauliFrame.verEC`) and the twirl, and any steps 3–7 satisfying `IsEncodedDistill`; with `t`
below the `Z`-distance of `D`, PPP and PCP hold. -/
theorem protocol134T_verEC_isPPP_isPCP {S : StabCode ι} (L : S.LogicalFrame Unit) {t : ℕ}
    (hd : S.DistGE (2 * t + 1)) {P : PrepGadget ι Φm}
    (hP : ∀ φ, P.faults φ = 0 → P.out φ ∈ S.hat) {D : CSSCode κ} {G : DistillGadget κ ι Ψ}
    (hG : G.IsEncodedDistill D S.hat t
      (QubitLogicals.ofCoords (LogicalCoords.ofFrame L)).Zbar)
    {d : ℕ} (hD : D.ZDistGE d) (htd : t < d) :
    (protocol134 P (twirlEC (verEC S t) (QubitLogicals.ofCoords (LogicalCoords.ofFrame L)) t)
        G).IsPPP S.hat t ∧
      (protocol134 P (twirlEC (verEC S t) (QubitLogicals.ofCoords (LogicalCoords.ofFrame L)) t)
        G).IsPCP S.hat t :=
  ⟨protocol134T_isPPP S.hat_le_dual (StabCode.distGE_iff_frame.1 hd) _ hP (verEC_isFTEC S hd)
      hG hD htd,
    protocol134T_isPCP S.hat_le_dual (StabCode.distGE_iff_frame.1 hd) _ hP (verEC_isFTEC S hd)
      hG hD htd⟩

end Instance

/-! ### Part 3: Steps 3–7 of Protocol 13.4 from three stages -/

section Stages

variable {ι : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)} {t m : ℕ}

/-- The frame of the logical pattern `P^{b}` on `m` blocks: `b j • P` on block `j`. With `P = Z̄`
it is `Z̄^{b}` and with `P = X̄` it is `X̄^{b}`. -/
def logicalPattern (P : Symp ι F2) (b : Fin m → F2) : Symp (Fin m × ι) F2 :=
  blkGlue fun j => b j • P

omit [Fintype ι] in
@[simp] theorem blkSlice_logicalPattern (Zbar : Symp ι F2) (b : Fin m → F2) (j : Fin m) :
    blkSlice j (logicalPattern Zbar b) = b j • Zbar := blkSlice_blkGlue _ j

omit [Fintype ι] in
theorem logicalPattern_add (Xbar : Symp ι F2) (c c' : Fin m → F2) :
    logicalPattern Xbar (c + c') = logicalPattern Xbar c + logicalPattern Xbar c' :=
  blk_ext fun j => by simp [add_smul]

omit [Fintype ι] in
theorem logicalPattern_smul (Xbar : Symp ι F2) (a : F2) (c : Fin m → F2) :
    logicalPattern Xbar (a • c) = a • logicalPattern Xbar c :=
  blk_ext fun j => by simp [mul_smul]

omit [Fintype ι] in
theorem logicalPattern_zero (Xbar : Symp ι F2) : logicalPattern Xbar (0 : Fin m → F2) = 0 :=
  blk_ext fun j => by simp

theorem logicalPattern_Zbar_mem_dual (Q : QubitLogicals V) (b : Fin m → F2) :
    logicalPattern Q.Zbar b ∈ Symp.dual (blockHat V m) := by
  rw [dual_blockHat]
  intro j
  rw [blkSlice_logicalPattern]
  exact (Symp.dual V).smul_mem _ Q.Zbar_mem

theorem logicalPattern_Xbar_mem_dual (Q : QubitLogicals V) (c : Fin m → F2) :
    logicalPattern Q.Xbar c ∈ Symp.dual (blockHat V m) := by
  rw [dual_blockHat]
  intro j
  rw [blkSlice_logicalPattern]
  exact (Symp.dual V).smul_mem _ Q.Xbar_mem

/-- **The measured `X`-type generator `X̄^{x}` flips exactly when `b · x = 1`** (Gottesman,
eqs. (13.24)–(13.26) at the logical level): `form (Z̄^{b}) (X̄^{x}) = b · x`. -/
theorem form_zPat_xPat (Q : QubitLogicals V) (b c : Fin m → F2) :
    Symp.form (logicalPattern Q.Zbar b) (logicalPattern Q.Xbar c) = b ⬝ᵥ c := by
  rw [form_eq_sum_blkSlice, dotProduct]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [blkSlice_logicalPattern, map_smul, LinearMap.smul_apply, smul_eq_mul, Q.form_ZX]
  ring

/-- The stabilizer after measuring the `X`-type generators of `D` on the blocks: the stabilizer
of the blocks together with the `X̄`-patterns of `C_X`. -/
def synHat (V : Submodule F2 (Symp ι F2)) (Xbar : Symp ι F2) (D : CSSCode (Fin m)) :
    Submodule F2 (Symp (Fin m × ι) F2) where
  carrier := {w | ∃ c ∈ D.C_X, w + logicalPattern Xbar c ∈ blockHat V m}
  add_mem' {w w'} := by
    rintro ⟨c, hc, hw⟩ ⟨c', hc', hw'⟩
    refine ⟨c + c', D.C_X.add_mem hc hc', ?_⟩
    rw [logicalPattern_add, show w + w' + (logicalPattern Xbar c + logicalPattern Xbar c') =
      (w + logicalPattern Xbar c) + (w' + logicalPattern Xbar c') by abel]
    exact (blockHat V m).add_mem hw hw'
  zero_mem' := ⟨0, D.C_X.zero_mem, by rw [logicalPattern_zero, add_zero]; exact (blockHat V
    m).zero_mem⟩
  smul_mem' a {w} := by
    rintro ⟨c, hc, hw⟩
    refine ⟨a • c, D.C_X.smul_mem a hc, ?_⟩
    rw [logicalPattern_smul, ← smul_add]
    exact (blockHat V m).smul_mem a hw

/-- **Steps 3–5 as a stage**: compressed teleportation of the encoded `R_{π/8}` into the blocks of
`|+̄⟩` of the concatenated code and the transversal `R̄_{-π/4}`. The stage maps magic blocks
carrying the logical pattern `Z̄^{b}` (after the twirl) to data blocks carrying `Z̄^{b}`, with
the errors of the input and of the stage. The Hilbert-space content (phase errors on the magic
states become phase errors on the same data qubits) is
`DistillationHilbert.teleport_ofZ` and `DistillationHilbert.teleport_error_local`. -/
def GateGadget.IsZTransfer {Ψ : Type*} (G : GateGadget (Fin m × ι) Ψ)
    (V : Submodule F2 (Symp ι F2)) (t : ℕ) (Zbar : Symp ι F2) : Prop :=
  ∀ (r : ℕ) (e : Symp (Fin m × ι) F2) (b : Fin m → F2) (ψ : Ψ),
    Decodes (blockHat V m) r e (logicalPattern Zbar b) → r + G.faults ψ ≤ t →
      Decodes (blockHat V m) (r + G.faults ψ) (G.out e ψ) (logicalPattern Zbar b)

/-- **Step 7 as a stage**: decoding of the distillation code `D` on the `m` blocks, returning
one block. -/
structure DecodeGadget (m : ℕ) (ι Ψ : Type*) [Fintype ι] where
  /-- The frame of the output block. -/
  out : Symp (Fin m × ι) F2 → Ψ → Symp ι F2
  /-- The number of faulty locations. -/
  faults : Ψ → ℕ

open Classical in
/-- **The decoding stage is fault tolerant**: blocks carrying the logical pattern
`Z̄^{b} X̄^{c}` with `b ∈ C_X⊥` (no `X`-syndrome) and `c ∈ C_X` (an `X`-stabilizer of `D`, left
by the syndrome measurement) decode to the output block `Z̄^{[b ∉ C_Z]}`, with the errors of the
input and of the stage. This is the GCP of a logical decoding Clifford of `D` restricted to
one block (for instance `PauliFrame.blockCliffordGadget` with a decoding Clifford of `D`). -/
def DecodeGadget.IsDecode {Ψ : Type*} (G : DecodeGadget m ι Ψ) (D : CSSCode (Fin m))
    (V : Submodule F2 (Symp ι F2)) (t : ℕ) (Q : QubitLogicals V) : Prop :=
  ∀ (r : ℕ) (e : Symp (Fin m × ι) F2) (b c : Fin m → F2) (ψ : Ψ), b ∈ D.C_X.dual →
    c ∈ D.C_X → Decodes (blockHat V m) r e (logicalPattern Q.Zbar b + logicalPattern Q.Xbar c) →
      r + G.faults ψ ≤ t →
        Decodes V (r + G.faults ψ) (G.out e ψ) ((if b ∈ D.C_Z then 0 else 1) • Q.Zbar)

variable {Ψa R Ψb Ψc κg : Type*}

/-- **Steps 3–7 of Protocol 13.4 from three stages**: the teleportation stage (steps 3–5), a
non-destructive measurement of the `X`-type generators of `D` on the blocks (step 6; the round is
accepted when no generator flips), and the decoding stage (step 7). -/
def stagesDistill (Tel : GateGadget (Fin m × ι) Ψa)
    (Syn : NDMeasGadget (Fin m × ι) R Ψb (κg → F2)) (Dec : DecodeGadget m ι Ψc) :
    DistillGadget (Fin m) ι (Ψa × R × Ψb × Ψc) where
  out E ψ := Dec.out (Syn.out ψ.2.1 (Tel.out (blkGlue E) ψ.1) ψ.2.2.1) ψ.2.2.2
  Accept E ψ := Syn.outcome ψ.2.1 (Tel.out (blkGlue E) ψ.1) ψ.2.2.1 = 0
  faults ψ := Tel.faults ψ.1 + Syn.faults ψ.2.2.1 + Dec.faults ψ.2.2.2

/-- The syndrome of the `X`-type generators vanishes exactly on `C_X⊥`. -/
theorem forall_dotProduct_eq_zero_iff {D : CSSCode (Fin m)} {x : κg → Fin m → F2}
    (hx : Submodule.span F2 (Set.range x) = D.C_X) (b : Fin m → F2) :
    (∀ g, b ⬝ᵥ x g = 0) ↔ b ∈ D.C_X.dual := by
  simp only [← hx, LinearCode.mem_dual_span, Set.forall_mem_range, dotProduct_comm b]

open Classical in
/-- **Steps 3–7 of Protocol 13.4 satisfy `IsEncodedDistill`** (Gottesman, p. 240: "steps 3–7 are
built out of fault-tolerant gadgets for `Q`"). If the teleportation stage transfers `Z̄`
patterns (`GateGadget.IsZTransfer`), the measurement of the `X`-type generators `x g` of `D`
(spanning `C_X`) satisfies the non-destructive MCP of eq. (12.30) on the blocks, and the
decoding stage is fault tolerant (`DecodeGadget.IsDecode`), then the round accepts exactly when
the logical pattern `b` of the magic blocks has no `X`-syndrome, and an accepted output decodes
to the ideal magic state when `b ∈ C_Z` and to its `Z̄` image otherwise: the hypothesis
`PauliFrame.DistillGadget.IsEncodedDistill` of `FTQCLean.FT.Magic.Distillation.EncodedDistillation`.
-/
theorem stagesDistill_isEncodedDistill {D : CSSCode (Fin m)} (Q : QubitLogicals V)
    {x : κg → Fin m → F2} (hx : Submodule.span F2 (Set.range x) = D.C_X)
    {Tel : GateGadget (Fin m × ι) Ψa} (hTel : Tel.IsZTransfer V t Q.Zbar)
    {Syn : NDMeasGadget (Fin m × ι) R Ψb (κg → F2)}
    (hSyn : Syn.IsNDMCP (blockHat V m) (synHat V Q.Xbar D) t
      (fun _ l g => Symp.form l (logicalPattern Q.Xbar (x g))))
    {Dec : DecodeGadget m ι Ψc} (hDec : Dec.IsDecode D V t Q) :
    (stagesDistill Tel Syn Dec).IsEncodedDistill D V t Q.Zbar := by
  rintro E b r ⟨ψa, ρ, ψb, ψc⟩ hE hrs
  change ∑ j, r j + (Tel.faults ψa + Syn.faults ψb + Dec.faults ψc) ≤ t at hrs
  have h0 : Decodes (blockHat V m) (∑ j, r j) (blkGlue E) (logicalPattern Q.Zbar b) :=
    decodes_blockHat fun j => by rw [blkSlice_blkGlue, blkSlice_logicalPattern]; exact hE j
  have h1 := hTel _ _ b ψa h0 (by omega)
  obtain ⟨hout, l', hl', h2⟩ :=
    hSyn ρ _ _ _ ψb (logicalPattern_Zbar_mem_dual Q b) h1 (by omega)
  have hacc : (stagesDistill Tel Syn Dec).Accept E (ψa, ρ, ψb, ψc) ↔ b ∈ D.C_X.dual := by
    change Syn.outcome ρ (Tel.out (blkGlue E) ψa) ψb = 0 ↔ _
    rw [hout, ← forall_dotProduct_eq_zero_iff hx, funext_iff]
    simp only [form_zPat_xPat, Pi.zero_apply]
  refine ⟨hacc, fun hA => ?_⟩
  have hbX := hacc.1 hA
  obtain ⟨c, hc, hmem⟩ := hl'
  have h2' : Decodes (blockHat V m) (∑ j, r j + Tel.faults ψa + Syn.faults ψb)
      (Syn.out ρ (Tel.out (blkGlue E) ψa) ψb) (logicalPattern Q.Zbar b + logicalPattern Q.Xbar c) :=
    h2.congr_logical (by
      rw [show l' + (logicalPattern Q.Zbar b + logicalPattern Q.Xbar c) = logicalPattern Q.Zbar b +
        l' + logicalPattern Q.Xbar c by
        f2_abel]
      exact hmem)
  have h3 := hDec _ _ b c ψc hbX hc h2' (by omega)
  have hcount : ∑ j, r j + Tel.faults ψa + Syn.faults ψb + Dec.faults ψc =
      ∑ j, r j + (stagesDistill Tel Syn Dec).faults (ψa, ρ, ψb, ψc) := by
    change _ = ∑ j, r j + (Tel.faults ψa + Syn.faults ψb + Dec.faults ψc)
    ring
  rw [hcount] at h3
  refine ⟨fun hbZ => ?_, fun hbZ => ?_⟩
  · change Decodes V _ (Dec.out (Syn.out ρ (Tel.out (blkGlue E) ψa) ψb) ψc) 0
    simpa [hbZ] using h3
  · change Decodes V _ (Dec.out (Syn.out ρ (Tel.out (blkGlue E) ψa) ψb) ψc) Q.Zbar
    simpa [hbZ] using h3

/-- **Protocol 13.4 from its stages** (Gottesman, Protocol 13.4 and p. 240): with the twirled EC
gadget of step 2 and steps 3–7 built from the three stages, the encoded distillation satisfies
PPP and PCP whenever `t` is below the `Z`-distance of `D`. Neither `htwirl` nor
`IsEncodedDistill` is assumed. -/
theorem protocol134Stages_isPPP_isPCP {Φm Φec : Type*} (hV : V ≤ Symp.dual V)
    (hd : DistGE V (2 * t + 1)) (Q : QubitLogicals V) {P : PrepGadget ι Φm}
    (hP : ∀ φ, P.faults φ = 0 → P.out φ ∈ V) {Ec : ECGadget ι Φec} (hEc : Ec.IsFTEC V t)
    {D : CSSCode (Fin m)} {d : ℕ} (hD : D.ZDistGE d) (htd : t < d)
    {x : κg → Fin m → F2} (hx : Submodule.span F2 (Set.range x) = D.C_X)
    {Tel : GateGadget (Fin m × ι) Ψa} (hTel : Tel.IsZTransfer V t Q.Zbar)
    {Syn : NDMeasGadget (Fin m × ι) R Ψb (κg → F2)}
    (hSyn : Syn.IsNDMCP (blockHat V m) (synHat V Q.Xbar D) t
      (fun _ l g => Symp.form l (logicalPattern Q.Xbar (x g))))
    {Dec : DecodeGadget m ι Ψc} (hDec : Dec.IsDecode D V t Q) :
    (protocol134 P (twirlEC Ec Q t) (stagesDistill Tel Syn Dec)).IsPPP V t ∧
      (protocol134 P (twirlEC Ec Q t) (stagesDistill Tel Syn Dec)).IsPCP V t :=
  ⟨protocol134T_isPPP hV hd Q hP hEc (stagesDistill_isEncodedDistill Q hx hTel hSyn hDec) hD htd,
    protocol134T_isPCP hV hd Q hP hEc (stagesDistill_isEncodedDistill Q hx hTel hSyn hDec) hD
      htd⟩

/-! #### The stage hypotheses are met by ideal stages -/

/-- The ideal teleportation stage: no faults, the frame is passed on. -/
def idealTelStage (m : ℕ) (ι : Type*) [Fintype ι] : GateGadget (Fin m × ι) Unit where
  out e _ := e
  faults _ := 0

theorem idealTelStage_isZTransfer (Zbar : Symp ι F2) : (idealTelStage m ι).IsZTransfer V t Zbar :=
  fun _ _ _ _ h _ => h

/-- The ideal measurement of the `X`-type generators: the syndrome of the decoded logical frame,
no faults. -/
noncomputable def idealSynStage (V : Submodule F2 (Symp ι F2)) (t : ℕ) (Xbar : Symp ι F2)
    (x : κg → Fin m → F2) : NDMeasGadget (Fin m × ι) Unit Unit (κg → F2) where
  outcome _ e _ g := Symp.form (decodedLogical (blockHat V m) t e) (logicalPattern Xbar (x g))
  faults _ := 0
  out _ e _ := e

theorem idealSynStage_isNDMCP (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    (Q : QubitLogicals V) (D : CSSCode (Fin m)) (x : κg → Fin m → F2) :
    (idealSynStage V t Q.Xbar x).IsNDMCP (blockHat V m) (synHat V Q.Xbar D) t
      (fun _ l g => Symp.form l (logicalPattern Q.Xbar (x g))) := by
  intro _ r e l _ hl hdec hrs
  change r + 0 ≤ t at hrs
  have hspec := decodedLogical_spec (blockHat_le_dual hV) (distGE_blockHat hd) (by omega) hl hdec
  refine ⟨funext fun g => form_eq_of_add_mem (logicalPattern_Xbar_mem_dual Q (x g)) hspec, l, ?_,
    ?_⟩
  · refine ⟨0, D.C_X.zero_mem, ?_⟩
    rw [logicalPattern_zero, add_zero, show l + l = 0 by f2_abel]
    exact (blockHat V m).zero_mem
  · change Decodes (blockHat V m) (r + 0) e l
    simpa using hdec

open Classical in
/-- The ideal decoding stage: read the logical pattern with the ideal decoder and output
`Z̄^{[b ∉ C_Z]}` exactly. -/
noncomputable def idealDecStage (V : Submodule F2 (Symp ι F2)) (t : ℕ) (Q : QubitLogicals V)
    (D : CSSCode (Fin m)) : DecodeGadget m ι Unit where
  out e _ :=
    (if (fun j => Symp.form (blkSlice j (decodedLogical (blockHat V m) t e)) Q.Xbar) ∈ D.C_Z
      then 0 else 1) • Q.Zbar
  faults _ := 0

theorem idealDecStage_isDecode (hV : V ≤ Symp.dual V) (hd : DistGE V (2 * t + 1))
    (Q : QubitLogicals V) (D : CSSCode (Fin m)) : (idealDecStage V t Q D).IsDecode D V t Q := by
  classical
  intro r e b c _ _ _ hdec hrs
  change r + 0 ≤ t at hrs
  have hl : logicalPattern Q.Zbar b + logicalPattern Q.Xbar c ∈ Symp.dual (blockHat V m) :=
    (Symp.dual _).add_mem (logicalPattern_Zbar_mem_dual Q b) (logicalPattern_Xbar_mem_dual Q c)
  have hspec := decodedLogical_spec (blockHat_le_dual hV) (distGE_blockHat hd) (by omega) hl hdec
  have hbits : (fun j => Symp.form (blkSlice j (decodedLogical (blockHat V m) t e)) Q.Xbar) =
      b := by
    funext j
    have hj : blkSlice j (decodedLogical (blockHat V m) t e) +
        blkSlice j (logicalPattern Q.Zbar b + logicalPattern Q.Xbar c) ∈ V := by
      rw [← map_add]
      exact hspec j
    rw [form_eq_of_add_mem Q.Xbar_mem hj, map_add, blkSlice_logicalPattern,
      blkSlice_logicalPattern, map_add,
      LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply, LinearMap.smul_apply,
      Q.form_ZX, Symp.form_self, smul_eq_mul, smul_eq_mul, mul_one, mul_zero, add_zero]
  refine ⟨0, by simp, ?_⟩
  change (if _ then 0 else 1) • Q.Zbar + 0 + _ ∈ V
  rw [hbits, add_zero, ← add_smul]
  split_ifs
  · rw [add_zero, zero_smul]
    exact V.zero_mem
  · rw [add_smul, one_smul, ZModModule.add_self]
    exact V.zero_mem

end Stages

end PauliFrame
