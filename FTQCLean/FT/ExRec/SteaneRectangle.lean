/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.Examples

/-!
# With Steane error correction a rectangle needs no faults outside its exRec

Gottesman, Section 14.4.1, p. 255. Figure 14.6 shows that the logical error of a bad exRec,
relative to the decoded state entering it, depends on the error entering it
(`PauliFrame.SteaneFrame.fig_14_6`). The book then remarks: "if we only push the ideal decoder
through the rectangle part of the exRec, then this particular example doesn't cause trouble,
since in both cases, we can accurately simulate the circuit by having a logical wait step with a
`Z` error relative to the state that comes out of the leading EC step, and we can deduce that by
only looking at faults within the exRec … In other situations … we can still have the problem
(although not, as it happens, for Steane EC; see exercise ??)."

This file proves both statements in the Pauli-frame model.

* For the example of Figure 14.6, the rectangle simulates a logical wait with the error `Z̄`,
  relative to the decoded output of the leading EC, for both incoming errors `X₂` and `Z₅`
  (`PauliFrame.SteaneFrame.fig_14_6_rectangle`).
* For Steane EC in general (the exercise): the output frames of a Steane EC gadget with fixed
  faults differ, for any two input frames, by a logical frame
  (`PauliFrame.steaneEC_out_add_out_mem_dual`), and adding a logical frame to the input adds it to
  the output (`PauliFrame.steaneEC_out_add_of_mem_dual`). Hence for an exRec made of a leading
  Steane EC, a gate gadget acting on frames by a Clifford frame action, and a trailing Steane EC,
  the logical error of the rectangle relative to the decoded output of the leading EC is the same
  for every input frame: it is determined by the faults inside the exRec
  (`PauliFrame.steaneEC_rectangle_logicalError_eq`).

The reason is that the syndrome a Steane EC gadget measures is the syndrome of its input plus a
syndrome fixed by its own faults, so the correction it applies cancels the incoming error up to a
logical frame, and the rest of the output depends on its faults only.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March
2026), Section 14.4.1 (Figure 14.6, p. 255), Section 12.3.1 (Table 12.1) for Steane EC.
-/

open Matrix

namespace PauliFrame

section IdealDecoder

variable {ι κ : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)}

/-- The ideal decoder commutes with adding a logical frame: a frame of the normalizer has trivial
syndrome. -/
theorem idealDec_add_of_mem_dual {M : κ → Symp ι F2} (δ : (κ → F2) → Symp ι F2)
    (hM : ∀ j, M j ∈ V) (e : Symp ι F2) {n : Symp ι F2} (hn : n ∈ Symp.dual V) :
    idealDec M δ (e + n) = idealDec M δ e + n := by
  rw [idealDec, idealDec, syn_add, syn_eq_zero_of_mem_dual hM hn, add_zero, add_right_comm]

end IdealDecoder

/-- The ideal decoder `vDec` commutes with adding a logical frame. -/
theorem vDec_add_of_mem_dual {ι : Type} [Fintype ι] {V : Submodule F2 (Symp ι F2)}
    (e : Symp ι F2) {n : Symp ι F2} (hn : n ∈ Symp.dual V) :
    vDec V (e + n) = vDec V e + n :=
  idealDec_add_of_mem_dual _ (fun v => v.property) e hn

section SteaneEC

variable {ι ρX ρZ Φ0 Φp : Type*} [Fintype ι] [DecidableEq ι] {C : CSSCode ι}
  {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2} {δX : (ρX → F2) → ι → F2}
  {δZ : (ρZ → F2) → ι → F2} {A0 : PrepGadget ι Φ0} {Ap : PrepGadget ι Φp}

/-- **Steane EC commutes with logical frames.** Adding a frame of the normalizer to the input of
a Steane EC gadget adds it to the output: the frame has trivial syndrome, so the measured syndromes
and the correction do not change. -/
theorem steaneEC_out_add_of_mem_dual
    (hHX : LinearCode.ofCheck HX = C.C_X.dual) (hHZ : LinearCode.ofCheck HZ = C.C_Z.dual)
    (e : Symp ι F2) {n : Symp ι F2} (hn : n ∈ Symp.dual C.toStabCode.hat)
    (φ : SteaneECFaults C Φ0 Φp) :
    (steaneEC C HX HZ δX δZ A0 Ap).out (e + n) φ = (steaneEC C HX HZ δX δZ A0 Ap).out e φ + n := by
  rw [CSSCode.mem_dual_hat_toStabCode, ← hHX, ← hHZ, LinearCode.mem_ofCheck,
    LinearCode.mem_ofCheck] at hn
  have hrX : φ.recX (A0.out φ.anc0) (Ap.out φ.ancP) (e + n) =
      φ.recX (A0.out φ.anc0) (Ap.out φ.ancP) e + Symp.x n := by
    simp only [SteaneECFaults.recX, map_add]
    f2_abel
  have hrZ : φ.recZ (A0.out φ.anc0) (e + n) = φ.recZ (A0.out φ.anc0) e + Symp.z n := by
    simp only [SteaneECFaults.recZ, map_add]
    f2_abel
  dsimp only [steaneEC]
  rw [hrX, hrZ, Matrix.mulVec_add, Matrix.mulVec_add, hn.1, hn.2, add_zero, add_zero]
  refine Symp.ext_xz ?_ ?_ <;> simp only [map_add, Symp.x_mk, Symp.z_mk] <;> f2_abel

/-- **The output of Steane EC is a logical frame plus a frame fixed by the faults.** For fixed
faults, the outputs of a Steane EC gadget for any two input frames differ by a frame of the
normalizer: the measured syndromes are those of the input plus syndromes fixed by the faults, and
the decoders match the syndromes they are given. -/
theorem steaneEC_out_add_out_mem_dual {tX tZ : ℕ}
    (hHX : LinearCode.ofCheck HX = C.C_X.dual) (hHZ : LinearCode.ofCheck HZ = C.C_Z.dual)
    (hδX : IsWordDecoder HX tX δX) (hδZ : IsWordDecoder HZ tZ δZ) (e e' : Symp ι F2)
    (φ : SteaneECFaults C Φ0 Φp) :
    (steaneEC C HX HZ δX δZ A0 Ap).out e φ + (steaneEC C HX HZ δX δZ A0 Ap).out e' φ ∈
      Symp.dual C.toStabCode.hat := by
  have hsx : ∀ r, δZ (HZ *ᵥ r) + r ∈ C.C_Z.dual := fun r => by
    rw [← hHZ, LinearCode.mem_ofCheck, Matrix.mulVec_add, hδZ.matching, ZModModule.add_self]
  have hsz : ∀ r, δX (HX *ᵥ r) + r ∈ C.C_X.dual := fun r => by
    rw [← hHX, LinearCode.mem_ofCheck, Matrix.mulVec_add, hδX.matching, ZModModule.add_self]
  rw [CSSCode.mem_dual_hat_toStabCode]
  dsimp only [steaneEC]
  constructor
  · convert C.C_Z.dual.add_mem (hsx (φ.recX (A0.out φ.anc0) (Ap.out φ.ancP) e))
      (hsx (φ.recX (A0.out φ.anc0) (Ap.out φ.ancP) e')) using 1
    simp only [SteaneECFaults.recX, map_add, Symp.x_mk]
    f2_abel
  · convert C.C_X.dual.add_mem (hsz (φ.recZ (A0.out φ.anc0) e))
      (hsz (φ.recZ (A0.out φ.anc0) e')) using 1
    simp only [SteaneECFaults.recZ, map_add, Symp.z_mk]
    f2_abel

end SteaneEC

section Rectangle

variable {ι ρX ρZ Φ0 Φp : Type} [Fintype ι] [DecidableEq ι] {C : CSSCode ι}
  {HX : Matrix ρX ι F2} {HZ : Matrix ρZ ι F2} {δX : (ρX → F2) → ι → F2}
  {δZ : (ρZ → F2) → ι → F2} {A0 : PrepGadget ι Φ0} {Ap : PrepGadget ι Φp}

/-- **With Steane EC a rectangle needs no faults outside its exRec** (Gottesman, Section 14.4.1,
p. 255, the exercise cited there). Consider an exRec made of a leading Steane EC gadget with
faults `φ`, a gate gadget `G` with faults `γ` that acts on frames through the Clifford frame action
`w` (a frame of the normalizer added to its input is added to its output after `w`), and a trailing
Steane EC gadget with faults `ψ`. Push the ideal decoder through the rectangle only: compare the
decoded output of the rectangle with `w` applied to the decoded output of the leading EC. The
logical error so obtained is the same for every input frame `e`, so it is determined by the faults
inside the exRec, those of the leading EC included. Figure 14.6 (`SteaneFrame.fig_14_6`) shows that
pushing the ideal decoder through the whole exRec has no such property. -/
theorem steaneEC_rectangle_logicalError_eq {tX tZ : ℕ} {Φg : Type*}
    (hHX : LinearCode.ofCheck HX = C.C_X.dual) (hHZ : LinearCode.ofCheck HZ = C.C_Z.dual)
    (hδX : IsWordDecoder HX tX δX) (hδZ : IsWordDecoder HZ tZ δZ) (G : GateGadget ι Φg)
    (w : Symp ι F2 →+ Symp ι F2) (hw : ∀ n ∈ Symp.dual C.toStabCode.hat,
      w n ∈ Symp.dual C.toStabCode.hat)
    (hG : ∀ v, ∀ n ∈ Symp.dual C.toStabCode.hat, ∀ γ, G.out (v + n) γ = G.out v γ + w n)
    (φ ψ : SteaneECFaults C Φ0 Φp) (γ : Φg) (e e' : Symp ι F2) :
    vDec C.toStabCode.hat ((steaneEC C HX HZ δX δZ A0 Ap).out
          (G.out ((steaneEC C HX HZ δX δZ A0 Ap).out e φ) γ) ψ) +
        w (vDec C.toStabCode.hat ((steaneEC C HX HZ δX δZ A0 Ap).out e φ)) =
      vDec C.toStabCode.hat ((steaneEC C HX HZ δX δZ A0 Ap).out
          (G.out ((steaneEC C HX HZ δX δZ A0 Ap).out e' φ) γ) ψ) +
        w (vDec C.toStabCode.hat ((steaneEC C HX HZ δX δZ A0 Ap).out e' φ)) := by
  have hn := steaneEC_out_add_out_mem_dual (A0 := A0) (Ap := Ap) hHX hHZ hδX hδZ e e' φ
  have he : (steaneEC C HX HZ δX δZ A0 Ap).out e φ = (steaneEC C HX HZ δX δZ A0 Ap).out e' φ +
      ((steaneEC C HX HZ δX δZ A0 Ap).out e φ + (steaneEC C HX HZ δX δZ A0 Ap).out e' φ) := by
    f2_abel
  generalize (steaneEC C HX HZ δX δZ A0 Ap).out e φ +
    (steaneEC C HX HZ δX δZ A0 Ap).out e' φ = n at hn he
  rw [he, hG _ _ hn, steaneEC_out_add_of_mem_dual hHX hHZ _ (hw n hn),
    vDec_add_of_mem_dual _ (hw n hn), vDec_add_of_mem_dual _ hn, map_add]
  f2_abel

end Rectangle

namespace SteaneFrame

local notation "V" => Steane713.code.hat

/-- **The rectangle of Figure 14.6 simulates a logical `Z̄` for both incoming errors**
(Gottesman, Section 14.4.1, p. 255). With the faults of Figure 14.6, compare the ideally decoded
output of the wait exRec with the ideally decoded output of its leading EC: for the incoming
errors `X₂` and `Z₅` alike they differ by the logical `Z̄`, although the logical errors of the
whole exRec differ (`fig_14_6`). -/
theorem fig_14_6_rectangle :
    vDec V (waitExRec (Symp.eX 1)) + vDec V (faultyLeadEC (Symp.eX 1)) + zBar ∈ V ∧
      vDec V (waitExRec (zAt 4)) + vDec V (faultyLeadEC (zAt 4)) + zBar ∈ V := by
  have hD : DecoderSpec (Subtype.val : V → Symp (Fin 7) F2)
      (minWeightSympDecoder Subtype.val) V 1 :=
    ⟨iso, span_range_subtype_val V, dist, isSympDecoder_minWeightSympDecoder _ 1⟩
  -- the frames after the leading EC are one phase error `Z₁` away from `X₁ X₂ X₇` and from `0`
  have hlx : faultyLeadEC (Symp.eX 1) + zAt 0 + Symp.mk ![1, 1, 0, 0, 0, 0, 1] 0 = 0 := by
    decide
  have hlz : faultyLeadEC (zAt 4) + zAt 0 + 0 = 0 := by
    decide
  have hw : Symp.weight (zAt 0) ≤ 1 := by
    decide
  have hL : Symp.mk ![1, 1, 0, 0, 0, 0, 1] 0 ∈ Symp.dual V := by
    rw [mem_dual_V]
    decide
  have hdx : vDec V (faultyLeadEC (Symp.eX 1)) + Symp.mk ![1, 1, 0, 0, 0, 0, 1] 0 ∈ V :=
    hD.idealDec_add_mem le_rfl hL ⟨zAt 0, hw, by rw [hlx]; exact Submodule.zero_mem V⟩
  have hdz : vDec V (faultyLeadEC (zAt 4)) + 0 ∈ V :=
    hD.idealDec_add_mem le_rfl (Symp.dual V).zero_mem ⟨zAt 0, hw,
        by rw [hlz]; exact Submodule.zero_mem V⟩
  have ha : waitExRec (Symp.eX 1) ∈ Symp.dual V := by
    rw [waitExRec_x, mem_dual_V]
    decide
  have hb : waitExRec (zAt 4) ∈ Symp.dual V := by
    rw [waitExRec_z, mem_dual_V]
    decide
  have hva := vDec_add_self_mem dist ha
  have hvb := vDec_add_self_mem dist hb
  have hY : waitExRec (Symp.eX 1) + Symp.mk ![1, 1, 0, 0, 0, 0, 1] 0 + zBar ∈ V := by
    rw [waitExRec_x, mem_V, LinearCode.mem_ofGenerator, LinearCode.mem_ofGenerator]
    exact ⟨⟨0, by decide⟩, ⟨![1, 0, 1], by decide⟩⟩
  have hZ : waitExRec (zAt 4) + zBar ∈ V := by
    rw [waitExRec_z, mem_V, LinearCode.mem_ofGenerator, LinearCode.mem_ofGenerator]
    exact ⟨⟨0, by decide⟩, ⟨![1, 0, 1], by decide⟩⟩
  refine ⟨?_, ?_⟩
  · have := Submodule.add_mem V (Submodule.add_mem V hva hdx) hY
    rwa [show vDec V (waitExRec (Symp.eX 1)) + waitExRec (Symp.eX 1) +
        (vDec V (faultyLeadEC (Symp.eX 1)) + Symp.mk ![1, 1, 0, 0, 0, 0, 1] 0) +
        (waitExRec (Symp.eX 1) + Symp.mk ![1, 1, 0, 0, 0, 0, 1] 0 + zBar) =
        vDec V (waitExRec (Symp.eX 1)) + vDec V (faultyLeadEC (Symp.eX 1))
          + zBar by f2_abel] at this
  · have := Submodule.add_mem V (Submodule.add_mem V hvb hdz) hZ
    rwa [show vDec V (waitExRec (zAt 4)) + waitExRec (zAt 4) +
        (vDec V (faultyLeadEC (zAt 4)) + 0) + (waitExRec (zAt 4) + zBar) =
        vDec V (waitExRec (zAt 4)) + vDec V (faultyLeadEC (zAt 4)) + zBar by f2_abel] at this

end SteaneFrame

end PauliFrame
