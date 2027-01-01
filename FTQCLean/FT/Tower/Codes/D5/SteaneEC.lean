/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.FTErrorCorrection
import FTQCLean.FT.Tower.CSS.CertificateW
import FTQCLean.FT.Tower.Codes.D5.Code

/-!
# Steane error correction from the preparation gadgets of a CSS code

Steane error correction is fault tolerant for every CSS code of distance at least `2 t + 1` and
every `t`, given ancilla preparations with PPP and PCP for `t` errors (Gottesman, Theorem 12.5;
`PauliFrame.steaneEC_isFTEC`). The tower's certificates for `t` errors (`CSS.ChecksT`,
`CSS.ChecksTW`) prove PPP and PCP of the preparation gadgets of the code from fault-set checks of
the two preparation fragments. This file joins the two:

* `Tower.prepOneBlock`: a preparation gadget of one block `Fin 1 × B`, read on `B`; PPP and PCP
  carry over (`Tower.isPPP_prepOneBlock`, `Tower.isPCP_prepOneBlock`).
* `CSS.steaneEC_prepGadgets_isFTEC`: the Steane error-correction gadget whose ancillas come from
  the preparation gadgets of `CSS.gadgets D` is fault tolerant for `t` errors whenever those
  gadgets have PPP and PCP for `t` errors; `CSS.ChecksT.steaneEC_isFTEC` and
  `CSS.ChecksTW.steaneEC_isFTEC` read these from a certificate.
* `D5.steaneEC_isFTEC`: for the `[[17, 1, 5]]` color code, Steane error correction with the
  coset-leader decoder `D5.synDec` is fault tolerant for `2` errors, given ancilla preparations
  with PPP and PCP for `2` errors.
* `PauliFrame.ECGadget.IsFTEC.of_simulation`: an error-correction gadget each of whose branches
  is simulated by a branch of a fault-tolerant gadget with at most as many faults, and the same
  output, is fault tolerant.

So the error-correction field `ec` of a certificate for `t` errors whose error-correction
fragment is Steane error correction with the code's own preparation fragments needs no
finite check of its own: it follows from the preparation checks and a simulation of the
fragment's branches by branches of `PauliFrame.steaneEC` (the location-by-location propagation
through the fragment; not proved here).

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 12.3.1,
Theorem 12.5, Definitions 10.12–10.18; Aliferis–Gottesman–Preskill, quant-ph/0504218, Section 7.
-/

open Finset PauliFrame

namespace PauliFrame

variable {ι Φ Φ' : Type*} [Fintype ι] {V : Submodule F2 (Symp ι F2)}

/-- **Fault tolerance by simulation.** If every branch of `G` with at most `t` faults has the same
output, on every input, as a branch of `G'` with at most as many faults, and `G'` is a
fault-tolerant error-correction gadget for `t` errors, then so is `G`. -/
theorem ECGadget.IsFTEC.of_simulation {G : ECGadget ι Φ} {G' : ECGadget ι Φ'} {t : ℕ}
    (h : G'.IsFTEC V t)
    (sim : ∀ φ, G.faults φ ≤ t → ∃ φ', G'.faults φ' ≤ G.faults φ ∧ ∀ e, G.out e φ = G'.out e φ') :
    G.IsFTEC V t where
  ecrp e φ hφ := by
    obtain ⟨φ', hle, hout⟩ := sim φ hφ
    obtain ⟨f, hf, hm⟩ := h.ecrp e φ' (hle.trans hφ)
    exact ⟨f, hf.trans hle, by rw [hout]; exact hm⟩
  eccp r e l φ hl hd hr := by
    obtain ⟨φ', hle, hout⟩ := sim φ (by omega)
    rw [hout]
    exact h.eccp r e l φ' hl hd (by omega)

end PauliFrame

namespace FTQCLean.Tower

section OneBlock

variable {B : Type} {Φ : Type*} [Fintype B] {W : Submodule F2 (Symp B F2)}

theorem passesFilter_blockFrame_of_one {r : ℕ} {v : Symp (Fin 1 × B) F2}
    (h : PassesFilter (blockHat 1 W) r v) : PassesFilter W r (blockFrame v 0) := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨blockFrame f 0, (weight_blockFrame_le f 0).trans hf, ?_⟩
  rw [← blockFrame_add]
  exact mem_dual_blockHat.1 hm 0

theorem decodes_blockFrame_of_one {r : ℕ} {v l : Symp (Fin 1 × B) F2}
    (h : Decodes (blockHat 1 W) r v l) : Decodes W r (blockFrame v 0) (blockFrame l 0) := by
  obtain ⟨f, hf, hm⟩ := h
  refine ⟨blockFrame f 0, (weight_blockFrame_le f 0).trans hf, ?_⟩
  rw [← blockFrame_add, ← blockFrame_add]
  exact mem_blockHat.1 hm 0

/-- A preparation gadget of one block `Fin 1 × B`, read on the block `B`. -/
def prepOneBlock (G : PrepGadget (Fin 1 × B) Φ) : PrepGadget B Φ where
  out φ := blockFrame (G.out φ) 0
  faults := G.faults

theorem isPPP_prepOneBlock {G : PrepGadget (Fin 1 × B) Φ} {t : ℕ}
    (h : G.IsPPP (blockHat 1 W) t) : (prepOneBlock G).IsPPP W t :=
  fun φ hφ => passesFilter_blockFrame_of_one (h φ hφ)

theorem isPCP_prepOneBlock {G : PrepGadget (Fin 1 × B) Φ} {t : ℕ} {T : Submodule F2 (Symp B F2)}
    (h : G.IsPCP (blockHat 1 T) t) : (prepOneBlock G).IsPCP T t := fun φ hφ => by
  have := decodes_blockFrame_of_one (h φ hφ)
  rwa [blockFrame_zero] at this

end OneBlock

namespace CSS

variable {D : Data} {C : CSSCode D.B} {ρX ρZ : Type*} {t : ℕ}

/-- **Steane error correction with the code's own preparation gadgets** (Gottesman,
Theorem 12.5): for a CSS code of distance at least `2 t + 1`, syndrome decoders `δX`, `δZ` of
check matrices of `C_X^⊥`, `C_Z^⊥` correcting `t` errors, and preparation gadgets of `|0̄⟩` and
`|+̄⟩` of `CSS.gadgets D` with PPP and PCP for `t` errors, the Steane error-correction gadget
whose ancillas are these preparations is fault tolerant for `t` errors. -/
theorem steaneEC_prepGadgets_isFTEC {HX : Matrix ρX D.B F2} {HZ : Matrix ρZ D.B F2}
    {δX : (ρX → F2) → D.B → F2} {δZ : (ρZ → F2) → D.B → F2}
    (hHX : LinearCode.ofCheck HX = C.C_X.dual) (hHZ : LinearCode.ofCheck HZ = C.C_Z.dual)
    (hd : C.toStabCode.DistGE (2 * t + 1)) (hδX : IsWordDecoder HX t δX)
    (hδZ : IsWordDecoder HZ t δZ)
    (hprep : ∀ k, k.IsPrep →
      ((gadgets D).prepGadget k).IsPPP (blockHat k.arity C.toStabCode.hat) t ∧
        ((gadgets D).prepGadget k).IsPCP (prepT C k) t) :
    (steaneEC C HX HZ δX δZ (prepOneBlock ((gadgets D).prepGadget .prep0))
      (prepOneBlock ((gadgets D).prepGadget .prepPlus))).IsFTEC C.toStabCode.hat t :=
  steaneEC_isFTEC hHX hHZ hd hδX hδZ (isPPP_prepOneBlock (hprep .prep0 trivial).1)
    (isPCP_prepOneBlock (hprep .prep0 trivial).2) (isPPP_prepOneBlock (hprep .prepPlus trivial).1)
    (isPCP_prepOneBlock (hprep .prepPlus trivial).2)

/-- Steane error correction with the preparation gadgets of a certificate for `t` errors
(`CSS.ChecksT`) is fault tolerant for `t` errors. -/
theorem ChecksT.steaneEC_isFTEC (X : ChecksT D C t) {HX : Matrix ρX D.B F2}
    {HZ : Matrix ρZ D.B F2} {δX : (ρX → F2) → D.B → F2} {δZ : (ρZ → F2) → D.B → F2}
    (hHX : LinearCode.ofCheck HX = C.C_X.dual) (hHZ : LinearCode.ofCheck HZ = C.C_Z.dual)
    (hδX : IsWordDecoder HX t δX) (hδZ : IsWordDecoder HZ t δZ) :
    (steaneEC C HX HZ δX δZ (prepOneBlock ((gadgets D).prepGadget .prep0))
      (prepOneBlock ((gadgets D).prepGadget .prepPlus))).IsFTEC C.toStabCode.hat t :=
  steaneEC_prepGadgets_isFTEC hHX hHZ X.dist hδX hδZ X.prep

/-- Steane error correction with the preparation gadgets of a wide certificate for `t` errors
(`CSS.ChecksTW`) is fault tolerant for `t` errors. -/
theorem ChecksTW.steaneEC_isFTEC (X : ChecksTW D C t) {HX : Matrix ρX D.B F2}
    {HZ : Matrix ρZ D.B F2} {δX : (ρX → F2) → D.B → F2} {δZ : (ρZ → F2) → D.B → F2}
    (hHX : LinearCode.ofCheck HX = C.C_X.dual) (hHZ : LinearCode.ofCheck HZ = C.C_Z.dual)
    (hδX : IsWordDecoder HX t δX) (hδZ : IsWordDecoder HZ t δZ) :
    (steaneEC C HX HZ δX δZ (prepOneBlock ((gadgets D).prepGadget .prep0))
      (prepOneBlock ((gadgets D).prepGadget .prepPlus))).IsFTEC C.toStabCode.hat t :=
  steaneEC_prepGadgets_isFTEC hHX hHZ X.dist hδX hδZ X.prep

end CSS

namespace D5

open ColorCode2D

/-- **Steane error correction for the `[[17, 1, 5]]` color code** (Gottesman, Theorem 12.5, at
`t = 2`): with the coset-leader decoder `D5.synDec` of the face matrix for both syndromes, and
ancilla preparations of `|0̄⟩` and `|+̄⟩` with PPP and PCP for `2` errors, the Steane
error-correction gadget is fault tolerant for `2` errors. -/
theorem steaneEC_isFTEC {Φ0 Φp : Type*} {A0 : PrepGadget (Fin 17) Φ0}
    {Ap : PrepGadget (Fin 17) Φp} (h0P : A0.IsPPP tri17.toCSSCode.toStabCode.hat 2)
    (h0C : A0.IsPCP (zeroHat tri17.toCSSCode) 2)
    (hpP : Ap.IsPPP tri17.toCSSCode.toStabCode.hat 2)
    (hpC : Ap.IsPCP (plusHat tri17.toCSSCode) 2) :
    (steaneEC tri17.toCSSCode H H synDec synDec A0 Ap).IsFTEC
      tri17.toCSSCode.toStabCode.hat 2 :=
  PauliFrame.steaneEC_isFTEC ofCheck_H ofCheck_H distGE_five isWordDecoder_synDec
    isWordDecoder_synDec h0P h0C hpP hpC

end D5

end FTQCLean.Tower
