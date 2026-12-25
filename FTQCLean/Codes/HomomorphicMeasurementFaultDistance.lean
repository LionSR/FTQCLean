/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.ForMathlib.Coding.Hamming
import Mathlib.Data.ENat.Lattice
import Mathlib.Data.Matrix.Mul
import Mathlib.Algebra.Module.Submodule.Basic

/-!
# Fault distance of a homomorphic measurement gadget

arXiv:2610.10731, Supplementary Information, Prop. `prop:fd` (homomorphic measurement of gauge
logical qubits, Alg. `alg:meas`). A data block with `Z`-checks `H_Z` and `X`-stabilizer space
`S_X` is coupled to an ancilla block with `Z`-checks `H'_Z` by CNOT layers whose action on `X`
errors is `e ↦ F e`; the ancilla `Z`-logical `z'` is read out.

**`X` faults.** A set of `X` faults is a triple `(e_d, e'_d, e_a)`: faults on the data before the
layers, on the data after them, and on the ancilla. It is *undetected* when
`H_Z (e_d + e'_d) = 0` and `H'_Z (F e_d + e_a) = 0`, and *harmful* when it flips the readout,
`z' · (F e_d + e_a) = 1`, or leaves a nontrivial logical error, `e_d + e'_d ∉ S_X`. With

* `dataDist`: the least weight of a vector of `ker H_Z` outside `S_X` (the source's `d`),
* `dX`: `min {2|e_d| + |e_a| : H'_Z (F e_d + e_a) = 0, z' · (F e_d + e_a) = 1}` (eq. `eq:dX`),

the `X`-type fault distance is `min(d, d_X)` (`xFaultDist_eq_min`), provided `F` maps the data
`X`-stabilizers to ancilla vectors that pass the ancilla checks and do not flip the readout (the
source's Prop. `prop:chain`: `F s` is an ancilla `X`-stabilizer).

**`Z` faults.** A triple `(δ_b, δ_a, e)` (ancilla faults before and after the layers, data faults)
is undetected when `H'_X (δ_b + δ_a) = 0` and `Fᵀ δ_b + e ∈ ker H_X`, and harmful when
`Fᵀ δ_b + e ∉ T` for `T = rowspace H_Z + W`. The `Z`-type fault distance is the source's `d_Z`
(eq. `eq:dZ`) by definition (`zFaultDist`); it is at most the weight of every data `Z`-logical
outside `T` (`zFaultDist_le`).

**Both types.** The `X` and `Z` parts of a fault set are detected by disjoint checks and act
independently. For any weight of combined fault sets that dominates the weight of each part and
equals it on pure fault sets, the fault distance is the minimum of the two
(`faultDist_eq_min_of_split`), which gives `min(d, d_X, d_Z)`.

**Local fix (the bound `d_Z ≤ d`):** the source justifies `d_Z ≤ d` by admitting a minimum-weight
data logical; it is admissible only if it lies outside `rowspace H_Z + W`. The formalized bound
`zFaultDist_le` is stated for logicals outside `T`; the conclusion `min(d, d_X, d_Z)` does not use
`d_Z ≤ d`. Recorded in `docs/paper-gaps/xu24_hgp_homomorphic_gadgets.tex`.
-/

open Matrix

namespace HomMeasFault

variable {n N rZ rZ' : Type*} [Fintype n] [Fintype N]

/-! ### `X` faults -/

section XFaults

variable (HZ : Matrix rZ n F2) (SX : Submodule F2 (n → F2)) (HZ' : Matrix rZ' N F2)
  (F : Matrix N n F2) (z' : N → F2)

/-- An `X` fault set `(e_d, e'_d, e_a)` is **undetected**: the data syndrome of the next round
and the ancilla `Z`-checks agree with the fault-free case (proof of Prop. `prop:fd`). -/
def XUndetected (c : (n → F2) × (n → F2) × (N → F2)) : Prop :=
  HZ *ᵥ (c.1 + c.2.1) = 0 ∧ HZ' *ᵥ (F *ᵥ c.1 + c.2.2) = 0

/-- An `X` fault set is **harmful**: it flips the readout or leaves a logical error on the data. -/
def XHarmful (c : (n → F2) × (n → F2) × (N → F2)) : Prop :=
  z' ⬝ᵥ (F *ᵥ c.1 + c.2.2) = 1 ∨ c.1 + c.2.1 ∉ SX

/-- The number of `X` faults. -/
def xWeight (c : (n → F2) × (n → F2) × (N → F2)) : ℕ :=
  hammingNorm c.1 + hammingNorm c.2.1 + hammingNorm c.2.2

/-- The `X`-type fault distance: the least weight of an undetected harmful `X` fault set. -/
noncomputable def xFaultDist : ℕ∞ :=
  ⨅ (c : (n → F2) × (n → F2) × (N → F2)) (_ : XUndetected HZ HZ' F c ∧ XHarmful SX F z' c),
    (xWeight c : ℕ∞)

/-- The `X`-distance of the data block: the least weight of a vector of `ker H_Z` outside the
`X`-stabilizers. -/
noncomputable def dataDist : ℕ∞ :=
  ⨅ (x : n → F2) (_ : HZ *ᵥ x = 0 ∧ x ∉ SX), (hammingNorm x : ℕ∞)

/-- The quantity `d_X` of arXiv:2610.10731, eq. `eq:dX`. -/
noncomputable def dX : ℕ∞ :=
  ⨅ (p : (n → F2) × (N → F2))
    (_ : HZ' *ᵥ (F *ᵥ p.1 + p.2) = 0 ∧ z' ⬝ᵥ (F *ᵥ p.1 + p.2) = 1),
    ((2 * hammingNorm p.1 + hammingNorm p.2 : ℕ) : ℕ∞)

/-- **The `X`-type fault distance is `min(d, d_X)`** (arXiv:2610.10731, Prop. `prop:fd`, `X`
part). The hypothesis `hF` is the content of Prop. `prop:chain` used in the proof: the image
`F s` of a data `X`-stabilizer passes the ancilla `Z`-checks and commutes with the read-out
ancilla `Z`-logical `z'`. -/
theorem xFaultDist_eq_min
    (hF : ∀ s ∈ SX, HZ' *ᵥ (F *ᵥ s) = 0 ∧ z' ⬝ᵥ (F *ᵥ s) = 0) :
    xFaultDist HZ SX HZ' F z' = min (dataDist HZ SX) (dX HZ' F z') := by
  apply le_antisymm
  · refine le_min (le_iInf₂ fun x hx => ?_) (le_iInf₂ fun p hp => ?_)
    · have hc : XUndetected HZ HZ' F ((0 : n → F2), x, (0 : N → F2)) ∧
          XHarmful SX F z' ((0 : n → F2), x, (0 : N → F2)) := by
        simp only [XUndetected, XHarmful]
        exact ⟨⟨by simpa using hx.1, by simp⟩, Or.inr (by simpa using hx.2)⟩
      exact (iInf₂_le ((0 : n → F2), x, (0 : N → F2)) hc :
        xFaultDist HZ SX HZ' F z' ≤ _).trans (by simp [xWeight])
    · have hc : XUndetected HZ HZ' F (p.1, p.1, p.2) ∧ XHarmful SX F z' (p.1, p.1, p.2) := by
        have : p.1 + p.1 = 0 := by funext i; exact CharTwo.add_self_eq_zero _
        simp only [XUndetected, XHarmful]
        exact ⟨⟨by rw [this, Matrix.mulVec_zero], hp.1⟩, Or.inl hp.2⟩
      refine (iInf₂_le (p.1, p.1, p.2) hc : xFaultDist HZ SX HZ' F z' ≤ _).trans ?_
      simp only [xWeight, Nat.cast_le]
      omega
  · refine le_iInf₂ fun c hc => ?_
    simp only [XUndetected, XHarmful] at hc
    obtain ⟨⟨hu1, hu2⟩, hh⟩ := hc
    have hlog : c.1 + c.2.1 ∉ SX → min (dataDist HZ SX) (dX HZ' F z') ≤ (xWeight c : ℕ∞) := by
      intro hnot
      refine min_le_left _ _ |>.trans ((iInf₂_le (c.1 + c.2.1) ⟨hu1, hnot⟩).trans ?_)
      have := hammingNorm_add_le c.1 c.2.1
      simp only [xWeight, Nat.cast_le]
      omega
    rcases hh with h1 | hnot
    · by_cases hs : c.1 + c.2.1 ∈ SX
      · refine min_le_right _ _ |>.trans ?_
        by_cases hle : hammingNorm c.1 ≤ hammingNorm c.2.1
        · refine (iInf₂_le (c.1, c.2.2) ⟨hu2, h1⟩).trans ?_
          simp only [xWeight, Nat.cast_le]
          omega
        · obtain ⟨hs1, hs2⟩ := hF _ hs
          have heq : F *ᵥ c.2.1 + c.2.2 = (F *ᵥ c.1 + c.2.2) + F *ᵥ (c.1 + c.2.1) := by
            rw [Matrix.mulVec_add]
            funext i
            simp only [Pi.add_apply]
            rw [add_comm ((F *ᵥ c.1) i) (c.2.2 i), add_assoc, ← add_assoc ((F *ᵥ c.1) i),
              CharTwo.add_self_eq_zero, zero_add, add_comm]
          have hp : HZ' *ᵥ (F *ᵥ c.2.1 + c.2.2) = 0 ∧ z' ⬝ᵥ (F *ᵥ c.2.1 + c.2.2) = 1 := by
            rw [heq, Matrix.mulVec_add, hu2, hs1, add_zero, dotProduct_add, h1, hs2, add_zero]
            exact ⟨rfl, rfl⟩
          refine (iInf₂_le (c.2.1, c.2.2) hp).trans ?_
          simp only [xWeight, Nat.cast_le]
          omega
      · exact hlog hs
    · exact hlog hnot

end XFaults

/-! ### `Z` faults -/

section ZFaults

variable {rX rX' : Type*} (HX : Matrix rX n F2)
  (HX' : Matrix rX' N F2) (F : Matrix N n F2) (T : Submodule F2 (n → F2))

/-- A `Z` fault set `(δ_b, δ_a, e)` is **undetected** (proof of Prop. `prop:fd`): the ancilla
`X`-checks of step 5 and the data `X`-checks agree with the fault-free case. -/
def ZUndetected (c : (N → F2) × (N → F2) × (n → F2)) : Prop :=
  HX' *ᵥ (c.1 + c.2.1) = 0 ∧ HX *ᵥ (Fᵀ *ᵥ c.1 + c.2.2) = 0

/-- A `Z` fault set is **harmful** when the data error `Fᵀ δ_b + e` is not in
`T = rowspace H_Z + W`, the operators acting trivially on the post-measurement state. -/
def ZHarmful (c : (N → F2) × (N → F2) × (n → F2)) : Prop :=
  Fᵀ *ᵥ c.1 + c.2.2 ∉ T

/-- The `Z`-type fault distance, the quantity `d_Z` of arXiv:2610.10731, eq. `eq:dZ`. -/
noncomputable def zFaultDist : ℕ∞ :=
  ⨅ (c : (N → F2) × (N → F2) × (n → F2)) (_ : ZUndetected HX HX' F c ∧ ZHarmful F T c),
    ((hammingNorm c.1 + hammingNorm c.2.1 + hammingNorm c.2.2 : ℕ) : ℕ∞)

/-- Every data `Z`-logical outside `T` bounds the `Z`-type fault distance (the bound `d_Z ≤ d` of
the source, for logicals outside `rowspace H_Z + W`). -/
theorem zFaultDist_le {e : n → F2} (he : HX *ᵥ e = 0) (heT : e ∉ T) :
    zFaultDist HX HX' F T ≤ hammingNorm e := by
  have hc : ZUndetected HX HX' F ((0 : N → F2), (0 : N → F2), e) ∧
      ZHarmful F T ((0 : N → F2), (0 : N → F2), e) := by
    simp only [ZUndetected, ZHarmful]
    exact ⟨⟨by simp, by simpa using he⟩, by simpa using heT⟩
  exact (iInf₂_le ((0 : N → F2), (0 : N → F2), e) hc : zFaultDist HX HX' F T ≤ _).trans
    (by simp)

end ZFaults

/-! ### Combining the two types -/

/-- **The fault distance is the minimum of the two type distances.** Let fault sets be pairs
`(cx, cz)` of an `X` part and a `Z` part, undetected when both parts are and harmful when one
part is, the zero part being undetected. If the weight `w` of a pair dominates the
weights `wx`, `wz` of its parts and equals them on pure fault sets, then the least weight of an
undetected harmful fault set is the minimum of the two type distances (arXiv:2610.10731, proof of
Prop. `prop:fd`, "it suffices to treat the two types separately"). -/
theorem faultDist_eq_min_of_split {α β : Type*} [Zero α] [Zero β]
    (Ux Hx : α → Prop) (Uz Hz : β → Prop) (wx : α → ℕ) (wz : β → ℕ) (w : α × β → ℕ)
    (hUx0 : Ux 0) (hUz0 : Uz 0)
    (hwx : ∀ p, wx p.1 ≤ w p) (hwz : ∀ p, wz p.2 ≤ w p)
    (hwx0 : ∀ a, w (a, 0) = wx a) (hwz0 : ∀ b, w (0, b) = wz b) :
    (⨅ (p : α × β) (_ : (Ux p.1 ∧ Uz p.2) ∧ (Hx p.1 ∨ Hz p.2)), (w p : ℕ∞)) =
      min (⨅ (a : α) (_ : Ux a ∧ Hx a), (wx a : ℕ∞))
        (⨅ (b : β) (_ : Uz b ∧ Hz b), (wz b : ℕ∞)) := by
  apply le_antisymm
  · refine le_min (le_iInf₂ fun a ha => ?_) (le_iInf₂ fun b hb => ?_)
    · refine (iInf₂_le (a, 0) ⟨⟨ha.1, hUz0⟩, Or.inl ha.2⟩).trans ?_
      rw [hwx0]
    · refine (iInf₂_le (0, b) ⟨⟨hUx0, hb.1⟩, Or.inr hb.2⟩).trans ?_
      rw [hwz0]
  · refine le_iInf₂ fun p hp => ?_
    rcases hp.2 with h | h
    · exact (min_le_left _ _).trans ((iInf₂_le p.1 ⟨hp.1.1, h⟩).trans
        (Nat.cast_le.2 (hwx p)))
    · exact (min_le_right _ _).trans ((iInf₂_le p.2 ⟨hp.1.2, h⟩).trans
        (Nat.cast_le.2 (hwz p)))

end HomMeasFault
