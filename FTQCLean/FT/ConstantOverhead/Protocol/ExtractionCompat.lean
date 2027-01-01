/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.Stagger

/-!
# Extraction slots that read the `X` sector first

One round of syndrome extraction (Gottesman, `arXiv:1310.2984v3`, Section 5) measures the
`Z`-type checks (which read `X` errors) and the `X`-type checks (which read `Z` errors) of a CSS
code with one ancilla per check. When the two kinds of `CNOT`s are interleaved on the same data
qubits, the outcome of a `Z`-type check can pick up the uniformly random preparation bit of an
`X`-type ancilla that acted earlier on an odd number of the shared qubits: its outcome is then
not the syndrome. A sufficient condition excluding this is to run all `CNOT`s of the `Z`-type
checks before all `CNOT`s of the `X`-type checks (`ExtractionSchedule.XFirst`): the `Z`-type
ancillas then read the data before anything is added to it, and the `X`-type ancillas pick up the
preparation bits of the `Z`-type ancillas on an even number of qubits of every check, since
`H_X H_Zᵀ = 0`.

A slot of `2 S₁ + 2` time steps realizes this from two valid schedules of depth `S₁`: step `0`
prepares the ancillas, steps `1, …, S₁` run the first schedule (`ExtractionSchedule.slotFst`),
steps `S₁ + 1, …, 2 S₁` the second (`ExtractionSchedule.slotSnd`), and step `2 S₁ + 1` measures
the ancillas.

## Main definitions

* `ExtractionSchedule.slotFst`, `ExtractionSchedule.slotSnd`: the two halves of a slot.
* `ExtractionSchedule.XFirst`: the conditions on a pair of in-slot schedules used by the
  extraction program of `FTQCLean.FT.Tower.CSS.Circuits.ExtractionProgram`.

## Main statements

* `ExtractionSchedule.XFirst.slot`: two valid schedules give an `XFirst` slot.
* `HGPSSF.hgp_overlap`: every `X` check and every `Z` check of `hgp H H` overlap evenly.
* `HGPSSF.exists_xfirst_hgp`: if the bits and checks of `H` have degree at most `D ≥ 1`, the
  checks of `hgp H H` have an `XFirst` slot of `2 (3 D - 1) + 2 = 6 D` time steps.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 5.
-/

open Finset Matrix

namespace ExtractionSchedule

variable {C C' Q : Type*} {S₁ : ℕ}

/-- **The first half of a slot** of `2 S₁ + 2` time steps: the step `τ c q + 1` (step `0` is the
preparation of the ancillas). -/
def slotFst (τ : C → Q → Fin S₁) : C → Q → Fin (2 * S₁ + 2) :=
  fun c q => ⟨τ c q + 1, by have := (τ c q).isLt; omega⟩

/-- **The second half of a slot** of `2 S₁ + 2` time steps: the step `S₁ + τ c q + 1` (step
`2 S₁ + 1` is the measurement of the ancillas). -/
def slotSnd (τ : C' → Q → Fin S₁) : C' → Q → Fin (2 * S₁ + 2) :=
  fun c q => ⟨S₁ + τ c q + 1, by have := (τ c q).isLt; omega⟩

@[simp] theorem slotFst_val (τ : C → Q → Fin S₁) (c : C) (q : Q) :
    (slotFst τ c q : ℕ) = τ c q + 1 := rfl

@[simp] theorem slotSnd_val (τ : C' → Q → Fin S₁) (c : C') (q : Q) :
    (slotSnd τ c q : ℕ) = S₁ + τ c q + 1 := rfl

theorem slotFst_pos (τ : C → Q → Fin S₁) (c : C) (q : Q) : 0 < (slotFst τ c q : ℕ) := by
  simp

theorem slotSnd_pos (τ : C' → Q → Fin S₁) (c : C') (q : Q) : 0 < (slotSnd τ c q : ℕ) := by
  simp

theorem slotFst_lt_slotSnd (τ : C → Q → Fin S₁) (τ' : C' → Q → Fin S₁) (c : C) (c' : C')
    (q q' : Q) : (slotFst τ c q : ℕ) < slotSnd τ' c' q' := by
  have := (τ c q).isLt
  simp only [slotFst_val, slotSnd_val]
  omega

theorem slotFst_add_one_lt (τ : C → Q → Fin S₁) (c : C) (q : Q) :
    (slotFst τ c q : ℕ) + 1 < 2 * S₁ + 2 := by
  have := (τ c q).isLt
  simp only [slotFst_val]
  omega

theorem slotSnd_add_one_lt (τ : C' → Q → Fin S₁) (c : C') (q : Q) :
    (slotSnd τ c q : ℕ) + 1 < 2 * S₁ + 2 := by
  have := (τ c q).isLt
  simp only [slotSnd_val]
  omega

/-- **Validity is preserved by an injective relabelling of the time steps.** -/
theorem Valid.map {H : Matrix C Q F2} {S S' : ℕ} {τ : C → Q → Fin S} (h : Valid H τ)
    {f : Fin S → Fin S'} (hf : Function.Injective f) : Valid H fun c q => f (τ c q) :=
  ⟨fun j q q' h₁ h₂ hne he => h.1 j q q' h₁ h₂ hne (hf he),
    fun j j' q h₁ h₂ hne he => h.2 j j' q h₁ h₂ hne (hf he)⟩

/-- **Validity is preserved by injective relabellings of the checks and the qubits.** -/
theorem Valid.submatrix {C₀ Q₀ : Type*} {H : Matrix C Q F2} {S : ℕ} {τ : C → Q → Fin S}
    (h : Valid H τ) {r : C₀ → C} (hr : Function.Injective r) {e : Q₀ → Q}
    (he : Function.Injective e) : Valid (H.submatrix r e) fun c q => τ (r c) (e q) :=
  ⟨fun j q q' h₁ h₂ hne heq => h.1 (r j) (e q) (e q') h₁ h₂ (he.ne hne) heq,
    fun j j' q h₁ h₂ hne heq => h.2 (r j) (r j') (e q) h₁ h₂ (hr.ne hne) heq⟩

theorem Valid.slotFst {H : Matrix C Q F2} {τ : C → Q → Fin S₁} (h : Valid H τ) :
    Valid H (slotFst τ) :=
  h.map (f := fun t => ⟨t + 1, by omega⟩) fun a b he => Fin.ext (by simpa using he)

theorem Valid.slotSnd {H : Matrix C' Q F2} {τ : C' → Q → Fin S₁} (h : Valid H τ) :
    Valid H (slotSnd τ) :=
  h.map (f := fun t => ⟨S₁ + t + 1, by omega⟩) fun a b he => Fin.ext (by simpa using he)

/-- **An extraction slot that reads the `X` sector first** (Gottesman, `arXiv:1310.2984v3`,
Section 5, with the order of the two kinds of checks fixed). The slot has `S₀ ≥ 2` time steps:
step `0` prepares the ancillas and step `S₀ - 1` measures them. The `CNOT`s of the `Z`-type checks
`HX` (which read `X` errors) are at the steps `τX c q`, those of the `X`-type checks `HZ` at the
steps `τZ c q`; all are strictly between the preparation and the measurement, every `CNOT` of
`HX` precedes every `CNOT` of `HZ`, and each of the two schedules is valid. -/
structure XFirst {CX CZ Q : Type*} {S₀ : ℕ} (HX : Matrix CX Q F2) (HZ : Matrix CZ Q F2)
    (τX : CX → Q → Fin S₀) (τZ : CZ → Q → Fin S₀) : Prop where
  /-- The slot has a preparation step and a distinct measurement step. -/
  two_le : 2 ≤ S₀
  /-- No `CNOT` of `HX` at the preparation step. -/
  posX : ∀ c q, 0 < (τX c q : ℕ)
  /-- No `CNOT` of `HX` at the measurement step. -/
  lastX : ∀ c q, (τX c q : ℕ) + 1 < S₀
  /-- No `CNOT` of `HZ` at the preparation step. -/
  posZ : ∀ c q, 0 < (τZ c q : ℕ)
  /-- No `CNOT` of `HZ` at the measurement step. -/
  lastZ : ∀ c q, (τZ c q : ℕ) + 1 < S₀
  /-- Every `CNOT` of `HX` precedes every `CNOT` of `HZ`. -/
  lt : ∀ c q c' q', (τX c q : ℕ) < τZ c' q'
  /-- The schedule of `HX` is valid. -/
  validX : Valid HX τX
  /-- The schedule of `HZ` is valid. -/
  validZ : Valid HZ τZ

/-- **Two valid schedules of depth `S₁` give an `XFirst` slot of `2 S₁ + 2` steps.** -/
theorem XFirst.slot {CX CZ : Type*} {HX : Matrix CX Q F2} {HZ : Matrix CZ Q F2}
    {τX : CX → Q → Fin S₁} {τZ : CZ → Q → Fin S₁} (hX : Valid HX τX) (hZ : Valid HZ τZ) :
    XFirst HX HZ (slotFst τX) (slotSnd τZ) where
  two_le := by omega
  posX := slotFst_pos τX
  lastX := slotFst_add_one_lt τX
  posZ := slotSnd_pos τZ
  lastZ := slotSnd_add_one_lt τZ
  lt c q c' q' := slotFst_lt_slotSnd τX τZ c c' q q'
  validX := hX.slotFst
  validZ := hZ.slotSnd

end ExtractionSchedule

namespace HGPSSF

open ExtractionSchedule

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]

/-- **The checks of `hgp H H` overlap evenly**: an `X` check and a `Z` check share an even number
of qubits (Tillich–Zémor, Proposition 4, in the form used by an extraction slot). -/
theorem hgp_overlap (H : Matrix κ ι F2) (c : κ × ι) (c' : ι × κ) :
    ∑ q, hgpHX H H c q * hgpHZ H H c' q = 0 := by
  have h := congrFun (congrFun (hgpHX_mul_hgpHZ_transpose H H) c) c'
  simpa [Matrix.mul_apply] using h

omit [Fintype κ] [Fintype ι] in
/-- **Valid schedules for the `Z` checks of `hgp H H`**, from those of its `X` checks through the
symmetry `hgpHZ H H = (hgpHX H H).submatrix swap σ`. -/
theorem valid_hgpHZ_of_hgpHX {H : Matrix κ ι F2} {S : ℕ} {τ : κ × ι → Qb κ ι → Fin S}
    (h : Valid (hgpHX H H) τ) :
    Valid (hgpHZ H H) fun c q => τ c.swap (hgpSwapEquiv κ ι κ ι q) := by
  rw [hgpHZ_eq_submatrix_hgpHX]
  exact h.submatrix Prod.swap_injective (hgpSwapEquiv κ ι κ ι).injective

/-- **`XFirst` slots for `hgp H H`.** If every bit and every check of `H` has degree at most
`D ≥ 1`, there are valid schedules `τX`, `τZ` of depth `3 D - 1` of the `X` and the `Z` checks of
`hgp H H` (greedy edge colouring, `ExtractionSchedule.exists_valid`), and the slot of
`2 (3 D - 1) + 2` steps running `τX` and then `τZ` is an `XFirst` slot. -/
theorem exists_xfirst_hgp {H : Matrix κ ι F2} {D : ℕ} (hD : 1 ≤ D) (hcn : ∀ j,
    #(FlipDecoder.nbr H j) ≤ D)
    (hrn : ∀ i, #(rn H i) ≤ D) :
    ∃ (τX : κ × ι → Qb κ ι → Fin (D + D + D - 1))
      (τZ : ι × κ → Qb κ ι → Fin (D + D + D - 1)),
      Valid (hgpHX H H) τX ∧ Valid (hgpHZ H H) τZ ∧
        XFirst (hgpHX H H) (hgpHZ H H) (slotFst τX) (slotSnd τZ) := by
  obtain ⟨τ, hτ⟩ := exists_valid (hgpHX H H) (a := D + D) (d := D) (by omega) hD
    (card_row_hgpHX_le hcn hrn) (card_nbr_hgpHX_le hcn hrn)
  exact ⟨τ, _, hτ, valid_hgpHZ_of_hgpHX hτ, XFirst.slot hτ (valid_hgpHZ_of_hgpHX hτ)⟩

end HGPSSF
