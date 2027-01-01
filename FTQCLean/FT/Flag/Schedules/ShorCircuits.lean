/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.ShorEC
import FTQCLean.FT.Flag.Codes.SteaneTwoAncillas
import FTQCLean.FT.Flag.Codes.FiveQubit

/-!
# The flag protocol for one fault with the two-ancilla circuits

The flagged circuit of Chao and Reichardt (`FlagCircuit`, one syndrome and one flag ancilla) is
a `1`-flag gadget (`FlagGadget.IsTFlag` with `t = 1`) whose flagged errors are its hooks. For
`t = 1` flag distinguishability reduces to distance three and distinguishable hooks of each
generator. With the block-restart protocol `flagShorEC` this gives **full fault tolerance (ECRP
and ECCP)** for one fault, for every code with distinguishable hooks, and in particular for the
Steane code (any CSS code with checks of weight at most five) and the five-qubit code.

## Main statements

* `PauliFrame.FlagCircuit.flagGadget_isTFlag`: the two-ancilla circuit is a `1`-flag gadget.
* `PauliFrame.flagDistinguishable_one`: flag distinguishability for one fault.
* `PauliFrame.flagCircuitShorEC_isFTEC`, `PauliFrame.flagCircuitShorEC_isFTEC_css`: ECRP and
  ECCP of the flag protocol with two-ancilla circuits.
* `PauliFrame.SteaneFlag.flagShorEC_isFTEC`, `PauliFrame.FiveQubitFlag.flagShorEC_isFTEC`: the
  Steane and five-qubit instances, with `4` rounds per block and `2` blocks; no hypothesis.

Source: R. Chao, B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329.
-/

open Finset

namespace PauliFrame

/-! ### Errors compatible with flag events for a budget of one -/

section One

variable {ι : Type*} [Fintype ι] {Λ : Type*} {H : ℕ → Λ → ℕ → Set (Symp ι F2)}

theorem eq_nil_of_mem_flagErr_zero {L : List (ℕ × Λ)} {x : Symp ι F2}
    (hx : x ∈ FlagErr H L 0) : L = [] ∧ x = 0 := by
  cases L with
  | nil => exact ⟨rfl, Symp.weight_eq_zero.1 (Nat.le_zero.1 hx)⟩
  | cons p L =>
    obtain ⟨v, h, y, hv, hvb, -⟩ := hx
    omega

/-- **Flag distinguishability for one fault**: distance three, and two flagged errors of the
same generator and flag value with one fault that have the same syndrome differ by a
stabilizer. -/
theorem flagDistinguishable_one {V : Submodule F2 (Symp ι F2)} (hd : DistGE V 3)
    (hH : ∀ j c, ∀ h ∈ H j c 1, ∀ h' ∈ H j c 1, h + h' ∈ Symp.dual V → h + h' ∈ V) :
    FlagDistinguishable V H 1 := by
  intro L x y hx hy hxy
  cases L with
  | nil =>
    refine hd _ hxy (lt_of_le_of_lt (Symp.weight_add_le x y) ?_)
    have h1 : Symp.weight x ≤ 1 := hx
    have h2 : Symp.weight y ≤ 1 := hy
    omega
  | cons p L =>
    obtain ⟨v, h, x', hv, hvb, hh, hx', rfl⟩ := hx
    obtain ⟨v', h', y', hv', hvb', hh', hy', rfl⟩ := hy
    obtain rfl : v = 1 := by omega
    obtain rfl : v' = 1 := by omega
    obtain ⟨-, rfl⟩ := eq_nil_of_mem_flagErr_zero hx'
    obtain ⟨-, rfl⟩ := eq_nil_of_mem_flagErr_zero hy'
    simp only [add_zero] at hxy ⊢
    exact hH p.1 p.2 h hh h' hh' hxy

end One

/-! ### The two-ancilla circuit as a `1`-flag gadget -/

namespace FlagCircuit

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ} (C : FlagCircuit ι w)

/-- The flagged circuit as a flag gadget (its flag depends only on the faults). -/
def flagGadget : FlagGadget ι (FlagFaults w) F2 where
  out := C.dataOut
  bit := C.bit
  flag := FlagFaults.flag
  faults := FlagFaults.count

/-- **The two-ancilla circuit is a `1`-flag gadget**, with its hooks as flagged errors. -/
theorem flagGadget_isTFlag : C.flagGadget.IsTFlag C.pauli 1 (fun _ _ => C.hooks) where
  zero e φ h0 := C.gadget_isFlagStep.zero e φ h0
  unflagged e φ h1 hfl := by
    obtain ⟨a, g, hg, hout⟩ := C.gadget_isFlagStep.unflagged e φ h1 hfl
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1 with h0 | h1'
    · obtain ⟨⟨a', ha'⟩, -⟩ := C.gadget_isFlagStep.zero e φ h0
      exact ⟨a', 0, by simp, by rw [add_zero]; exact ha'⟩
    · have : φ.count = 1 := h1'
      exact ⟨a, g, by change Symp.weight g ≤ φ.count; omega, hout⟩
  flagged e φ h1 hfl := by
    obtain ⟨h, hh, hout⟩ := C.gadget_isFlagStep.flagged e φ h1 hfl
    exact ⟨0, h, hh, by rw [zero_smul, add_zero]; exact hout⟩

end FlagCircuit

/-! ### The protocol with two-ancilla circuits -/

section Circuits

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {V : Submodule F2 (Symp ι F2)} {m : ℕ}
  {wd : ℕ → ℕ}

/-- The flagged error sets of the two-ancilla circuits of generators `0, …, m - 1`. -/
def circuitHooks (m : ℕ) (C : (j : ℕ) → FlagCircuit ι (wd j)) :
    ℕ → F2 → ℕ → Set (Symp ι F2) :=
  fun j _ _ => if j < m then (C j).hooks else ∅

/-- **Flag error correction with two ancillas is fault tolerant (ECRP and ECCP) for one
fault**, for every code of distance at least three whose generators' hooks are
distinguishable, with `N ≥ 4` rounds per block and `B ≥ 2` blocks. -/
theorem flagCircuitShorEC_isFTEC (hV : V ≤ Symp.dual V) (C : (j : ℕ) → FlagCircuit ι (wd j))
    (hM : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = V) (hd : DistGE V 3)
    (hH : ∀ i < m, Distinguishable (fun j : Fin m => (C j).pauli) V (C i).hooks) {N B : ℕ}
    (hN : 4 ≤ N) (hB : 2 ≤ B) :
    (flagShorEC (fun j => (C j).flagGadget) m (fun j => (C j).pauli) (circuitHooks m C)
      1 N B).IsFTEC V 1 := by
  refine flagShorEC_isFTEC hV hM (fun j hj => ?_) (flagDistinguishable_one hd ?_) hN hB
  · have : (circuitHooks m C j : F2 → ℕ → Set (Symp ι F2)) = fun _ _ => (C j).hooks := by
      funext _ _
      simp [circuitHooks, hj]
    rw [this]
    exact (C j).flagGadget_isTFlag
  · intro j c h hh h' hh' hhh
    unfold circuitHooks at hh hh'
    split_ifs at hh hh' with hj
    · exact hH j hj h hh h' hh' ((syn_eq_syn_iff hM).2 hhh)
    · exact absurd hh (Set.notMem_empty _)

/-- **CSS version**: for checks of weight at most five, each of `X` or `Z` type, the hooks are
distinguishable, and the flag protocol is fault tolerant for one fault. -/
theorem flagCircuitShorEC_isFTEC_css (hV : V ≤ Symp.dual V) (hS : Symp.IsCSS V)
    (C : (j : ℕ) → FlagCircuit ι (wd j))
    (hM : Submodule.span F2 (Set.range fun j : Fin m => (C j).pauli) = V) (hd : DistGE V 3)
    (hw : ∀ j < m, wd j ≤ 5)
    (htype : ∀ j < m, (C j).ctrl = Symp.mk 1 0 ∨ (C j).ctrl = Symp.mk 0 1) {N B : ℕ}
    (hN : 4 ≤ N) (hB : 2 ≤ B) :
    (flagShorEC (fun j => (C j).flagGadget) m (fun j => (C j).pauli) (circuitHooks m C)
      1 N B).IsFTEC V 1 := by
  refine flagCircuitShorEC_isFTEC hV C hM hd (fun i hi => ?_) hN hB
  have hPi : (C i).pauli ∈ V := generators_mem hM ⟨i, hi⟩
  rcases htype i hi with h | h
  · exact (C i).distinguishable_of_xType hV hM hd hS (hw i hi) h hPi
  · exact (C i).distinguishable_of_zType hV hM hd hS (hw i hi) h hPi

end Circuits

/-! ### Instances -/

namespace SteaneFlag

/-- **Fault-tolerant flag error correction of the Steane code with two ancillas** (ECRP and
ECCP for one fault): blocks of four rounds of the six flagged measurements, at most two
blocks. -/
theorem flagShorEC_isFTEC :
    (flagShorEC (fun j => (circuit j).flagGadget) 6 (fun j => (circuit j).pauli)
      (circuitHooks 6 circuit) 1 4 2).IsFTEC Steane713.code.hat 1 :=
  flagCircuitShorEC_isFTEC_css (StabCode.hat_le_dual _) Steane713.css.isCSS_hat circuit span_pauli
    distGE (fun _ _ => by norm_num) (fun j _ => by unfold circuit; split_ifs <;> simp)
    le_rfl le_rfl

end SteaneFlag

namespace FiveQubitFlag

open FiveQubit513

/-- **Fault-tolerant flag error correction of the five-qubit code with two ancillas** by the
block-restart protocol (ECRP and ECCP for one fault). -/
theorem flagShorEC_isFTEC :
    (flagShorEC (fun j => (circuit j).flagGadget) 4 (fun j => (circuit j).pauli)
      (circuitHooks 4 circuit) 1 4 2).IsFTEC cyclic.hat 1 :=
  flagCircuitShorEC_isFTEC (StabCode.hat_le_dual _) circuit span_pauli distGE
    (fun i hi => distinguishable ⟨i, hi⟩) le_rfl le_rfl

end FiveQubitFlag

end PauliFrame
