/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Malignant.Count
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.FinCases

/-!
# The post-selected ancillas of the AGP `CNOT` exRec

Each of the four EC gadgets of the `CNOT` exRec of Aliferis, Gottesman and Preskill
(`AGP.exRec`, AGP Figs. 7 and 11) prepares two verified ancillas: a `|0̄⟩` ancilla checked by a
`Z` measurement of its verifier, and a `|+̄⟩` ancilla checked by an `X` measurement of its
verifier. An ancilla is rejected when its verifier shows a nonzero syndrome or the wrong logical
value (AGP §8.1). This file locates the `8` ancillas and shows that their acceptance is a
property of the ancilla alone.

* **The slots** (`AGP.slotOf`): the preparation and verification of an ancilla occupy `50`
  locations of the exRec, two encoders of `18` locations, a transversal `CNOT` and a transversal
  measurement (AGP §8.3: `C = 50`; `AGP.card_slot`). The ancilla `(p, k)` is the one of the EC
  gadget `k` checked in the picture `p`.
* **Locality** (`AGP.vf_final_congr`): the verifier field of the ancilla `(p, k)` in the final
  state of the picture `p` (`AGP.vf`, zero exactly when the ancilla is accepted) depends only on
  the fault components at the locations of its slot, and not on the input errors of the data
  blocks. The kernel checks this on the signature sweep of each picture (`AGP.localOK`).

## Main definitions

* `AGP.slotOf`: the ancilla whose preparation and verification contain a location.

## Main statements

* `AGP.card_slot`: every ancilla has `50` locations.
* `AGP.vf_final_congr`: acceptance of an ancilla depends only on the faults in its slot.
* `AGP.vf_final_zero`: an ancilla without faults is accepted.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Quantum accuracy threshold for concatenated
distance-3 codes*, arXiv:quant-ph/0504218, §§7.2.2, 8.1 and 8.3, Figs. 7, 11 and 12;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 14.5.2.
-/

namespace AGP

open FrameCircuit

/-- The two pictures, `X` and `Z`. -/
instance : Fintype Pic where
  elems := {.X, .Z}
  complete p := by cases p <;> decide

/-! ### The slots of the ancillas -/

/-- The EC gadget of a location of the exRec and the position of the location in the gadget
(`AGP.leading`, `AGP.trailing`: the gadgets start at `0`, `142`, `291` and `433`). -/
def ecOf (l : ℕ) : Option (Fin 4 × ℕ) :=
  if l < 142 then some (0, l) else if l < 284 then some (1, l - 142)
  else if l < 291 then none else if l < 433 then some (2, l - 291)
  else if l < 575 then some (3, l - 433) else none

/-- The ancilla of a position in an EC gadget (`AGP.ec`): the `|0̄⟩` ancilla, checked in the `X`
picture, has the encoders of the ancilla and of its verifier (positions `0, …, 35`), the
verifying `CNOT`s (`72, …, 78`) and the measurement of the verifier (`86, …, 92`); the `|+̄⟩`
ancilla, checked in the `Z` picture, has the positions `36, …, 71`, `79, …, 85` and `93, …, 99`.
-/
def kindOf (o : ℕ) : Option Pic :=
  if o < 36 ∨ 72 ≤ o ∧ o < 79 ∨ 86 ≤ o ∧ o < 93 then some .X
  else if o < 72 ∨ 79 ≤ o ∧ o < 86 ∨ 93 ≤ o ∧ o < 100 then some .Z else none

/-- **The ancilla of a location** of the exRec, if any: `(p, k)` for the ancilla of the EC
gadget `k` checked in the picture `p`. -/
def slotOf (l : ℕ) : Option (Pic × Fin 4) :=
  (ecOf l).bind fun ko => (kindOf ko.2).map fun p => (p, ko.1)

/-- A location of an ancilla is a location of the exRec. -/
theorem lt_of_slotOf_eq_some {l : ℕ} {a : Pic × Fin 4} (h : slotOf l = some a) : l < 575 := by
  by_contra hl
  have : ecOf l = none := by
    unfold ecOf
    split_ifs <;> first | rfl | omega
  simp [slotOf, this] at h

/-- **Every ancilla has `50` locations** (AGP §8.3: `C = 50`). -/
theorem card_slot : ∀ a : Pic × Fin 4,
    (Finset.univ.filter fun l : Fin 575 => slotOf l = some a).card = 50 := by
  decide +kernel

/-! ### Locality of acceptance -/

/-- The verifier field of the gadget `k` read from a signature. -/
def vfOf (k : Fin 4) (c : ℕ) : ℕ :=
  (c >>> (4 * (k : ℕ))) % 2 ^ 4

/-- Reading a verifier field is linear. -/
theorem vfOf_xor (k : Fin 4) (a b : ℕ) : vfOf k (a ^^^ b) = vfOf k a ^^^ vfOf k b := by
  unfold vfOf
  rw [Nat.shiftRight_xor_distrib, Nat.xor_mod_two_pow]

/-- The verifier field of the gadget `k` is the field `k` of the signature. -/
theorem vf_eq_vfOf_sig (p : Pic) (s : ℕ) (k : Fin 4) : vf p s k = vfOf k (sig p s) := by
  have h0 := vf_lt p s 0
  have h1 := vf_lt p s 1
  have h2 := vf_lt p s 2
  have h3 := vf_lt p s 3
  fin_cases k
  · change vf p s 0 = (sig p s >>> 0) % 2 ^ 4
    rw [Nat.shiftRight_zero, sig, put_mod _ h0]
  · change vf p s 1 = (sig p s >>> 4) % 2 ^ 4
    rw [sig, put_shiftRight _ h0, put_mod _ h1]
  · change vf p s 2 = (sig p s >>> (4 + 4)) % 2 ^ 4
    rw [Nat.shiftRight_add, sig, put_shiftRight _ h0, put_shiftRight _ h1, put_mod _ h2]
  · change vf p s 3 = (sig p s >>> (4 + 4 + 4)) % 2 ^ 4
    rw [Nat.shiftRight_add, Nat.shiftRight_add, sig, put_shiftRight _ h0, put_shiftRight _ h1,
      put_shiftRight _ h2, put_mod _ h3]

/-- **The locality certificate**: in the signature sweep of the picture `p`, the verifier field
of the gadget `k` of every effect of a location outside the slot `(p, k)` vanishes. -/
def localOK (p : Pic) : Bool :=
  (sigSweep p).2.all fun e => e.2.all fun v =>
    (List.finRange 4).all fun k => decide (slotOf e.1 = some (p, k)) || vfOf k v == 0

/-- The locality certificate holds in both pictures (kernel computation). -/
theorem localOK_eq_true (p : Pic) : localOK p = true := by
  cases p <;> decide +kernel

/-- The final verifier field as a sum over the fault table. -/
theorem vf_final (p : Pic) (k : Fin 4) (φ : ℕ → ℕ) {u : ℕ} (hu : u < 2 ^ 14) :
    vf p (final p φ u) k = tabEval φ ((sigSweep p).2.map fun e => (e.1, e.2.map (vfOf k))) := by
  rw [vf_eq_vfOf_sig, sig_final (inputs_of_check p) φ hu, tabEval_map (vfOf_xor k)]

/-- A table evaluates equally under two fault configurations that agree at every entry with a
nonzero vector. -/
theorem tabEval_congr {φ φ' : ℕ → ℕ} {tab : List (ℕ × List ℕ)}
    (h : ∀ e ∈ tab, (∀ v ∈ e.2, v = 0) ∨ φ e.1 = φ' e.1) : tabEval φ tab = tabEval φ' tab := by
  induction tab with
  | nil => rfl
  | cons e tab ih =>
    obtain ⟨l, vs⟩ := e
    rw [tabEval, tabEval, ih fun e he => h e (List.mem_cons_of_mem _ he)]
    rcases h (l, vs) List.mem_cons_self with h0 | heq
    · rw [combine_eq_zero h0, combine_eq_zero h0]
    · rw [heq]

/-- **Acceptance of an ancilla depends only on the faults in its slot**: the verifier field of
the ancilla `(p, k)` in the final state of the picture `p` is the same for two fault
configurations that agree on the slot, whatever the input errors of the data blocks. -/
theorem vf_final_congr (p : Pic) (k : Fin 4) {φ φ' : ℕ → ℕ}
    (h : ∀ l, slotOf l = some (p, k) → φ l = φ' l) {u u' : ℕ} (hu : u < 2 ^ 14)
    (hu' : u' < 2 ^ 14) : vf p (final p φ u) k = vf p (final p φ' u') k := by
  rw [vf_final p k φ hu, vf_final p k φ' hu']
  refine tabEval_congr fun e he => ?_
  obtain ⟨e₀, he₀, rfl⟩ := List.mem_map.mp he
  by_cases hs : slotOf e₀.1 = some (p, k)
  · exact Or.inr (h _ hs)
  · refine Or.inl fun v hv => ?_
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hv
    have hok := localOK_eq_true p
    simp only [localOK, List.all_eq_true, Bool.or_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
    exact (hok e₀ he₀ c hc k (List.mem_finRange k)).resolve_left hs

/-- The verifier fields of the zero state vanish. -/
theorem vf_zero (p : Pic) (k : ℕ) : vf p 0 k = 0 := by
  have h := vf_xor p 0 0 k
  rwa [Nat.xor_self, Nat.xor_self] at h

/-- **An ancilla without faults is accepted**, whatever the input errors of the data blocks and
the faults outside its slot. -/
theorem vf_final_zero (p : Pic) (k : Fin 4) {φ : ℕ → ℕ}
    (h : ∀ l, slotOf l = some (p, k) → φ l = 0) {u : ℕ} (hu : u < 2 ^ 14) :
    vf p (final p φ u) k = 0 := by
  rw [vf_final_congr p k (φ' := fun _ => 0) h hu (Nat.two_pow_pos 14), final_zero, vf_zero]

/-- The acceptance of all ancillas checked in the picture `p` does not depend on the input
errors of the data blocks. -/
theorem accepts_final_iff (p : Pic) (φ : ℕ → ℕ) {u : ℕ} (hu : u < 2 ^ 14) :
    Accepts p (final p φ u) ↔ ∀ k : Fin 4, vf p (final p φ 0) k = 0 := by
  have hc : ∀ k : Fin 4, vf p (final p φ u) k = vf p (final p φ 0) k := fun k =>
    vf_final_congr p k (fun _ _ => rfl) hu (Nat.two_pow_pos 14)
  rw [accepts_iff]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩ k
    rw [← hc k]
    fin_cases k
    exacts [h0, h1, h2, h3]
  · intro h
    exact ⟨(hc 0).trans (h 0), (hc 1).trans (h 1), (hc 2).trans (h 2), (hc 3).trans (h 3)⟩

end AGP
