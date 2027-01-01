/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.Universal.Gadgets.Table
import FTQCLean.FT.MeasurementFree.Universal.Magic.FragPrep
import FTQCLean.FT.MeasurementFree.Universal.Magic.FragReal
/-!
# The measurement-free gadgets with the preparation of magic states (Section 15.3.1)

Gottesman, Section 15.3.1 (p. 288) with Section 13.5: the table of measurement-free gadgets
`MFGad.mfGad` is extended by the gadget of the preparation of a qubit in the magic state
`T|+⟩` (`MFGad.tPrepG`: the encoder with the magic state as input). The preparations of magic
states are the fragile locations: their gadget is correct without faults only, every other
gadget with at most one fault.

The first location of the gadget of a preparation of a magic state is again such a
preparation, on a qubit of the block, and no other location of any gadget is one: a magic
state of the level `k + 1` is made from one magic state of the level `k` and Clifford
locations.

## Main definitions

* `MFGad.tFr`: the preparations of magic states.
* `MFGad.mfDomT`: the locations that have a gadget in the extended table.
* `MFGad.gadLT`, `MFGad.mfGadT`: the extended table.

## Main statements

* `MFGad.mfGadT_wf`, `MFGad.mfGadT_gad_mem_dom`, `MFGad.mfGadT_ec_mem_dom`.
* `MFGad.mfGadT_gad_mem_tFr_iff`, `MFGad.mfGadT_ec_notMem_tFr`: where the fragile locations
  of the next level are.
* `MFGad.mfGadT_correctDF`: the extended table is correct, the preparations of magic states
  without faults.
* `MFGad.mem_mfDomT_of_mem_injT`: the locations of a magic state injection, the preparation
  of the magic state included, have gadgets.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Sections 13.3, 13.5, 15.3.1 (pp. 286–291, Figures 15.4, 15.5).
-/

open Finset Matrix

namespace HilbertMB

open HilbertStrip SteaneCh Wire

namespace MFGad

variable {W : Type}

/-- **The fragile locations**: the preparations of a qubit in the magic state `T|+⟩`. -/
noncomputable def tFr : Set (WLoc W) :=
  Set.range prepT

/-- The preparation of a magic state is a fragile location. -/
theorem prepT_mem_tFr (a : W) : prepT a ∈ (tFr : Set (WLoc W)) :=
  ⟨a, rfl⟩

/-- The preparations of magic states on different qubits are different. -/
theorem prepT_injective : Function.Injective (prepT : W → WLoc W) := by
  intro a b h
  have h' : ({a} : Finset W) = {b} := by
    simp only [prepT, WLoc.prep.injEq] at h
    exact h.1
  exact Finset.singleton_injective h'

open Classical in
/-- **The locations of the gadget of a location, in the table with magic states**: the encoder
with the magic state as input for the preparation of a magic state, the locations of
`MFGad.gadL` otherwise. -/
noncomputable def gadLT (k : WLoc W) : List (WLoc (W × ECQ2)) :=
  if h : ∃ a, k = prepT a then tPrepG h.choose else gadL k

/-- The gadget of the preparation of a magic state is the encoder with that state as input. -/
theorem gadLT_prepT (a : W) : gadLT (prepT a) = tPrepG a := by
  have h : ∃ b, prepT a = prepT b := ⟨a, rfl⟩
  rw [gadLT, dite_eq_left h, ← prepT_injective h.choose_spec]

/-- The gadget of a location that is not fragile is that of the table without magic states. -/
theorem gadLT_of_notMem {k : WLoc W} (hk : k ∉ (tFr : Set (WLoc W))) : gadLT k = gadL k := by
  rw [gadLT, dite_eq_right fun ⟨a, ha⟩ => hk ⟨a, ha.symm⟩]

variable (W) in
/-- **The gadgets of one level of the measurement-free tower with magic states** (Gottesman,
Section 15.3.1 with Section 13.5): those of `MFGad.mfGad`, and the encoder with the magic
state as input for the preparation of a magic state. -/
noncomputable def mfGadT : WGad W ECQ2 where
  N := (mfGad W).N
  M := (mfGad W).M
  xbit := (mfGad W).xbit
  ec := (mfGad W).ec
  gad k l := (gadLT k).getD l (WLoc.idle ∅)

/-- The locations of the gadget of a location that is not fragile are those of the table
without magic states. -/
theorem mfGadT_gad_of_notMem {k : WLoc W} (hk : k ∉ (tFr : Set (WLoc W))) (l : ℕ) :
    (mfGadT W).gad k l = (mfGad W).gad k l := by
  change (gadLT k).getD l _ = (gadL k).getD l _
  rw [gadLT_of_notMem hk]

/-- The locations of the gadget of the preparation of a magic state. -/
theorem mfGadT_gad_prepT (a : W) (l : ℕ) :
    (mfGadT W).gad (prepT a) l = (tPrepG a).getD l (WLoc.idle ∅) := by
  change (gadLT (prepT a)).getD l _ = _
  rw [gadLT_prepT]

/-- The first location of the gadget of the preparation of a magic state is the preparation of
a magic state on the data wire `1` of the block. -/
theorem mfGadT_gad_prepT_zero (a : W) : (mfGadT W).gad (prepT a) 0 = prepT (a, dW 1) :=
  (mfGadT_gad_prepT a 0).trans (tPrepL_getD_zero _ _)

/-- The data wires of the block of a qubit are qubits of the next level. -/
theorem bit1_dW {bit : W → Bool} {a : W} (ha : bit a = false) (i : Fin 7) :
    (mfGadT W).bit1 bit (a, dW i) = false := by
  change (bit a || MFSteane.mfBit (dW i)) = false
  rw [ha]
  rfl

/-- The preparation of a magic state is not the preparation of a qubit in `|0⟩`. -/
theorem not_isPrep0_prepT (a : W) : ¬ IsPrep0 (prepT a) := by
  classical
  intro h
  obtain ⟨q, hq, hζ⟩ := h {a} (tState a) rfl
  obtain rfl : a = q := Finset.singleton_injective hq
  have h1 := hζ ⟨fun w => if w = a then 1 else 0, fun w hw => by simp_all⟩
  simp [tState, Complex.exp_ne_zero] at h1

/-- A location whose preparations are preparations of single qubits in `|0⟩` is not
fragile. -/
theorem notMem_tFr_of_isPrep0 {k : WLoc W} (hk : IsPrep0 k) : k ∉ (tFr : Set (WLoc W)) :=
  fun ⟨a, ha⟩ => not_isPrep0_prepT a (ha ▸ hk)

section Encoder

variable {X : Type}

/-- The encoder with the magic state as input has no copy. -/
theorem tPrepL_ne_copy (b : Fin 7 → X) : ∀ k ∈ tPrepL b, ∀ q c, k ≠ WLoc.copy q c := by
  intro k hk q c e
  subst e
  simp [tPrepL, prepT, prep0] at hk

variable [DecidableEq X]

/-- The locations of the encoder with the magic state as input act on its seven qubits. -/
theorem supp_subset_of_mem_tPrepL (b : Fin 7 → X) {k : WLoc X} (hk : k ∈ tPrepL b) :
    k.supp ⊆ univ.image b := by
  simp only [tPrepL, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [prepT, prep0, WLoc.supp, Finset.insert_subset_iff]

variable [Fintype X]

/-- **The locations of the encoder with the magic state as input, after the first**, are
locations of a table, for seven distinct qubits. -/
theorem tabLoc_of_mem_tail_tPrepL {bit : X → Bool} {b : Fin 7 → X} (hb : Function.Injective b)
    (h0 : ∀ i, bit (b i) = false) {k : WLoc X} (hk : k ∈ (tPrepL b).tail) : TabLoc bit k := by
  simp only [tPrepL, List.tail_cons, List.mem_cons, List.not_mem_nil, or_false] at hk
  rcases hk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals first
    | exact tabLoc_prep0 (h0 _)
    | exact tabLoc_had (h0 _)
    | exact tabLoc_cnot (hb.ne (by decide)) (h0 _) (h0 _)

/-- The locations of the encoder with the magic state as input, padded by idle locations on no
wire, are locations of a table away from the first position. -/
theorem tabLoc_tPrepL_getD {bit : X → Bool} {b : Fin 7 → X} (hb : Function.Injective b)
    (h0 : ∀ i, bit (b i) = false) {l : ℕ} (hl : l ≠ 0) :
    TabLoc bit ((tPrepL b).getD l (WLoc.idle ∅)) := by
  obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hl
  exact tabLoc_getD (fun _ => tabLoc_of_mem_tail_tPrepL hb h0) l

end Encoder

/-- No location of an EC gadget is the preparation of a magic state. -/
theorem mfGadT_ec_notMem_tFr (b : Bool) (w : W) (l : ℕ) :
    ((mfGadT W).ec b l).map (Function.Embedding.sectR w ECQ2) ∉
      (tFr : Set (WLoc (W × ECQ2))) := by
  rintro ⟨a, ha⟩
  exact not_isPrep0_prepT a (ha ▸ (tabLoc_ec (W := W) b l).2.1.map _)

variable [Fintype W] [DecidableEq W]

/-- **The locations that have a gadget in the table with magic states**: those of
`MFGad.mfDom` and the preparations of qubits in the magic state. -/
def mfDomT (bit : W → Bool) : Set (WLoc W) :=
  mfDom bit ∪ {k | ∃ a, bit a = false ∧ k = prepT a}

/-- A location with a measurement-free gadget has a gadget in the table with magic states. -/
theorem mem_mfDomT_of_mem_mfDom {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) :
    k ∈ mfDomT bit :=
  Or.inl hk

/-- The preparation of a qubit in the magic state has a gadget. -/
theorem prepT_mem_mfDomT {bit : W → Bool} {a : W} (ha : bit a = false) :
    prepT a ∈ mfDomT bit :=
  Or.inr ⟨a, ha, rfl⟩

/-- The preparation of a magic state is not a location of the table without magic states. -/
theorem prepT_notMem_mfDom (bit : W → Bool) (a : W) : prepT a ∉ mfDom bit :=
  fun h => not_isPrep0_prepT a h.2

/-- A location of the table with magic states is fragile or a location of the table without
magic states, not both. -/
theorem mem_mfDom_of_notMem_tFr {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDomT bit)
    (hf : k ∉ (tFr : Set (WLoc W))) : k ∈ mfDom bit := by
  rcases hk with hk | ⟨a, -, rfl⟩
  · exact hk
  · exact absurd (prepT_mem_tFr a) hf

/-- A location of the table without magic states is not fragile. -/
theorem notMem_tFr_of_mem_mfDom {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDom bit) :
    k ∉ (tFr : Set (WLoc W)) :=
  notMem_tFr_of_isPrep0 hk.2

/-- **The locations of the gadget of the preparation of a magic state, after the first**, are
locations of a table for the bits of the next level. -/
theorem tabLoc_mfGadT_gad_prepT {bit : W → Bool} {a : W} (ha : bit a = false) {l : ℕ}
    (hl : l ≠ 0) : TabLoc ((mfGadT W).bit1 bit) ((mfGadT W).gad (prepT a) l) := by
  rw [mfGadT_gad_prepT]
  exact tabLoc_tPrepL_getD (fun i j h => dW_inj.1 (congrArg Prod.snd h)) (bit1_dW ha) hl

/-- **The measurement-free gadgets with magic states are well formed.** -/
theorem mfGadT_wf (bit : W → Bool) : (mfGadT W).WF bit (mfDomT bit) where
  ec_ok := (mfGad_wf bit).ec_ok
  gad_ok k hk hok l := by
    by_cases hf : k ∈ (tFr : Set (WLoc W))
    · obtain ⟨a, rfl⟩ := hf
      have ha : bit a = false := hok.1 a (Finset.mem_singleton_self a)
      rcases eq_or_ne l 0 with rfl | hl
      · rw [mfGadT_gad_prepT_zero]
        exact prepT_ok (bit1_dW ha 1)
      · exact (tabLoc_mfGadT_gad_prepT ha hl).1
    · rw [mfGadT_gad_of_notMem hf]
      exact (mfGad_wf bit).gad_ok k (mem_mfDom_of_notMem_tFr hk hf) hok l
  gad_supp k hk l := by
    by_cases hf : k ∈ (tFr : Set (WLoc W))
    · obtain ⟨a, rfl⟩ := hf
      rw [mfGadT_gad_prepT]
      rcases getD_mem_or (tPrepG a) l (WLoc.idle ∅) with h | h
      · refine (supp_subset_of_mem_tPrepL _ h).trans (Finset.image_subset_iff.2 fun i _ => ?_)
        exact Finset.mem_product.2 ⟨Finset.mem_singleton_self a, Finset.mem_univ _⟩
      · rw [h]
        exact Finset.empty_subset _
    · rw [mfGadT_gad_of_notMem hf]
      exact (mfGad_wf bit).gad_supp k (mem_mfDom_of_notMem_tFr hk hf) l
  ec_fresh := (mfGad_wf bit).ec_fresh
  gad_fresh k hk l q c h := by
    by_cases hf : k ∈ (tFr : Set (WLoc W))
    · obtain ⟨a, rfl⟩ := hf
      rw [mfGadT_gad_prepT] at h
      rcases getD_mem_or (tPrepG a) l (WLoc.idle ∅) with h' | h'
      · exact absurd h (tPrepL_ne_copy _ _ h' q c)
      · rw [h'] at h
        cases h
    · simp only [mfGadT_gad_of_notMem hf] at h ⊢
      exact (mfGad_wf bit).gad_fresh k (mem_mfDom_of_notMem_tFr hk hf) l q c h

/-- **The locations of the gadget of a location have gadgets**, in the table with magic
states. -/
theorem mfGadT_gad_mem_dom {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDomT bit) (l : ℕ) :
    (mfGadT W).gad k l ∈ mfDomT ((mfGadT W).bit1 bit) := by
  rcases hk with hk | ⟨a, ha, rfl⟩
  · rw [mfGadT_gad_of_notMem (notMem_tFr_of_mem_mfDom hk)]
    exact Or.inl (mfGad_gad_mem_dom hk l)
  · rcases eq_or_ne l 0 with rfl | hl
    · rw [mfGadT_gad_prepT_zero]
      exact prepT_mem_mfDomT (bit1_dW ha 1)
    · have h := tabLoc_mfGadT_gad_prepT ha hl
      exact Or.inl ⟨h.1, h.2.1⟩

/-- **The locations of the EC gadget of a wire, placed on its block, have gadgets.** -/
theorem mfGadT_ec_mem_dom (bit : W → Bool) (w : W) (l : ℕ) :
    ((mfGadT W).ec (bit w) l).map (Function.Embedding.sectR w ECQ2) ∈
      mfDomT ((mfGadT W).bit1 bit) :=
  Or.inl (mfGad_ec_mem_dom bit w l)

/-- **The fragile locations of the next level**: a location of a gadget is the preparation of
a magic state exactly when it is the first location of the gadget of such a preparation. -/
theorem mfGadT_gad_mem_tFr_iff {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDomT bit) (l : ℕ) :
    (mfGadT W).gad k l ∈ (tFr : Set (WLoc (W × ECQ2))) ↔
      k ∈ (tFr : Set (WLoc W)) ∧ l = 0 := by
  rcases hk with hk | ⟨a, ha, rfl⟩
  · have hf := notMem_tFr_of_mem_mfDom hk
    rw [mfGadT_gad_of_notMem hf]
    exact iff_of_false (notMem_tFr_of_mem_mfDom (mfGad_gad_mem_dom hk l)) fun h => hf h.1
  · refine ⟨fun h => ⟨prepT_mem_tFr a, ?_⟩, fun h => ?_⟩
    · by_contra hl
      exact notMem_tFr_of_isPrep0 (tabLoc_mfGadT_gad_prepT ha hl).2.1 h
    · rw [h.2, mfGadT_gad_prepT_zero]
      exact prepT_mem_tFr _

/-- A location of a gadget acts on at most as many wires as the location, or on at most `15`
wires. -/
theorem card_supp_gadT_le {bit : W → Bool} {k : WLoc W} (hk : k ∈ mfDomT bit) (l : ℕ) :
    ((mfGadT W).gad k l).supp.card ≤ max k.supp.card 15 := by
  rcases hk with hk | ⟨a, ha, rfl⟩
  · rw [mfGadT_gad_of_notMem (notMem_tFr_of_mem_mfDom hk)]
    exact card_supp_gad_le hk l
  · rcases eq_or_ne l 0 with rfl | hl
    · rw [mfGadT_gad_prepT_zero]
      simp [prepT, WLoc.supp]
    · exact (tabLoc_mfGadT_gad_prepT ha hl).2.2.trans (le_max_right _ _)

set_option maxRecDepth 8000 in
/-- **The measurement-free gadgets with magic states are correct, the preparations of magic
states without faults** (Gottesman, Section 15.3.1, Figures 15.4, 15.5, with Section 13.5):
the EC gadgets and the gadgets of the locations other than preparations of magic states with
at most one fault. -/
theorem mfGadT_correctDF (bit : W → Bool) :
    (mfGadT W).CorrectDF mfCode.code bit (mfDomT bit) tFr 1 where
  ec := (mfGad_correctD bit).ec
  gad k hk hf _ _ _ e f a0 F h1 h2 p := by
    have hk' := mem_mfDom_of_notMem_tFr hk hf
    simp only [mfGadT_gad_of_notMem hf] at h1 h2
    exact (mfGad_correctD bit).gad k hk' e f a0 F h1 h2 p
  gad0 k hk hf _ _ _ e f a0 h1 h2 p := by
    obtain ⟨a, rfl⟩ := hf
    have ha : bit a = false := by
      rcases hk with hk | ⟨b, hb, h⟩
      · exact absurd hk (prepT_notMem_mfDom bit a)
      · rw [prepT_injective h]
        exact hb
    simp only [mfGadT_gad_prepT] at h1 h2
    exact gadOK0_prepT ha e f a0 h1 h2 p

/-- **The locations of a magic state injection have gadgets, the preparation of the magic
state included** (Gottesman, Sections 13.3, 15.3.1): the preparation of `T|+⟩` on the qubit
`a`, then the reset of the bit `c`, the `CNOT` from `q` to `a`, the copy of `a` onto `c` and
the phase gate on `q` controlled by `c`. -/
theorem mem_mfDomT_of_mem_injT {bit : W → Bool} {q a c : W} (hq : bit q = false)
    (ha : bit a = false) (hc : bit c = true) (hqa : q ≠ a) {k : WLoc W}
    (hk : k ∈ prepT a :: injL q a c) : k ∈ mfDomT bit := by
  rcases List.mem_cons.1 hk with rfl | hk
  · exact prepT_mem_mfDomT ha
  · exact Or.inl (mem_mfDom_of_mem_injL hq ha hc hqa hk)

end MFGad

end HilbertMB
