/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Gadget.FrameGadgets
import FTQCLean.FT.Hamiltonian.Twirling.RobustSuppression

/-!
# Bacon–Shor gauge-check error correction: ECRP, ECCP and a one-level memory threshold

Gottesman, Section 18.3 (the fault-tolerance benefit of subsystem codes, Aliferis–Cross), in
the Pauli-frame model of `FTQCLean.FT.Gadget.FrameGadgets` and
`FTQCLean.Stabilizer.CodeFamilies.BaconShorExtraction`.

## Subsystem codes in the Pauli-frame model

For a subsystem code `C` with stabilizer space `S = C.stab.hat` and gauge space
`G = C.gaugeHat` (`S ≤ G ≤ S^⊥`), the filters are those of the stabilizer, while logical frames
are compared modulo the gauge group, since gauge operators act trivially on the logical
subsystem. So the recovery property is `ECGadget.IsECRP S t` and the correctness property is
`ECGadget.IsECCP G t`, both the definitions of `FrameGadgets` (Definitions 10.17 and 10.18), and
the distance is the dressed distance `C.DressedDistGE`. The sharpening argument of
`PauliFrame.Decodes.sharpen` (which needs an isotropic `V`) is redone for this pair:

* `add_mem_gaugeHat_of_decodes`: uniqueness of the decoded logical class modulo the gauge group;
* `decodes_sharpen`, `decodes_of_ecrp_eccp`: ECRP + ECCP give an exact error count;
* `memOut_decodes`: a memory (EC, wait, EC, …) whose exRecs all have at most `t` faults ends at
  most `t` errors away from the stored logical frame (Theorem 10.1 for the memory exRec).

## The `[[9, 1, 3]]` Bacon–Shor EC gadget

`ecGadget` measures the twelve weight-2 gauge checks of `bs3Round` (each with one ancilla and two
`CNOT`s, `BaconShorExtraction.GaugeCheck.run`), assembles the stabilizer syndrome from the
products of the gauge outcomes over rows and columns (`bitsSyn`, `bitsSyn_clean`), and, if it is
nontrivial, corrects with the syndrome of a second round; the second round is always performed,
and the faults of both rounds count. The decoder `dec` puts a single-qubit Pauli at the odd row
and the odd column (`add_dec_mem_dual`). Proved:

* `ecGadget_isECRP`: ECRP with `t = 1`. Every frame passes the `1`-filter of this code
  (`passesFilter_one`: every syndrome is that of a single-qubit error), so the content is the
  fault-free case: the output lies in the dressed normalizer.
* `ecGadget_isECCP`: ECCP with `t = 1`, modulo the gauge group. The key facts are that one fault
  in a round leaves a row/column-bounded error (`runRound_single_fault`), which is a single-qubit
  error modulo the gauge group (`exists_weight_le_one_of_rowColBounded`), and that a round with a
  fault is followed by a fault-free round when it matters.
* `ecGadget_decodes`: ECRP + ECCP, the exact error count.

## A one-level threshold for the Bacon–Shor memory

`MemFaults.out` runs `T` steps (a wait with an arbitrary Pauli error, then `ecGadget`) after a
first `ecGadget`, with faults confined to a fault path on the locations `MemLoc T`: four per
gauge check and round, one per qubit and wait. Each exRec (`exRec k`) has `201` locations.

* `out_decodes_of_exRec_good`: if every exRec has at most one faulty location, the output
  decodes to the stored logical state.
* `memory_fails_prob_le`: under local stochastic noise of rate `p`
  (`IsLocalStochastic`, Gottesman Section 14.1) and an adversary choosing arbitrary Pauli faults
  on each fault path, the memory fails with probability at most `20100 T p²`;
  `memory_fails_prob_lt`: below `p = 1/20100` this beats `T` unencoded waits;
  `memory_fails_prob_le_independent`: the instance for independent noise (`faultWeight`), with
  `MemFaults.zero_confined` showing that the confinement hypothesis is satisfiable.

## What is not proved

* Only the memory exRec is treated. Gate gadgets (transversal `CNOT`, preparations,
  measurements) for the subsystem code and their GPP/GCP are not, and neither is the located
  one-block protocol of `FTQCLean.FT.Gadget.GenericThreshold`, whose definitions use a single
  isotropic stabilizer space for both the filters and the decoder; transplanting it to the pair
  `(S, G)` would give the full one-level threshold for Bacon–Shor circuits.
* Concatenation (a threshold below which the logical error goes to zero) is not proved; only
  the one-level statement `20100 T p²`.
* The ECRP/ECCP analysis is for the `3 × 3` code (`t = 1`); for larger Bacon–Shor codes one
  round of gauge measurements is not enough, since a fault between the two checks of a row
  gives a syndrome inconsistent with a low-weight error.
* As in `BaconShorExtraction`, the model is the Pauli frame; the Hilbert-space lift is by
  linearity (Gottesman, Theorem 10.1, Corollary 10.2) and is not redone here.

## References

* P. Aliferis, A. W. Cross, *Subsystem fault tolerance with the Bacon–Shor code*, Phys. Rev.
  Lett. 98, 220502 (2007).
* D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
  Definitions 10.16–10.18, Theorem 10.1, Section 14.1, Section 18.3.
-/

open Finset SubsystemCode PauliFrame BaconShorExtraction

namespace BaconShorExRec

/-! ### Decoding modulo the gauge group -/

section Subsystem

variable {ι : Type*} [Fintype ι] (C : SubsystemCode ι)

theorem dual_gaugeHat_le : Symp.dual C.gaugeHat ≤ Symp.dual C.stab.hat :=
  Symp.dual_le_dual C.hat_le_gaugeHat

variable {C}

/-- Enlarging the subspace modulo which frames are compared preserves decoding. -/
theorem decodes_mono_space {V W : Submodule F2 (Symp ι F2)} (hVW : V ≤ W) {r : ℕ}
    {e l : Symp ι F2} (h : Decodes V r e l) : Decodes W r e l := by
  obtain ⟨f, hf, hm⟩ := h
  exact ⟨f, hf, hVW hm⟩

/-- **Uniqueness of the decoded logical class of a subsystem code.** Two decompositions of the
same frame modulo the gauge group, with `r₁` and `r₂` errors and dressed logical frames, have
logical frames that agree modulo the gauge group when `r₁ + r₂` is below the dressed distance. -/
theorem add_mem_gaugeHat_of_decodes {d r₁ r₂ : ℕ} (hd : C.DressedDistGE d) {e l₁ l₂ : Symp ι F2}
    (h₁ : Decodes C.gaugeHat r₁ e l₁) (h₂ : Decodes C.gaugeHat r₂ e l₂)
    (hl₁ : l₁ ∈ Symp.dual C.stab.hat) (hl₂ : l₂ ∈ Symp.dual C.stab.hat) (hr : r₁ + r₂ < d) :
    l₁ + l₂ ∈ C.gaugeHat := by
  obtain ⟨f₁, hf₁, hm₁⟩ := h₁
  obtain ⟨f₂, hf₂, hm₂⟩ := h₂
  have hsum : f₁ + f₂ + (l₁ + l₂) ∈ C.gaugeHat := by
    have : f₁ + f₂ + (l₁ + l₂) = (e + f₁ + l₁) + (e + f₂ + l₂) := by f2_abel
    rw [this]
    exact C.gaugeHat.add_mem hm₁ hm₂
  have hdual : f₁ + f₂ ∈ Symp.dual C.stab.hat := by
    have : f₁ + f₂ = (f₁ + f₂ + (l₁ + l₂)) + (l₁ + l₂) := by f2_abel
    rw [this]
    exact (Symp.dual _).add_mem (C.gaugeHat_le_dual_hat hsum) ((Symp.dual _).add_mem hl₁ hl₂)
  have hf : f₁ + f₂ ∈ C.gaugeHat := dressedDistGE_iff_symp.1 hd _ hdual
    (lt_of_le_of_lt ((Symp.weight_add_le _ _).trans (Nat.add_le_add hf₁ hf₂)) hr)
  have : l₁ + l₂ = (f₁ + f₂ + (l₁ + l₂)) + (f₁ + f₂) := by f2_abel
  rw [this]
  exact C.gaugeHat.add_mem hsum hf

/-- **Sharpening for subsystem codes**: a frame that decodes to the dressed logical frame `l`
modulo the gauge group within the correction radius `t`, and passes the `s`-filter of the
stabilizer, is `s` errors away from `l` modulo the gauge group. -/
theorem decodes_sharpen {t s : ℕ} (hd : C.DressedDistGE (2 * t + 1)) {e l : Symp ι F2}
    (h : Decodes C.gaugeHat t e l) (hl : l ∈ Symp.dual C.stab.hat) (hs : s ≤ t)
    (hf : PassesFilter C.stab.hat s e) : Decodes C.gaugeHat s e l := by
  obtain ⟨l', hl', h'⟩ := hf.exists_decodes
  have h'' := decodes_mono_space C.hat_le_gaugeHat h'
  exact h''.congr_logical (add_mem_gaugeHat_of_decodes hd h'' h hl' hl (by omega))

/-- **ECRP and ECCP of a subsystem EC gadget combine to an exact error count**: the recovery
property is stated with the stabilizer filter, the correctness property modulo the gauge group;
with `s` faults and `r + s ≤ t`, the output is `s` errors away from the logical frame of the
input, modulo the gauge group. -/
theorem decodes_of_ecrp_eccp {Φ : Type*} {E : ECGadget ι Φ} {t : ℕ}
    (hR : E.IsECRP C.stab.hat t) (hC : E.IsECCP C.gaugeHat t)
    (hd : C.DressedDistGE (2 * t + 1)) {r : ℕ} {e l : Symp ι F2} {φ : Φ}
    (hl : l ∈ Symp.dual C.gaugeHat) (h : Decodes C.gaugeHat r e l) (hrs : r + E.faults φ ≤ t) :
    Decodes C.gaugeHat (E.faults φ) (E.out e φ) l :=
  decodes_sharpen hd (hC r e l φ hl h hrs) (dual_gaugeHat_le C hl) (by omega)
    (hR e φ (by omega))

/-! ### A memory of repeated error correction -/

variable {Φ : Type*}

/-- **A quantum memory built from an EC gadget.** Starting from the frame `e`, the gadget runs
with the branch `φ₀`; each later step is a wait, on which the Pauli error `w` occurs, followed by
the gadget with the branch `φ`. -/
def memOut (E : ECGadget ι Φ) : Symp ι F2 → Φ → List (Symp ι F2 × Φ) → Symp ι F2
  | e, φ₀, [] => E.out e φ₀
  | e, φ₀, (w, φ) :: l => memOut E (E.out e φ₀ + w) φ l

/-- The extended rectangles of the memory are good: every exRec (an EC gadget, a wait, the next
EC gadget) has at most `t` faults in all. -/
def GoodChain (E : ECGadget ι Φ) (t : ℕ) : Φ → List (Symp ι F2 × Φ) → Prop
  | _, [] => True
  | φ₀, (w, φ) :: l => E.faults φ₀ + Symp.weight w + E.faults φ ≤ t ∧ GoodChain E t φ l

/-- **One level of fault tolerance for a memory** (Gottesman, Theorem 10.1 for the memory
exRec). If the input is `r` errors away from the logical frame `l`, the first gadget has `s₀`
faults with `r + s₀ ≤ t`, and every exRec has at most `t` faults, then the final output is at
most `t` errors away from `l` modulo the gauge group, so the ideal decoder returns `l`. -/
theorem memOut_decodes {E : ECGadget ι Φ} {t : ℕ}
    (hR : E.IsECRP C.stab.hat t) (hC : E.IsECCP C.gaugeHat t)
    (hd : C.DressedDistGE (2 * t + 1)) {l : Symp ι F2} (hl : l ∈ Symp.dual C.gaugeHat) :
    ∀ (steps : List (Symp ι F2 × Φ)) (r : ℕ) (e : Symp ι F2) (φ₀ : Φ),
      Decodes C.gaugeHat r e l → r + E.faults φ₀ ≤ t → GoodChain E t φ₀ steps →
      Decodes C.gaugeHat t (memOut E e φ₀ steps) l
  | [], r, e, φ₀, h, hr, _ => (decodes_of_ecrp_eccp hR hC hd hl h hr).mono (by omega)
  | (w, φ) :: steps, r, e, φ₀, h, hr, hg => by
    have h1 := (decodes_of_ecrp_eccp hR hC hd hl h hr).add_weight (le_refl (Symp.weight w))
    exact memOut_decodes hR hC hd hl steps _ _ φ h1 hg.1 hg.2

end Subsystem

/-! ### The `[[9, 1, 3]]` Bacon–Shor code: parities, syndromes and a decoder -/

section BS33

/-- The row parities of the `X` part of a frame. -/
def rowPar (v : Symp (Fin 3 × Fin 3) F2) : Fin 3 → F2 := baconShorRowSum 3 3 (Symp.x v)

/-- The column parities of the `Z` part of a frame. -/
def colPar (v : Symp (Fin 3 × Fin 3) F2) : Fin 3 → F2 := baconShorColSum 3 3 (Symp.z v)

theorem rowPar_add (v w : Symp (Fin 3 × Fin 3) F2) : rowPar (v + w) = rowPar v + rowPar w := by
  simp [rowPar]

theorem colPar_add (v w : Symp (Fin 3 × Fin 3) F2) : colPar (v + w) = colPar v + colPar w := by
  simp [colPar]

/-- The gauge group of the Bacon–Shor code: even `X` parity in every row, even `Z` parity in
every column. -/
theorem mem_gaugeHat_iff {v : Symp (Fin 3 × Fin 3) F2} :
    v ∈ baconShor33.gaugeHat ↔ rowPar v = 0 ∧ colPar v = 0 := by
  rw [SubsystemCode.baconShor33, baconShor_eq_ofCSS, ofCSS_mem_gaugeHat]
  rfl

/-- The dressed normalizer of the Bacon–Shor code: all rows have the same `X` parity and all
columns the same `Z` parity. -/
theorem mem_dual_hat_iff {v : Symp (Fin 3 × Fin 3) F2} :
    v ∈ Symp.dual baconShor33.stab.hat ↔
      (∀ i, rowPar v i = rowPar v 0) ∧ (∀ j, colPar v j = colPar v 0) := by
  have h : v ∈ Symp.dual baconShor33.stab.hat ↔
      Pauli.ofSymp v ∈ baconShor33.stab.normalizer := by
    rw [StabCode.mem_normalizer_iff_toSymp, GenPauli.toSymp_ofSymp]
  rw [h]
  change Pauli.ofSymp v ∈ (baconShorCSS 3 3 _ _).toStabCode.normalizer ↔ _
  rw [CSSCode.mem_normalizer_toStabCode]
  change (Symp.x v ∈ (baconShorSZ 3 3 _).dual ∧ Symp.z v ∈ (baconShorSX 3 3 _).dual) ↔ _
  rw [mem_dual_baconShorSZ, mem_dual_baconShorSX]
  rfl

/-- The syndrome of a frame: the bits of the stabilizer generators `X`-columns `0, 1`,
`X`-columns `1, 2`, `Z`-rows `0, 1`, `Z`-rows `1, 2`. -/
def syn (v : Symp (Fin 3 × Fin 3) F2) : Fin 4 → F2 :=
  ![colPar v 0 + colPar v 1, colPar v 1 + colPar v 2, rowPar v 0 + rowPar v 1,
    rowPar v 1 + rowPar v 2]

/-- The odd index of a parity vector on three sites from its two adjacent differences. -/
def oddIdx (s t : F2) : Fin 3 :=
  if s = 1 ∧ t = 0 then 0 else if s = 1 ∧ t = 1 then 1 else if s = 0 ∧ t = 1 then 2 else 0

/-- Whether the two adjacent differences flag an error. -/
def flag (s t : F2) : F2 := if s = 0 ∧ t = 0 then 0 else 1

/-- The finite check behind the decoder: flipping the parity at `oddIdx` makes every parity
vector on three sites constant. -/
theorem fix3 : ∀ (a : Fin 3 → F2) (i : Fin 3),
    a i + (Pi.single (oddIdx (a 0 + a 1) (a 1 + a 2)) (flag (a 0 + a 1) (a 1 + a 2)) :
      Fin 3 → F2) i =
    a 0 + (Pi.single (oddIdx (a 0 + a 1) (a 1 + a 2)) (flag (a 0 + a 1) (a 1 + a 2)) :
      Fin 3 → F2) 0 := by
  decide

/-- The position of the correction for the syndrome `s`. -/
def decPos (s : Fin 4 → F2) : Fin 3 × Fin 3 := (oddIdx (s 2) (s 3), oddIdx (s 0) (s 1))

/-- **The decoder**: a single-qubit Pauli at the odd row and the odd column. -/
def dec (s : Fin 4 → F2) : Symp (Fin 3 × Fin 3) F2 :=
  Symp.mk (Pi.single (decPos s) (flag (s 2) (s 3))) (Pi.single (decPos s) (flag (s 0) (s 1)))

theorem weight_dec_le (s : Fin 4 → F2) : Symp.weight (dec s) ≤ 1 := by
  refine (weight_mk_le_card {decPos s} fun i hi => ?_).trans (by simp)
  rw [Finset.mem_singleton] at hi
  exact ⟨Pi.single_eq_of_ne hi _, Pi.single_eq_of_ne hi _⟩

/-- **The decoder corrects to the dressed normalizer**: `v + dec (syn v)` has trivial
syndrome. -/
theorem add_dec_mem_dual (v : Symp (Fin 3 × Fin 3) F2) :
    v + dec (syn v) ∈ Symp.dual baconShor33.stab.hat := by
  rw [mem_dual_hat_iff, rowPar_add, colPar_add]
  have hr : rowPar (dec (syn v)) = Pi.single (oddIdx (rowPar v 0 + rowPar v 1)
      (rowPar v 1 + rowPar v 2)) (flag (rowPar v 0 + rowPar v 1) (rowPar v 1 + rowPar v 2)) := by
    simp [rowPar, dec, decPos, syn, rowSum_single]
  have hc : colPar (dec (syn v)) = Pi.single (oddIdx (colPar v 0 + colPar v 1)
      (colPar v 1 + colPar v 2)) (flag (colPar v 0 + colPar v 1) (colPar v 1 + colPar v 2)) := by
    simp [colPar, dec, decPos, syn, colSum_single]
  rw [hr, hc]
  exact ⟨fun i => fix3 (rowPar v) i, fun j => fix3 (colPar v) j⟩

/-- **Every frame passes the `1`-filter of the `[[9, 1, 3]]` Bacon–Shor code**: every syndrome
is that of a single-qubit Pauli. -/
theorem passesFilter_one (v : Symp (Fin 3 × Fin 3) F2) :
    PassesFilter baconShor33.stab.hat 1 v :=
  ⟨dec (syn v), weight_dec_le _, add_dec_mem_dual v⟩

theorem dressedDistGE_three : baconShor33.DressedDistGE 3 := by
  have h := baconShor_dressedDistGE 3 3 (by omega) (by omega)
  rw [min_self] at h
  exact h

/-- A frame `v` of the dressed normalizer that is at most two errors away from `l` is equivalent
to `l` modulo the gauge group. -/
theorem decodes_zero_of_mem_dual {v l : Symp (Fin 3 × Fin 3) F2}
    (hl : l ∈ Symp.dual baconShor33.stab.hat) (h : Decodes baconShor33.gaugeHat 2 v l)
    (hv : v ∈ Symp.dual baconShor33.stab.hat) : Decodes baconShor33.gaugeHat 0 v l :=
  decodes_self v |>.congr_logical
    (add_mem_gaugeHat_of_decodes dressedDistGE_three (decodes_self v) h hv hl (by omega))

/-- **Correction succeeds within the correction radius**: if `v` is one error away from `l`, the
corrected frame `v + dec (syn v)` is equivalent to `l` modulo the gauge group. -/
theorem decodes_add_dec {v l : Symp (Fin 3 × Fin 3) F2}
    (hl : l ∈ Symp.dual baconShor33.stab.hat) (h : Decodes baconShor33.gaugeHat 1 v l) :
    Decodes baconShor33.gaugeHat 0 (v + dec (syn v)) l :=
  decodes_zero_of_mem_dual hl (h.add_weight (weight_dec_le (syn v))) (add_dec_mem_dual v)

/-- **A row/column-bounded error is a single-qubit error modulo the gauge group.** -/
theorem exists_weight_le_one_of_rowColBounded {d : DataErr (Fin 3 × Fin 3)}
    (hd : RowColBounded 3 3 d) :
    ∃ f : Symp (Fin 3 × Fin 3) F2, Symp.weight f ≤ 1 ∧ Symp.mk d.1 d.2 + f ∈ baconShor33.gaugeHat
    := by
  obtain ⟨i, hi⟩ := hammingNorm_le_one_iff_exists_single.mp hd.1
  obtain ⟨j, hj⟩ := hammingNorm_le_one_iff_exists_single.mp hd.2
  set a := baconShorRowSum 3 3 d.1 i
  set b := baconShorColSum 3 3 d.2 j
  refine ⟨Symp.mk (Pi.single (i, j) a) (Pi.single (i, j) b), ?_, ?_⟩
  · refine (weight_mk_le_card {(i, j)} fun q hq => ?_).trans (by simp)
    rw [Finset.mem_singleton] at hq
    exact ⟨Pi.single_eq_of_ne hq _, Pi.single_eq_of_ne hq _⟩
  · rw [mem_gaugeHat_iff, rowPar_add, colPar_add]
    simp only [rowPar, colPar, Symp.x_mk, Symp.z_mk, rowSum_single, colSum_single]
    rw [← hi, ← hj]
    exact ⟨ZModModule.add_self _, ZModModule.add_self _⟩

/-- A row/column-bounded error added to a frame equivalent to `l` leaves it one error away. -/
theorem decodes_add_rowColBounded {v l : Symp (Fin 3 × Fin 3) F2}
    (h : Decodes baconShor33.gaugeHat 0 v l) {d : DataErr (Fin 3 × Fin 3)}
    (hd : RowColBounded 3 3 d) : Decodes baconShor33.gaugeHat 1 (v + Symp.mk d.1 d.2) l := by
  obtain ⟨f, hf, hm⟩ := exists_weight_le_one_of_rowColBounded hd
  have h0 := decodes_zero_iff.1 h
  refine ⟨f, hf, ?_⟩
  have : v + Symp.mk d.1 d.2 + f + l = (v + l) + (Symp.mk d.1 d.2 + f) := by f2_abel
  rw [this]
  exact baconShor33.gaugeHat.add_mem h0 hm

/-- The syndrome vanishes exactly on the dressed normalizer. -/
theorem syn_eq_zero_iff {v : Symp (Fin 3 × Fin 3) F2} :
    syn v = 0 ↔ v ∈ Symp.dual baconShor33.stab.hat := by
  rw [mem_dual_hat_iff]
  have key : ∀ a : Fin 3 → F2, (a 0 + a 1 = 0 ∧ a 1 + a 2 = 0) ↔ ∀ i, a i = a 0 := by decide
  rw [← key (rowPar v), ← key (colPar v)]
  constructor
  · intro h
    have h0 := congrFun h 0
    have h1 := congrFun h 1
    have h2 := congrFun h 2
    have h3 := congrFun h 3
    simp only [syn, Matrix.cons_val, Pi.zero_apply] at h0 h1 h2 h3
    exact ⟨⟨h2, h3⟩, ⟨h0, h1⟩⟩
  · rintro ⟨⟨h2, h3⟩, ⟨h0, h1⟩⟩
    funext i
    fin_cases i <;> simp [syn, h0, h1, h2, h3]

end BS33

/-! ### The two-round gauge-check EC gadget -/

section Gadget

/-- The faults of the two rounds of gauge measurements of the EC gadget. -/
abbrev Branch := (Fin 12 → CheckFault) × (Fin 12 → CheckFault)

/-- A frame as a data error `(X part, Z part)`. -/
def toD (v : Symp (Fin 3 × Fin 3) F2) : DataErr (Fin 3 × Fin 3) := (Symp.x v, Symp.z v)

/-- A data error as a frame. -/
def ofD (d : DataErr (Fin 3 × Fin 3)) : Symp (Fin 3 × Fin 3) F2 := Symp.mk d.1 d.2

theorem ofD_toD (v : Symp (Fin 3 × Fin 3) F2) : ofD (toD v) = v := Symp.mk_x_z v

theorem ofD_add (d d' : DataErr (Fin 3 × Fin 3)) : ofD (d + d') = ofD d + ofD d' := by
  simp [ofD]

/-- A round of the twelve gauge checks `bs3Round` with the faults `f`. -/
def round (f : Fin 12 → CheckFault) (d : DataErr (Fin 3 × Fin 3)) :
    DataErr (Fin 3 × Fin 3) × List F2 :=
  runRound (roundOf bs3Round f) d

/-- The number of faulty locations of a round. -/
def roundFaults (f : Fin 12 → CheckFault) : ℕ := faultCount (roundOf bs3Round f)

/-- The syndrome read off the reported bits of a round: the sums of the gauge outcomes over the
rows (for the `X` stabilizers) and over the columns (for the `Z` stabilizers). -/
def bitsSyn (b : List F2) : Fin 4 → F2 :=
  ![b.getD 0 0 + b.getD 2 0 + b.getD 4 0, b.getD 1 0 + b.getD 3 0 + b.getD 5 0,
    b.getD 6 0 + b.getD 8 0 + b.getD 10 0, b.getD 7 0 + b.getD 9 0 + b.getD 11 0]

theorem roundOf_valid (f : Fin 12 → CheckFault) : ∀ q ∈ roundOf bs3Round f, q.1.Valid := by
  intro q hq
  obtain ⟨k, rfl⟩ := List.mem_ofFn.1 hq
  exact bs3Round_valid k

/-- A fault-free round leaves the data error and reports the ideal bits. -/
theorem round_clean {f : Fin 12 → CheckFault} (hf : roundFaults f = 0)
    (d : DataErr (Fin 3 × Fin 3)) :
    round f d = (d, List.ofFn fun k => (bs3Round k).bit d) := by
  rw [round, runRound_of_faultCount_eq_zero (roundOf_valid f) hf d, roundOf, List.map_ofFn]
  rfl

/-- **Fault-free gauge measurements give the stabilizer syndrome**: the sums of the twelve ideal
gauge bits over rows and columns are the syndrome of the data error. -/
theorem bitsSyn_clean (d : DataErr (Fin 3 × Fin 3)) :
    bitsSyn (List.ofFn fun k => (bs3Round k).bit d) = syn (ofD d) := by
  funext i
  fin_cases i <;>
  · simp [bitsSyn, List.ofFn_succ, bs3Round, GaugeCheck.bit, syn, rowPar, colPar, ofD,
      baconShorRowSum, baconShorColSum, Fin.sum_univ_three]
    ring

/-- A round with at most one fault adds a row/column-bounded error. -/
theorem round_single {f : Fin 12 → CheckFault} (hf : roundFaults f ≤ 1)
    (d : DataErr (Fin 3 × Fin 3)) :
    ∃ δ, RowColBounded 3 3 δ ∧ (round f d).1 = d + δ :=
  runRound_single_fault (roundOf_valid f) hf d

/-- **The EC gadget of the `[[9, 1, 3]]` Bacon–Shor code**: measure the twelve weight-2 gauge
checks; if the syndrome assembled from the gauge outcomes is trivial, measure them again and do
nothing; otherwise measure them again and correct with the syndrome of the second round. -/
def ecOut (e : Symp (Fin 3 × Fin 3) F2) (φ : Branch) : Symp (Fin 3 × Fin 3) F2 :=
  if bitsSyn (round φ.1 (toD e)).2 = 0 then ofD (round φ.2 (round φ.1 (toD e)).1).1
  else ofD (round φ.2 (round φ.1 (toD e)).1).1 + dec (bitsSyn (round φ.2 (round φ.1 (toD e)).1).2)

/-- The EC gadget as a Pauli-frame gadget; its faults are those of both rounds. -/
def ecGadget : ECGadget (Fin 3 × Fin 3) Branch where
  out := ecOut
  faults φ := roundFaults φ.1 + roundFaults φ.2

/-- **ECRP of the Bacon–Shor gauge-check EC gadget** (Gottesman, Definition 10.17, for the
subsystem code): with `s ≤ 1` faults the output passes the `s`-filter, whatever the input. -/
theorem ecGadget_isECRP : ecGadget.IsECRP baconShor33.stab.hat 1 := by
  intro e φ hφ
  rcases Nat.eq_zero_or_pos (ecGadget.faults φ) with h0 | hpos
  · have h1 : roundFaults φ.1 = 0 := by simp only [ecGadget] at h0; omega
    have h2 : roundFaults φ.2 = 0 := by simp only [ecGadget] at h0; omega
    rw [h0]
    change PassesFilter _ 0 (ecOut e φ)
    simp only [ecOut, round_clean h1, round_clean h2, bitsSyn_clean, ofD_toD]
    split_ifs with hs
    · exact ⟨0, by simp, by simpa using syn_eq_zero_iff.1 hs⟩
    · exact ⟨0, by simp, by simpa using add_dec_mem_dual e⟩
  · exact (passesFilter_one _).mono hpos

/-- **ECCP of the Bacon–Shor gauge-check EC gadget** (Gottesman, Definition 10.18, modulo the
gauge group): if the input is `r` errors away from the logical frame `l` and `r + s ≤ 1`, the
output decodes to `l`. -/
theorem ecGadget_isECCP : ecGadget.IsECCP baconShor33.gaugeHat 1 := by
  intro r e l φ hl h hrs
  have hlS := dual_gaugeHat_le _ hl
  have hrs' : r + roundFaults φ.1 + roundFaults φ.2 ≤ 1 := by
    simp only [ecGadget] at hrs
    omega
  change Decodes _ 1 (ecOut e φ) l
  by_cases h2 : roundFaults φ.2 = 0
  · by_cases h1 : roundFaults φ.1 = 0
    · simp only [ecOut, round_clean h1, round_clean h2, bitsSyn_clean, ofD_toD]
      split_ifs with hs
      · exact (decodes_zero_of_mem_dual hlS (h.mono (by omega)) (syn_eq_zero_iff.1 hs)).mono
          (by omega)
      · exact (decodes_add_dec hlS (h.mono (by omega))).mono (by omega)
    · have hr0 : r = 0 := by omega
      subst hr0
      obtain ⟨δ, hδ, hδe⟩ := round_single (f := φ.1) (by omega) (toD e)
      have hv : Decodes baconShor33.gaugeHat 1 (ofD (round φ.1 (toD e)).1) l := by
        rw [hδe, ofD_add, ofD_toD]
        exact decodes_add_rowColBounded h hδ
      simp only [ecOut, round_clean h2, bitsSyn_clean]
      split_ifs
      · exact hv
      · exact (decodes_add_dec hlS hv).mono (by omega)
  · have h1 : roundFaults φ.1 = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hr0
    have he : e ∈ Symp.dual baconShor33.stab.hat := by
      have hm := decodes_zero_iff.1 h
      have : e = (e + l) + l := by f2_abel
      rw [this]
      exact (Symp.dual _).add_mem (baconShor33.gaugeHat_le_dual_hat hm) hlS
    have hs : syn e = 0 := syn_eq_zero_iff.2 he
    obtain ⟨δ, hδ, hδe⟩ := round_single (f := φ.2) (by omega) (toD e)
    simp only [ecOut, round_clean h1, bitsSyn_clean, ofD_toD, hs, ↓reduceIte]
    rw [hδe, ofD_add, ofD_toD]
    exact decodes_add_rowColBounded h hδ

/-- **The Bacon–Shor gauge-check EC gadget is fault tolerant** for `t = 1`: with `s` faults and
an input `r` errors away from `l`, `r + s ≤ 1`, the output is `s` errors away from `l` modulo the
gauge group. -/
theorem ecGadget_decodes {r : ℕ} {e l : Symp (Fin 3 × Fin 3) F2} {φ : Branch}
    (hl : l ∈ Symp.dual baconShor33.gaugeHat) (h : Decodes baconShor33.gaugeHat r e l)
    (hrs : r + ecGadget.faults φ ≤ 1) :
    Decodes baconShor33.gaugeHat (ecGadget.faults φ) (ecGadget.out e φ) l :=
  decodes_of_ecrp_eccp ecGadget_isECRP ecGadget_isECCP dressedDistGE_three hl h hrs

end Gadget

/-! ### A memory of `T` exRecs under local stochastic noise -/

section Memory

/-- The locations of the EC gadget: the round, the gauge check and its location (preparation,
two `CNOT`s, measurement). -/
abbrev ECLoc := Fin 2 × (Fin 12 × Fin 4)

/-- The locations of a memory of `T` steps: the `96` locations of each of the `T + 1` EC
gadgets and the nine single-qubit wait locations of each of the `T` waits. -/
abbrev MemLoc (T : ℕ) := (Fin (T + 1) × ECLoc) ⊕ (Fin T × (Fin 3 × Fin 3))

/-- The locations of one exRec: the leading EC gadget, the wait, the trailing EC gadget. -/
abbrev ExRecLoc := ECLoc ⊕ ((Fin 3 × Fin 3) ⊕ ECLoc)

/-- The faults of round `r` of a branch. -/
def branchRound (φ : Branch) (r : Fin 2) : Fin 12 → CheckFault := if r = 0 then φ.1 else φ.2

/-- The Pauli faults of a memory run: a branch of each EC gadget and an error at each wait. -/
structure MemFaults (T : ℕ) where
  /-- The faults of the EC gadget number `k`. -/
  ec : Fin (T + 1) → Branch
  /-- The Pauli error of the wait number `k`. -/
  wait : Fin T → Symp (Fin 3 × Fin 3) F2

namespace MemFaults

variable {T : ℕ}

/-- The faults are confined to the fault path `Φ`: every faulty location lies in `Φ`. -/
def Confined (F : MemFaults T) (Φ : Finset (MemLoc T)) : Prop :=
  (∀ k r c j, (branchRound (F.ec k) r c).IsFaulty j → Sum.inl (k, (r, (c, j))) ∈ Φ) ∧
    ∀ k q, q ∈ Symp.support (F.wait k) → Sum.inr (k, q) ∈ Φ

/-- The steps of the memory after the first EC gadget. -/
def steps (F : MemFaults T) : List (Symp (Fin 3 × Fin 3) F2 × Branch) :=
  List.ofFn fun k : Fin T => (F.wait k, F.ec k.succ)

/-- The output frame of the memory on the input frame `e`. -/
def out (F : MemFaults T) (e : Symp (Fin 3 × Fin 3) F2) : Symp (Fin 3 × Fin 3) F2 :=
  memOut ecGadget e (F.ec 0) F.steps

end MemFaults

/-- The locations of the exRec number `k` among those of the memory. -/
def exRecEmb {T : ℕ} (k : Fin T) : ExRecLoc → MemLoc T
  | .inl a => .inl (k.castSucc, a)
  | .inr (.inl q) => .inr (k, q)
  | .inr (.inr a) => .inl (k.succ, a)

theorem exRecEmb_injective {T : ℕ} (k : Fin T) : Function.Injective (exRecEmb k) := by
  have hk : k.castSucc ≠ k.succ := Fin.castSucc_lt_succ.ne
  rintro (a | q | a) (b | q' | b) h <;> simp_all [exRecEmb, hk.symm]

/-- The `201` locations of the exRec number `k`. -/
def exRec {T : ℕ} (k : Fin T) : Finset (MemLoc T) :=
  univ.map ⟨exRecEmb k, exRecEmb_injective k⟩

theorem card_exRec {T : ℕ} (k : Fin T) : #(exRec k) = 201 := by
  simp [exRec]

theorem card_inter_exRec {T : ℕ} (k : Fin T) (Φ : Finset (MemLoc T)) :
    #(Φ ∩ exRec k) = ∑ x : ExRecLoc, if exRecEmb k x ∈ Φ then 1 else 0 := by
  classical
  rw [inter_comm, ← filter_mem_eq_inter, card_filter, exRec, sum_map]
  exact sum_congr rfl fun x _ => by congr

/-- The faults of the EC gadget `k` are at most the faulty locations of `Φ` in it. -/
theorem faults_ec_le {T : ℕ} {F : MemFaults T} {Φ : Finset (MemLoc T)} (hF : F.Confined Φ)
    (k : Fin (T + 1)) :
    ecGadget.faults (F.ec k) ≤ ∑ a : ECLoc, if (Sum.inl (k, a) : MemLoc T) ∈ Φ then 1 else 0 := by
  have hr : ∀ r : Fin 2, roundFaults (branchRound (F.ec k) r) ≤
      ∑ cj : Fin 12 × Fin 4, if (Sum.inl (k, (r, cj)) : MemLoc T) ∈ Φ then 1 else 0 := by
    intro r
    rw [← card_filter]
    exact faultCount_roundOf_le bs3Round fun c j h => by
      simpa using hF.1 k r c j h
  rw [Fintype.sum_prod_type, Fin.sum_univ_two]
  have h0 := hr 0
  have h1 := hr 1
  simp only [branchRound, Fin.isValue, ↓reduceIte, one_ne_zero] at h0 h1
  exact Nat.add_le_add h0 h1

/-- The weight of the error of the wait `k` is at most the faulty locations of `Φ` in it. -/
theorem weight_wait_le {T : ℕ} {F : MemFaults T} {Φ : Finset (MemLoc T)} (hF : F.Confined Φ)
    (k : Fin T) :
    Symp.weight (F.wait k) ≤ ∑ q : Fin 3 × Fin 3, if (Sum.inr (k, q) : MemLoc T) ∈ Φ then 1 else 0
    := by
  rw [← card_filter]
  exact card_le_card fun q hq => by simpa using hF.2 k q hq

/-- The faults of an exRec are at most its faulty locations. -/
theorem exRec_faults_le {T : ℕ} {F : MemFaults T} {Φ : Finset (MemLoc T)} (hF : F.Confined Φ)
    (k : Fin T) :
    ecGadget.faults (F.ec k.castSucc) + Symp.weight (F.wait k) + ecGadget.faults (F.ec k.succ) ≤
      #(Φ ∩ exRec k) := by
  rw [card_inter_exRec, Fintype.sum_sum_type, Fintype.sum_sum_type]
  have h1 := faults_ec_le hF k.castSucc
  have h2 := weight_wait_le hF k
  have h3 := faults_ec_le hF k.succ
  calc _ ≤ (∑ a : ECLoc, if (Sum.inl (k.castSucc, a) : MemLoc T) ∈ Φ then 1 else 0) +
        ((∑ q : Fin 3 × Fin 3, if (Sum.inr (k, q) : MemLoc T) ∈ Φ then 1 else 0) +
          ∑ a : ECLoc, if (Sum.inl (k.succ, a) : MemLoc T) ∈ Φ then 1 else 0) := by omega
    _ = _ := rfl

/-- Good exRecs give a good chain. -/
theorem goodChain_ofFn {Φ : Type*} (E : ECGadget (Fin 3 × Fin 3) Φ) (t : ℕ) :
    ∀ {T : ℕ} (φ : Fin (T + 1) → Φ) (w : Fin T → Symp (Fin 3 × Fin 3) F2),
      (∀ k : Fin T, E.faults (φ k.castSucc) + Symp.weight (w k) + E.faults (φ k.succ) ≤ t) →
      GoodChain E t (φ 0) (List.ofFn fun k : Fin T => (w k, φ k.succ))
  | 0, _, _, _ => trivial
  | T + 1, φ, w, h => by
    rw [List.ofFn_succ]
    refine ⟨h 0, ?_⟩
    have := goodChain_ofFn E t (fun i : Fin (T + 1) => φ i.succ) (fun i => w i.succ)
      fun k => by simpa using h k.succ
    simpa using this

/-- **One level of fault tolerance for a Bacon–Shor memory**: if every exRec of the memory
contains at most one location of the fault path, the output frame is at most one error away from
the logical frame of the input, modulo the gauge group, so the ideal decoder returns it. -/
theorem out_decodes_of_exRec_good {T : ℕ} (hT : 0 < T) {F : MemFaults T}
    {Φ : Finset (MemLoc T)} (hF : F.Confined Φ) (hgood : ∀ k, #(Φ ∩ exRec k) ≤ 1)
    {e l : Symp (Fin 3 × Fin 3) F2} (hl : l ∈ Symp.dual baconShor33.gaugeHat)
    (he : Decodes baconShor33.gaugeHat 0 e l) : Decodes baconShor33.gaugeHat 1 (F.out e) l := by
  have hchain := goodChain_ofFn ecGadget 1 F.ec F.wait fun k =>
    (exRec_faults_le hF k).trans (hgood k)
  have h0 : 0 + ecGadget.faults (F.ec 0) ≤ 1 := by
    have := (exRec_faults_le hF ⟨0, hT⟩).trans (hgood ⟨0, hT⟩)
    have hc : (⟨0, hT⟩ : Fin T).castSucc = 0 := rfl
    rw [hc] at this
    omega
  exact memOut_decodes ecGadget_isECRP ecGadget_isECCP dressedDistGE_three hl F.steps 0 e
    (F.ec 0) he h0 hchain

/-- The union bound over finitely many events. -/
theorem sum_filter_le_sum_sum {α κ : Type*} [Fintype α] [Fintype κ] {w : α → ℝ}
    (hw : ∀ a, 0 ≤ w a) (P : α → Prop) (Q : κ → α → Prop) [DecidablePred P]
    [∀ i, DecidablePred (Q i)] (h : ∀ a, P a → ∃ i, Q i a) :
    ∑ a with P a, w a ≤ ∑ i, ∑ a with Q i a, w a := by
  calc ∑ a with P a, w a ≤ ∑ a with P a, ∑ i, if Q i a then w a else 0 := by
        refine sum_le_sum fun a ha => ?_
        obtain ⟨i, hi⟩ := h a (mem_filter.1 ha).2
        calc w a = if Q i a then w a else 0 := by simp [hi]
          _ ≤ ∑ i, if Q i a then w a else 0 :=
            single_le_sum (f := fun i => if Q i a then w a else 0)
              (fun j _ => by split_ifs <;> simp [hw a]) (mem_univ i)
    _ ≤ ∑ a, ∑ i, if Q i a then w a else 0 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun a _ _ =>
          sum_nonneg fun i _ => by split_ifs <;> simp [hw a]
    _ = ∑ i, ∑ a with Q i a, w a := by
        rw [sum_comm]
        exact sum_congr rfl fun i _ => (sum_filter _ _).symm

/-- **The one-level threshold of the Bacon–Shor memory** (Aliferis–Cross; Gottesman,
Section 18.3 with Theorem 10.1). Store an encoded state of the `[[9, 1, 3]]` Bacon–Shor code for
`T ≥ 1` steps, each a wait followed by the two-round gauge-check EC gadget, under local
stochastic noise of rate `p` on the locations (each of the twelve weight-2 gauge measurements
has four, each qubit one per wait), with arbitrary Pauli faults at the faulty locations. The
probability that the output is not decoded to the stored logical state is at most
`T · (201 choose 2) p² = 20100 T p²`. -/
theorem memory_fails_prob_le {T : ℕ} (hT : 0 < T) {w : Finset (MemLoc T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w fun _ ↦ p) (adv : Finset (MemLoc T) → MemFaults T)
    (hadv : ∀ Φ, (adv Φ).Confined Φ) {e l : Symp (Fin 3 × Fin 3) F2}
    (hl : l ∈ Symp.dual baconShor33.gaugeHat) (he : Decodes baconShor33.gaugeHat 0 e l)
    [DecidablePred fun Φ ↦ ¬ Decodes baconShor33.gaugeHat 1 ((adv Φ).out e) l] :
    ∑ Φ with ¬ Decodes baconShor33.gaugeHat 1 ((adv Φ).out e) l, w Φ ≤ T * 20100 * p ^ 2 := by
  have hu := sum_filter_le_sum_sum hw.nonneg
    (fun Φ ↦ ¬ Decodes baconShor33.gaugeHat 1 ((adv Φ).out e) l)
    (fun (k : Fin T) Φ => 1 < #(Φ ∩ exRec k))
    fun Φ hΦ => by
      by_contra hne
      push Not at hne
      exact hΦ (out_decodes_of_exRec_good hT (hadv Φ) hne hl he)
  refine hu.trans ?_
  have hk : ∀ k : Fin T, ∑ Φ with 1 < #(Φ ∩ exRec k), w Φ ≤ 20100 * p ^ 2 := by
    intro k
    have h := hw.sum_card_inter_le (exRec k) 1 (q := p) fun _ _ => le_rfl
    rw [card_exRec] at h
    have hc : (201 : ℕ).choose (1 + 1) = 20100 := by
      rw [Nat.choose_two_right]
    rw [hc] at h
    exact_mod_cast h
  calc ∑ k : Fin T, ∑ Φ with 1 < #(Φ ∩ exRec k), w Φ ≤ ∑ _k : Fin T, 20100 * p ^ 2 :=
        sum_le_sum fun k _ => hk k
    _ = T * 20100 * p ^ 2 := by simp [mul_assoc]

/-- **The pseudo-threshold**: below `p = 1/20100` the encoded memory fails with probability
smaller than `T p`, that of `T` unencoded waits. -/
theorem memory_fails_prob_lt {T : ℕ} (hT : 0 < T) {w : Finset (MemLoc T) → ℝ} {p : ℝ}
    (hp : 0 < p) (hth : 20100 * p < 1)
    (hw : IsLocalStochastic w fun _ ↦ p) (adv : Finset (MemLoc T) → MemFaults T)
    (hadv : ∀ Φ, (adv Φ).Confined Φ) {e l : Symp (Fin 3 × Fin 3) F2}
    (hl : l ∈ Symp.dual baconShor33.gaugeHat) (he : Decodes baconShor33.gaugeHat 0 e l)
    [DecidablePred fun Φ ↦ ¬ Decodes baconShor33.gaugeHat 1 ((adv Φ).out e) l] :
    ∑ Φ with ¬ Decodes baconShor33.gaugeHat 1 ((adv Φ).out e) l, w Φ < T * p := by
  refine (memory_fails_prob_le hT hw adv hadv hl he).trans_lt ?_
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have : (T : ℝ) * 20100 * p ^ 2 = (T * p) * (20100 * p) := by ring
  rw [this]
  calc (T : ℝ) * p * (20100 * p) < T * p * 1 := mul_lt_mul_of_pos_left hth (by positivity)
    _ = T * p := mul_one _

/-- The fault-free run. -/
def MemFaults.zero (T : ℕ) : MemFaults T := ⟨fun _ => (0, 0), fun _ => 0⟩

/-- The confinement hypothesis is satisfiable: the fault-free run is confined to every fault
path. -/
theorem MemFaults.zero_confined {T : ℕ} (Φ : Finset (MemLoc T)) :
    (MemFaults.zero T).Confined Φ := by
  refine ⟨fun k r c j h => ?_, fun k q hq => ?_⟩
  · exfalso
    have h0 : branchRound ((MemFaults.zero T).ec k) r c = 0 := by
      unfold branchRound MemFaults.zero
      split_ifs <;> rfl
    rw [h0] at h
    revert h
    fin_cases j <;> decide
  · simp [MemFaults.zero] at hq

/-- **A concrete instance**: under independent noise of rate `p ∈ [0, 1]` on every location
(`faultWeight`), and for any adversary confined to the fault paths, the Bacon–Shor memory of
`T ≥ 1` steps fails with probability at most `20100 T p²`. -/
theorem memory_fails_prob_le_independent {T : ℕ} (hT : 0 < T) {p : ℝ} (hp0 : 0 ≤ p)
    (hp1 : p ≤ 1) (adv : Finset (MemLoc T) → MemFaults T) (hadv : ∀ Φ, (adv Φ).Confined Φ)
    [DecidablePred fun Φ ↦ ¬ Decodes baconShor33.gaugeHat 1 ((adv Φ).out 0) 0] :
    ∑ Φ with ¬ Decodes baconShor33.gaugeHat 1 ((adv Φ).out 0) 0, faultWeight (fun _ ↦ p) Φ ≤
      T * 20100 * p ^ 2 :=
  memory_fails_prob_le hT (isLocalStochastic_faultWeight (fun _ ↦ hp0) fun _ ↦ hp1) adv hadv
    (Symp.dual _).zero_mem (decodes_self 0)

end Memory

end BaconShorExRec
