/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocationFlagCircuit
import FTQCLean.FT.FlagFTEC

/-!
# Flag error correction for the Steane code

The Steane code `[[7, 1, 3]]` has the three rows of the Hamming parity-check matrix as its `X`- and
`Z`-type generators: qubit `q` carries the binary label of `q + 1`, and row `j` acts on the
four qubits whose label has bit `j` set. Measured with bare ancillas, a single fault can leave a
weight-two error `X_q X_{q'}` on the last two qubits of a check, which has the syndrome of the
single-qubit error on the third point `q ⊕ q'` of their Fano line, and the decoder turns it into a
logical error (`FTQCLean.FT.CircuitTV.SteaneFlags`).

With the flagged circuits of `FTQCLean.FT.LocationFlagCircuit` the hook raises the flag, and the
decoder can tell the flagged errors of each check apart by their syndromes: a flagged error is a
single-qubit error on the support of the check, or the hook on its last two qubits, whose syndrome
is the label of a qubit *outside* the support. The Chao–Reichardt protocol
(`FTQCLean.FT.LocationFlagEC`) with these circuits and the decoder `steaneDec`, which corrects the
hook when the flagged check reports its syndrome and a single-qubit error otherwise, therefore
satisfies the error-correction correctness property for one fault, with only two extra qubits.

## Main definitions

* `PauliFrame.FlagSteane.circ`: the flagged circuits of the six generators.
* `PauliFrame.FlagSteane.steaneV`: the stabilizer space of the Steane code.
* `PauliFrame.FlagSteane.steaneDec`: the flag-aware decoder.
* `PauliFrame.FlagSteane.steaneFlagEC`: the flag error-correction gadget.

## Main statements

* `PauliFrame.FlagSteane.steaneFlagEC_isECCP`: ECCP for `t = 1` (Gottesman, Definition 10.18).
* `PauliFrame.FlagSteane.steaneFlagEC_isECRP_zero`: without faults every input returns to the
  code space.
* `PauliFrame.FlagSteane.steaneFTEC_isFTEC`: with repeated flagged rounds
  (`FTQCLean.FT.FlagFTEC`) the gadget satisfies both ECRP and ECCP for `t = 1`.
* `PauliFrame.FlagSteane.not_isECRP_one`: with a single bare second round the protocol does *not*
  satisfy the error-correction recovery property for `t = 1`, whatever the decoder: an arbitrary
  input can stop the flagged round, and one fault in the bare round then leaves an inconsistent
  syndrome. Recovery from arbitrary inputs needs repeated syndrome measurement.

Source: R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329, Figures 1 and 2.
-/

open Finset

namespace PauliFrame

namespace FlagSteane

/-! ### The Hamming code -/

/-- Bit `j` of the binary label `q + 1` of qubit `q`. -/
def hlab (q : Fin 7) (j : Fin 3) : F2 := if (q.val + 1) / 2 ^ j.val % 2 = 1 then 1 else 0

/-- The support of row `j` of the Hamming matrix, in increasing order: the data qubits of the
gates of the flagged circuit for generator `j`. -/
def pos (j : Fin 3) : Fin 4 → Fin 7 := ![![0, 2, 4, 6], ![1, 2, 5, 6], ![3, 4, 5, 6]] j

theorem pos_injective (j : Fin 3) : Function.Injective (pos j) := by
  revert j
  decide

/-- `X` on every gate qubit. -/
def ctrlX : Symp (Fin 4) F2 := Symp.mk (fun _ => 1) 0

/-- `Z` on every gate qubit. -/
def ctrlZ : Symp (Fin 4) F2 := Symp.mk 0 (fun _ => 1)

/-- The index of the row measured by generator `j`. -/
def row (j : ℕ) : Fin 3 := ⟨(if j < 3 then j else j - 3) % 3, Nat.mod_lt _ (by norm_num)⟩

/-- **The flagged circuit of generator `j`**: the `X`-type rows for `j < 3`, the `Z`-type rows
for `3 ≤ j`. -/
def circ (j : ℕ) : LocationFlagCircuit (Fin 7) 4 :=
  ⟨pos (row j), pos_injective _, if j < 3 then ctrlX else ctrlZ⟩

/-- The six generators. -/
def gen (j : ℕ) : Symp (Fin 7) F2 := (circ j).pauli

/-- The generators indexed by `Fin 6`. -/
def gen6 (j : Fin 6) : Symp (Fin 7) F2 := gen j

/-- **The stabilizer space of the Steane code.** -/
def steaneV : Submodule F2 (Symp (Fin 7) F2) := Submodule.span F2 (Set.range gen6)

/-- The generators commute pairwise. -/
theorem form_gen6 : ∀ i j : Fin 6, Symp.form (gen6 i) (gen6 j) = 0 := by
  decide

/-- The span of pairwise commuting vectors is isotropic. -/
theorem span_le_dual_span {κ : Type*} {S : κ → Symp (Fin 7) F2}
    (h : ∀ i j, Symp.form (S i) (S j) = 0) :
    Submodule.span F2 (Set.range S) ≤ Symp.dual (Submodule.span F2 (Set.range S)) := by
  rw [Submodule.span_le]
  rintro _ ⟨j, rfl⟩
  intro v hv
  induction hv using Submodule.span_induction with
  | mem v hv =>
    obtain ⟨i, rfl⟩ := hv
    exact h i j
  | zero => exact LinearMap.map_zero₂ _ _
  | add v w _ _ hv hw => rw [map_add, LinearMap.add_apply, hv, hw, add_zero]
  | smul c v _ hv => rw [map_smul, LinearMap.smul_apply, hv, smul_zero]

theorem steaneV_le_dual : steaneV ≤ Symp.dual steaneV :=
  span_le_dual_span form_gen6

theorem gen_mem : ∀ j < 6, gen j ∈ steaneV := fun j hj =>
  Submodule.subset_span ⟨⟨j, hj⟩, rfl⟩

/-! ### The decoder -/

/-- The qubit with label `s` (none for `s = 0`), as an indicator vector. -/
def dec1 (s : Fin 3 → F2) : Fin 7 → F2 := fun q => if ∀ j, hlab q j = s j then 1 else 0

/-- The outcomes of the `X`-type generators (they detect `Z` errors). -/
def sX (σ : Fin 6 → F2) : Fin 3 → F2 := fun j => σ ⟨j.val, by omega⟩

/-- The outcomes of the `Z`-type generators (they detect `X` errors). -/
def sZ (σ : Fin 6 → F2) : Fin 3 → F2 := fun j => σ ⟨j.val + 3, by omega⟩

/-- The hook of row `j`: the last two qubits of its flagged circuit. -/
def hookCorr (j : Fin 3) : Fin 7 → F2 := Pi.single (pos j 2) 1 + Pi.single (pos j 3) 1

/-- The syndrome of the hook of row `j`. -/
def hookSyn (j : Fin 3) : Fin 3 → F2 := fun i => hlab (pos j 2) i + hlab (pos j 3) i

/-- The correction of one Pauli type after a flag on row `j`: the hook when the syndrome is that
of the hook, a single-qubit error otherwise. -/
def flagCorr (j : Fin 3) (s : Fin 3 → F2) : Fin 7 → F2 :=
  if s = hookSyn j then hookCorr j else dec1 s

/-- **The flag-aware decoder**: without a flag, the single-qubit correction of each Pauli type;
after a flag of generator `j`, the hook correction for the Pauli type of generator `j`. -/
def steaneDec : Option ℕ → (Fin 6 → F2) → Symp (Fin 7) F2
  | none, σ => Symp.mk (dec1 (sZ σ)) (dec1 (sX σ))
  | some j, σ => if j < 3 then Symp.mk (flagCorr (row j) (sZ σ)) (dec1 (sX σ))
      else Symp.mk (dec1 (sZ σ)) (flagCorr (row j) (sX σ))

/-! ### The gadget -/

/-- A flagged gadget, forgetting the flag, is a measurement step without faults. -/
def toStep {ι Φ : Type*} [Fintype ι] (G : LocationFlagGadget ι Φ) : StepGadget ι Φ :=
  ⟨G.out, G.bit, G.faults⟩

theorem isMeasStep_toStep {ι Φ : Type*} [Fintype ι] {G : LocationFlagGadget ι Φ} {M : Symp ι F2}
    {H : Set (Symp ι F2)} (hG : G.IsFlagStep M H) : (toStep G).IsMeasStep M 0 := by
  intro e ψ hψ
  obtain ⟨⟨a, ha⟩, hb, -⟩ := hG.clean e ψ (Nat.le_zero.1 hψ)
  exact ⟨⟨a, 0, by simp, by rw [add_zero]; exact ha⟩, fun _ => hb⟩

/-- **The flag error-correction gadget for the Steane code**: flagged measurements of the six
generators, stopped at the first flag or nontrivial outcome; then the same circuits as a bare
round and the decoder `steaneDec`. -/
noncomputable def steaneFlagEC : ECGadget (Fin 7)
    (LocationFlagFaults (Fin 7) (fun _ => FLoc 4 → LocFault) (fun _ => FLoc 4 → LocFault)) :=
  locationFlagEC (fun j => (circ j).gadget) (fun j => toStep (circ j).gadget) 6 steaneDec

/-! ### The decoder tables -/

/-- A frame of weight at most one is a single-qubit Pauli. -/
theorem exists_single_of_weight_le_one {g : Symp (Fin 7) F2} (hg : Symp.weight g ≤ 1) :
    ∃ (q : Fin 7) (a b : F2), g = Symp.mk (Pi.single q a) (Pi.single q b) := by
  rcases Finset.card_le_one_iff_subset_singleton.1 hg with ⟨q, hq⟩
  refine ⟨q, Symp.x g q, Symp.z g q, Symp.ext_xz ?_ ?_⟩ <;> funext i <;>
    by_cases hi : i = q
  · subst hi; simp
  · have := x_z_eq_zero_of_notMem (v := g) (i := i) fun h => hi (by simpa using hq h)
    simp [hi, this.1]
  · subst hi; simp
  · have := x_z_eq_zero_of_notMem (v := g) (i := i) fun h => hi (by simpa using hq h)
    simp [hi, this.2]

/-- Without a flag, the decoder corrects every single-qubit error. -/
theorem dec_single : ∀ (q : Fin 7) (a b : F2),
    Symp.mk (Pi.single q a) (Pi.single q b) + steaneDec none
      (syn (fun j : Fin 6 => gen j) (Symp.mk (Pi.single q a) (Pi.single q b))) = 0 := by
  decide

/-- The decoder returns a correction with the given syndrome. -/
theorem syn_dec : ∀ σ : Fin 6 → F2, syn (fun j : Fin 6 => gen j) (steaneDec none σ) = σ := by
  decide

/-- After a flag, the decoder corrects every flagged error up to the flagged generator. -/
theorem dec_flag : ∀ (j : Fin 6) (j' : Fin 4) (c u v : F2),
    (c • push (circ j).pos (mask (sufN j'.val) (circ j).ctrl) +
      push (circ j).pos (single1 j' u v)) + steaneDec (some j)
      (syn (fun j : Fin 6 => gen j) (c • push (circ j).pos (mask (sufN j'.val) (circ j).ctrl) +
        push (circ j).pos (single1 j' u v))) ∈ ({0, gen j} : Set (Symp (Fin 7) F2)) := by
  decide

/-! ### Fault tolerance -/

theorem isFlagStep_circ (j : ℕ) : (circ j).gadget.IsFlagStep (gen j) (circ j).hookSet :=
  (circ j).isFlagStep (by norm_num)

theorem dec_none_mem (g : Symp (Fin 7) F2) (hg : Symp.weight g ≤ 1) :
    g + steaneDec none (syn (fun j : Fin 6 => gen j) g) ∈ steaneV := by
  obtain ⟨q, a, b, rfl⟩ := exists_single_of_weight_le_one hg
  rw [dec_single]
  exact steaneV.zero_mem

theorem dec_flag_mem (j : ℕ) (hj : j < 6) (g : Symp (Fin 7) F2) (hg : g ∈ (circ j).hookSet) :
    g + steaneDec (some j) (syn (fun j : Fin 6 => gen j) g) ∈ steaneV := by
  obtain ⟨j', c, u, v, rfl⟩ := (circ j).exists_of_mem_hookSet (by norm_num) hg
  rcases dec_flag ⟨j, hj⟩ j' c u v with h | h
  · rw [h]
    exact steaneV.zero_mem
  · rw [Set.mem_singleton_iff.1 h]
    exact gen_mem j hj

/-- **Flag error correction for the Steane code satisfies ECCP for one fault** (Chao–Reichardt):
with at most one input error or one fault, the output decodes to the input logical frame. -/
theorem steaneFlagEC_isECCP : steaneFlagEC.IsECCP steaneV 1 :=
  locationFlagEC_isECCP (M := gen) (H := fun j => (circ j).hookSet) steaneV_le_dual gen_mem
    isFlagStep_circ (fun j => isMeasStep_toStep (isFlagStep_circ j)) dec_none_mem dec_flag_mem

/-- **Without faults, flag error correction returns every input to the Steane code space.** -/
theorem steaneFlagEC_isECRP_zero : steaneFlagEC.IsECRP steaneV 0 :=
  locationFlagEC_isECRP_zero (M := gen) (H := fun j => (circ j).hookSet) steaneV_le_dual gen_mem
    (fun _ h => mem_dual_of_syn_eq_zero (M := gen6) rfl h) isFlagStep_circ
    (fun j => isMeasStep_toStep (isFlagStep_circ j)) fun _ => syn_dec _

/-! ### Repeated flagged rounds: a fault-tolerant error-correction gadget -/

theorem syn_flagX : ∀ (r : Fin 3) (σ : Fin 6 → F2),
    syn (fun j : Fin 6 => gen j) (Symp.mk (flagCorr r (sZ σ)) (dec1 (sX σ))) = σ := by
  decide

theorem syn_flagZ : ∀ (r : Fin 3) (σ : Fin 6 → F2),
    syn (fun j : Fin 6 => gen j) (Symp.mk (dec1 (sZ σ)) (flagCorr r (sX σ))) = σ := by
  decide

/-- The decoder matches every syndrome, with or without flag information. -/
theorem syn_steaneDec (o : Option ℕ) (σ : Fin 6 → F2) :
    syn (fun j : Fin 6 => gen j) (steaneDec o σ) = σ := by
  rcases o with _ | j
  · exact syn_dec σ
  · by_cases hj : j < 3
    · simp only [steaneDec, hj, ↓reduceIte]
      exact syn_flagX _ σ
    · simp only [steaneDec, hj, ↓reduceIte]
      exact syn_flagZ _ σ

/-- **Flag error correction with repeated syndromes for the Steane code**: up to three rounds of
the six flagged measurements and the flag-aware decoder `steaneDec`. -/
noncomputable def steaneFTEC : ECGadget (Fin 7) (FlagRounds (Fin 7) fun _ => FLoc 4 → LocFault) :=
  flagFTEC (fun j => (circ j).gadget) 6 steaneDec

/-- **The Steane code has a fault-tolerant error-correction gadget with two extra qubits**: flag
error correction with repeated syndromes satisfies ECRP and ECCP for `t = 1` (Gottesman,
Definitions 10.16–10.18). -/
theorem steaneFTEC_isFTEC : steaneFTEC.IsFTEC steaneV 1 :=
  flagFTEC_isFTEC (M := gen) (H := fun j => (circ j).hookSet) steaneV_le_dual gen_mem
    (fun _ h => mem_dual_of_syn_eq_zero (M := gen6) rfl h) isFlagStep_circ
    (fun o _ => syn_steaneDec o _) dec_none_mem dec_flag_mem

/-! ### One bare round does not give ECRP -/

/-- `X` on qubit `q`. -/
def xErr (q : Fin 7) : Symp (Fin 7) F2 := Symp.mk (Pi.single q 1) 0

/-- A `Y` data fault after the last gate of a flagged circuit. -/
def yFault : FLoc 4 → LocFault := fun L => if L = FLoc.gate 3 then ![0, 0, 1, 1] else 0

/-- The fault-free branch. -/
def φz : LocationFlagFaults (Fin 7) (fun _ => FLoc 4 → LocFault) (fun _ => FLoc 4 → LocFault) :=
  ⟨fun _ => 0, fun _ => 0, 0⟩

/-- The branch with a single `Y` fault on qubit `6` in the second-round measurement of the
`Z`-type generator `4`, after the `Z`-type generator `3` and before the `Z`-type generator `5`. -/
def φy : LocationFlagFaults (Fin 7) (fun _ => FLoc 4 → LocFault) (fun _ => FLoc 4 → LocFault) :=
  ⟨fun _ => 0, fun j => if j = 4 then yFault else 0, 0⟩

theorem stop_xErr (q : Fin 7) (hq : q = 0 ∨ q = 4) :
    flagStop (fun j => (circ j).gadget) 6 (xErr q) (fun _ => 0) = some 3 := by
  refine flagStop_eq_some_of (by norm_num) ?_ ?_ <;> rcases hq with rfl | rfl <;> decide

theorem faults_φz {δ : Option ℕ → (Fin 6 → F2) → Symp (Fin 7) F2} :
    (locationFlagEC (fun j => (circ j).gadget) (fun j => toStep (circ j).gadget) 6 δ).faults φz =
        0 := by
  change (∑ j ∈ range 6, (circ j).gadget.faults (φz.flagged j)) +
    roundFaults (fun j => toStep (circ j).gadget) 6 φz.bare + Symp.weight φz.corr = 0
  decide

theorem faults_φy {δ : Option ℕ → (Fin 6 → F2) → Symp (Fin 7) F2} :
    (locationFlagEC (fun j => (circ j).gadget) (fun j => toStep (circ j).gadget) 6 δ).faults φy =
        1 := by
  change (∑ j ∈ range 6, (circ j).gadget.faults (φy.flagged j)) +
    roundFaults (fun j => toStep (circ j).gadget) 6 φy.bare + Symp.weight φy.corr = 1
  decide

theorem flagInfo_zero : flagInfo (fun j => (circ j).gadget) (fun _ => 0) 3 = none := by
  decide

theorem round_φz : roundTraj (fun j => toStep (circ j).gadget)
      (locationFlagTraj (fun j => (circ j).gadget) (xErr 4) (fun _ => 0) 4) φz.bare 6 = xErr 4 ∧
    roundBits (fun j => toStep (circ j).gadget) 6
      (locationFlagTraj (fun j => (circ j).gadget) (xErr 4) (fun _ => 0) 4) φz.bare =
      syn (fun j : Fin 6 => gen j) (xErr 4) := by
  decide

/-- The data after the faulty second round: `X_0` from the input and `Y_6` from the fault. -/
def tY : Symp (Fin 7) F2 := Symp.mk (Pi.single 0 1 + Pi.single 6 1) (Pi.single 6 1)

theorem round_φy : roundTraj (fun j => toStep (circ j).gadget)
      (locationFlagTraj (fun j => (circ j).gadget) (xErr 0) (fun _ => 0) 4) φy.bare 6 = tY ∧
    roundBits (fun j => toStep (circ j).gadget) 6
      (locationFlagTraj (fun j => (circ j).gadget) (xErr 0) (fun _ => 0) 4) φy.bare =
      syn (fun j : Fin 6 => gen j) (xErr 4) := by
  decide

/-- No single-qubit error has the syndrome left by the `Y` fault. -/
theorem syn_single_ne : ∀ (q : Fin 7) (a b : F2),
    syn (fun j : Fin 6 => gen j) (Symp.mk (Pi.single q a) (Pi.single q b)) ≠
      syn (fun j : Fin 6 => gen j) tY + syn (fun j : Fin 6 => gen j) (xErr 4) := by
  decide

/-- **One bare round does not give the error-correction recovery property.** With the flagged
circuits and a single bare second round, the Chao–Reichardt protocol fails ECRP for `t = 1`
(Gottesman, Definition 10.17) whatever the decoder: an input error `X_0` stops the flagged round,
and a `Y` fault on qubit `6` between the `Z`-type measurements of the bare round leaves an
inconsistent syndrome. A decoder that satisfies ECRP without faults must correct that syndrome as
it corrects `X_4`, and the output is then two errors (`X_2 Z_6`) away from the code space. -/
theorem not_isECRP_one (δ : Option ℕ → (Fin 6 → F2) → Symp (Fin 7) F2) :
    ¬ (locationFlagEC (fun j => (circ j).gadget) (fun j => toStep (circ j).gadget) 6 δ).IsECRP
      steaneV 1 := by
  intro h
  have hdual : ∀ x, x ∈ Symp.dual steaneV → syn (fun j : Fin 6 => gen j) x = 0 :=
    fun x hx => syn_eq_zero_of_dual gen_mem hx
  -- without faults, the decoder must correct the syndrome of `X_4`
  obtain ⟨f, hf, hm⟩ := h (xErr 4) φz (by rw [faults_φz]; norm_num)
  rw [faults_φz] at hf
  rw [Symp.weight_eq_zero.1 (Nat.le_zero.1 hf), add_zero] at hm
  change flagCore _ _ 6 δ (xErr 4) φz + φz.corr ∈ _ at hm
  simp only [flagCore, show φz.flagged = fun _ => 0 from rfl, stop_xErr 4 (Or.inr rfl),
    flagInfo_zero, round_φz.1, round_φz.2] at hm
  have h4 := hdual _ hm
  rw [show φz.corr = 0 from rfl, add_zero, syn_add] at h4
  -- one `Y` fault in the bare round
  obtain ⟨g, hg, hmg⟩ := h (xErr 0) φy (by rw [faults_φy])
  rw [faults_φy] at hg
  change flagCore _ _ 6 δ (xErr 0) φy + φy.corr + g ∈ _ at hmg
  simp only [flagCore, show φy.flagged = fun _ => 0 from rfl, stop_xErr 0 (Or.inl rfl),
    flagInfo_zero, round_φy.1, round_φy.2] at hmg
  have h0 := hdual _ hmg
  rw [show φy.corr = 0 from rfl, add_zero, syn_add, syn_add] at h0
  obtain ⟨q, a, b, rfl⟩ := exists_single_of_weight_le_one hg
  refine syn_single_ne q a b ?_
  have hδ : syn (fun j : Fin 6 => gen j) (δ none (syn (fun j : Fin 6 => gen j) (xErr 4))) =
      syn (fun j : Fin 6 => gen j) (xErr 4) := by
    rw [← sub_eq_zero, f2_sub, add_comm]
    exact h4
  rw [hδ] at h0
  rw [← sub_eq_zero, f2_sub]
  rw [← h0]
  f2_abel

end FlagSteane

end PauliFrame
