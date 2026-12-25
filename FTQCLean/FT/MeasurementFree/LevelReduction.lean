/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.MeasurementFree.SteaneEC
import FTQCLean.FT.MeasurementFree.ClassicalThreshold
import FTQCLean.FT.GenericThreshold

/-!
# A threshold for measurement-free fault tolerance

Gottesman's Section 15.3.1 removes the intermediate measurements of fault-tolerant protocols:
error correction computes the syndrome into ancilla qubits, decodes it with classical
reversible circuits acting on the ancilla qubits as bits, and corrects with controlled gates
(Figure 15.5), and "there is still a threshold". `FTQCLean.FT.MeasurementFree.SteaneEC` proves
the gadget properties of Figure 15.5 in the Pauli frame for errors measured from the code
space; this file turns the figure into an error-correction gadget of the exRec framework
(`PauliFrame.ECGadget` with located faults) and runs the generic level reduction on it.

## Results

* `css`, `V`, `mem_dual_V`, `distGE_V`: the seven-qubit code in the column order of Figure 15.5
  (the CSS code of `hammingChecks` with itself; its normalizer is the pairs of Hamming codewords,
  and its distance is three).
* `steaneEC_add`: **the gadget commutes with the logical frame**. An incoming error `u` goes
  through unchanged, and the gadget acts on the rest as with the random codewords of its ancillas
  shifted by `u` (`xHalf_add`, `zHalf_add`); for `u` in the normalizer the shifted codewords are
  still codewords, so the faults stay valid (`valid_shift`). This is what makes the ECCP of the
  figure (stated in `SteaneEC` for inputs near the code space) hold for inputs near every logical
  state.
* `mfEC`, `mfLocated`: the gadget, with branches carrying the faults of both halves and the
  faulty preparation locations, and its faults located on the ancilla preparations, the
  transversal CNOTs, the gates of the classical decoders and the controlled corrections
  (`HalfBranch.card_supp`: the number of faults is the number of faulty locations).
* `mfEC_isFTEC`: **Figure 15.5 satisfies ECRP and ECCP for `t = 1`** (Gottesman, Definitions
  10.16–10.18).
* `mfProtocol`: a located one-block protocol (`PauliFrame.LocatedProtocol`) with the
  measurement-free EC gadget and the ideal-with-error preparation, gates and final logical
  measurement of `PauliFrame.idealProtocol`; there is no measurement before the final readout.
* `mfProtocol_levelReduces`, `mfProtocol_statDist_out_le`,
  `mfProtocol_statDist_out_le_thresholdRate`: **one level of measurement-free fault
  tolerance**: under adversarial local stochastic noise of rate `q` on all locations of `FT(C)`
  (including the classical decoders), the outcome is ideal except with probability at most
  `(n + 2) A.choose 2 q ^ 2 = (n + 2) p_th (q / p_th) ^ 2`, `A = mfExRecSize Np`,
  `p_th = 1 / A.choose 2 > 0` (`thresholdRate_mfExRecSize_pos`, `choose_mul_sq_lt`).

## The model

Faults are Pauli faults in the Pauli frame, as in `SteaneEC`. A faulty classical gate writes
arbitrary values on its support (`ClassicalFT`); faults in the decoders are located at the gates
of `decoderCircuit decode7`. The ancilla preparation is taken to be fault tolerant on `Np`
locations: `fp` faulty locations leave an error of weight at most `fp` (a hypothesis of the
figure in `SteaneEC`, not a circuit here).

## Not formalized

Concatenation (the tower of levels is a hypothesis of `toleratesRate_of_lt_thresholdRate`, as
for every protocol of `FTQCLean.FT.GenericThreshold`), measurement-free gates and preparation
gadgets beyond the ideal ones with located errors, and the noise model of the coherent classical
circuits beyond the Pauli frame (`FTQCLean.FT.Assumptions.FreshAncilla` treats the coherent
correction as a channel).

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Section 15.3.1 (Figures 15.4 and 15.5), Definitions 10.16–10.18, Theorem 14.6 and eq. (14.50);
D. Aharonov and M. Ben-Or, *Fault-tolerant quantum computation with constant error*, STOC '97,
`arXiv:quant-ph/9611025` (fault tolerance without intermediate measurements).
-/

open Finset Matrix ClassicalFT CoherentCorrection MeasurementFreeSteane PauliFrame

namespace MeasurementFreeThreshold

/-! ## Part 1: the seven-qubit code of Figure 15.5 -/

section Code

theorem hammingChecks_mul_transpose : hammingChecks * hammingChecksᵀ = 0 := by
  unfold hammingChecks
  decide

/-- The CSS code of the Hamming code with itself, with the check matrix `hammingChecks` of
Figure 15.5 for both the `X` and the `Z` checks (the seven-qubit code, in the column order of the
figure). -/
def css : CSSCode (Fin 7) :=
  CSSCode.ofCheck hammingChecks hammingChecks hammingChecks_mul_transpose

/-- The stabilizer space of the seven-qubit code of Figure 15.5. -/
def V : Submodule F2 (Symp (Fin 7) F2) :=
  css.toStabCode.hat

theorem V_le_dual : V ≤ Symp.dual V :=
  css.toStabCode.hat_le_dual

/-- The normalizer of the code: both the bit-flip and the phase-flip pattern are Hamming
codewords. -/
theorem mem_dual_V {v : Symp (Fin 7) F2} :
    v ∈ Symp.dual V ↔ hammingChecks *ᵥ Symp.x v = 0 ∧ hammingChecks *ᵥ Symp.z v = 0 := by
  rw [V, CSSCode.mem_dual_hat_toStabCode, css, CSSCode.ofCheck_C_X, CSSCode.ofCheck_C_Z,
    LinearCode.dual_ofGenerator, LinearCode.mem_ofCheck, LinearCode.mem_ofCheck]

/-- A Hamming codeword with fewer than three flipped bits is zero. -/
theorem eq_zero_of_mulVec_eq_zero {x : Fin 7 → ZMod 2} (hx : hammingChecks *ᵥ x = 0)
    (h : #(supp7 x) < 3) : x = 0 := by
  by_contra hne
  obtain ⟨i, hi⟩ : (supp7 x).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro he
    exact hne (funext fun j => by
      by_contra hj
      have : j ∈ supp7 x := mem_supp7.mpr hj
      rw [he] at this
      simp at this)
  have hxi : x i = 1 := by
    have := mem_supp7.mp hi
    have h01 : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
    exact h01 _ this
  set y := x + Pi.single i 1 with hy
  have hsupp : supp7 y = (supp7 x).erase i := by
    ext j
    simp only [mem_supp7, mem_erase, hy, Pi.add_apply]
    by_cases hj : j = i
    · subst hj
      simp only [Pi.single_eq_same, hxi, ne_eq, not_true_eq_false, false_and, iff_false,
        not_not]
      decide
    · simp [hj]
  have hy1 : #(supp7 y) ≤ 1 := by
    rw [hsupp, card_erase_of_mem hi]
    omega
  have hdec := columnDecoder_of_card_le_one hy1
  have hHy : hammingChecks *ᵥ y = hammingChecks *ᵥ Pi.single i 1 := by
    rw [hy, mulVec_add, hx, zero_add]
  rw [hHy, columnDecoder_single hammingChecks_columnsDistinct] at hdec
  apply hne
  have : x = y + Pi.single i 1 := by rw [hy, add_assoc, vec_add_self, add_zero]
  rw [this, ← hdec, vec_add_self]

/-- The support of a Pauli error of the seven qubits is the support of its symplectic vector. -/
theorem suppP_eq_support (v : Symp (Fin 7) F2) : suppP (Symp.x v, Symp.z v) = Symp.support v := by
  ext i
  simp [suppP, mem_supp7]

/-- The symplectic vector of a Pauli error on the seven qubits. -/
def toSymp (E : PauliErr) : Symp (Fin 7) F2 := Symp.mk E.1 E.2

theorem weight_toSymp (E : PauliErr) : Symp.weight (toSymp E) = #(suppP E) := by
  have h := suppP_eq_support (toSymp E)
  simp only [toSymp, Symp.x_mk, Symp.z_mk] at h
  rw [Symp.weight, toSymp, ← h]

/-- **The seven-qubit code has distance three.** -/
theorem distGE_V : DistGE V (2 * 1 + 1) := by
  intro v hv hw
  obtain ⟨hx, hz⟩ := mem_dual_V.mp hv
  have hwt : Symp.weight v < 3 := hw
  have hsx : #(supp7 (Symp.x v)) < 3 := by
    refine lt_of_le_of_lt (card_le_card ?_) hwt
    rw [← suppP_eq_support]
    exact subset_union_left
  have hsz : #(supp7 (Symp.z v)) < 3 := by
    refine lt_of_le_of_lt (card_le_card ?_) hwt
    rw [← suppP_eq_support]
    exact subset_union_right
  have hx0 := eq_zero_of_mulVec_eq_zero hx hsx
  have hz0 := eq_zero_of_mulVec_eq_zero hz hsz
  have hv0 : v = 0 := by
    funext b
    rcases b with i | i
    · exact congrFun hx0 i
    · exact congrFun hz0 i
  rw [hv0]
  exact V.zero_mem

end Code


/-! ## Part 2: the gadget does not depend on the logical frame -/

section Translation

/-- The faults of one half with the random codeword of the ancilla shifted by `w`. -/
def shift (F : HalfFaults) (w : Fin 7 → ZMod 2) : HalfFaults := { F with c := F.c + w }

theorem nf_shift (F : HalfFaults) (w : Fin 7 → ZMod 2) : (shift F w).nf = F.nf := rfl

theorem valid_shift {F : HalfFaults} (hF : F.Valid) {w : Fin 7 → ZMod 2}
    (hw : hammingChecks *ᵥ w = 0) : (shift F w).Valid :=
  { hF with hc := by simp only [shift, mulVec_add, hF.hc, hw, add_zero] }

theorem swap_shift (F : HalfFaults) (w : Fin 7 → ZMod 2) : (shift F w).swap = shift F.swap w :=
  rfl

/-- **The bit-flip half commutes with an incoming error `u`**, up to a shift of the random
codeword of its ancilla by the bit-flip part of `u`: the ancilla bits are `c + a + e + u`, so the
decoders see `c + u.1` in place of `c`. -/
theorem xHalf_add (F : HalfFaults) (u E : PauliErr) :
    xHalf F (u + E) = u + xHalf (shift F u.1) E := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [xHalf, shift, halfOut, Prod.fst_add, Pi.add_apply]
    rw [show F.c + F.aX + (u.1 + E.1) + F.uX = F.c + u.1 + F.aX + E.1 + F.uX by abel]
    ring
  · simp only [xHalf, shift, Prod.snd_add, Pi.add_apply]
    ring

theorem swap_add (u E : PauliErr) : (u + E).swap = u.swap + E.swap := rfl

/-- The phase-flip half commutes with an incoming error `u`, up to a shift of the codeword by the
phase-flip part of `u`. -/
theorem zHalf_add (F : HalfFaults) (u E : PauliErr) :
    zHalf F (u + E) = u + zHalf (shift F u.2) E := by
  unfold zHalf
  rw [swap_add, xHalf_add, swap_add, Prod.swap_swap, swap_shift]
  rfl

/-- **Measurement-free Steane error correction commutes with the logical frame**: an incoming
error `u` passes through the gadget unchanged, and the gadget acts on the rest as with shifted
ancilla codewords (Gottesman, Section 15.3.1: the ancilla carries no information about the
logical state). -/
theorem steaneEC_add (F₁ F₂ : HalfFaults) (u E : PauliErr) :
    MeasurementFreeSteane.steaneEC F₁ F₂ (u + E) =
      u + MeasurementFreeSteane.steaneEC (shift F₁ u.1) (shift F₂ u.2) E := by
  unfold MeasurementFreeSteane.steaneEC
  rw [xHalf_add, zHalf_add]

end Translation

/-! ## Part 3: the gadget with located faults -/

section Gadget

/-- The number of gates of the classical decoders of one half. -/
def nDec : ℕ := (decoderCircuit decode7).length

/-- The locations of one half of the gadget: the `Np` locations of the ancilla preparation, the
seven transversal CNOTs, the gates of the classical decoders and the seven controlled
corrections. -/
abbrev HalfLoc (Np : ℕ) : Type := Fin Np ⊕ Fin 7 ⊕ Fin nDec ⊕ Fin 7

/-- The locations of the gadget: two halves. -/
abbrev ECLoc (Np : ℕ) : Type := HalfLoc Np ⊕ HalfLoc Np

instance instDecidableEqHalfLoc (Np : ℕ) : DecidableEq (HalfLoc Np) := inferInstance

instance instDecidableEqECLoc (Np : ℕ) : DecidableEq (ECLoc Np) := inferInstance

/-- A branch of one half with its faulty locations: valid faults `F`, and a set `P` of faulty
preparation locations with `#P = F.fp` (the preparation is fault tolerant: `fp` faults leave an
error of weight at most `fp`). -/
structure HalfBranch (Np : ℕ) where
  /-- The faults of the half. -/
  F : HalfFaults
  valid : F.Valid
  /-- The faulty locations of the ancilla preparation. -/
  P : Finset (Fin Np)
  card_P : #P = F.fp

theorem HalfBranch.length_L {Np : ℕ} (B : HalfBranch Np) : B.F.L.length = nDec := by
  rw [nDec, ← B.valid.hL, List.length_map]

/-- The faulty gates of the classical decoders. -/
def HalfBranch.decFaults {Np : ℕ} (B : HalfBranch Np) : Finset (Fin nDec) :=
  (univ.filter fun k : Fin B.F.L.length => (B.F.L.get k).2.isSome).map
    ⟨Fin.cast B.length_L, Fin.cast_injective _⟩

theorem HalfBranch.card_decFaults {Np : ℕ} (B : HalfBranch Np) :
    #B.decFaults = nfaults B.F.L := by
  rw [HalfBranch.decFaults, card_map, nfaults]
  conv_rhs => rw [← List.ofFn_get B.F.L]
  rw [countP_ofFn]

/-- The faulty locations of one half. -/
def HalfBranch.supp {Np : ℕ} (B : HalfBranch Np) : Finset (HalfLoc Np) :=
  B.P.disjSum (B.F.C.disjSum (B.decFaults.disjSum B.F.K))

theorem HalfBranch.card_supp {Np : ℕ} (B : HalfBranch Np) : #B.supp = B.F.nf := by
  rw [HalfBranch.supp, card_disjSum, card_disjSum, card_disjSum, B.card_decFaults, B.card_P,
    HalfFaults.nf]
  ring

/-- **Figure 15.5 as an error-correction gadget** in the Pauli-frame model of Gottesman's
Chapter 10: the bit-flip half and then the phase-flip half, each with its ancilla preparation,
transversal CNOTs, classical decoders run as reversible circuits on the ancilla qubits, and
controlled corrections. No qubit is measured. -/
def mfEC (Np : ℕ) : ECGadget (Fin 7) (HalfBranch Np × HalfBranch Np) where
  out e φ := toSymp (MeasurementFreeSteane.steaneEC φ.1.F φ.2.F (Symp.x e, Symp.z e))
  faults φ := φ.1.F.nf + φ.2.F.nf

/-- The faults of the gadget sit at its faulty locations. -/
def mfLocated (Np : ℕ) : Located (mfEC Np).faults (ECLoc Np) where
  supp φ := φ.1.supp.disjSum φ.2.supp
  faults_le φ := by
    rw [card_disjSum, φ.1.card_supp, φ.2.card_supp]
    rfl

/-- **ECRP for Figure 15.5** (Gottesman, Definition 10.17, `t = 1`). -/
theorem mfEC_ecrp (Np : ℕ) : (mfEC Np).IsECRP V 1 := by
  intro e φ hφ
  obtain ⟨cX, cZ, hcX, hcZ, hcard⟩ := steaneEC_ecrp_le_one φ.1.valid φ.2.valid hφ
    (Symp.x e, Symp.z e)
  set O := MeasurementFreeSteane.steaneEC φ.1.F φ.2.F (Symp.x e, Symp.z e)
  refine ⟨toSymp (O + (cX, cZ)), ?_, ?_⟩
  · rw [weight_toSymp]
    exact hcard
  · change toSymp O + toSymp (O + (cX, cZ)) ∈ Symp.dual V
    have : toSymp O + toSymp (O + (cX, cZ)) = Symp.mk cX cZ := by
      funext b
      rcases b with i | i <;>
        simp only [toSymp, Symp.mk, Pi.add_apply, Sum.elim_inl, Sum.elim_inr, Prod.fst_add,
          Prod.snd_add] <;> ring_nf <;> simp [CharTwo.two_eq_zero]
    rw [this, mem_dual_V, Symp.x_mk, Symp.z_mk]
    exact ⟨hcX, hcZ⟩

/-- **ECCP for Figure 15.5** (Gottesman, Definition 10.18, `t = 1`): an input at most `r` errors
from the logical frame `l`, with `r` plus the number of faults at most one, leaves the gadget at
most one error from `l`. -/
theorem mfEC_eccp (Np : ℕ) : (mfEC Np).IsECCP V 1 := by
  intro r e l φ hl ⟨f, hf, hm⟩ hrs
  change r + (φ.1.F.nf + φ.2.F.nf) ≤ 1 at hrs
  -- the input is a small error `f` on top of an element `u` of the normalizer
  set u : Symp (Fin 7) F2 := e + f + l + l with hu
  have hu_mem : u ∈ Symp.dual V := by
    have : u = (e + f + l) + l := rfl
    rw [this]
    exact (Symp.dual V).add_mem (V_le_dual hm) hl
  have he : e = u + f := by
    rw [hu]
    f2_abel
  obtain ⟨hux, huz⟩ := mem_dual_V.mp hu_mem
  have hsplit : ((Symp.x e, Symp.z e) : PauliErr) =
      (Symp.x u, Symp.z u) + (Symp.x f, Symp.z f) := by
    rw [he, map_add, map_add]
    rfl
  set F₁' := shift φ.1.F (Symp.x u)
  set F₂' := shift φ.2.F (Symp.z u)
  have hv₁ : F₁'.Valid := valid_shift φ.1.valid hux
  have hv₂ : F₂'.Valid := valid_shift φ.2.valid huz
  have hsmall : #(suppP (Symp.x f, Symp.z f)) + (F₁'.nf + F₂'.nf) ≤ 1 := by
    rw [suppP_eq_support, nf_shift, nf_shift]
    change Symp.weight f + _ ≤ 1
    omega
  have hcc := steaneEC_eccp hv₁ hv₂ hsmall
  rw [nf_shift, nf_shift] at hcc
  set g := MeasurementFreeSteane.steaneEC F₁' F₂' (Symp.x f, Symp.z f)
  have hout : (mfEC Np).out e φ = u + toSymp g := by
    change toSymp (MeasurementFreeSteane.steaneEC φ.1.F φ.2.F (Symp.x e, Symp.z e)) = _
    rw [hsplit, steaneEC_add]
    funext b
    rcases b with i | i <;> rfl
  refine ⟨toSymp g, ?_, ?_⟩
  · rw [weight_toSymp]
    omega
  · rw [hout]
    have : u + toSymp g + toSymp g + l = e + f + l := by
      rw [hu]
      f2_abel
    rw [this]
    exact hm

/-- **Figure 15.5 is a fault-tolerant error-correction gadget** for `t = 1` (ECRP and ECCP,
Gottesman, Definitions 10.16–10.18), with all of its faults located. -/
theorem mfEC_isFTEC (Np : ℕ) : (mfEC Np).IsFTEC V 1 :=
  ⟨mfEC_ecrp Np, mfEC_eccp Np⟩

end Gadget


/-! ## Part 4: one level of measurement-free fault tolerance -/

section Protocol

variable (Np : ℕ) {Gt : Type} (act : Gt → (Symp (Fin 7) F2 →+ Symp (Fin 7) F2))
  (hact : ∀ g, IsFrameAction V (act g)) {P : Symp (Fin 7) F2} (hP : P ∈ Symp.dual V)

/-- **A located measurement-free protocol for the seven-qubit code** (`t = 1`): the error
correction is the measurement-free Steane gadget of Figure 15.5 with all of its locations
(ancilla preparations, transversal CNOTs, classical decoders run on qubits, controlled
corrections), and the other gadgets are those of `PauliFrame.idealProtocol` (ideal operations
followed by located Pauli errors, and a final logical measurement of `P` repeated three times
with a majority vote). The only measurements are those of the final readout, as in Gottesman's
Section 15.3.1: no measurement is needed during the computation. -/
noncomputable def mfProtocol :
    LocatedProtocol (Fin 7) V 1 Gt (ECLoc Np) (Fin 7) (Fin (2 * 1 + 1)) (fun _ => Fin 7) where
  iso := V_le_dual
  dist := distGE_V
  Φe := HalfBranch Np × HalfBranch Np
  ec := mfEC Np
  ec_ftec := mfEC_isFTEC Np
  ecLoc := mfLocated Np
  Φp := Symp (Fin 7) F2
  prep := PrepGadget.idealWithError (Fin 7)
  prepTarget := V
  hat_le_prepTarget := le_rfl
  prepTarget_le_dual := V_le_dual
  prep_ppp := PrepGadget.idealWithError_isPPP 1
  prep_pcp := PrepGadget.idealWithError_isPCP V 1
  prepLoc := sympLocated
  Φg _ := Symp (Fin 7) F2
  gate g := idealGate V (act g)
  act := act
  act_frame := hact
  gate_ft g := idealGate_isFTGate V_le_dual distGE_V (hact g)
  gateLoc _ := sympLocated
  R := Unit
  Φm := Fin (2 * 1 + 1) → F2
  measOp := P
  measOp_mem := hP
  base _ := 0
  meas := idealMeas V 1 P
  meas_mcp := idealMeas_isMCP V_le_dual distGE_V hP
  measLoc := flipLocated 1

theorem mfProtocol_isDeterministic {n : ℕ} (c : Fin n → Gt) :
    (mfProtocol Np act hact hP).IsDeterministic c :=
  LocatedProtocol.isDeterministic_of_prepTarget_eq _ c rfl




/-- The size of the largest exRec of `mfProtocol`: a gate exRec, two measurement-free EC gadgets
and a gate. -/
def mfExRecSize : ℕ := 2 * Fintype.card (ECLoc Np) + 7

theorem card_ECLoc : Fintype.card (ECLoc Np) = 2 * (Np + 14 + nDec) := by
  simp only [Fintype.card_sum, Fintype.card_fin]
  ring

theorem exRecSizeLE_mfProtocol :
    ExRecSizeLE (ECLoc Np) (Fin 7) (Fin (2 * 1 + 1)) (fun _ : Gt => Fin 7) (mfExRecSize Np) := by
  unfold mfExRecSize
  refine ⟨?_, fun _ => ?_, ?_⟩ <;> simp only [Fintype.card_fin] <;> omega

theorem two_le_mfExRecSize : 2 ≤ mfExRecSize Np := by
  unfold mfExRecSize
  omega

/-- **Level reduction for measurement-free fault tolerance** (Gottesman, Theorem 14.6, with the
gadget of Figure 15.5): adversarial local stochastic noise of rate `q` on `FT(C)` is simulated by
noise of rate at most `A.choose 2 * q ^ 2` on the logical circuit `C`, with `A = mfExRecSize Np`
the size of the largest exRec. -/
theorem mfProtocol_levelReduces {n : ℕ} (c : Fin n → Gt) (I : Type*) [Fintype I] {q : ℝ}
    (hq : 0 ≤ q) :
    LevelReduces I ((mfProtocol Np act hact hP).ftCircuit c
        (mfProtocol_isDeterministic Np act hact hP c))
      ((mfProtocol Np act hact hP).logCircuit c)
      q ((mfExRecSize Np).choose (1 + 1) * q ^ (1 + 1)) := by
  have h := (mfProtocol Np act hact hP).levelReduces c
    (mfProtocol_isDeterministic Np act hact hP c) I (exRecSizeLE_mfProtocol Np) hq
  convert h using 2

/-- **One level of measurement-free fault tolerance** (Gottesman, Section 15.3.1, with the level
reduction of Theorem 14.6): for every one-block circuit `C` of logical gates, the simulation
`FT(C)` with measurement-free Steane error correction, under adversarial local stochastic noise of
rate `q` on all of its locations (including the classical decoders, which run on qubits), has
the ideal outcome except with probability at most `(n + 2) * A.choose 2 * q ^ 2`, `A` the size of
the largest exRec. -/
theorem mfProtocol_statDist_out_le {n : ℕ} (c : Fin n → Gt) {I : Type*} [Fintype I] {q : ℝ}
    (hq : 0 ≤ q)
    (ν : AdvNoise ((mfProtocol Np act hact hP).ftCircuit c
      (mfProtocol_isDeterministic Np act hact hP c)) I)
    (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out (pointDist 0) ≤
      (n + 2) * ((mfExRecSize Np).choose (1 + 1) * q ^ (1 + 1)) := by
  have h := (mfProtocol Np act hact hP).totalVariationDistance_out_le c
    (mfProtocol_isDeterministic Np act hact hP c) (exRecSizeLE_mfProtocol Np) hq ν hν
  convert h using 4

/-- **The measurement-free threshold, one level** (Gottesman, Section 15.3.1: "there is still a
threshold"; eq. (14.50) for its value). With `A = mfExRecSize Np` and the threshold
`p_th = thresholdRate (A.choose 2) 1 = 1 / A.choose 2 > 0`, the outcome of `FT(C)` under noise of
rate `q` is within `(n + 2) p_th (q / p_th) ^ 2` of ideal: below `p_th` one level of
measurement-free fault tolerance improves on the `(n + 2) q` of the unprotected circuit. -/
theorem mfProtocol_statDist_out_le_thresholdRate {n : ℕ} (c : Fin n → Gt) {I : Type*}
    [Fintype I] {q : ℝ} (hq : 0 ≤ q)
    (ν : AdvNoise ((mfProtocol Np act hact hP).ftCircuit c
      (mfProtocol_isDeterministic Np act hact hP c)) I)
    (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out (pointDist 0) ≤
      (n + 2) * (thresholdRate ((mfExRecSize Np).choose (1 + 1)) 1 *
        (q / thresholdRate ((mfExRecSize Np).choose (1 + 1)) 1) ^ (1 + 1)) := by
  have h := (mfProtocol Np act hact hP).tvDist_out_le_thresholdRate c
    (mfProtocol_isDeterministic Np act hact hP c) (exRecSizeLE_mfProtocol Np) one_ne_zero
    (two_le_mfExRecSize Np) hq ν hν
  convert h using 6

/-- The measurement-free threshold is positive. -/
theorem thresholdRate_mfExRecSize_pos :
    0 < thresholdRate ((mfExRecSize Np).choose (1 + 1)) 1 :=
  thresholdRate_pos (by exact_mod_cast Nat.choose_pos (two_le_mfExRecSize Np))

/-- Below the measurement-free threshold, one level strictly improves on a bare location:
`A.choose 2 * q ^ 2 < q` for `0 < q < p_th`. -/
theorem choose_mul_sq_lt {q : ℝ} (hq : 0 < q)
    (hlt : q < thresholdRate ((mfExRecSize Np).choose (1 + 1)) 1) :
    ((mfExRecSize Np).choose (1 + 1) : ℝ) * q ^ (1 + 1) < q := by
  have hc : (0 : ℝ) < (mfExRecSize Np).choose (1 + 1) := by
    exact_mod_cast Nat.choose_pos (two_le_mfExRecSize Np)
  have h := (lt_thresholdRate_iff hc one_ne_zero hq.le).mp hlt
  rw [pow_one] at h
  calc ((mfExRecSize Np).choose (1 + 1) : ℝ) * q ^ (1 + 1)
      = ((mfExRecSize Np).choose (1 + 1) * q) * q := by ring
    _ < 1 * q := mul_lt_mul_of_pos_right h hq
    _ = q := one_mul q

end Protocol

end MeasurementFreeThreshold
