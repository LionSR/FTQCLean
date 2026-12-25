/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertLevelReduction
import FTQCLean.FT.ExRec.HilbertTInjection

/-!
# Code simulations from the gadget properties; Theorem 14.6 for Steane Clifford+`T` gadgets

`FTQCLean.FT.ExRec.HilbertLevelReduction` proves Lemma 14.5 and Theorem 14.6 in Hilbert space for
one-block circuits with arbitrary gates, assuming correctness of the good exRecs
(`HilbertStrip.StripSim.Correct`). This file discharges that hypothesis from the Hilbert-space
gadget properties, and assembles a concrete one-level statement for the Steane code with Steane EC,
the transversal Hadamard and the `T` gadget by magic-state injection.

## The model

* **`codeSim`**: one block of a stabilizer code `S` with a frame `F` and an encoded zero `z`; the
  \*-decoder `(F.embed z)†` (Section 14.4.2) with the syndromes as register `R`; the input of `C`
  encoded with the trivial syndrome. The EC gadget of a link with the faulty locations `Fs` may be
  any trace-preserving map whose Kraus operators satisfy the Hilbert ECRP and ECCP with `#Fs`
  faults (`Gadget.IsFTECH`); the gadget of a location `j` any trace-preserving map whose Kraus
  operators satisfy the Hilbert GPP and GCP for `C.gate j` with `#Fs` faults (`Gadget.IsGa`). The
  noisy concrete circuits with arbitrary CP faults are such maps (`steaneEC_admissible`,
  `steaneT_admissible`, `steaneH_admissible`); the class is defined by the properties, so the
  theorems hold for all its members.
* **The Steane simulation** (`steaneSim`): `t = 1`, EC gadgets with the 49 locations of the
  Steane EC circuit, gadgets with 28 locations (those of the `T` gadget), exRecs of at most
  `A = 126` locations.

## Main statements

* `HilbertStrip.CodeSim.codeSim_correct` (**Theorem 14.1 in the form of `StripSim.Correct`**):
  from the gadget properties, every good exRec of `codeSim` is correct for \*-decoding; the
  faults of an exRec split between its gadgets (`lead_add_gad_add_trail_le`).
* `HilbertStrip.CodeSim.transCircuit_realizesGatePauli`: the Pauli branches of the transversal
  gadget `transCircuit V` of a physical operator `V` realize the encoded gate when conjugation by
  `V` does not increase the weight of Pauli operators, for every stabilizer code.
* `HilbertStrip.CodeSim.hadMat_mul_encoderMatrix`: `H^⊗7` is the logical Hadamard of the Steane
  code; `HilbertStrip.CodeSim.steaneH_isGa`: GPP and GCP of the transversal Hadamard gadget
  `hCircuit = transCircuit hadMat` under arbitrary faults.
* `HilbertStrip.CodeSim.steaneSim_correct`, `HilbertStrip.CodeSim.steane_levelReduces`
  (**Theorem 14.6 for the Steane simulation**, eqs. (14.42), (14.49), `t = 1`) and
  `HilbertStrip.CodeSim.steane_statDist_le` (one level of the threshold theorem, eq. (14.59)).
* `HilbertStrip.CodeSim.steaneSim_nonempty`: for every circuit whose gates are `1`, `H` or `T`
  (universal for the encoded qubit) and every fault path, realizations of the noisy `FT(C)` exist
  (ideal-syndrome EC gadgets, fault-free wait, Hadamard and `T` gadgets);
  `HilbertStrip.CodeSim.exists_frame_transversal` provides the frames.

## Explicit hypotheses and restrictions

* **One block, one encoded qubit.** Universality is for single-qubit circuits (`H`, `T`); circuits
  with `CNOT` need the multi-block reduction `FTQCLean.FT.ExRec.HilbertMultiBlock`, whose
  correctness hypothesis is not discharged for concrete two-block gadgets.
* **No persistent environment** in this instance (`R` holds the syndromes only): faults are
  arbitrary CP maps at the faulty locations of each gadget, without memory across gadgets.
* The frame has the transversal logical operators `X̄ = X^⊗7`, `Z̄ = Z^⊗7` and least weight.
* The admissible EC maps used for non-vacuity are the ideal-syndrome EC gadgets; trace
  preservation of the Steane EC circuit family is not proved here (its Kraus operators are
  admissible).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.10, 10.11, 10.17, 10.18, Section 11.3, Section 12.3.1, Section 13.2,
Definitions 14.2–14.8, Theorem 14.1, Section 14.4.2, Lemma 14.5, Theorem 14.6, eqs. (14.42),
(14.49), (14.59).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertStrip

namespace CodeSim

open PauliFrame

variable {ι lam κ : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam]
  [Fintype κ] [DecidableEq κ] {S : StabCode ι}

/-- The pure state of the trivial syndrome `0`. -/
noncomputable def synZero : Matrix (κ → F2) (κ → F2) ℂ :=
  vecMulVec (Pi.single 0 1) (star (Pi.single 0 1))

omit [DecidableEq κ] in
theorem synZero_psd : (synZero (κ := κ)).PosSemidef :=
  posSemidef_vecMulVec_self_star _

theorem synZero_trace : (synZero (κ := κ)).trace = 1 := by
  simp [synZero, trace, vecMulVec_apply, Pi.single_apply]

/-- **The one-block simulation of a circuit by a stabilizer code, from the gadget properties**
(Gottesman, Definitions 10.5, 10.6, 10.9–10.18). The physical system is one code block `ι → F2`;
the \*-decoder is `(F.embed z)†` (Section 14.4.2), with the syndromes `κ → F2` as register `R`; the
physical initial state is the input of `C` encoded with the trivial syndrome. The EC gadget of a
link with the faulty locations `Fs` can be any trace-preserving map whose Kraus operators satisfy
the Hilbert ECRP and ECCP with `#Fs` faults (`Gadget.IsFTECH`, Definitions 10.17, 10.18); the
gadget of the location `j` any trace-preserving map whose Kraus operators satisfy the Hilbert GPP
and GCP for the logical gate `C.gate j` with `#Fs` faults (`Gadget.IsGa`, Definitions 10.10,
10.11). Concrete noisy circuits with arbitrary CP faults are such maps
(`PauliFrame.TInjection.steaneEC_isFTECH`, `PauliFrame.TInjection.steaneT_isGa`). -/
noncomputable def codeSim {n : ℕ} {Out : Type} (C : StripCircuit n (lam → F2) Out)
    (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState) (t : ℕ) (Le Lg : Type) :
    StripSim C (κ → F2) (ι → F2) Le Lg where
  dec := (F.embed z)ᴴ
  dec_isometry := by rw [conjTranspose_conjTranspose, F.embed_mul_conjTranspose z]
  dec_unitary := by rw [conjTranspose_conjTranspose, F.conjTranspose_embed_mul_embed z]
  initState := F.embed z * (vecMulVec C.input (star C.input) ⊗ₖ synZero) * (F.embed z)ᴴ
  initEnv := synZero
  initEnv_psd := synZero_psd
  initEnv_trace := synZero_trace
  dec_initState := by
    simp only [conjTranspose_conjTranspose, ← Matrix.mul_assoc,
      F.conjTranspose_embed_mul_embed z, Matrix.one_mul]
    rw [Matrix.mul_assoc, F.conjTranspose_embed_mul_embed z, Matrix.mul_one]
  admEC _ Fs K := K.IsTP ∧ ∀ a, Gadget.IsFTECH F z t (K.op a) Fs.card
  admGad j Fs K := K.IsTP ∧ ∀ a, Gadget.IsGa F z t (C.gate j) (K.op a) Fs.card
  isTP_of_admEC _ _ _ h := h.1
  isTP_of_admGad _ _ _ h := h.1


/-! ### The fault counts of an exRec -/

section Counts

variable {n : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg]

omit [Fintype Le] [DecidableEq Le] [Fintype Lg] [DecidableEq Lg] in
theorem gadSite_injective (j : Fin (n + 2)) :
    Function.Injective (gadSite (Le := Le) (Lg := Lg) (n := n) j) := by
  intro a b h
  unfold gadSite at h
  split_ifs at h
  · exact StripExRec.Site.prep_injective h
  · exact StripExRec.Site.gate_injective _ h
  · exact StripExRec.Site.meas_injective h

/-- The faults of the leading EC gadget of the location `j` (none for the preparation). -/
def leadFaults (Φ : Finset (Site n Le Lg)) (j : Fin (n + 2)) : ℕ :=
  if h : j.val = 0 then 0 else (ecFaults Φ ⟨j.val - 1, by omega⟩).card

/-- The faults of the trailing EC gadget of the location `j` (none if the exRec is truncated or
`j` is the measurement). -/
def trailFaults (Φ : Finset (Site n Le Lg)) (j : Fin (n + 2)) (cut : Bool) : ℕ :=
  if h : cut = false ∧ j.val < n + 1 then (ecFaults Φ ⟨j.val, h.2⟩).card else 0

/-- **The faults of the three gadgets of an exRec are faults of the exRec**: the leading EC
gadget, the gadget and the trailing EC gadget (if not cut) have at most as many faulty locations
together as the exRec. -/
theorem lead_add_gad_add_trail_le (Φ : Finset (Site n Le Lg)) (j : Fin (n + 2)) (cut : Bool) :
    leadFaults Φ j + (gadFaults Φ j).card + trailFaults Φ j cut ≤
      (StripExRec.faultsIn Φ j cut).card := by
  set G := (gadFaults Φ j).image (gadSite (Le := Le) j)
  set A : Finset (Site n Le Lg) := if h : j.val = 0 then ∅ else
    (ecFaults Φ ⟨j.val - 1, by omega⟩).image (StripExRec.Site.ec ⟨j.val - 1, by omega⟩)
  set T : Finset (Site n Le Lg) := if h : cut = false ∧ j.val < n + 1 then
    (ecFaults Φ ⟨j.val, h.2⟩).image (StripExRec.Site.ec ⟨j.val, h.2⟩) else ∅
  have hA : A.card = leadFaults Φ j := by
    simp only [A, leadFaults]
    split_ifs
    · rfl
    · exact Finset.card_image_of_injective _ (StripExRec.Site.ec_injective _)
  have hG : G.card = (gadFaults Φ j).card :=
    Finset.card_image_of_injective _ (gadSite_injective j)
  have hT : T.card = trailFaults Φ j cut := by
    simp only [T, trailFaults]
    split_ifs
    · exact Finset.card_image_of_injective _ (StripExRec.Site.ec_injective _)
    · rfl
  have hsubA : A ⊆ StripExRec.faultsIn Φ j cut := by
    intro x hx
    simp only [A] at hx
    split_ifs at hx with h0
    · simp at hx
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).2, ?_⟩
      rw [StripExRec.inExRec_ec]
      left
      simp only
      omega
  have hsubG : G ⊆ StripExRec.faultsIn Φ j cut := by
    intro x hx
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
    exact Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).2, inExRec_gadSite j cut a⟩
  have hsubT : T ⊆ StripExRec.faultsIn Φ j cut := by
    intro x hx
    simp only [T] at hx
    split_ifs at hx with h
    · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hx
      refine Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).2, ?_⟩
      rw [StripExRec.inExRec_ec]
      exact Or.inr ⟨rfl, h.1⟩
    · simp at hx
  have hAG : Disjoint A G := by
    rw [Finset.disjoint_left]
    intro x hxA hxG
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hxG
    simp only [A] at hxA
    split_ifs at hxA
    · simp at hxA
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hxA
      unfold gadSite at ha
      split_ifs at ha <;>
        simp [StripExRec.Site.ec, StripExRec.Site.gate, StripExRec.Site.meas] at ha
  have hGT : Disjoint G T := by
    rw [Finset.disjoint_left]
    intro x hxG hxT
    obtain ⟨b, -, rfl⟩ := Finset.mem_image.1 hxG
    simp only [T] at hxT
    split_ifs at hxT
    · obtain ⟨a, -, ha⟩ := Finset.mem_image.1 hxT
      unfold gadSite at ha
      split_ifs at ha <;> simp [StripExRec.Site.ec, StripExRec.Site.prep, StripExRec.Site.gate,
        StripExRec.Site.meas] at ha
    · simp at hxT
  have hAT : Disjoint A T := by
    rw [Finset.disjoint_left]
    intro x hxA hxT
    simp only [A] at hxA
    simp only [T] at hxT
    split_ifs at hxA hxT with h0 h
    · simp at hxA
    · simp at hxA
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hxA
      obtain ⟨b, -, hb⟩ := Finset.mem_image.1 hxT
      have := (Prod.ext_iff.mp (Sum.inl_injective hb)).1
      simp only [Fin.mk.injEq] at this
      omega
    · simp at hxT
  calc leadFaults Φ j + (gadFaults Φ j).card + trailFaults Φ j cut
      = (A ∪ G ∪ T).card := by
        rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨hAT, hGT.symm.symm⟩),
          Finset.card_union_of_disjoint hAG, hA, hG, hT]
    _ ≤ _ := Finset.card_le_card (Finset.union_subset (Finset.union_subset hsubA hsubG) hsubT)

end Counts

/-! ### Monotonicity and scaling of the gadget properties -/

section Props

variable {F : S.Frame lam κ} {z : F.toLogicalFrame.ZeroState} {t : ℕ}

theorem isFTECH_mono {op : Matrix (ι → F2) (ι → F2) ℂ} {s s' : ℕ}
    (h : Gadget.IsFTECH F z t op s) (hs : s ≤ s') : Gadget.IsFTECH F z t op s' :=
  ⟨fun hs' ψ => S.errorSpace_mono hs (h.ecrp (hs.trans hs') ψ),
    fun r hr => h.eccp r (by omega)⟩

theorem isGa_mono {U : Matrix (lam → F2) (lam → F2) ℂ} {op : Matrix (ι → F2) (ι → F2) ℂ}
    {s s' : ℕ} (h : Gadget.IsGa F z t U op s) (hs : s ≤ s') : Gadget.IsGa F z t U op s' :=
  ⟨fun r hr ψ hψ => S.errorSpace_mono (by omega) (h.prop r (by omega) ψ hψ),
    fun r hr => h.correct r (by omega)⟩

theorem isFTECH_smul {op : Matrix (ι → F2) (ι → F2) ℂ} {s : ℕ} (c : ℂ)
    (h : Gadget.IsFTECH F z t op s) : Gadget.IsFTECH F z t (c • op) s :=
  Gadget.mem_ftecSpace.1 (Submodule.smul_mem _ c (Gadget.mem_ftecSpace.2 h))

theorem isGa_smul {U : Matrix (lam → F2) (lam → F2) ℂ} {op : Matrix (ι → F2) (ι → F2) ℂ} {s : ℕ}
    (c : ℂ) (h : Gadget.IsGa F z t U op s) : Gadget.IsGa F z t U (c • op) s :=
  Gadget.mem_gaSpace.1 (Submodule.smul_mem _ c (Gadget.mem_gaSpace.2 h))

end Props

/-! ### Admissible maps exist: the ideal-syndrome EC gadget and the wait gadget -/

section Ideal

variable (F : S.Frame lam κ) (z : F.toLogicalFrame.ZeroState)

/-- **The ideal decoder is trace preserving**: `∑ₛ decodeKraus s† decodeKraus s = 1`. -/
theorem sum_decodeKraus_conjTranspose_mul :
    ∑ s : κ → F2, (F.decodeKraus z s)ᴴ * F.decodeKraus z s = 1 := by
  have h := F.embed_mul_conjTranspose z
  ext c c'
  have hc := congrFun (congrFun h c) c'
  rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_comm] at hc
  rw [Matrix.sum_apply, ← hc]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [Matrix.mul_apply, F.decodeKraus_eq_submatrix z]
  refine Finset.sum_congr rfl fun x _ => ?_
  simp [conjTranspose_apply]

/-- **The ideal-syndrome EC gadget is trace preserving.** -/
theorem sum_idealECBranch :
    ∑ s : κ → F2, (Gadget.idealECBranch F z s)ᴴ * Gadget.idealECBranch F z s = 1 := by
  simp only [Gadget.idealECBranch, conjTranspose_mul, Matrix.mul_assoc]
  simp only [← Matrix.mul_assoc (F.encoderMatrix z)ᴴ,
    F.toLogicalFrame.conjTranspose_encoderMatrix_mul_self z, Matrix.one_mul]
  exact sum_decodeKraus_conjTranspose_mul F z

/-- The ideal-syndrome EC gadget, as a trace-preserving map. -/
noncomputable def idealECFam : KFam (ι → F2) :=
  ⟨κ → F2, fun s => Gadget.idealECBranch F z s⟩

theorem idealECFam_isTP : (idealECFam F z).IsTP :=
  sum_idealECBranch F z

theorem isFaultFamily_empty_one {Q Loc W : Type*} [Fintype Q] [DecidableEq Q] [AddCommMonoid W]
    [Module ℂ W] (G : LocGadget Q Loc W) : G.IsFaultFamily ∅ fun _ => 1 :=
  ⟨fun l hl => absurd hl (Finset.notMem_empty l), fun _ _ => Submodule.mem_span_singleton_self _⟩

/-- The ideal-syndrome EC gadget satisfies the Hilbert ECRP and ECCP (with any number of
faults, since it has none). -/
theorem idealECFam_isFTECH (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1)) (s : ℕ)
    (a : (idealECFam F z).idx) : Gadget.IsFTECH F z t ((idealECFam F z).op a) s := by
  have h := idealSyndromeEC_hilbert_isFTECH F z hMin hd a
    (isFaultFamily_empty_one (idealSyndromeCircuit F z a))
  have heval : (idealSyndromeCircuit F z a).eval (fun _ => 1) = Gadget.idealECBranch F z a := by
    change prodML ι (Matrix (ι → F2) (ι → F2) ℂ) (fun _ => 1) * _ = _
    rw [TInjection.prodML_one, Matrix.one_mul]
  rw [heval, Finset.card_empty] at h
  exact isFTECH_mono h (Nat.zero_le s)

/-- The fault-free wait gadget, as a trace-preserving map. -/
def waitFam : KFam (ι → F2) :=
  ⟨Unit, fun _ => 1⟩

theorem waitFam_isTP : (waitFam (ι := ι)).IsTP := by
  change ∑ _a : Unit, (1 : Matrix (ι → F2) (ι → F2) ℂ)ᴴ * 1 = 1
  simp

/-- The fault-free wait gadget satisfies the Hilbert GPP and GCP for the identity. -/
theorem waitFam_isGa (hMin : F.IsMinWeight) {t : ℕ} (hd : S.DistGE (2 * t + 1)) (s : ℕ)
    (a : (waitFam (ι := ι)).idx) : Gadget.IsGa F z t 1 ((waitFam (ι := ι)).op a) s := by
  have h := LocGadget.isGa_of_realizesGate (storageCircuit ι) F z hMin hd
    (storage_isFTGate S.hat t) rfl (by rw [Matrix.one_mul, Matrix.mul_one])
    (fun _ hP => storageCircuit_realizesGate hP) (isFaultFamily_empty_one (storageCircuit ι))
  have heval : (storageCircuit ι).eval (fun _ => 1) = 1 := TInjection.prodML_one
  rw [heval, Finset.card_empty] at h
  exact isGa_mono h (Nat.zero_le s)

end Ideal

/-! ### Correctness of good exRecs from the gadget properties -/

section Correct

variable {n : ℕ} {Out : Type} (C : StripCircuit n (lam → F2) Out) (F : S.Frame lam κ)
  (z : F.toLogicalFrame.ZeroState) {t : ℕ} {Le Lg : Type} [Fintype Le] [DecidableEq Le]
  [Fintype Lg] [DecidableEq Lg]

omit [DecidableEq ι] [DecidableEq lam] in
theorem syndromeFilter_mul_self (r : ℕ) :
    Pauli.syndromeFilter F.gen r * Pauli.syndromeFilter F.gen r = Pauli.syndromeFilter F.gen r := by
  rw [Pauli.syndromeFilter, diagonal_mul_diagonal]
  congr 1
  funext s
  split_ifs <;> simp

/-- Ideal-decoder correctness gives correctness for \*-decoding on filtered inputs. -/
theorem correctOn_of_idealDecodeCorrect {r : ℕ} {U : Matrix (lam → F2) (lam → F2) ℂ}
    {K : KFam (ι → F2)} (h : ∀ a, Gadget.IdealDecodeCorrect F z r U (K.op a))
    (Q : Matrix (lam → F2) (lam → F2) ℂ) :
    CorrectOn (F.embed z)ᴴ Q (Pauli.syndromeFilter F.gen r) U K := by
  intro a
  obtain ⟨A, hA⟩ := (Gadget.idealDecodeCorrect_iff_starCorrect F z).1 (h a)
  refine ⟨A, ?_⟩
  rw [conjTranspose_conjTranspose]
  calc (F.embed z)ᴴ * K.op a * F.embed z * (Q ⊗ₖ Pauli.syndromeFilter F.gen r)
      = (F.embed z)ᴴ * K.op a * F.embed z * ((1 ⊗ₖ Pauli.syndromeFilter F.gen r) * (Q ⊗ₖ 1)) := by
        rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
    _ = (U ⊗ₖ A) * (Q ⊗ₖ 1) := by rw [← Matrix.mul_assoc, hA]
    _ = (U * Q) ⊗ₖ A := by rw [← mul_kronecker_mul, Matrix.mul_one]

theorem chain_one_op {X : Type} [Fintype X] [DecidableEq X] (f : ℕ → KFam X) (a : ℕ)
    (x : (KFam.chain f a 1).idx) : (KFam.chain f a 1).op x = (f a).op x.2 * 1 :=
  rfl

theorem chain_two_op {X : Type} [Fintype X] [DecidableEq X] (f : ℕ → KFam X) (a : ℕ)
    (x : (KFam.chain f a 2).idx) :
    (KFam.chain f a 2).op x = (f (a + 1)).op x.2 * ((f a).op x.1.2 * 1) :=
  rfl

/-- **Theorem 14.1 for the one-block simulation by a stabilizer code** (Gottesman, Theorem 14.1,
eqs. (14.9)–(14.14), and Corollary 14.4, in Hilbert space with arbitrary gates): every exRec of
`codeSim` with at most `t` faults is correct for \*-decoding, that is, the hypothesis
`StripSim.Correct` of the level reduction `StripSim.levelReduces_count` holds for the criterion
of Definition 14.4. The distance of the code and the frame of least weight enter only through
the gadget properties of the admissible maps. -/
theorem codeSim_correct :
    (codeSim C F z t Le Lg).Correct (StripExRec.countBad t) := by
  intro Φ r j cut hgood
  have hle : (StripExRec.faultsIn Φ j cut).card ≤ t := by
    simp only [StripExRec.countBad, not_le] at hgood
    omega
  have hcount := lead_add_gad_add_trail_le Φ j cut
  set s₁ := leadFaults Φ j
  set s₂ := (gadFaults Φ j).card
  set s₃ := trailFaults Φ j cut
  have hs : s₁ + s₂ + s₃ ≤ t := hcount.trans hle
  -- the gadget
  have hgad : ∀ b, Gadget.IsGa F z t (C.gate j) ((r.seg (2 * j.val)).op b) s₂ := by
    rw [StripSim.Realization.seg_gad]
    exact (r.gad_adm j).2
  refine ⟨Pauli.syndromeFilter F.gen s₁, Pauli.isHermitian_syndromeFilter _ _,
    syndromeFilter_mul_self F s₁, fun hj0 => ?_, fun hj0 => ?_, ?_⟩
  · -- the preparation: the trivial syndrome passes the filter
    change Pauli.syndromeFilter F.gen s₁ * synZero = synZero
    rw [synZero, Matrix.mul_vecMulVec]
    congr 1
    funext s
    rw [Pauli.syndromeFilter, mulVec_diagonal]
    by_cases hs0 : s = 0
    · subst hs0
      rw [ite_eq_left ⟨1, by simp, by simp⟩, one_mul]
    · simp [hs0]
  · -- the leading EC gadget produces outputs with at most `s₁` errors
    have hk : 2 * j.val - 1 = 2 * (j.val - 1) + 1 := by omega
    have hlead : ∀ b, Gadget.IsFTECH F z t ((r.seg (2 * j.val - 1)).op b) s₁ := by
      rw [hk, show j.val - 1 = (⟨j.val - 1, by omega⟩ : Fin (n + 1)).val from rfl,
        StripSim.Realization.seg_ec]
      have h1 := (r.ec_adm ⟨j.val - 1, by omega⟩).2
      have hs₁ : s₁ = (ecFaults Φ ⟨j.val - 1, by omega⟩).card := by
        simp only [s₁, leadFaults, hj0, dite_false]
      rw [hs₁]
      exact h1
    intro b
    exact Gadget.filter_mul_starDecode_of_forall_mem F z ((hlead b).ecrp (by omega))
  · -- the rectangle acts as the gate on inputs with at most `s₁` errors
    have hG : ∀ b, Gadget.IdealDecodeCorrect F z s₁ (C.gate j) ((r.seg (2 * j.val)).op b * 1) :=
      fun b => by
        rw [Matrix.mul_one]
        exact (hgad b).correct s₁ (by omega)
    have h1 : ∀ x : (KFam.chain r.seg (2 * j.val) 1).idx,
        Gadget.IdealDecodeCorrect F z s₁ (C.gate j) ((KFam.chain r.seg (2 * j.val) 1).op x) :=
      fun x => by
        rw [chain_one_op]
        exact hG x.2
    have h2 : cut = false → ∀ x : (KFam.chain r.seg (2 * j.val) 2).idx,
        Gadget.IdealDecodeCorrect F z s₁ (C.gate j) ((KFam.chain r.seg (2 * j.val) 2).op x) := by
      intro hcut x
      rw [chain_two_op]
      by_cases hj : j.val < n + 1
      · have htrail : ∀ b, Gadget.IsFTECH F z t ((r.seg (2 * j.val + 1)).op b) s₃ := by
          rw [show j.val = (⟨j.val, hj⟩ : Fin (n + 1)).val from rfl, StripSim.Realization.seg_ec]
          have hs₃ : s₃ = (ecFaults Φ ⟨j.val, hj⟩).card := by
            simp only [s₃, trailFaults, hcut, hj, and_self, dite_true]
          rw [hs₃]
          exact (r.ec_adm _).2
        have hc := ((hgad x.1.2).correct s₁ (by omega)).comp ((hgad x.1.2).prop s₁ (by omega))
          ((htrail x.2).isEC.eccp (s₁ + s₂) (by omega))
        rw [Matrix.one_mul] at hc
        rwa [Matrix.mul_one]
      · have hone : r.seg (2 * j.val + 1) = KFam.one := by
          have h1 : (2 * j.val + 1) % 2 = 1 := by omega
          have h2 : ¬ (2 * j.val + 1) / 2 < n + 1 := by omega
          simp only [StripSim.Realization.seg, h1, one_ne_zero, ↓reduceIte, h2, ↓reduceDIte]
        have hx : (r.seg (2 * j.val + 1)).op x.2 = 1 := by
          have key : ∀ (K : KFam (ι → F2)), K = KFam.one → ∀ y : K.idx, K.op y = 1 := by
            rintro K rfl y
            rfl
          exact key _ hone x.2
        rw [hx, Matrix.one_mul]
        exact hG x.1.2
    cases cut with
    | true => exact correctOn_of_idealDecodeCorrect F z h1 _
    | false => exact correctOn_of_idealDecodeCorrect F z (h2 rfl) _

end Correct


/-! ### Transversal gadgets on one block -/

section Transversal

open TInjection ECCircuit

/-- **The transversal gadget of a physical operator** `V` on one block: `V` followed by a fault
location on each qubit (Gottesman, Section 11.2, with the locations of Definition 10.2). -/
noncomputable def transCircuit (V : Matrix (ι → F2) (ι → F2) ℂ) :
    LocGadget ι ι (Matrix (ι → F2) (ι → F2) ℂ) where
  supp i := {i}
  eval := (LinearMap.mulRight ℂ V).compMultilinearMap (prodML ι _)

theorem transCircuit_pauliBranch (V : Matrix (ι → F2) (ι → F2) ℂ) (Pf : ι → Pauli ι) :
    (transCircuit V).pauliBranch Pf = Pauli.toMatrix (lprod Pf) * V := by
  change prodML ι _ (fun i => Pauli.toMatrix (Pf i)) * V = _
  rw [prodML_toMatrix_lprod]

/-- **The Pauli branches of a transversal gadget realize the encoded gate up to Pauli errors**:
if conjugation by `V` sends every Pauli operator `P` to a Pauli operator `conj P` of no larger
weight, up to a scalar, with the encoded gate `Ubar` on the code space, the Pauli faults after
`V` add at most `#Ψ` to the weight of the error. -/
theorem transCircuit_realizesGatePauli
    {V Ubar : Matrix (ι → F2) (ι → F2) ℂ} {conj : Pauli ι → Pauli ι}
    (hw : ∀ P, (conj P).weight ≤ P.weight)
    (hV : ∀ P : Pauli ι, ∃ c : ℂ, ∀ χ ∈ S.codeSpace,
      V *ᵥ (Pauli.toMatrix P *ᵥ χ) = c • (Pauli.toMatrix (conj P) *ᵥ (Ubar *ᵥ χ)))
    {Ψ : Finset ι} {Pf : ι → Pauli ι} (hPf : (transCircuit V).IsPauliFault Ψ Pf) (t : ℕ) :
    RealizesGatePauli S Ubar t Ψ.card ((transCircuit V).pauliBranch Pf) := by
  intro E _
  have hsupp : (lprod Pf).support ⊆ Ψ := by
    intro q hq
    obtain ⟨l, hl, hql⟩ := mem_support_lprod (supp := fun q => {q}) hPf.1 hPf.2 hq
    rw [Finset.mem_singleton.1 hql]
    exact hl
  obtain ⟨c, hc⟩ := hV E
  refine ⟨lprod Pf * conj E, ?_, c, fun χ hχ => ?_⟩
  · calc (lprod Pf * conj E).weight ≤ (lprod Pf).weight + (conj E).weight :=
          GenPauli.weight_mul_le _ _
      _ ≤ Ψ.card + E.weight := by
          rw [GenPauli.weight_eq_card_support (lprod Pf)]
          exact Nat.add_le_add (Finset.card_le_card hsupp) (hw E)
      _ = E.weight + Ψ.card := by ring
  · rw [transCircuit_pauliBranch, ← Matrix.mulVec_mulVec, hc χ hχ, Matrix.mulVec_smul,
      Matrix.mulVec_mulVec, ← map_mul]

end Transversal

/-! ### The transversal Hadamard gadget of the Steane code -/

section Hadamard

open Steane713 Hamming743 TInjection ECCircuit

/-- **The transversal Hadamard** `H^⊗7` on one block. -/
noncomputable def hadMat : Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ :=
  Matrix.of hadRow

theorem hadMat_mulVec_apply (ψ : (Fin 7 → F2) → ℂ) (d : Fin 7 → F2) :
    (hadMat *ᵥ ψ) d = ∑ a, hadRow d a * ψ a :=
  rfl

/-- The conjugate of a Pauli operator by the transversal Hadamard, up to a sign:
`X^x Z^z ↦ X^z Z^x`. -/
def hConj (P : Pauli (Fin 7)) : Pauli (Fin 7) :=
  ⟨P.z, P.x, P.phase⟩

theorem support_hConj (P : Pauli (Fin 7)) : (hConj P).support = P.support := by
  ext i
  simp only [GenPauli.mem_support, hConj]
  tauto

theorem sgn_mul_sgn_self (v : F2) : sgn v * sgn v = 1 := by
  rw [← sgn_add, f2_add_self, sgn_zero]

/-- **Pauli operators through the transversal Hadamard.** -/
theorem hadMat_mulVec_toMatrix (P : Pauli (Fin 7)) (ψ : (Fin 7 → F2) → ℂ) :
    hadMat *ᵥ (Pauli.toMatrix P *ᵥ ψ) =
      sgn (P.x ⬝ᵥ P.z) • (Pauli.toMatrix (hConj P) *ᵥ (hadMat *ᵥ ψ)) := by
  funext d
  rw [hadMat_mulVec_apply, Pi.smul_apply, toMatrix_mulVec_apply, hadMat_mulVec_apply]
  simp only [toMatrix_mulVec_apply, hConj, smul_eq_mul]
  rw [← Equiv.sum_comp (Equiv.addRight P.x)]
  simp only [Equiv.coe_addRight, add_assoc, f2_add_self, add_zero, hadRow_add_right]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [hadRow_add_left, dotProduct_add, sgn_add, dotProduct_comm d P.x]
  have := sgn_mul_sgn_self (P.x ⬝ᵥ P.z)
  linear_combination (-(Pauli.phaseChar P.phase * sgn (P.x ⬝ᵥ d) * hadRow d b *
    sgn (P.z ⬝ᵥ b) * ψ b)) * this

/-- **The transversal Hadamard gadget** of one block: `H^⊗7` followed by a fault location on each
qubit. -/
noncomputable def hCircuit : LocGadget (Fin 7) (Fin 7) (Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) :=
  transCircuit hadMat

set_option maxRecDepth 100000 in
/-- The words of `C_X`, the dual Hamming code: the even words of the Hamming code. -/
theorem mem_C_X_iff (a : Fin 7 → F2) :
    a ∈ css.C_X ↔ checkMatrix *ᵥ a = 0 ∧ parity a = 0 := by
  rw [css, CSSCode.ofWeaklySelfDual_C_X, dual_code, LinearCode.mem_ofGenerator]
  revert a
  decide

theorem mem_C_X_dual_iff (d : Fin 7 → F2) : d ∈ css.C_X.dual ↔ checkMatrix *ᵥ d = 0 := by
  rw [css, CSSCode.ofWeaklySelfDual_C_X, LinearCode.dual_dual, Hamming743.code,
    LinearCode.mem_ofCheck]

set_option maxRecDepth 100000 in
theorem card_C_X : (univ.filter fun a : Fin 7 → F2 => checkMatrix *ᵥ a = 0 ∧ parity a = 0).card =
    8 := by
  decide

/-- **The Hadamard transform of `|0̄⟩`** (unnormalized): `H^⊗7 1_{C_X} = 2^{-7/2} |C_X| 1_{C_X^⊥}`.
-/
theorem hadMat_zero_indicator (d : Fin 7 → F2) :
    ∑ a, hadRow d a * (if checkMatrix *ᵥ a = 0 ∧ parity a = 0 then (1 : ℂ) else 0) =
      if checkMatrix *ᵥ d = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 7 * 8 else 0 := by
  by_cases hd : checkMatrix *ᵥ d = 0
  · rw [ite_eq_left hd]
    have hall : ∀ a, (if checkMatrix *ᵥ a = 0 ∧ parity a = 0 then hadRow d a else 0) =
        if checkMatrix *ᵥ a = 0 ∧ parity a = 0 then ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 7 else 0 := by
      intro a
      split_ifs with ha
      · have hdual := (mem_C_X_dual_iff d).2 hd
        rw [LinearCode.mem_dual] at hdual
        have := hdual a ((mem_C_X_iff a).2 ha)
        rw [hadRow, dotProduct_comm, this, sgn_zero, mul_one, Fintype.card_fin]
      · rfl
    simp only [mul_ite, mul_one, mul_zero, hall]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, card_C_X]
    simp [mul_comm]
  · rw [ite_eq_right hd]
    obtain ⟨c, hc, hdc⟩ : ∃ c ∈ css.C_X, c ⬝ᵥ d ≠ 0 := by
      by_contra h
      push Not at h
      exact hd ((mem_C_X_dual_iff d).1 (LinearCode.mem_dual.2 h))
    have hneg : ∑ a, hadRow d a * (if checkMatrix *ᵥ a = 0 ∧ parity a = 0 then (1 : ℂ) else 0) =
        -∑ a, hadRow d a * (if checkMatrix *ᵥ a = 0 ∧ parity a = 0 then (1 : ℂ) else 0) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight c)]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hmem : (checkMatrix *ᵥ (a + c) = 0 ∧ parity (a + c) = 0) ↔
          (checkMatrix *ᵥ a = 0 ∧ parity a = 0) := by
        rw [← mem_C_X_iff, ← mem_C_X_iff]
        exact ⟨fun h' => by simpa [add_assoc, f2_add_self] using css.C_X.add_mem h' hc,
          fun h' => css.C_X.add_mem h' hc⟩
      simp only [Equiv.coe_addRight, hadRow_add_right, hmem, dotProduct_comm d c,
        F2.eq_one_of_ne_zero hdc, sgn_one]
      ring
    exact CharZero.eq_neg_self_iff.1 hneg

theorem sqrt_two_inv_pow_seven_mul_eight :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 7 * 8 = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
  have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero]
    positivity
  calc ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 7 * 8 =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹ ^ 3 * 8 := by
        field_simp
    _ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ := by
        rw [h2]
        ring

end Hadamard

/-! ### `H^⊗7` is the logical Hadamard -/

section LogicalH

open Steane713 Hamming743 TInjection ECCircuit

set_option maxRecDepth 100000 in
theorem hamming_add_ones (d : Fin 7 → F2) :
    checkMatrix *ᵥ (d + 1) = checkMatrix *ᵥ d ∧ parity (d + 1) = parity d + 1 := by
  revert d
  decide

/-- **The encoded zero state of the Steane code** is a multiple of the superposition of `C_X`. -/
theorem zeroState_apply {κ : Type} (F : Steane713.code.Frame (Fin 1) κ)
    (hZ : F.zbar 0 = logicalZ) (z : F.toLogicalFrame.ZeroState) (d : Fin 7 → F2) :
    z.vec d = z.vec 0 * (if checkMatrix *ᵥ d = 0 ∧ parity d = 0 then 1 else 0) := by
  have hcode : z.vec ∈ css.toStabCode.codeSpace := z.mem_codeSpace
  by_cases hd : checkMatrix *ᵥ d = 0
  · by_cases hp : parity d = 0
    · rw [ite_eq_left ⟨hd, hp⟩, mul_one]
      have := cssCodeword_add hcode ((mem_C_X_iff d).2 ⟨hd, hp⟩) 0
      rwa [zero_add] at this
    · rw [ite_eq_right (fun h => hp h.2), mul_zero]
      have h : Pauli.toMatrix (F.zbar 0) *ᵥ z.vec = z.vec := z.zbar_mulVec 0
      rw [hZ] at h
      have hpar : (logicalZ.z ⬝ᵥ (d + logicalZ.x)) = 1 := by
        simp only [logicalZ, GenPauli.ofZ, add_zero]
        rw [one_dotProduct]
        exact F2.eq_one_of_ne_zero hp
      have h' := congrFun h d
      rw [toMatrix_mulVec_apply, hpar, sgn_one] at h'
      simp only [logicalZ, GenPauli.ofZ, add_zero, AddChar.map_zero_eq_one, one_mul] at h'
      linear_combination -h' / 2
  · rw [ite_eq_right (fun h => hd h.1), mul_zero]
    exact codeword_eq_zero hcode hd

/-- **The encoder of the Steane code**: the column of the logical value `t` is the superposition
of the Hamming codewords of parity `t`. -/
theorem encoderMatrix_apply {κ : Type} (F : Steane713.code.Frame (Fin 1) κ)
    (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX) (z : F.toLogicalFrame.ZeroState)
    (c : Fin 7 → F2) (t : Fin 1 → F2) :
    F.encoderMatrix z c t =
      z.vec 0 * (if checkMatrix *ᵥ c = 0 ∧ parity c = t 0 then 1 else 0) := by
  have ht : t = fun _ => t 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  rcases F2.eq_zero_or_eq_one (t 0) with h0 | h1
  · have : t = 0 := by rw [ht, h0]; rfl
    subst this
    change (Pauli.toMatrix (F.toHom (GenPauli.ofX 0)) *ᵥ z.vec) c = _
    rw [GenPauli.ofX_zero, map_one, map_one, Matrix.one_mulVec, zeroState_apply F hZ z c]
    rfl
  · have hX0 : (GenPauli.ofX t : Pauli (Fin 1)) = GenPauli.X 0 := by
      rw [GenPauli.X]
      congr 1
      funext i
      rw [Fin.fin_one_eq_zero i, h1, Pi.single_eq_same]
    change (Pauli.toMatrix (F.toHom (GenPauli.ofX t)) *ᵥ z.vec) c = _
    rw [hX0, StabCode.LogicalFrame.toHom_X]
    rw [hX, toMatrix_mulVec_apply, zeroState_apply F hZ z (c + logicalX.x)]
    have hx : logicalX.x = 1 := rfl
    have hz : logicalX.z = 0 := rfl
    have hph : logicalX.phase = 0 := rfl
    rw [hx, hz, hph, zero_dotProduct, sgn_zero, AddChar.map_zero_eq_one, one_mul, one_mul,
      (hamming_add_ones c).1, (hamming_add_ones c).2, h1]
    congr 1
    have h11 : (1 : F2) + 1 = 0 := by decide
    by_cases hc : checkMatrix *ᵥ c = 0
    · rcases F2.eq_zero_or_eq_one (parity c) with hp | hp <;> simp [hc, hp, h11]
    · simp [hc]

theorem hadamard_one_apply (s t : Fin 1 → F2) :
    Clifford.hadamard (0 : Fin 1) s t = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * sgn (s 0 * t 0) := by
  simp only [Clifford.hadamard, Qubit.onSite_eq_piKronecker, Matrix.piKronecker_apply,
      Fin.prod_univ_one,
    Function.update_self, Qubit.hadamard, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  congr 1
  rcases F2.eq_zero_or_eq_one (s 0) with h | h <;>
    rcases F2.eq_zero_or_eq_one (t 0) with h' | h' <;>
    simp [h, h', sgn_one, show (1 : F2).val = 1 from rfl]

/-- The Hadamard transform of the superposition of the Hamming codewords of parity `b`. -/
theorem hadMat_indicator (c : Fin 7 → F2) (b : F2) :
    ∑ a, hadRow c a * (if checkMatrix *ᵥ a = 0 ∧ parity a = b then (1 : ℂ) else 0) =
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if checkMatrix *ᵥ c = 0 then 1 else 0) *
        sgn (parity c * b) := by
  have h0 := hadMat_zero_indicator c
  rw [sqrt_two_inv_pow_seven_mul_eight] at h0
  rcases F2.eq_zero_or_eq_one b with rfl | rfl
  · rw [h0, mul_zero, sgn_zero, mul_one]
    split_ifs <;> ring
  · have hrow : ∀ a : Fin 7 → F2, hadRow c (a + 1) = hadRow c a * sgn (parity c) := by
      intro a
      rw [hadRow_add_right, dotProduct_one]
      rfl
    have hmem : ∀ a : Fin 7 → F2, (checkMatrix *ᵥ (a + 1) = 0 ∧ parity (a + 1) = 1) ↔
        (checkMatrix *ᵥ a = 0 ∧ parity a = 0) := by
      intro a
      rw [(hamming_add_ones a).1, (hamming_add_ones a).2]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨h1, ?_⟩
        have := congrArg (· + 1) h2
        simpa [add_assoc, f2_add_self] using this
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [h2, zero_add]⟩
    calc ∑ a, hadRow c a * (if checkMatrix *ᵥ a = 0 ∧ parity a = 1 then (1 : ℂ) else 0)
        = ∑ a, hadRow c (a + 1) *
            (if checkMatrix *ᵥ (a + 1) = 0 ∧ parity (a + 1) = 1 then (1 : ℂ) else 0) :=
          (Equiv.sum_comp (Equiv.addRight (1 : Fin 7 → F2)) _).symm
      _ = sgn (parity c) * ∑ a, hadRow c a *
            (if checkMatrix *ᵥ a = 0 ∧ parity a = 0 then (1 : ℂ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ => ?_
          simp only [hrow, hmem]
          ring
      _ = _ := by
          rw [h0, mul_one]
          split_ifs <;> ring

/-- **`H^⊗7` is the logical Hadamard of the Steane code**, for every frame with the transversal
logical operators `X̄ = X^⊗7`, `Z̄ = Z^⊗7`. -/
theorem hadMat_mul_encoderMatrix {κ : Type} (F : Steane713.code.Frame (Fin 1) κ)
    (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX) (z : F.toLogicalFrame.ZeroState) :
    hadMat * F.encoderMatrix z = F.encoderMatrix z * Clifford.hadamard (0 : Fin 1) := by
  ext c t
  rw [Matrix.mul_apply, Matrix.mul_apply]
  change ∑ a, hadRow c a * F.encoderMatrix z a t = _
  simp only [encoderMatrix_apply F hZ hX, hadamard_one_apply]
  have hL : ∑ a, hadRow c a * (z.vec 0 * (if checkMatrix *ᵥ a = 0 ∧ parity a = t 0 then 1 else 0))
      = z.vec 0 * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if checkMatrix *ᵥ c = 0 then 1 else 0) *
        sgn (parity c * t 0)) := by
    rw [← hadMat_indicator, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    ring
  rw [hL, Finset.sum_eq_single (fun _ => parity c)]
  · by_cases hc : checkMatrix *ᵥ c = 0
    · simp [hc]
    · simp [hc]
  · intro s _ hs
    have : ¬ (parity c = s 0) := fun h =>
      hs (funext fun i => by rw [Fin.fin_one_eq_zero i, h])
    simp [this]
  · simp


/-- `∑ₐ (-1)^{a·v} = 2⁷ [v = 0]`. -/
theorem sum_sgn_dotProduct (v : Fin 7 → F2) :
    ∑ a : Fin 7 → F2, sgn (a ⬝ᵥ v) = if v = 0 then 128 else 0 := by
  by_cases hv : v = 0
  · subst hv
    simp
  · rw [ite_eq_right hv]
    obtain ⟨i, hi⟩ : ∃ i, v i ≠ 0 := by
      by_contra h
      push Not at h
      exact hv (funext h)
    have hneg : ∑ a : Fin 7 → F2, sgn (a ⬝ᵥ v) = -∑ a : Fin 7 → F2, sgn (a ⬝ᵥ v) := by
      conv_lhs => rw [← Equiv.sum_comp (Equiv.addRight (Pi.single i 1 : Fin 7 → F2))]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [Equiv.coe_addRight, add_dotProduct, sgn_add, single_dotProduct, one_mul,
        F2.eq_one_of_ne_zero hi, sgn_one]
      ring
    exact CharZero.eq_neg_self_iff.1 hneg

/-- **The transversal Hadamard is unitary.** -/
theorem hadMat_unitary : hadMatᴴ * hadMat = 1 := by
  have hκ : star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 7) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 7 * 128 = 1 := by
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [star_pow, star_inv₀, Complex.star_def, Complex.conj_ofReal]
    calc (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 7 * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 7 * 128 =
        ((((Real.sqrt 2 : ℝ) : ℂ) ^ 2)⁻¹) ^ 7 * 128 := by ring
      _ = 1 := by rw [h2]; norm_num
  ext d d'
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ a, star (hadMat a d) * hadMat a d' =
      star (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 7) * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 7 *
        sgn (a ⬝ᵥ (d + d')) := by
    intro a
    have hs : star (sgn (a ⬝ᵥ d)) = sgn (a ⬝ᵥ d) := by
      rcases F2.eq_zero_or_eq_one (a ⬝ᵥ d) with h | h <;> simp [h, sgn_one]
    simp only [hadMat, Matrix.of_apply, hadRow, Fintype.card_fin, star_mul, hs, dotProduct_add,
      sgn_add]
    ring
  simp only [conjTranspose_apply, hterm]
  rw [← Finset.mul_sum, sum_sgn_dotProduct]
  by_cases h : d = d'
  · subst h
    rw [ite_eq_left (f2_add_self d), ite_eq_left rfl, hκ]
  · have hne : d + d' ≠ 0 := fun h' => h (by
      have := congrArg (· + d') h'
      simpa [add_assoc, f2_add_self] using this)
    rw [ite_eq_right hne, ite_eq_right h, mul_zero]

/-- **Hilbert GPP and GCP of the transversal Hadamard gadget under arbitrary faults**, for the
logical Hadamard, `t = 1`. -/
theorem steaneH_isGa {κ : Type} [Fintype κ] [DecidableEq κ]
    (F : Steane713.code.Frame (Fin 1) κ) (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX)
    (z : F.toLogicalFrame.ZeroState) (hMin : F.IsMinWeight) {Ψ : Finset (Fin 7)}
    {N : Fin 7 → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ} (hN : hCircuit.IsFaultFamily Ψ N) :
    Gadget.IsGa F z 1 (Clifford.hadamard (0 : Fin 1)) (hCircuit.eval N) Ψ.card :=
  isGa_of_realizesGatePauli hCircuit F z hMin distGE_code (hadMat_mul_encoderMatrix F hZ hX z)
    (fun _ hP => transCircuit_realizesGatePauli (V := hadMat) (conj := hConj)
      (fun P => by rw [GenPauli.weight_eq_card_support, support_hConj,
        ← GenPauli.weight_eq_card_support])
      (fun P => ⟨sgn (P.x ⬝ᵥ P.z), fun χ _ => hadMat_mulVec_toMatrix P χ⟩) hP 1) hN

/-- Frames of least weight with the transversal logical operators exist. -/
theorem exists_frame_transversal :
    ∃ F : Steane713.code.Frame (Fin 1) (Fin Steane713.code.rank),
      F.zbar 0 = logicalZ ∧ F.xbar 0 = logicalX ∧ F.IsMinWeight := by
  obtain ⟨M, hM⟩ := StabCode.exists_isBasis Steane713.code
  obtain ⟨F, hF, -, hmin⟩ := StabCode.exists_frame hM Steane713.logicalFrame
  exact ⟨F, by rw [hF]; rfl, by rw [hF]; rfl, hmin⟩

end LogicalH

/-! ### The Steane code with Steane EC and the `T` gadget -/

section Steane

open Steane713 Hamming743 TInjection ECCircuit

/-- The locations of a Steane EC gadget. -/
def SteaneLe : Type := SteaneLoc (Fin 7) (Fin 7) (Fin 7)

/-- The locations of a gadget (those of the `T` gadget: 7 for the magic ancilla, 7 `CNOT`s,
7 measurements, 7 corrections). -/
def SteaneLg : Type := TLoc (Fin 7) (Fin 7)

instance : Fintype SteaneLe := inferInstanceAs (Fintype (SteaneLoc (Fin 7) (Fin 7) (Fin 7)))
instance : DecidableEq SteaneLe := inferInstanceAs (DecidableEq (SteaneLoc (Fin 7) (Fin 7) (Fin 7)))
instance : Fintype SteaneLg := inferInstanceAs (Fintype (TLoc (Fin 7) (Fin 7)))
instance : DecidableEq SteaneLg := inferInstanceAs (DecidableEq (TLoc (Fin 7) (Fin 7)))

variable {n : ℕ} {Out : Type} (C : StripCircuit n (Fin 1 → F2) Out) {κ : Type} [Fintype κ]
  [DecidableEq κ] (F : Steane713.code.Frame (Fin 1) κ) (z : F.toLogicalFrame.ZeroState)

/-- **The one-block Steane simulation `FT(C)`**, `t = 1`: one block of the Steane code, decoded by
`(F.embed z)†`; EC gadgets of 49 locations and gadgets of 28 locations, admissible when their
Kraus operators satisfy the Hilbert gadget properties (`codeSim`). -/
noncomputable abbrev steaneSim : StripSim C (κ → F2) (Fin 7 → F2) SteaneLe SteaneLg :=
  codeSim C F z 1 SteaneLe SteaneLg

/-- **Theorem 14.1 for the Steane simulation**: every good exRec is correct. -/
theorem steaneSim_correct : (steaneSim C F z).Correct (StripExRec.countBad 1) :=
  codeSim_correct C F z

/-- **The noisy Steane EC circuits are admissible EC gadgets**: a trace-preserving map whose
Kraus operators are multiples of Kraus operators of the Steane EC circuit (any records) with
arbitrary CP maps at the locations of `Φ`. -/
theorem steaneEC_admissible (hMin : F.IsMinWeight) (k : Fin (n + 1)) {Φ : Finset SteaneLe}
    {K : KFam (Fin 7 → F2)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (mA mB : Fin 7 → F2) (A : SteaneLe → Type)
      (Kr : ∀ l, A l → Matrix (Fin 3 × Fin 7 → F2) (Fin 3 × Fin 7 → F2) ℂ) (b : ∀ l, A l)
      (c : ℂ), (steaneEC mA mB).IsKrausFault Φ Kr ∧ K.op a = c • (steaneEC mA mB).krausOp Kr b) :
    (steaneSim C F z).admEC k Φ K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨mA, mB, A, Kr, b, c, hKr, heq⟩ := hK a
  rw [heq]
  exact isFTECH_smul c (steaneEC_isFTECH F z hMin mA mB hKr b)

/-- **The noisy Steane `T` gadgets are admissible gadgets of the `T` locations**: a
trace-preserving map whose Kraus operators are multiples of Kraus operators of the injection
circuit (any record) with arbitrary CP maps at the locations of `Ψ`. -/
theorem steaneT_admissible (hF : F.zbar 0 = logicalZ) (hMin : F.IsMinWeight) {j : Fin (n + 2)}
    (hj : C.gate j = Clifford.tGate 0) {Ψ : Finset SteaneLg} {K : KFam (Fin 7 → F2)}
    (hTP : K.IsTP)
    (hK : ∀ a, ∃ (m : Fin 7 → F2) (A : SteaneLg → Type)
      (Kr : ∀ l, A l → Matrix (Fin 2 × Fin 7 → F2) (Fin 2 × Fin 7 → F2) ℂ) (b : ∀ l, A l)
      (c : ℂ), (steaneT m).IsKrausFault Ψ Kr ∧ K.op a = c • (steaneT m).krausOp Kr b) :
    (steaneSim C F z).admGad j Ψ K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨m, A, Kr, b, c, hKr, heq⟩ := hK a
  change Gadget.IsGa F z 1 (C.gate j) (K.op a) Ψ.card
  rw [heq, hj]
  exact isGa_smul c (steaneT_isGa F hF z hMin m (hKr b))

/-- The fault-free `T` gadget as a trace-preserving map: the records `m` with the Kraus operators
`W_m / 4`. -/
noncomputable def tFam : KFam (Fin 7 → F2) :=
  ⟨Fin 7 → F2, fun m => (1 / 4 : ℂ) • (steaneT m).eval fun _ => 1⟩

theorem tFam_isTP : tFam.IsTP := by
  change ∑ m : Fin 7 → F2, ((1 / 4 : ℂ) • (steaneT m).eval fun _ => 1)ᴴ *
    ((1 / 4 : ℂ) • (steaneT m).eval fun _ => 1) = 1
  simp only [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [← Finset.smul_sum, sum_steaneT_eval_one, smul_smul]
  have : (1 / 4 : ℂ) * star (1 / 4) * 16 = 1 := by
    rw [show star (1 / 4 : ℂ) = 1 / 4 by simp]
    norm_num
  rw [this, one_smul]

/-- **The noisy transversal Hadamard gadgets are admissible gadgets of the Hadamard locations**:
a trace-preserving map whose Kraus operators are multiples of Kraus operators of `H^⊗7` with
arbitrary CP maps on the qubits of `Ψ'`, with at most as many faulty qubits as faulty locations
of the gadget. -/
theorem steaneH_admissible (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX)
    (hMin : F.IsMinWeight) {j : Fin (n + 2)} (hj : C.gate j = Clifford.hadamard 0)
    {Ψ : Finset SteaneLg} {K : KFam (Fin 7 → F2)} (hTP : K.IsTP)
    (hK : ∀ a, ∃ (Ψ' : Finset (Fin 7)) (A : Fin 7 → Type)
      (Kr : ∀ l, A l → Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) (b : ∀ l, A l) (c : ℂ),
      Ψ'.card ≤ Ψ.card ∧ hCircuit.IsKrausFault Ψ' Kr ∧ K.op a = c • hCircuit.krausOp Kr b) :
    (steaneSim C F z).admGad j Ψ K := by
  refine ⟨hTP, fun a => ?_⟩
  obtain ⟨Ψ', A, Kr, b, c, hcard, hKr, heq⟩ := hK a
  change Gadget.IsGa F z 1 (C.gate j) (K.op a) Ψ.card
  rw [heq, hj]
  exact isGa_mono (isGa_smul c (steaneH_isGa F hZ hX z hMin (hKr b))) hcard

/-- The fault-free Hadamard gadget as a trace-preserving map. -/
noncomputable def hFam : KFam (Fin 7 → F2) :=
  ⟨Unit, fun _ => hadMat⟩

theorem hFam_isTP : hFam.IsTP := by
  change ∑ _a : Unit, hadMatᴴ * hadMat = 1
  rw [Fintype.sum_unique, hadMat_unitary]

/-- **Realizations of the noisy Steane `FT(C)` exist** for every circuit with gates `1`, `H` and
`T` (a universal gate set for the encoded qubit) and every fault path: the ideal-syndrome EC
gadget and the fault-free wait, Hadamard and `T` gadgets are admissible (with any set of faulty
locations). -/
theorem steaneSim_nonempty (hZ : F.zbar 0 = logicalZ) (hX : F.xbar 0 = logicalX)
    (hMin : F.IsMinWeight)
    (hC : ∀ j, C.gate j = 1 ∨ C.gate j = Clifford.hadamard 0 ∨ C.gate j = Clifford.tGate 0)
    (Φ : Finset (HilbertStrip.Site n SteaneLe SteaneLg)) :
    Nonempty ((steaneSim C F z).Realization Φ) := by
  classical
  refine ⟨{ ec := fun _ => idealECFam F z
            gad := fun j => if C.gate j = 1 then waitFam else
              if C.gate j = Clifford.hadamard 0 then hFam else tFam
            ec_adm := fun k => ⟨idealECFam_isTP F z, fun a =>
              idealECFam_isFTECH F z hMin distGE_code _ a⟩
            gad_adm := fun j => ?_ }⟩
  by_cases h1 : C.gate j = 1
  · rw [ite_eq_left h1]
    refine ⟨waitFam_isTP, fun a => ?_⟩
    change Gadget.IsGa F z 1 (C.gate j) _ _
    rw [h1]
    exact waitFam_isGa F z hMin distGE_code _ a
  · by_cases h2 : C.gate j = Clifford.hadamard 0
    · rw [ite_eq_right h1, ite_eq_left h2]
      refine ⟨hFam_isTP, fun a => ?_⟩
      change Gadget.IsGa F z 1 (C.gate j) _ _
      rw [h2]
      have h := steaneH_isGa F hZ hX z hMin (isFaultFamily_empty_one hCircuit)
      have heval : hCircuit.eval (fun _ => 1) = hadMat := by
        change prodML (Fin 7) (Matrix (Fin 7 → F2) (Fin 7 → F2) ℂ) (fun _ => 1) * hadMat = _
        rw [prodML_one, Matrix.one_mul]
      rw [heval, Finset.card_empty] at h
      exact isGa_mono h (Nat.zero_le _)
    · rw [ite_eq_right h1, ite_eq_right h2]
      refine ⟨tFam_isTP, fun a => ?_⟩
      change Gadget.IsGa F z 1 (C.gate j) _ _
      rw [((hC j).resolve_left h1).resolve_left h2]
      have h := steaneT_isGa F hZ z hMin a (isFaultFamily_empty_one (steaneT a))
      rw [Finset.card_empty] at h
      exact isGa_mono (isGa_smul (1 / 4) h) (Nat.zero_le _)

/-- The number of locations of an exRec of the Steane simulation. -/
abbrev steaneA : ℕ := 2 * Fintype.card SteaneLe + Fintype.card SteaneLg

theorem card_steaneExRec_le (j : Fin (n + 2)) :
    (StripExRec.exRec (Lp := SteaneLg) (Lm := SteaneLg) (Le := SteaneLe)
      (Lg := fun _ => SteaneLg) j false).card ≤ steaneA :=
  StripExRec.card_exRec_le j false (by unfold steaneA; omega) (fun _ => le_rfl)
    (by unfold steaneA; omega)

variable [Fintype Out] [DecidableEq Out]

/-- **Theorem 14.6 for the Steane simulation with Steane EC and the `T` gadget** (Gottesman,
Theorem 14.6 and eq. (14.49), `t = 1`), at one level: adversarial local stochastic noise of rate
at most `q` on the Steane `FT(C)` is simulated, with the same outcome distribution, by adversarial
local stochastic noise of rate at most `A.choose 2 * q ^ 2` on `C`, `A = 126` the number of
locations of an exRec. -/
theorem steane_levelReduces (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I ((steaneSim C F z).ftNoisy (StripExRec.countBad 1) (steaneSim_correct C F z)
      StripSim.not_countBad_empty) (C.noisy (κ → F2)) q (steaneA.choose (1 + 1) * q ^ (1 + 1)) :=
  StripSim.levelReduces_count (steaneSim_correct C F z) (card_steaneExRec_le (n := n)) I hq

/-- **One level of the threshold theorem for the Steane simulation** (Gottesman, Theorem 10.4 and
eq. (14.59), one level): the outcome distribution of the noisy Steane `FT(C)` under adversarial
local stochastic noise of rate at most `q` is within `(n + 2) * A.choose 2 * q ^ 2` of the ideal
outcome distribution of `C`. -/
theorem steane_statDist_le {I : Type*} [Fintype I]
    (ν : AdvNoise ((steaneSim C F z).ftNoisy (StripExRec.countBad 1) (steaneSim_correct C F z)
      StripSim.not_countBad_empty) I) {q : ℝ} (hq : 0 ≤ q) (hν : ∀ l, ν.rate l ≤ q) :
    totalVariationDistance ν.out C.ideal ≤ (n + 2) * (steaneA.choose (1 + 1) * q ^ (1 + 1)) :=
  StripSim.totalVariationDistance_out_le (steaneSim_correct C F z) (card_steaneExRec_le (n := n)) ν
      hq hν

end Steane

end CodeSim

end HilbertStrip
