/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FlagLookup
import FTQCLean.FT.VerifiedCatProtocol

/-!
# The protocol of Theorem 13.3 with flag error correction

Error correction is the most frequent gadget of a fault-tolerant protocol: an exRec holds two or
three EC gadgets. The protocol `PauliFrame.verProtocol` of `FTQCLean.FT.VerifiedCatProtocol` uses
Shor EC with verified cat states, which needs a cat state as wide as the code block for every
generator measurement. This file replaces the EC gadget of a fault-tolerant protocol by any
fault-tolerant EC gadget, carries the fault locations along, and instantiates this with flag error
correction with repeated syndromes (`PauliFrame.flagFTEC`), which needs two ancilla qubits per
generator measurement. For codes of distance three whose generators are measured by flagged
circuits with distinguishable flagged errors, this gives a fault-tolerant protocol for `t = 1`
with flag error correction, with its locations, and one level of the threshold theorem for it.

## Main definitions

* `PauliFrame.FTProtocol.withEC`, `PauliFrame.FTProtocol.Locations.withEC`: a protocol, and its
  locations, with the EC gadget replaced.
* `PauliFrame.flagFTECLocated`: the locations of flag error correction: every gate location of
  the three flagged rounds and every qubit of the final correction.
* `PauliFrame.flagProtocol`, `PauliFrame.flagLocations`: the verified protocol with flag error
  correction, and its locations.

## Main statements

* `PauliFrame.flagFTECLocated`: a branch of flag error correction has exactly as many faulty
  locations as faults.
* `PauliFrame.flagProtocol_levelReduces`, `PauliFrame.flagProtocol_statDist_out_le_thresholdRate`
  (**Theorem 14.6 and one level of the threshold theorem for the protocol with flag error
  correction**).

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Theorems 13.3, 14.6; R. Chao and B. W. Reichardt, *Quantum error correction with only two extra
qubits*, Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329; C. Chamberland and M. E.
Beverland, *Flag fault-tolerant error correction with arbitrary distance codes*, Quantum 2, 53
(2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

/-! ### Replacing the EC gadget of a protocol -/

section WithEC

variable {ι lam : Type} [Fintype ι] [Fintype lam] [DecidableEq lam] {S : StabCode ι}
  {L : S.LogicalFrame lam} {t : ℕ}

/-- **A fault-tolerant protocol with its EC gadget replaced** by another fault-tolerant EC
gadget. -/
def FTProtocol.withEC (Pr : FTProtocol S L t) {Φ : Type} (ec : ECGadget ι Φ)
    (h : ec.IsFTEC S.hat t) : FTProtocol S L t :=
  { Pr with Φe := Φ, ec := ec, ec_ftec := h }

theorem FTProtocol.withEC_ec (Pr : FTProtocol S L t) {Φ : Type} (ec : ECGadget ι Φ)
    (h : ec.IsFTEC S.hat t) : (Pr.withEC ec h).ec = ec := rfl

/-- The locations of a protocol with its EC gadget replaced: those of the new EC gadget, and the
old ones for the other gadgets. -/
def FTProtocol.Locations.withEC {Pr : FTProtocol S L t} {Le Lp Lg Lm : Type}
    (Lo : Pr.Locations Le Lp Lg Lm) {Φ : Type} {ec : ECGadget ι Φ} (h : ec.IsFTEC S.hat t)
    {Le' : Type} (lec : Located ec.faults Le') : (Pr.withEC ec h).Locations Le' Lp Lg Lm :=
  { Lo with ec := lec }

end WithEC

/-! ### The locations of flag error correction -/

section FlagLocated

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- The locations of flag error correction with `r` generators and circuits of `w` gates: every
location of the flagged circuit of every generator in each of the three rounds, and every qubit of
the final correction. -/
abbrev FlagLe (ι : Type) (r w : ℕ) : Type := (Fin 3 × Fin r × FLoc w) ⊕ ι

omit [Fintype ι] in
set_option synthInstance.maxSize 2000 in
instance instDecidableEqFlagLe (r w : ℕ) : DecidableEq (FlagLe ι r w) :=
  inferInstanceAs (DecidableEq ((Fin 3 × Fin r × FLoc w) ⊕ ι))

/-- The branch of round `k` of flag error correction. -/
def FlagRounds.round {Ψ : ℕ → Type} (φ : FlagRounds ι Ψ) : Fin 3 → (j : ℕ) → Ψ j :=
  ![φ.r1, φ.r2, φ.r3]

/-- **The locations of flag error correction**: on every branch, the faulty locations are
exactly as many as its faults. -/
noncomputable def flagFTECLocated (circ : ℕ → LocationFlagCircuit ι w) (r : ℕ)
    (δ : Option ℕ → (Fin r → F2) → Symp ι F2) :
    Located (flagFTEC (fun j => (circ j).gadget) r δ).faults (FlagLe ι r w) where
  supp φ := (univ.filter fun p : Fin 3 × Fin r × FLoc w => φ.round p.1 p.2.1 p.2.2 ≠ 0).disjSum
    (Symp.support φ.corr)
  faults_le φ := by
    refine le_of_eq ?_
    rw [card_disjSum, Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_three]
    change flagFaults _ r φ.r1 + flagFaults _ r φ.r2 + flagFaults _ r φ.r3 +
      (Symp.support φ.corr).card = _
    have hk : ∀ ψ : (j : ℕ) → FLoc w → LocFault,
        flagFaults (fun j => (circ j).gadget) r ψ =
          ∑ y : Fin r × FLoc w, if ψ y.1 y.2 ≠ 0 then 1 else 0 := by
      intro ψ
      rw [flagFaults, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (univ.filter fun L => ψ j L ≠ 0).card = _
      rw [Finset.card_filter]
    rw [hk, hk, hk]
    rfl

end FlagLocated

/-! ### The verified protocol with flag error correction -/

section FlagProtocol

variable {ι lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam] [Nonempty ι]
  {S : StabCode ι} (L : S.LogicalFrame lam) (hd : S.DistGE (2 * 1 + 1)) (j₀ : lam)
  {w : ℕ} (hw : 2 ≤ w) (circ : ℕ → LocationFlagCircuit ι w) (r : ℕ)
  (hS : circSpan circ r = S.hat) (cs : List (Fin r → F2))
  (hD0 : ∀ (q q' : ι) (a b a' b' : F2),
    syn (fun j : Fin r => (circ j).pauli) (sgl q a b) =
      syn (fun j : Fin r => (circ j).pauli) (sgl q' a' b') →
    cs.any (fun c => decide (sgl q a b + sgl q' a' b' = ∑ i, c i • (circ i).pauli)) = true)
  (hDF : ∀ j : Fin r, (circ j).hookList.Forall fun g => (circ j).hookList.Forall fun g' =>
    syn (fun j : Fin r => (circ j).pauli) g = syn (fun j : Fin r => (circ j).pauli) g' →
    cs.any (fun c => decide (g + g' = ∑ i, c i • (circ i).pauli)) = true)

/-- The flag error-correction gadget of the circuits `circ` with the lookup decoder. -/
noncomputable def flagCircuitsEC : ECGadget ι (FlagRounds ι fun _ => FLoc w → LocFault) :=
  flagFTEC (fun j => (circ j).gadget) r
    (flagLookup (fun j => (circ j).pauli) r fun j => (circ j).hookSet)

include hS in
omit [Nonempty ι] in
/-- The measured operators of circuits spanning the stabilizer commute. -/
theorem form_pauli_eq_zero_of_circSpan (i j : Fin r) :
    Symp.form (circ i).pauli (circ j).pauli = 0 := by
  have hmem : ∀ k : Fin r, (circ k).pauli ∈ S.hat := fun k => hS ▸ Submodule.subset_span ⟨k, rfl⟩
  exact Symp.mem_dual'.1 (S.hat_le_dual (hmem i)) _ (hmem j)

include hw hS hD0 hDF in
omit [Nonempty ι] in
theorem flagCircuitsEC_isFTEC : (flagCircuitsEC circ r).IsFTEC S.hat 1 :=
  hS ▸ flagCircuits_isFTEC hw circ r (form_pauli_eq_zero_of_circSpan circ r hS) cs hD0 hDF

/-- **The protocol of Theorem 13.3 with flag error correction**: the verified protocol
(`PauliFrame.verProtocol`) for `t = 1`, with its EC gadget replaced by flag error correction with
repeated syndromes and the lookup decoder, for flagged circuits measuring generators of the
stabilizer with distinguishable flagged errors. -/
noncomputable def flagProtocol : FTProtocol S L 1 :=
  (verProtocol L hd j₀).withEC (flagCircuitsEC circ r)
    (flagCircuitsEC_isFTEC hw circ r hS cs hD0 hDF)

theorem flagProtocol_ec : (flagProtocol L hd j₀ hw circ r hS cs hD0 hDF).ec =
    flagCircuitsEC circ r := rfl

/-- **The locations of the protocol with flag error correction.** -/
noncomputable def flagLocations :
    (flagProtocol L hd j₀ hw circ r hS cs hD0 hDF).Locations (FlagLe ι r w)
      (VerPrepLoc ι ((1 + 1) * (1 + 1)) (zeroGenCount L) 1)
      (VerLg ι ((1 + 1) * (1 + 1)) (cliffGenBound S) 1)
      (VerLm ι ((1 + 1) * (1 + 1)) (zeroGenCount L) 1) :=
  (verLocations L hd j₀).withEC _ (flagFTECLocated circ r _)

variable (S) in
/-- The size of the largest exRec of the protocol with flag error correction, computed from its
location types. -/
noncomputable def flagExRecSize (r w : ℕ) : ℕ :=
  max (Fintype.card (FlagLe ι r w) +
      Fintype.card (VerPrepLoc ι ((1 + 1) * (1 + 1)) (zeroGenCount L) 1))
    (max (2 * Fintype.card (FlagLe ι r w) +
        Fintype.card (VerLg ι ((1 + 1) * (1 + 1)) (cliffGenBound S) 1))
      (Fintype.card (FlagLe ι r w) +
        Fintype.card (VerLm ι ((1 + 1) * (1 + 1)) (zeroGenCount L) 1)))

omit [DecidableEq ι] [Nonempty ι] in
theorem exRecSizeLE_flag (r w : ℕ) :
    ExRecSizeLE (FlagLe ι r w) (VerPrepLoc ι ((1 + 1) * (1 + 1)) (zeroGenCount L) 1)
      (VerLm ι ((1 + 1) * (1 + 1)) (zeroGenCount L) 1)
      (fun _ : FTProtocol.GateLabel lam => VerLg ι ((1 + 1) * (1 + 1)) (cliffGenBound S) 1)
      (flagExRecSize S L r w) :=
  ⟨le_max_left _ _, fun _ => (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

include hd j₀ in
omit [DecidableEq ι] [Nonempty ι] [DecidableEq lam] in
theorem two_le_flagExRecSize (r w : ℕ) : 1 + 1 ≤ flagExRecSize S L r w := by
  have h := two_mul_add_one_le_card L hd j₀
  have : Fintype.card ι ≤ Fintype.card (FlagLe ι r w) := by
    simp only [FlagLe, Fintype.card_sum]
    exact Nat.le_add_left _ _
  exact le_trans (by omega) ((Nat.le_add_right _ _).trans (le_max_left _ _))

/-- **Theorem 14.6 for the protocol with flag error correction**: for every one-block circuit of
logical Clifford gates and waits with a deterministic ideal outcome, noise of rate at most `q` on
`FT(C)` is simulated by noise of rate at most `A.choose 2 * q ^ 2` on `C`,
`A = flagExRecSize`. -/
theorem flagProtocol_levelReduces {n : ℕ} (c : Fin n → FTProtocol.GateLabel lam)
    (hdet : ((flagProtocol L hd j₀ hw circ r hS cs hD0 hDF).toLocated hd
      (flagLocations L hd j₀ hw circ r hS cs hD0 hDF)).IsDeterministic c)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (((flagProtocol L hd j₀ hw circ r hS cs hD0 hDF).toLocated hd
      (flagLocations L hd j₀ hw circ r hS cs hD0 hDF)).ftCircuit c hdet)
      (((flagProtocol L hd j₀ hw circ r hS cs hD0 hDF).toLocated hd
        (flagLocations L hd j₀ hw circ r hS cs hD0 hDF)).logCircuit c) q
      ((flagExRecSize S L r w).choose (1 + 1) * q ^ (1 + 1)) :=
  (flagProtocol L hd j₀ hw circ r hS cs hD0 hDF).levelReduces hd
    (flagLocations L hd j₀ hw circ r hS cs hD0 hDF) c hdet I (exRecSizeLE_flag L r w) hq

/-- **One level of fault tolerance for the protocol with flag error correction, in threshold
form**: with `A = flagExRecSize` and `c = A.choose 2`, the outcome of `FT(C)` under adversarial
local stochastic noise of rate `p` is within `(n + 2) * c * p ^ 2` of the ideal one, written as
`(n + 2) * p_th * (p / p_th) ^ 2` with `p_th = 1 / c`. -/
theorem flagProtocol_statDist_out_le_thresholdRate {n : ℕ} (c : Fin n → FTProtocol.GateLabel lam)
    (hdet : ((flagProtocol L hd j₀ hw circ r hS cs hD0 hDF).toLocated hd
      (flagLocations L hd j₀ hw circ r hS cs hD0 hDF)).IsDeterministic c)
    {I : Type*} [Fintype I] {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (((flagProtocol L hd j₀ hw circ r hS cs hD0 hDF).toLocated hd
      (flagLocations L hd j₀ hw circ r hS cs hD0 hDF)).ftCircuit c hdet) I)
    (hν : ∀ l, ν.rate l ≤ p) :
    totalVariationDistance ν.out (pointDist 0) ≤ (n + 2) *
      (thresholdRate ((flagExRecSize S L r w).choose (1 + 1)) 1 *
        (p / thresholdRate ((flagExRecSize S L r w).choose (1 + 1)) 1) ^ (1 + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := flagProtocol_levelReduces L hd j₀ hw circ r hS cs hD0 hDF c hdet I
    hp ν hν
  rw [← hout]
  have h := ν'.totalVariationDistance_out_ideal_le_card_mul hrate
  have hc : (0 : ℝ) < (flagExRecSize S L r w).choose (1 + 1) :=
    by exact_mod_cast Nat.choose_pos (two_le_flagExRecSize L hd j₀ r w)
  have hform := mul_pow_sum_eq_thresholdRate hc one_ne_zero p 1
  simp only [range_one, sum_singleton, pow_zero, pow_one] at hform
  rw [show ((flagExRecSize S L r w).choose (1 + 1) : ℝ) * p ^ (1 + 1) =
    p * (((flagExRecSize S L r w).choose (1 + 1) : ℝ) * p) by ring, hform] at h
  simpa [LocatedProtocol.logCircuit] using h

/-- Circuits of waits have a deterministic ideal outcome for the protocol with flag error
correction (the hypothesis of the level reduction is satisfiable). -/
theorem flagProtocol_isDeterministic_waits (n : ℕ) :
    ((flagProtocol L hd j₀ hw circ r hS cs hD0 hDF).toLocated hd
      (flagLocations L hd j₀ hw circ r hS cs hD0 hDF)).IsDeterministic
      (fun _ : Fin n => (none : FTProtocol.GateLabel lam)) :=
  LocatedProtocol.isDeterministic_of_act_eq_id _ _ (fun _ => rfl) fun τ hτ =>
    (isStateHat_zeroLogHat L).le_dual (zbar_mem_zeroLogHat L j₀) τ hτ

end FlagProtocol

end PauliFrame
