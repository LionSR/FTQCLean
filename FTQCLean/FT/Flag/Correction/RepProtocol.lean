/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Correction.Protocol
import FTQCLean.FT.Flag.Correction.RepLookup
import FTQCLean.FT.Flag.Hilbert.RepCodes

/-!
# The protocol of Theorem 13.3 with repeated flag error correction

`FTQCLean.FT.Flag.Correction.Protocol` replaces the EC gadget of the verified protocol of Theorem
13.3 by flag error correction with repeated syndromes for one fault. This file does the same with
repeated flag error correction for `t` faults (`PauliFrame.flagRepEC`,
`FTQCLean.FT.Flag.Correction.RepEC`), with its fault locations (every location of the flagged
circuits of the `N` rounds and every qubit of the final correction), and derives one level of the
threshold theorem for codes of distance `2 t + 1`.

## Main definitions

* `PauliFrame.flagRepECLocated`: the locations of repeated flag error correction; a branch has
  exactly as many faulty locations as faults.
* `PauliFrame.flagRepProtocol`, `PauliFrame.flagRepLocations`: the verified protocol with repeated
  flag error correction, and its locations.

## Main statements

* `PauliFrame.flagRepProtocol_levelReduces`, `PauliFrame.flagRepProtocol_statDist_out_le` (**Theorem
  14.6 and one level of the threshold theorem for the protocol with repeated flag error
  correction**, for every `t ≥ 1`).
* `PauliFrame.flagRep4Protocol_statDist_out_le`: the same for weight-four flagged circuits under the
  flag `t`-FTEC condition, which also gives the distance.

Sources: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (2026 draft),
Theorems 13.3, 14.6; C. Chamberland and M. E. Beverland, *Flag fault-tolerant error correction
with arbitrary distance codes*, Quantum 2, 53 (2018), arXiv:1708.02246.
-/

open Finset

namespace PauliFrame

/-! ### The locations of repeated flag error correction -/

section Located

variable {ι : Type} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- The locations of repeated flag error correction with `N` rounds, `r` generators and circuits
of `w` gates: every location of the flagged circuit of every generator in every round, and every
qubit of the final correction. -/
abbrev FlagRepLe (ι : Type) (N r w : ℕ) : Type := (Fin N × Fin r × FLoc w) ⊕ ι

omit [Fintype ι] in
set_option synthInstance.maxSize 2000 in
instance instDecidableEqFlagRepLe (N r w : ℕ) : DecidableEq (FlagRepLe ι N r w) :=
  inferInstanceAs (DecidableEq ((Fin N × Fin r × FLoc w) ⊕ ι))

/-- **The locations of repeated flag error correction**: on every branch, the faulty locations
are exactly as many as its faults. -/
noncomputable def flagRepECLocated (circ : ℕ → LocationFlagCircuit ι w) (r : ℕ)
    (δ : List ℕ → (Fin r → F2) → Symp ι F2) (t N : ℕ) :
    Located (flagRepEC (fun j => (circ j).gadget) r δ t N).faults (FlagRepLe ι N r w) where
  supp φ := (univ.filter fun p : Fin N × Fin r × FLoc w => φ.rounds p.1 p.2.1 p.2.2 ≠ 0).disjSum
    (Symp.support φ.corr)
  faults_le φ := by
    refine le_of_eq ?_
    rw [card_disjSum, Finset.card_filter, Fintype.sum_prod_type]
    change ∑ i ∈ range N, flagFaults _ r (φ.rounds i) + (Symp.support φ.corr).card = _
    have hk : ∀ ψ : (j : ℕ) → FLoc w → LocFault,
        flagFaults (fun j => (circ j).gadget) r ψ =
          ∑ y : Fin r × FLoc w, if ψ y.1 y.2 ≠ 0 then 1 else 0 := by
      intro ψ
      rw [flagFaults, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
      refine Finset.sum_congr rfl fun j _ => ?_
      change (univ.filter fun L => ψ j L ≠ 0).card = _
      rw [Finset.card_filter]
    rw [← Fin.sum_univ_eq_sum_range (fun i => flagFaults _ r (φ.rounds i)) N]
    simp only [hk]

end Located

/-! ### The verified protocol with repeated flag error correction -/

section FlagRepProtocol

variable {ι lam : Type} [Fintype ι] [DecidableEq ι] [Fintype lam] [DecidableEq lam] [Nonempty ι]
  {S : StabCode ι} (L : S.LogicalFrame lam) {t : ℕ} (hd : S.DistGE (2 * t + 1)) (j₀ : lam)
  {w : ℕ} (circ : ℕ → LocationFlagCircuit ι w) (r : ℕ) (δ : List ℕ → (Fin r → F2) → Symp ι F2)
  (N : ℕ)
  (hFT : (flagRepEC (fun j => (circ j).gadget) r δ t N).IsFTEC S.hat t)

/-- **The protocol of Theorem 13.3 with repeated flag error correction**: the verified protocol
(`PauliFrame.verProtocol`) for `t` faults, with its EC gadget replaced by repeated flag error
correction with `N` rounds and the decoder `δ`. -/
noncomputable def flagRepProtocol : FTProtocol S L t :=
  (verProtocol L hd j₀).withEC _ hFT

/-- **The locations of the protocol with repeated flag error correction.** -/
noncomputable def flagRepLocations :
    (flagRepProtocol L hd j₀ circ r δ N hFT).Locations (FlagRepLe ι N r w)
      (VerPrepLoc ι ((t + 1) * (t + 1)) (zeroGenCount L) t)
      (VerLg ι ((t + 1) * (t + 1)) (cliffGenBound S) t)
      (VerLm ι ((t + 1) * (t + 1)) (zeroGenCount L) t) :=
  (verLocations L hd j₀).withEC _ (flagRepECLocated circ r δ t N)

variable (S) in
/-- The size of the largest exRec of the protocol with repeated flag error correction, computed
from its location types. -/
noncomputable def flagRepExRecSize (t N r w : ℕ) : ℕ :=
  max (Fintype.card (FlagRepLe ι N r w) +
      Fintype.card (VerPrepLoc ι ((t + 1) * (t + 1)) (zeroGenCount L) t))
    (max (2 * Fintype.card (FlagRepLe ι N r w) +
        Fintype.card (VerLg ι ((t + 1) * (t + 1)) (cliffGenBound S) t))
      (Fintype.card (FlagRepLe ι N r w) +
        Fintype.card (VerLm ι ((t + 1) * (t + 1)) (zeroGenCount L) t)))

omit [DecidableEq ι] [Nonempty ι] in
theorem exRecSizeLE_flagRep (t N r w : ℕ) :
    ExRecSizeLE (FlagRepLe ι N r w) (VerPrepLoc ι ((t + 1) * (t + 1)) (zeroGenCount L) t)
      (VerLm ι ((t + 1) * (t + 1)) (zeroGenCount L) t)
      (fun _ : FTProtocol.GateLabel lam => VerLg ι ((t + 1) * (t + 1)) (cliffGenBound S) t)
      (flagRepExRecSize S L t N r w) :=
  ⟨le_max_left _ _, fun _ => (le_max_left _ _).trans (le_max_right _ _),
    (le_max_right _ _).trans (le_max_right _ _)⟩

include hd j₀ in
omit [DecidableEq ι] [Nonempty ι] [DecidableEq lam] in
theorem succ_le_flagRepExRecSize (N r w : ℕ) : t + 1 ≤ flagRepExRecSize S L t N r w := by
  have h := two_mul_add_one_le_card L hd j₀
  have : Fintype.card ι ≤ Fintype.card (FlagRepLe ι N r w) := by
    simp only [FlagRepLe, Fintype.card_sum]
    exact Nat.le_add_left _ _
  exact le_trans (by omega) ((Nat.le_add_right _ _).trans (le_max_left _ _))

/-- **Theorem 14.6 for the protocol with repeated flag error correction**: for every one-block
circuit of logical Clifford gates and waits with a deterministic ideal outcome, noise of rate at
most `q` on `FT(C)` is simulated by noise of rate at most `A.choose (t + 1) * q ^ (t + 1)` on `C`,
`A = flagRepExRecSize`. -/
theorem flagRepProtocol_levelReduces {n : ℕ} (c : Fin n → FTProtocol.GateLabel lam)
    (hdet : ((flagRepProtocol L hd j₀ circ r δ N hFT).toLocated hd
      (flagRepLocations L hd j₀ circ r δ N hFT)).IsDeterministic c)
    (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (((flagRepProtocol L hd j₀ circ r δ N hFT).toLocated hd
      (flagRepLocations L hd j₀ circ r δ N hFT)).ftCircuit c hdet)
      (((flagRepProtocol L hd j₀ circ r δ N hFT).toLocated hd
        (flagRepLocations L hd j₀ circ r δ N hFT)).logCircuit c) q
      ((flagRepExRecSize S L t N r w).choose (t + 1) * q ^ (t + 1)) :=
  (flagRepProtocol L hd j₀ circ r δ N hFT).levelReduces hd
    (flagRepLocations L hd j₀ circ r δ N hFT) c hdet I (exRecSizeLE_flagRep L t N r w) hq

/-- **One level of fault tolerance for the protocol with repeated flag error correction, in
threshold form**: with `A = flagRepExRecSize`, `c = A.choose (t + 1)` and `p_th = c ^ (-1 / t)`,
the outcome of `FT(C)` under adversarial local stochastic noise of rate `p` is within
`(n + 2) * p_th * (p / p_th) ^ (t + 1)` of the ideal one. -/
theorem flagRepProtocol_statDist_out_le (ht : t ≠ 0) {n : ℕ}
    (c : Fin n → FTProtocol.GateLabel lam)
    (hdet : ((flagRepProtocol L hd j₀ circ r δ N hFT).toLocated hd
      (flagRepLocations L hd j₀ circ r δ N hFT)).IsDeterministic c)
    {I : Type*} [Fintype I] {p : ℝ} (hp : 0 ≤ p)
    (ν : AdvNoise (((flagRepProtocol L hd j₀ circ r δ N hFT).toLocated hd
      (flagRepLocations L hd j₀ circ r δ N hFT)).ftCircuit c hdet) I)
    (hν : ∀ l, ν.rate l ≤ p) :
    statDist ν.out (pointDistOn 0) ≤ (n + 2) *
      (thresholdRate ((flagRepExRecSize S L t N r w).choose (t + 1)) t *
        (p / thresholdRate ((flagRepExRecSize S L t N r w).choose (t + 1)) t) ^ (t + 1)) := by
  obtain ⟨ν', hout, hrate⟩ := flagRepProtocol_levelReduces L hd j₀ circ r δ N hFT c hdet I hp ν hν
  rw [← hout]
  have h := ν'.statDist_out_ideal_le_card_mul hrate
  have hc : (0 : ℝ) < (flagRepExRecSize S L t N r w).choose (t + 1) :=
    by exact_mod_cast Nat.choose_pos (succ_le_flagRepExRecSize L hd j₀ N r w)
  have hform := mul_pow_sum_eq_thresholdRate hc ht p 1
  simp only [range_one, sum_singleton, pow_zero, pow_one] at hform
  rw [show ((flagRepExRecSize S L t N r w).choose (t + 1) : ℝ) * p ^ (t + 1) =
    p * (((flagRepExRecSize S L t N r w).choose (t + 1) : ℝ) * p ^ t) by ring, hform] at h
  simpa [LocatedProtocol.logCircuit] using h

/-- Circuits of waits have a deterministic ideal outcome for the protocol with repeated flag error
correction (the hypothesis of the level reduction is satisfiable). -/
theorem flagRepProtocol_isDeterministic_waits (n : ℕ) :
    ((flagRepProtocol L hd j₀ circ r δ N hFT).toLocated hd
      (flagRepLocations L hd j₀ circ r δ N hFT)).IsDeterministic
      (fun _ : Fin n => (none : FTProtocol.GateLabel lam)) :=
  LocatedProtocol.isDeterministic_of_act_eq_id _ _ (fun _ => rfl) fun τ hτ =>
    (isStateHat_zeroLogHat L).le_dual (zbar_mem_zeroLogHat L j₀) τ hτ

end FlagRepProtocol

/-! ### Weight-four flagged circuits -/

section WeightFour

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The frame hypotheses of the protocol with repeated flag error correction for weight-four
flagged circuits: the flag `t`-FTEC condition gives the fault tolerance of the EC gadget with the
canonical decoder and the distance `2 t + 1`. -/
theorem flagRep4_hyps (circ : ℕ → LocationFlagCircuit ι 4) (r t : ℕ) {S : StabCode ι}
    (hSV : S.hat = circSpan circ r)
    (hdist : ∀ P E E', (∀ j ∈ P, j < r) → InFlagErr (fun j v => (circ j).flagErr v) P t E →
      InFlagErr (fun j v => (circ j).flagErr v) P t E' →
      syn (fun j : Fin r => (circ j).pauli) E = syn (fun j : Fin r => (circ j).pauli) E' →
      E + E' ∈ circSpan circ r) {N : ℕ} (hN : (t + 1) * (t + 1) ≤ N) :
    S.DistGE (2 * t + 1) ∧ (flagRepEC (fun j => (circ j).gadget) r
      (flagRepDec (fun j v => (circ j).flagErr v) (fun j => (circ j).pauli) r t
        (lookup (fun j : Fin r => (circ j).pauli) ∅)) t N).IsFTEC S.hat t := by
  have hmem : ∀ k : Fin r, (circ k).pauli ∈ S.hat := fun k => hSV ▸ Submodule.subset_span ⟨k, rfl⟩
  have hcomm : ∀ i j : Fin r, Symp.form (circ i).pauli (circ j).pauli = 0 := fun i j =>
    Symp.mem_dual'.1 (S.hat_le_dual (hmem i)) _ (hmem j)
  refine ⟨FlagHilbert.distGE_of_weight_le (M := fun j : Fin r => (circ j).pauli) hmem
    fun g g' hg hg' hs => hSV ▸ hdist [] g g' (by simp) (InFlagErr.small hg)
      (InFlagErr.small hg') hs, ?_⟩
  have h := flagRepCircuits4_isFTEC circ r t hcomm hN hdist
  rw [← hSV] at h
  exact h

end WeightFour

end PauliFrame
