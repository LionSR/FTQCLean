/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.Steane.CertEnc

/-!
# Outputs of the gate fragments of the Steane code

At a record with trivial syndromes the tracked frame of a gate fragment at frame `0` is `0`
(`Steane.gateTrack_zero_of_mem_recR`), so the output of a gate fragment that neither prepares
nor measures is its input followed by the logical gate. The output is described by the tableau
run of the logical gate on the reference qubits (`Reflect.fixes_runM_ref`); the factorizations
themselves are in `FTQCLean.FT.Tower.Steane.CertFactor`.

Source: Gottesman, *Surviving as a Quantum Computer in a Classical World*, Section 13.1
(transversal gates of the Steane code); Aliferis–Gottesman–Preskill, quant-ph/0504218, §3.

## Main statements

* `FTQCLean.Tower.Steane.gateTrack_zero_of_mem_recR`,
  `FTQCLean.Tower.Steane.ecTrack_zero_of_mem_recEC`: trivial syndromes give the tracked frame `0`.
* `FTQCLean.Tower.Steane.fixes_gateTm`: the description of the output of a gate fragment.
-/

open Finset Matrix FTQCLean.Semantics

namespace FTQCLean.Tower.Steane

open Reflect Noiseless _root_.FTQCLean.Tower.Tableau

/-! ### Trivial syndromes -/

theorem gateTrack_zero_of_mem_recR (k : Kind) {t : (gateFrag k).Loc → F2} (ht : t ∈ recR k) :
    gateTrack k 0 t = 0 := by
  have h1 : (gateRule k).syn t = 0 := ht.1
  rw [gateTrack_eq, extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero,
    restrictInl_zero, zero_add, add_zero, SynRule.eval, show (gateRule k).lin t = 0 from rfl,
    zero_add, h1, (gateRule k).corr_zero]

set_option maxRecDepth 4000 in
theorem ecTrack_zero_of_mem_recEC {t : ecFrag.Loc → F2} (ht : t ∈ recEC) : ecTrack 0 t = 0 := by
  have h1 : ecRule.syn t = 0 := ht
  have h2 : ecRule.eval t = 0 := by
    unfold SynRule.eval
    rw [show ecRule.lin t = 0 from rfl, zero_add, h1, ecRule.corr_zero]
  rw [ecTrack_eq, extendInl_zero, Frag.outFrame_zero_zero, Frag.flipIn_zero_zero,
    restrictInl_zero, zero_add, add_zero, h2]

theorem readout_of_mem_recR (k : Kind) (hk : k.IsMeas) {t : (gateFrag k).Loc → F2}
    (ht : t ∈ recR k) : readout k 0 t = sgnBit (rowPos 0 3) (posRec (gateFrag k) t) := by
  have h1 : (measRule k).syn t = 0 := ht.2 hk
  rw [← measRule_eval k hk, SynRule.eval, h1, (measRule k).corr_zero, add_zero,
    ← clsVec_strG]
  rfl

theorem posRec_gateFrag_eq_zero (k : Kind) (t : (gateFrag k).Loc → F2) (m : ℕ) (hm : 1000 ≤ m) :
    posRec (gateFrag k) t m = 0 := by
  refine (posRec_frag (numG k) (gateOps k) (valid_gateOps k) t m).trans (dite_eq_right ?_)
  rw [length_gateOps]
  split_ifs <;> omega

set_option maxRecDepth 4000 in
theorem posRec_ecFrag_eq_zero (t : ecFrag.Loc → F2) (m : ℕ) (hm : 1000 ≤ m) :
    posRec ecFrag t m = 0 := by
  refine (posRec_frag numE ecOps valid_ecOps t m).trans (dite_eq_right ?_)
  rw [length_ecOps]
  omega

/-! ### The logical gate on the reference qubits -/

/-- The numbering of the reference qubits of the gate fragment of a kind. -/
def NR (k : Kind) : Num (Fin k.arity) := (Num.fin k.arity k.arity_pos).shift (7 * k.arity + 14)

/-- The logical operation of a kind on the reference qubits, as a raw instruction. -/
def refOp (k : Kind) : RawOp := ⟨k, 7 * k.arity + 14, 7 * k.arity + 14 + (k.arity - 1)⟩

theorem valid_refOp (k : Kind) : ∀ o ∈ [refOp k], (NR k).Valid o := by
  have : (NR k).Valid (refOp k) := by cases k <;> decide
  simpa using this

theorem toOp_refOp (k : Kind) :
    (NR k).toOp (refOp k) ((valid_refOp k) _ List.mem_cons_self) = ⟨k, .refl _⟩ := by
  cases k <;>
  · simp only [Num.toOp, refOp, Op.mk.injEq, heq_eq_eq, true_and]
    ext j
    simp only [Function.Embedding.refl_apply]
    rcases j with ⟨j, hj⟩
    simp only [Kind.arity] at hj
    interval_cases j <;> rfl

/-- The description of the output of the gate fragment of a kind, as masks: the logical gate run
on the reference qubits. -/
def gateTm (k : Kind) : List MP := (runM (gpos k) [refOp k] 1000 (S0m k)).map (stripM 1000)

/-- The input with frame `0` of the gate fragment of a kind. -/
noncomputable def gIn0 (k : Kind) :
    Matrix (Fin k.arity × steane.B ⊕ steane.GAnc → F2) (Fin k.arity → F2) ℂ :=
  encLoc (steane.gateBlk k) Sum.inr (fun _ => steaneEnc 0)

theorem fixes_gateTm (k : Kind) (hk : ¬k.IsPrep) (t : (gateFrag k).Loc → F2) :
    ∀ g ∈ (gateTm k).map (decP (NG k)),
      g.Fixes (posRec (gateFrag k) t)
        (Tableau.vec (gIn0 k * (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0)) := by
  have h := fixes_runM_ref (NR k) (NG k) (enum_NG k) (fun _ => rfl) [refOp k] (valid_refOp k)
    1000 (posRec (gateFrag k) t) (posRec_gateFrag_eq_zero k t) (S0m k) (gIn0 k)
    (fun e he => fixes_S0m k hk e he _)
  simp only [Num.toOps, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
    toOp_refOp] at h
  exact h

/-! ### The base configuration -/

theorem vec_encLoc_mul_zero (a : ℕ) (M : Matrix (Fin a → F2) (Fin a → F2) ℂ) :
    Tableau.vec (encLoc (fun j (b : Fin 7) => (.inl (j, b) : Fin a × Fin 7 ⊕ Fin 14)) Sum.inr
      (fun _ => steaneV) * M) 0 = c8 ^ a * M 0 0 := by
  simp only [Tableau.vec, mul_apply, encLoc, Pi.zero_apply, implies_true, ↓reduceIte, one_mul]
  rw [Finset.sum_eq_single 0]
  · simp [steaneV, Finset.prod_const, ← Pi.zero_def]
  · intro x _ hx
    obtain ⟨p, hp⟩ : ∃ p, x p ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (funext h)
    rw [Finset.prod_eq_zero (Finset.mem_univ p), zero_mul]
    simp only [steaneV]
    rw [ite_eq_right]
    intro h
    apply hp
    rcases F2.eq_zero_or_eq_one (x p) with h0 | h1
    · exact h0
    · rw [h1] at h
      exact absurd h (by decide)
  · simp

theorem locMat_zero_zero_ne_zero (k : Kind) (hk : ¬k.IsMeas) :
    (⟨k, .refl _⟩ : Op (Fin k.arity)).locMat 0 0 0 ≠ 0 := by
  cases k <;> try exact absurd trivial hk
  all_goals simp only [Op.locMat, instrMat, Op.instr, ↓reduceIte, CliffordGate.toMatrix]
  · simp
  · rw [Clifford.hadamard, Qubit.onSite_apply]
    simp [Qubit.hadamard]
  · simp
  · rw [Clifford.hadamard, Qubit.onSite_apply]
    simp [Qubit.hadamard]
  · rw [Clifford.phaseGate, Clifford.rot, Qubit.onSite_apply]
    simp [Qubit.rot, Complex.exp_ne_zero]
  · simp [Clifford.cnot]

end FTQCLean.Tower.Steane
