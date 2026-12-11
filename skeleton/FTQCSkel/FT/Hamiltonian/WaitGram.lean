/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.CoherentCliffordLiftLines
import FTQCSkel.FT.Hamiltonian.WaitStab
import FTQCSkel.FT.Hamiltonian.WaitTower

/-!
# Lemma 15.7 for the tower with its waiting steps

Lemma 15.7 in Gram form: for any two fault runs of the level-`L` circuit of the tower
`QHam.towerW` on fault paths whose level-`0` fault path is empty, the Gram form on an outcome is
proportional to the ideal Born probability of the outcome in `C`. The proof follows that of the
library for the tower without waits:

* a statement for any circuit with a decoder (`QHam.gram_of_stab_of_support`): if every period of
  the ideal record distribution is the decoded record shift of a spacetime stabilizer avoiding
  any two good fault paths, and good fault runs are supported on records whose decoding is
  possible in `C`, then the decoded Gram form of two good fault runs is proportional to the ideal
  record distribution;
* the spacetime stabilizers at every level (`QHam.exists_stab_towerW`), from the lifting step of
  the Steane gadgets and `QHam.stab_wfill`;
* the support (`QHam.recDist_pos_of_runC_towerW`), from Lemma 14.5, Theorem 14.6 and
  `QHam.recDist_wfill`.

## Main definitions

* `QHam.decW`: the decoder of the records of the level `k`.

## Main statements

* `QHam.gram_of_stab_of_support`, `QHam.exists_stab_towerW`,
  `QHam.push_recDist_of_cbadW_eq_empty`, `QHam.recDist_pos_of_runC_towerW`.
* `QHam.gramDecodes_towerW`: Lemma 15.7 in Gram form at every level of the tower.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 2026),
Lemma 15.7 (p. 312), with Lemma 14.5 and Theorem 14.6.
-/

open Matrix Finset

namespace QHam

open QCoh CSSTower HTower STower

variable {Out : Type}

-- SKEL unit=g15.wait_gram size=M route=exists_eq_mul_of_period; gramQ_symm with Stab.act_runC
/-- **Lemma 15.7 in Gram form from spacetime stabilizers and supports**, for a circuit `D` with a
decoder `dec` of its records to the records of `C`. If, for any two good fault paths and every
period `t` of the ideal record distribution of `C`, a spacetime stabilizer of `D` avoiding both
paths shifts the decoded records by `t`, and every fault run on a good fault path is supported on
registers whose decoded record is possible in `C`, then the decoded Gram form of two fault runs
on good fault paths is proportional to the ideal record distribution of `C`. -/
theorem gram_of_stab_of_support {Out' : Type} (C : STower.Circuit Out) (D : STower.Circuit Out')
    (good : Finset D.L → Prop) (dec : (D.L → Bool) → C.L → Bool)
    (hstab : ∀ Φ Φ', good Φ → good Φ' → ∀ t, IsPeriod (C.recDist 0) t →
      ∃ V, Stab D (Φ ∪ Φ') V ∧ ∀ r, dec (r + regRec D.prog V.flip) = dec r + t)
    (hsupp : ∀ Φ, good Φ → ∀ M ∈ Frames D Φ, ∀ p : Cfg D.L D.Q, runC D.prog M p ≠ 0 →
      0 < C.recDist 0 (dec (regRec D.prog p.1)))
    {Φ Φ' : Finset D.L} (hΦ : good Φ) (hΦ' : good Φ')
    {M M' : D.L → Bool → Matrix (D.Q → F2) (D.Q → F2) ℂ} (hM : M ∈ Frames D Φ)
    (hM' : M' ∈ Frames D Φ') :
    ∃ c : ℂ, ∀ r : C.L → Bool,
      gramQ (fun p : Cfg D.L D.Q => dec (regRec D.prog p.1)) (runC D.prog M)
        (runC D.prog M') r = c * C.recDist 0 r := by
  sorry

/-- **The decoder of the records of the level `k`** of the tower with its waiting steps to
records of `C`: at every level the decoder `STower.decRecS` of the simulation, on the cells of
its locations. -/
noncomputable def decW (C : STower.Circuit Out) (τ : C.L → ℕ) :
    (k : ℕ) → ((towerW C τ k).L → Bool) → C.L → Bool
  | 0 => fun r => r
  | k + 1 => fun r => decW C τ k (decRecS (towerW C τ k).fixC.prog (towerW C τ k).fixC.had
      (towerW C τ k).fixC.ph (towerW C τ k).fixC.basis false fun s => r (Sum.inl s))

/-- The readout of the level-`k` circuit is the readout of `C` after the decoder. -/
theorem readout_towerW (C : STower.Circuit Out) (τ : C.L → ℕ) :
    ∀ (k : ℕ) (r : (towerW C τ k).L → Bool),
      (towerW C τ k).readout r = C.readout (decW C τ k r)
  | 0, _ => rfl
  | k + 1, _ => readout_towerW C τ k _

-- SKEL unit=g15.wait_gram size=M route=baseStab; liftStab_of_liftSymp then stab_wfill, regRec_wfill
/-- **The spacetime stabilizers of the tower with its waiting steps**: every period of the ideal
record distribution of `C` is the decoded record shift of a spacetime stabilizer of the level-`L`
circuit avoiding any two fault paths with empty level-`0` fault paths. -/
theorem exists_stab_towerW (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) :
    ∀ (L : ℕ) (Φ Φ' : Finset (towerW C τ L).L), cbadW C τ L Φ = ∅ → cbadW C τ L Φ' = ∅ →
      ∀ t, IsPeriod (C.recDist 0) t → ∃ V, Stab (towerW C τ L) (Φ ∪ Φ') V ∧
        ∀ r, decW C τ L (r + regRec (towerW C τ L).prog V.flip) = decW C τ L r + t := by
  sorry

-- SKEL unit=g15.wait_gram size=M route=recDist_wfill then bornLaw_sft, as push_recDist_of_cbadS
/-- **Lemma 14.5 and Theorem 14.6 at the level of the records, iterated, with the waits**: Pauli
faults confined to a fault path of the level `m` whose level-`0` fault path is empty give, after
the decoder, the ideal record distribution of `C`. -/
theorem push_recDist_of_cbadW_eq_empty (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) :
    ∀ (m : ℕ) (Φ : Finset (towerW C τ m).L) (F : (towerW C τ m).L → Fault),
      (∀ l, l ∉ Φ → F l = 0) → cbadW C τ m Φ = ∅ → ∀ r : C.L → Bool,
        ∑ ρ, (if decW C τ m ρ = r then (towerW C τ m).recDist F ρ else 0) = C.recDist 0 r := by
  sorry

-- SKEL unit=g15.wait_gram size=S route=exists_recDist_pos_of_runC_ne_zero and the push of records
/-- **Lemma 14.5 for fault runs with the waits**: a fault run of the level-`L` circuit on a fault
path with empty level-`0` fault path has no component on the registers whose decoded record has
probability zero in the ideal circuit `C`. -/
theorem recDist_pos_of_runC_towerW (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (L : ℕ)
    {Φ : Finset (towerW C τ L).L} (hΦ : cbadW C τ L Φ = ∅)
    {M : (towerW C τ L).L → Bool → Matrix ((towerW C τ L).Q → F2) ((towerW C τ L).Q → F2) ℂ}
    (hM : M ∈ Frames (towerW C τ L) Φ) (p : Cfg (towerW C τ L).L (towerW C τ L).Q)
    (hp : runC (towerW C τ L).prog M p ≠ 0) :
    0 < C.recDist 0 (decW C τ L (regRec (towerW C τ L).prog p.1)) := by
  sorry

-- SKEL unit=g15.wait_gram size=S route=gram_of_stab_of_support, then gramQ_comp with readout_towerW
/-- **Lemma 15.7 in Gram form for the tower with its waiting steps**: for any two fault runs of
the level-`L` circuit on fault paths with empty level-`0` fault paths, the Gram form on the
outcome `o` is proportional to the ideal Born probability of `o` in `C`. -/
theorem gramDecodes_towerW [DecidableEq Out] (C : STower.Circuit Out) (τ : C.L → ℕ)
    (hC : PrepFirstH C.gates ∅ C.prog) (hτ : IsSched C.prog τ) (L : ℕ)
    {Φ Φ' : Finset (towerW C τ L).L} (hΦ : cbadW C τ L Φ = ∅) (hΦ' : cbadW C τ L Φ' = ∅)
    {M M' : (towerW C τ L).L → Bool →
      Matrix ((towerW C τ L).Q → F2) ((towerW C τ L).Q → F2) ℂ}
    (hM : M ∈ Frames (towerW C τ L) Φ) (hM' : M' ∈ Frames (towerW C τ L) Φ') :
    ∃ c : ℂ, ∀ o, gramQ (readQ (towerW C τ L)) (runC (towerW C τ L).prog M)
      (runC (towerW C τ L).prog M') o = c * C.bornLaw 0 o := by
  sorry

end QHam
