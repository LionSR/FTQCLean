/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.Postselection.PostSelectWiring
import FTQCLean.FT.Threshold.Postselection.PostSelectExRec

/-!
# One level of a simulation with post-selected ancillas, for a whole circuit

A circuit `C` on a wiring `W` (`DagExRec.Wiring`) is given by the value that each location puts on
its output links and the record that it produces, as functions of the values on its input links,
and by a readout of the records (`PSDag.Circuit`). Classical links carry the records that later
locations depend on, so the circuit may be adaptive. Its noisy version (`PSDag.Circuit.toNoisy`)
lets a faulty location put any values on its output links and produce any record.

Its fault-tolerant simulation with `N` attempts per verified ancilla (Aliferis, Gottesman and
Preskill, arXiv:quant-ph/0504218, §§5 and 8.3) has the sites `PSWiring.SN Lk se sg N`. It is
given by its decoded semantics (`PSDag.PSFT`), as a function of the faults `ψ` of the circuit with
one attempt per ancilla: acceptance of the ancillas, the decoded value of every link after its
EC gadget (`decA`) and before it (`decB`), and the decoded record of every location (`decR`).
Its one assumption (`PSDag.PSFT.correct`) is the correctness of the exRecs (Theorem 14.1): if
every ancilla of the exRec of `j`, truncated by `cut`, is accepted, and its faults contain no
malignant set of the full exRec, then the decoded outputs are the ideal ones of the decoded
inputs. With `N` attempts the faults `φ` decide the attempts used (`PSWiring.Acc.used`), and the
outcome is the readout of the decoded records for the faults `ψ` of the attempts used
(`PSDag.PSFT.ftNoisy`).

## Main statements

* `PSDag.PSFT.levelReduction`: **Lemma 14.5 and Procedure 14.1 for the whole circuit**, with the
  criterion `PSWiring.psBad` (a truncated exRec is bad when its faults contain a lift of a
  malignant set of the full exRec, AGP §5): a level reduction from the simulation to `C`.
* `PSDag.PSFT.levelReduces_attempts`: **one level of Theorem 14.6 with post-selection**: noise of
  rate `q` on the simulation is simulated by noise of rate
  `P / (1 - C q)^K + K (C q)^N` on `C`, where `P` bounds the enumerators of the malignant sets,
  attempts have at most `C` locations and exRecs at most `K` ancillas (eq. (14.33)).

The simulation is given through its decoded semantics and the correctness of its exRecs, not built
from gadgets, and the statement is one level of the concatenation. At level two the exRec of a
location of a level-one EC gadget contains the EC of the ancilla selected by level-one records, so
its exRec depends on the faults, which this wiring does not express. The tower built from gadgets,
with every exRec type of the AGP protocol at every level, is `AGP.Compile.towerSel`, and
`AGP.Compile.threshold_ge` bounds its threshold.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Theorem 14.1, Lemma 14.5, Procedure 14.1, Theorem 14.6, Section 14.5.2
(eq. (14.33)); P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §5 and §8.3.
-/

open Finset

namespace PSDag

open DagExRec PSWiring PostSelect

variable {Loc Lk : Type} (W : Wiring Loc Lk)

/-- **A circuit on the wiring `W`**: every location `j` puts the values `act j x k` on its output
links `k` and produces the record `res j x`, both reading only the values `x` on its input links;
the outcome is a readout of the records. `ideal` is the assignment of values without faults. -/
structure Circuit (V R Out : Type) where
  /-- The value that the location `j` puts on the link `k`. -/
  act : Loc → (Lk → V) → Lk → V
  /-- A location reads only its input links. -/
  act_congr : ∀ j x x', (∀ k, W.cons k = j → x k = x' k) → ∀ k, act j x k = act j x' k
  /-- The record of the location `j`. -/
  res : Loc → (Lk → V) → R
  /-- The record reads only the input links. -/
  res_congr : ∀ j x x', (∀ k, W.cons k = j → x k = x' k) → res j x = res j x'
  /-- The outcome of the circuit, from the records. -/
  readout : (Loc → R) → Out
  /-- The values on the links without faults. -/
  ideal : Lk → V
  /-- Without faults every link carries the value its producer puts on it. -/
  ideal_spec : ∀ k, ideal k = act (W.prod k) ideal k

namespace Circuit

variable {W} {V R Out : Type} (C : Circuit W V R Out)

/-- Without faults the values on the links are the ideal ones: they are determined in the order
of the time steps. -/
theorem eq_ideal {x : Lk → V} (hx : ∀ k, x k = C.act (W.prod k) x k) : x = C.ideal := by
  suffices h : ∀ n k, W.rk (W.prod k) = n → x k = C.ideal k from funext fun k => h _ k rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro k hk
    rw [hx k, C.ideal_spec k]
    refine C.act_congr _ _ _ (fun k' hk' => ih _ ?_ k' rfl) k
    rw [← hk, ← hk']
    exact W.rk_lt k'

/-- The realizations of `C` with faults at `B`: values on the links and records that are the
ones of the circuit at the locations outside `B`. -/
def Real (B : Finset Loc) : Type :=
  {p : (Lk → V) × (Loc → R) //
    (∀ k, W.prod k ∉ B → p.1 k = C.act (W.prod k) p.1 k) ∧ ∀ j ∉ B, p.2 j = C.res j p.1}

variable [Fintype Out] [DecidableEq Out]

/-- **The noisy circuit `C`**: a faulty location puts any values on its output links and produces
any record; the outcome is the readout of the records. -/
def toNoisy : NoisyCircuit Loc Out where
  Real := C.Real
  out r := pointDistOn (C.readout r.val.2)
  ideal := pointDistOn (C.readout fun j => C.res j C.ideal)
  isProbDist_out _ := isProbDist_pointDistOn _
  isProbDist_ideal := isProbDist_pointDistOn _
  out_empty r := by
    have h1 : r.val.1 = C.ideal := C.eq_ideal fun k => r.property.1 k (notMem_empty _)
    have h2 : r.val.2 = fun j => C.res j C.ideal :=
      funext fun j => by rw [r.property.2 j (notMem_empty _), h1]
    rw [h2]

end Circuit

/-! ### The simulation with post-selected ancillas -/

variable {Le αe : Type} {Lg αg : Loc → Type} (se : Le → Option αe)
  (sg : ∀ j, Lg j → Option (αg j)) [DecidableEq Loc] {V R Out : Type}

/-- **The fault-tolerant simulation of `C` with verified ancillas**, by its decoded semantics as a
function of the faults `ψ` of the circuit with one attempt per ancilla, and the correctness of
its exRecs (Theorem 14.1) with respect to the malignant sets `mal j` of the full exRecs. -/
structure PSFT (C : Circuit W V R Out) (F : Type) [Zero F] where
  /-- Acceptance of the ancillas. -/
  toAcc : Acc se sg F
  /-- The decoded value of a link after its EC gadget. -/
  decA : (Site Lk Le Lg → F) → Lk → V
  /-- The decoded value of a link before its EC gadget. -/
  decB : (Site Lk Le Lg → F) → Lk → V
  /-- The decoded record of a location. -/
  decR : (Site Lk Le Lg → F) → Loc → R
  /-- The malignant sets of the full exRec of a location. -/
  mal : Loc → Finset (Finset (Site Lk Le Lg))
  /-- A malignant set is not empty. -/
  mal_ne : ∀ j, ∅ ∉ mal j
  /-- **Correctness of the exRecs**: if every ancilla of the exRec of `j`, truncated by `cut`, is
  accepted and its faults contain no malignant set, the decoded outputs (before the EC gadget
  where it is cut) and the decoded record of `j` are the ideal ones of the decoded inputs. -/
  correct : ∀ j cut ψ, (∀ x, instIn W j cut x = true → toAcc.acc x ψ) →
    (∀ M ∈ mal j, ¬ ∀ l ∈ M, ψ l ≠ 0 ∧ W.inExRec j cut l = true) →
    (∀ k, W.prod k = j → (if cut k then decB ψ k else decA ψ k) = C.act j (decA ψ) k) ∧
      decR ψ j = C.res j (decA ψ)

namespace PSFT

variable {W se sg} {C : Circuit W V R Out} {F : Type} [Zero F] (T : PSFT W se sg C F)

/-- Without faults the decoded values are the ideal ones. -/
theorem decA_zero : T.decA 0 = C.ideal := by
  refine C.eq_ideal fun k => ?_
  have h := (T.correct (W.prod k) (fun _ => false) 0 (fun x _ => T.toAcc.acc_zero x)
    fun M hM hall => ?_).1 k rfl
  · simpa using h
  · have hne : M ≠ ∅ := fun h => T.mal_ne _ (h ▸ hM)
    obtain ⟨l, hl⟩ := nonempty_of_ne_empty hne
    exact (hall l hl).1 rfl

/-- Without faults the decoded records are the ideal ones. -/
theorem decR_zero (j : Loc) : T.decR 0 j = C.res j C.ideal := by
  rw [← T.decA_zero]
  refine (T.correct j (fun _ => false) 0 (fun x _ => T.toAcc.acc_zero x) fun M hM hall => ?_).2
  have hne : M ≠ ∅ := fun h => T.mal_ne _ (h ▸ hM)
  obtain ⟨l, hl⟩ := nonempty_of_ne_empty hne
  exact (hall l hl).1 rfl

variable [Fintype Out] [DecidableEq Out] (N : ℕ) [NeZero N]

/-- **The simulation with `N` attempts per ancilla**: the faults `φ` decide the attempts used,
and the outcome is the readout of the decoded records for the faults of the attempts used. -/
noncomputable def ftNoisy : NoisyCircuit (SN Lk se sg N) Out where
  Real Φ := {φ : SN Lk se sg N → F // ∀ s ∉ Φ, φ s = 0}
  out φ := pointDistOn (C.readout (T.decR (Acc.pull φ.val (T.toAcc.used φ.val))))
  ideal := pointDistOn (C.readout fun j => C.res j C.ideal)
  isProbDist_out _ := isProbDist_pointDistOn _
  isProbDist_ideal := isProbDist_pointDistOn _
  out_empty φ := by
    have h0 : φ.val = 0 := funext fun s => φ.property s (notMem_empty _)
    have hp : Acc.pull φ.val (T.toAcc.used φ.val) = 0 := by
      funext s
      change φ.val _ = 0
      rw [h0]
      rfl
    simp only [hp, show T.decR 0 = fun j => C.res j C.ideal from funext T.decR_zero]

variable [Fintype Loc] [Fintype Lk] [Fintype Le] [∀ j, Fintype (Lg j)] [Fintype αe]
  [∀ j, Fintype (αg j)] [DecidableEq Lk] [DecidableEq Le] [∀ j, DecidableEq (Lg j)]
  [DecidableEq αe] [∀ j, DecidableEq (αg j)]

/-- **Lemma 14.5 and Procedure 14.1 for the whole circuit, with post-selected ancillas**: the
locations of `C` whose exRecs Procedure 14.1 marks bad under the criterion `PSWiring.psBad`, with
the witness families `PSWiring.liftFam`, form a level reduction from the simulation to `C`. The
values of `C` on a link are the decoded values after its EC gadget, or before it when its
consumer is bad. -/
noncomputable def levelReduction : LevelReduction (T.ftNoisy N) C.toNoisy where
  bad Φ := W.badBy (psBad se sg W T.mal) Φ
  malignant := liftFam se sg W T.mal
  sim {Φ} r := by
    set B := W.badBy (psBad se sg W T.mal) Φ
    set ψ := Acc.pull r.val (T.toAcc.used r.val)
    have hcorr : ∀ j ∉ B, _ := fun j hj =>
      have hg := good_of_not_psBad W T.toAcc (mal := T.mal) r.property
        (cut := W.cutBy (psBad se sg W T.mal) Φ j) fun h => hj (W.mem_badBy_iff.mpr h)
      T.correct j _ ψ hg.1 hg.2
    let x : Lk → V := fun k => if W.cons k ∈ B then T.decB ψ k else T.decA ψ k
    have hin : ∀ j ∉ B, ∀ k, W.cons k = j → x k = T.decA ψ k := fun j hj k hk => by
      simp only [x]
      rw [ite_eq_right (by rw [hk]; exact hj)]
    refine ⟨⟨(x, T.decR ψ), fun k hk => ?_, fun j hj => ?_⟩, rfl⟩
    · have hcut : W.cutBy (psBad se sg W T.mal) Φ (W.prod k) k = true ↔ W.cons k ∈ B := by
        rw [W.cutBy_eq_true_iff]
        simp [B]
      have e := (hcorr _ hk).1 k rfl
      rw [C.act_congr _ _ _ (hin _ hk)]
      refine Eq.trans ?_ e
      by_cases hc : W.cons k ∈ B
      · simp only [x]
        rw [ite_eq_left hc, ite_eq_left (hcut.mpr hc)]
      · simp only [x]
        rw [ite_eq_right hc, ite_eq_right (mt hcut.mp hc)]
    · change T.decR ψ j = C.res j x
      rw [(hcorr j hj).2]
      exact C.res_congr _ _ _ fun k hk => (hin j hj k hk).symm
  exists_disjoint_witness Φ := by
    obtain ⟨g, hg, hdisj⟩ := W.exists_disjoint_witnessBy (Bad := psBad se sg W T.mal)
      (fam := liftFam se sg W T.mal) (fun _ _ _ h => by unfold psBad at h; exact h) Φ
    exact ⟨g, fun L hL => ⟨(hg L hL).1, (hg L hL).2.trans (W.faultsIn_subset _ _ _)⟩, hdisj⟩

/-- **One level of Theorem 14.6 with post-selected ancillas** (eq. (14.33)): if the malignant sets
of every full exRec have enumerator at most `P` at `q`, every attempt has at most `C` locations,
every full exRec at most `K` ancillas, and `C q < 1`, then noise of rate `q` on the simulation
with `N` attempts is simulated by noise of rate `P / (1 - C q)^K + K (C q)^N` on `C`. -/
theorem levelReduces_attempts {I : Type*} [Fintype I] {q P : ℝ} (hq : 0 ≤ q) {Cn K : ℕ}
    (hC : ∀ p : Σ _ : Inst Lk αe αg, ℕ, #(att se sg N p) ≤ Cn) (hCq : (Cn : ℝ) * q < 1)
    (hK : ∀ j, #(instFull W j : Finset (Inst Lk αe αg)) ≤ K)
    (hP : ∀ j, ∑ M ∈ T.mal j, q ^ #M ≤ P) :
    LevelReduces I (T.ftNoisy N) C.toNoisy q
      (P / (1 - Cn * q) ^ K + K * ((Cn : ℝ) * q) ^ N) := by
  have hQ : 0 ≤ (Cn : ℝ) * q := mul_nonneg (Nat.cast_nonneg _) hq
  have hpos : 0 < 1 - (Cn : ℝ) * q := by linarith
  have hge1 : 1 ≤ 1 / (1 - (Cn : ℝ) * q) := by
    rw [le_div_iff₀ hpos]
    linarith
  refine (T.levelReduction N).levelReduces fun j => ?_
  refine (sum_liftFam_le se sg W T.mal j hq hC).trans (add_le_add ?_ ?_)
  · have hprod : ∏ _x ∈ (instFull W j : Finset (Inst Lk αe αg)),
        ∑ i ∈ range N, ((Cn : ℝ) * q) ^ i ≤ (1 / (1 - (Cn : ℝ) * q)) ^ K := by
      refine (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => pow_nonneg hQ _)
        fun _ _ => by
          simpa using geom_sum_Ico_le_of_lt_one (m := 0) (n := N) hQ hCq).trans ?_
      rw [prod_const, ← one_div]
      exact pow_le_pow_right₀ hge1 (hK j)
    calc (∑ M ∈ T.mal j, q ^ #M) * ∏ _x ∈ (instFull W j : Finset (Inst Lk αe αg)),
          ∑ i ∈ range N, ((Cn : ℝ) * q) ^ i
        ≤ (∑ M ∈ T.mal j, q ^ #M) * (1 / (1 - (Cn : ℝ) * q)) ^ K :=
          mul_le_mul_of_nonneg_left hprod (sum_nonneg fun _ _ => pow_nonneg hq _)
      _ ≤ P * (1 / (1 - (Cn : ℝ) * q)) ^ K :=
          mul_le_mul_of_nonneg_right (hP j) (pow_nonneg (by positivity) _)
      _ = P / (1 - Cn * q) ^ K := by rw [one_div_pow, ← div_eq_mul_one_div]
  · exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK j) (pow_nonneg hQ _)

end PSFT

end PSDag
