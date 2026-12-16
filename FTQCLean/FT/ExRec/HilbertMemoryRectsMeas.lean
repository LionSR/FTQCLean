/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ExRec.HilbertMemoryColumns

/-!
# The multi-level threshold with EC between the levels, from the measurement and preparation
rectangles

`FTQCLean.FT.ExRec.HilbertMemoryColumns` proves the correctness of the good rectangles
(`QSpec.RectsOKAt`) at every unitary location (`QK.IsUnitary`: Hadamard, `CNOT`, classically
controlled Pauli, memory-controlled one-qubit gate and `CNOT`). This file assembles: the
hypothesis `QSpec.RectsOK` of the multi-level threshold reduces to the measurement and
preparation locations, and it holds outright for circuits without them.

## Main results

* `rp_sCode` (**the logical input of a measurement or reset of a Steane block**, Section 12.3):
  an operator on a block whose good columns read the raw bits `w` (a `Z` measurement reporting
  `w i`, or a reset `|0⟩⟨w i|`), with at most one arbitrary column, acts on the inputs passing the
  `r`-filter (`r + #faulty ≤ 1`) only through their logical component `decodeBit w`
  (`Stab.embed_apply_eq_zero`: the decoded basis states of the Steane frame decode to their
  logical value for every syndrome).
* `QSpec.rectsOK_of_mp`: `RectsOK` from `RectsOKAt` at the measurements and preparations.
* `QSpec.rectsOK_of_isUnitary`, `QSpec.levelReduces_of_isUnitary` (**one level of Theorem 10.4
  with EC between the locations, unconditionally, for circuits of unitary locations**: noise
  of rate `q` on the compilation is simulated by noise of rate `C(1363, 2) q²`), and the
  instance `levelReduces_hcxX`.
* `toleratesRate_towerSpec_of_mp`, `statDist_le_towerSpec_of_mp`,
  `toleratesRate_feedTower_of_mp`: the multi-level threshold of the tower from the correctness of
  the good measurement and preparation rectangles at every level.

## What remains

`QSpec.RectsOKAt` at the preparation and measurement locations (at the levels `k ≥ 1` of the
tower they occur in every EC gadget, so the multi-level statement still needs them). Their
rectangles are: for `prep q`, the verified preparation (`QSpec.v_mem`) whose first seven locations
reset the data qubits; for `measZ q`, `measX q`, seven column measurements, the verified
preparation and `X̄^o` (`o` the Hamming decoding of the seven outcomes); then the kept EC gadget.
`QSpec.rect_of_gad` composes the gadget with the EC gadget; what is missing is, in the decoded
coordinates with the workspaces and environments:
1. the right projection of the reset or measurement columns: `Wd Mc Wd† Pin` equals itself times
   the logical projector `|o⟩⟨o|` of the block (`o` the decoded outcome, or the decoding of the
   bits found by the resets), from `rp_sCode` through the data slices (as `QSpec.dsl_cols`, with
   outcome-dependent column operators; for `measX` with the transversal `H` factored out);
2. the decoded output of the verified preparation: `Wd V Wd† = (|0⟩⟨0| ⊗ filt s_v) Wd V Wd†` on
   the block, from `QSpec.v_mem` (columns in `sxV1`) and `D (e_i |0̄⟩) ∈ |0⟩ ⊗ range (filt 1)`;
3. the column `X̄^o` (`QSpec.colGad_isGaMB` at the offset `99`, the memory invariant: the data
   slots, written by the measurements, untouched by the verified preparation), and a rank-one
   lemma: a block-local `Y = (|0⟩⟨0| ⊗ 1) Y (|o⟩⟨o| ⊗ 1)` is `|0⟩⟨o| ⊗ B`, giving the Kraus form
   `|o⟩⟨o| ⊗ A` (measurement) and `|0⟩⟨x| ⊗ A` (preparation, relabelled by `QSpec.rectsOKAt_of`).

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Section 12.3, Theorems 10.4, 14.1, 14.6, 14.7, eqs. (14.49), (14.50), (14.57).
-/

open Finset Matrix
open scoped Kronecker ComplexOrder Pointwise

namespace HilbertMB

namespace MemTower

open HilbertStrip MemEC BlockCode EnvSlice EnvCode PauliFrame.TInjection SteaneCh

/-! ### Measurements and resets on one Steane block in decoded coordinates -/

section Block

open Steane713 Hamming743 AdaptiveCM

/-- **The logical input of a measurement or a reset of a Steane block** (Gottesman, Section
12.3): an operator on the seven qubits of a block whose good columns read the raw bits `w`
(`W i z z' ≠ 0 → z' = w i`), with at most one other column, acts on the inputs passing the
`r`-filter, `r + #Fs ≤ 1`, only through their logical component `decodeBit w`. -/
theorem rp_sCode {W : Fin 7 → Matrix F2 F2 ℂ} {w : Fin 7 → F2} {Fs : Finset (Fin 7)} {r : ℕ}
    (hr : r + Fs.card ≤ 1) (hW : ∀ i ∉ Fs, ∀ z z', W i z z' ≠ 0 → z' = w i) :
    DepthOne.sCode.D * piKronecker W * DepthOne.sCode.Dᴴ *
        ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ DepthOne.sCode.filt r) =
      DepthOne.sCode.D * piKronecker W * DepthOne.sCode.Dᴴ *
        ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ DepthOne.sCode.filt r) *
        (projL (decodeBit w) ⊗ₖ (1 : Matrix (κS → F2) (κS → F2) ℂ)) := by
  set M := DepthOne.sCode.D * piKronecker W * DepthOne.sCode.Dᴴ *
    ((1 : Matrix (Fin 1 → F2) (Fin 1 → F2) ℂ) ⊗ₖ DepthOne.sCode.filt r) with hM
  have key : ∀ x s x' s', M (x, s) (x', s') ≠ 0 → x' 0 = decodeBit w := by
    intro x s x' s' hne
    rw [hM, Matrix.mul_apply, Fintype.sum_prod_type] at hne
    obtain ⟨x'', hx''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    obtain ⟨s'', hs''⟩ := Finset.exists_ne_zero_of_sum_ne_zero hx''.2
    have h1 := left_ne_zero_of_mul hs''.2
    have h2 := right_ne_zero_of_mul hs''.2
    rw [kroneckerMap_apply] at h2
    have hxx : x'' = x' := by
      by_contra h
      exact h2 (by rw [one_apply_ne h, zero_mul])
    subst hxx
    have hF := right_ne_zero_of_mul h2
    rw [Matrix.mul_apply] at h1
    obtain ⟨y', hy'⟩ := Finset.exists_ne_zero_of_sum_ne_zero h1
    have he := right_ne_zero_of_mul hy'.2
    rw [conjTranspose_apply, sCode_D_apply, star_star] at he
    rw [Matrix.mul_apply] at hy'
    obtain ⟨y, hy⟩ := Finset.exists_ne_zero_of_sum_ne_zero (left_ne_zero_of_mul hy'.2)
    have hWyy := right_ne_zero_of_mul hy.2
    rw [piKronecker_apply] at hWyy
    have hagree : ∀ i ∉ Fs, y' i = w i := fun i hi =>
      hW i hi _ _ (Finset.prod_ne_zero_iff.1 hWyy i (mem_univ i))
    have hdec : decodeBit y' = x'' 0 := by
      by_contra hc
      exact he (Stab.embed_apply_eq_zero DepthOne.sFrame_zbar DepthOne.sFrame_xbar
        DepthOne.sFrame_dec DepthOne.sZero s'' hc)
    by_cases hFs : Fs = ∅
    · subst hFs
      have : y' = w := funext fun i => hagree i (Finset.notMem_empty i)
      rw [← hdec, this]
    · have hr0 : r = 0 := by
        have := Finset.card_pos.2 (Finset.ne_empty_iff_nonempty.1 hFs)
        omega
      subst hr0
      rw [sCode_filt_zero_apply] at hF
      have hs0 : s'' = 0 := by
        by_contra hc
        exact hF (by rw [ite_eq_right_iff.2 fun h => absurd h.2 hc])
      subst hs0
      rw [embed_zero_apply] at he
      have hc : checkMatrix *ᵥ y' = 0 ∧ parity y' = x'' 0 := by
        by_contra hc
        rw [ite_eq_right hc, mul_zero] at he
        exact he rfl
      rw [← hc.2, decodeBit_of_agree (by omega) hc.1 fun i hi => (hagree i hi).symm]
  ext ⟨x, s⟩ ⟨x', s'⟩
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single x' (fun x'' _ hx'' => Finset.sum_eq_zero fun s'' _ => by
    simp [kroneckerMap_apply, projL_apply, Matrix.one_apply, hx'']) (by simp)]
  rw [Finset.sum_eq_single s' (fun s'' _ hs'' => by
    simp [kroneckerMap_apply, hs'']) (by simp)]
  rw [kroneckerMap_apply, one_apply_eq, mul_one, projL_apply]
  by_cases h : x' 0 = decodeBit w
  · simp [h]
  · rw [ite_eq_right_iff.2 fun h' => absurd h'.2 h, mul_zero]
    by_contra hne
    exact h (key x s x' s' hne)

end Block

/-! ### The good rectangles of the compiler: what is proved and what remains -/

/-- **The measurement and preparation locations** (raw preparations included), whose good
rectangles are not covered by `QSpec.rectsOKAt_of_unitary`. -/
def QK.IsMP {Q : Type} : QK Q → Prop
  | .prep _ => True
  | .measZ _ => True
  | .measX _ => True
  | .raw _ _ => True
  | _ => False

/-- The unitary locations: Hadamard, `CNOT`, classically controlled Pauli, memory-controlled
one-qubit gate and memory-controlled `CNOT`. -/
def QK.IsUnitary {Q : Type} : QK Q → Prop
  | .had _ => True
  | .cx _ _ => True
  | .pauli _ _ => True
  | .u1 _ _ => True
  | .ccx _ _ _ => True
  | _ => False

namespace QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} (A : QSpec Q n Out)

theorem rectsOKAt_of_isUnitary {j : Fin (n + 2)} (hk : (A.kind j).IsUnitary) :
    A.RectsOKAt j := by
  refine A.rectsOKAt_of_unitary j ?_
  revert hk
  cases A.kind j with
  | had q => exact fun _ => Or.inl ⟨q, rfl⟩
  | cx q q' => exact fun _ => Or.inr (Or.inl ⟨q, q', rfl⟩)
  | pauli q f => exact fun _ => Or.inr (Or.inr (Or.inl ⟨q, f, rfl⟩))
  | u1 q u => exact fun _ => Or.inr (Or.inr (Or.inr (Or.inl ⟨q, u, rfl⟩)))
  | ccx q q' c => exact fun _ => Or.inr (Or.inr (Or.inr (Or.inr ⟨q, q', c, rfl⟩)))
  | prep _ => exact fun h => h.elim
  | measZ _ => exact fun h => h.elim
  | measX _ => exact fun h => h.elim
  | raw _ _ => exact fun h => h.elim

/-- **`RectsOK` reduced to the measurement and preparation locations**: the good rectangles of
every unitary location (`QK.IsUnitary`) are correct
(`rectsOKAt_of_unitary`), so the correctness of all the good rectangles follows from that of the
good rectangles of the measurements and preparations. -/
theorem rectsOK_of_mp (h : ∀ j, (A.kind j).IsMP → A.RectsOKAt j) : A.RectsOK := by
  refine A.rectsOK_of_forall fun j => ?_
  have hc : (A.kind j).IsUnitary ∨ (A.kind j).IsMP := by
    cases A.kind j <;> simp [QK.IsUnitary, QK.IsMP]
  rcases hc with hc | hc
  · exact A.rectsOKAt_of_isUnitary hc
  · exact h j hc

/-- **The circuits of the family without measurements and preparations have correct good
rectangles** (unconditionally). -/
theorem rectsOK_of_isUnitary (h : ∀ j, (A.kind j).IsUnitary) : A.RectsOK :=
  A.rectsOK_of_forall fun j => A.rectsOKAt_of_isUnitary (h j)

/-- The circuits of unitary locations have no raw preparation. -/
theorem noRaw_of_isUnitary (h : ∀ j, (A.kind j).IsUnitary) : A.NoRaw := fun j => by
  have hj := h j
  revert hj
  cases A.kind j <;> simp [QK.IsUnitary, QK.isRaw]

/-- **One level of Theorem 10.4 with EC between the locations, unconditionally, for circuits of
unitary locations (`QK.IsUnitary`)** (Gottesman, Theorems 14.1, 14.6, eq. (14.49), `t = 1`):
under block-local CP faults seeing the selected gate (environments of any type), noise of rate
`q` on the Steane compilation `A.compile` (transversal gadgets, verified preparations and EC
gadgets on every link, noiseless classical memory) is simulated by noise of rate
`C(1363, 2) q²` on `A`. -/
theorem levelReduces_of_isUnitary [Nonempty Q] [Fintype Out] [DecidableEq Out]
    (h : ∀ j, (A.kind j).IsUnitary) (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (A.compile.circuit.noisyViewAny A.compile.blk)
      (A.circuit.noisyViewAny A.layout.blk) q ((1363).choose (1 + 1) * q ^ (1 + 1)) :=
  (A.cmLevelV (A.noRaw_of_isUnitary h) (A.rectsOK_of_isUnitary h)).levelReduces
    (fun j => A.card_exRec_le j _) I hq

end QSpec

variable {Q : Type} [Fintype Q] [DecidableEq Q] {n : ℕ} {Out : Type} [Fintype Out]
  [DecidableEq Out]

/-- **The multi-level threshold with EC between the levels, from the correctness of the good
measurement and preparation rectangles only** (`toleratesRate_towerSpec_of` with the
transversal rectangles discharged by `QSpec.rectsOKAt_of_unitary`), for a circuit without raw
preparations. -/
theorem toleratesRate_towerSpec_of_mp [Nonempty Q] (A : QSpec Q n Out) (hN : A.NoRaw)
    (hR : ∀ k j, ((towerSpec A k).2.kind j).IsMP → (towerSpec A k).2.RectsOKAt j) (I : Type)
    [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : p < thresholdRate ((1363).choose 2) 1) :
    ToleratesRate I (fun k => (towerSpec A k).2.circuit.noisyViewAny
      (towerSpec A k).2.layout.blk) p :=
  toleratesRate_towerSpec_of A hN (fun k => (towerSpec A k).2.rectsOK_of_mp (hR k)) I hp0 hp

/-- **The accuracy of the level `l` of the tower** (Theorem 14.7, eq. (14.57)) from the
correctness of the good measurement and preparation rectangles only, for a circuit without raw
preparations. -/
theorem statDist_le_towerSpec_of_mp [Nonempty Q] (A : QSpec Q n Out) (hN : A.NoRaw)
    (hR : ∀ k j, ((towerSpec A k).2.kind j).IsMP → (towerSpec A k).2.RectsOKAt j) {I : Type}
    [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ thresholdRate ((1363).choose 2) 1) (l : ℕ)
    (ν : AdvNoise ((towerSpec A l).2.circuit.noisyViewAny (towerSpec A l).2.layout.blk) I)
    (hν : ∀ L, ν.rate L ≤ p) :
    totalVariationDistance ν.out A.circuit.ideal ≤ (n + 2 : ℕ) * (thresholdRate ((1363).choose 2) 1
        *
      (p / thresholdRate ((1363).choose 2) 1) ^ ((1 + 1) ^ l)) :=
  statDist_le_towerSpec_of A hN (fun k => (towerSpec A k).2.rectsOK_of_mp (hR k)) hp0 hp l ν hν

/-- **The instance**: the tower of the measurement-controlled Pauli `feedQ` tolerates every rate
below `thresholdRate (C(1363, 2)) 1` if its good measurement and preparation rectangles are
correct at every level. -/
theorem toleratesRate_feedTower_of_mp
    (hR : ∀ k j, ((feedTower k).2.kind j).IsMP → (feedTower k).2.RectsOKAt j) (I : Type)
    [Fintype I] {p : ℝ} (hp0 : 0 ≤ p) (hp : p < thresholdRate ((1363).choose 2) 1) :
    ToleratesRate I (fun k => (feedTower k).2.circuit.noisyViewAny (feedTower k).2.layout.blk) p :=
  toleratesRate_towerSpec_of_mp feedQ feedQ_noRaw hR I hp0 hp

/-! ### A concrete unitary instance -/

/-- **A Hadamard, a `CNOT` and an `X`** on two encoded qubits starting in `|00⟩`, reading out
the final value of the qubit `1`. -/
noncomputable def hcxX : QSpec (Fin 2) 1 F2 where
  kind := ![.had 0, .cx 0 1, .pauli 1 fun _ => (1, 0)]
  valid j := by
    fin_cases j
    · exact QK.valid_had _
    · exact QK.valid_cx (by decide)
    · exact QK.valid_pauli _ _
  input := Pi.single 0 1
  input_norm := by simp [dotProduct, Pi.single_apply]
  read _ x := x 1

theorem hcxX_isUnitary : ∀ j, (hcxX.kind j).IsUnitary := by
  intro j
  fin_cases j <;> simp [hcxX, QK.IsUnitary]

/-- **One level of the threshold with EC for `hcxX`, unconditionally.** -/
theorem levelReduces_hcxX (I : Type*) [Fintype I] {q : ℝ} (hq : 0 ≤ q) :
    LevelReduces I (hcxX.compile.circuit.noisyViewAny hcxX.compile.blk)
      (hcxX.circuit.noisyViewAny hcxX.layout.blk) q ((1363).choose (1 + 1) * q ^ (1 + 1)) :=
  hcxX.levelReduces_of_isUnitary hcxX_isUnitary I hq

end MemTower

end HilbertMB
