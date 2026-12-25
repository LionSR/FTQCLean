/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotCircuit
import FTQCLean.FT.HGPSingleShotCircuit
import FTQCLean.FT.HGPSingleShotGatesCSS

/-!
# Gates between single-shot rounds under circuit noise

`FTQCLean.FT.SingleShotCircuit` derives the phenomenological noise of single-shot memory from the
syndrome-extraction circuit. This file does the same for the rounds with gates of
`FTQCLean.FT.SingleShotRounds`: before round `t` a linear gate `L t` acts on the data.

## The circuit

The data entering round `t` is `L t` of the data after round `t - 1`, and round `t` flips it by
its data flips (`dataG`). A fault of the gate is a data flip of the first time step of the next
round, so the locations of the extraction circuit already contain it. The decoder keeps a Pauli
frame (`frameG`) and moves it through the gate: in round `t` the frame is `L t` of the old frame,
the decoder reads the measured outcome corrected by that frame, and adds its correction.

## Results

* `measuredG_eq`: the measured outcome is the syndrome of the data after the round plus the
  outcome flips.
* `dataG_add_frameG`, `circFinalG_eq`: **the circuit is the phenomenological model with gates.**
  After `t ≤ T` rounds the data plus the frame is `physG` of the faults of the circuit. These
  faults do not depend on the gates, so `isLocalStochastic_circuitFaults` gives their law.
* `prob_circuitG_logicalError_eq`: the probability of a logical error of the circuit is that of
  `LogicalErrorG` under that law.
* `HGPSSF.hgp_circuit_blocks_gates_threshold`: the same for one code `H` with the expansion key
  at width `W`; the existential below instantiates it on Gallager codes.
* `HGPSSF.exists_hgp_circuit_blocks_gates_threshold`: blocks of `hgp H H` with block-linear gates
  and circuit noise below `p_circ(r, a, d, S) = p_th(r, a, d) ^ (r + 1) / extK (2r) S`.

Sources:
* O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
  quantum expander codes*, `arXiv:1808.03821`, Section 2;
* D. Gottesman, *Fault-tolerant quantum computation with constant overhead*, `arXiv:1310.2984v3`,
  Section 4.
-/

open Finset Matrix Relation SingleShot SingleShotPerc ConstantOverheadCircuit

namespace SingleShotCirc

variable {κ Q : Type*} [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q] {S T : ℕ}
  (HX : Matrix κ Q F2) (τ : κ → Q → Fin S) (L : ℕ → (Q → F2) → Q → F2)

/-- **The data with gates**: the data entering round `t` is `L t` of the data after round
`t - 1`, and round `t` flips it by its data flips. -/
def dataG (x : ExtLoc Q κ S T → F2) : ℕ → Q → F2
  | 0 => 0
  | t + 1 => if h : t < T then L t (dataG x t) + fun q => roundFlip x q ⟨t, h⟩ else dataG x t

omit [Fintype κ] [Fintype Q] [DecidableEq κ] [DecidableEq Q] in
theorem dataG_succ (x : ExtLoc Q κ S T → F2) (t : Fin T) :
    dataG L x (t.val + 1) = L t (dataG L x t) + fun q => roundFlip x q t := by
  simp [dataG, t.isLt]

/-- The measured outcome of check `j` in round `t` of the circuit with gates. -/
def measuredG (x : ExtLoc Q κ S T → F2) (t : Fin T) (j : κ) : F2 :=
  (∑ q, HX j q * (L t (dataG L x t) q + ∑ k with k.val ≤ (τ j q).val, x (.inl (q, k, t)))) +
    x (.inr (.inl (j, t)))

omit [Fintype κ] [DecidableEq κ] [DecidableEq Q] in
theorem measuredG_eq (x : ExtLoc Q κ S T → F2) (t : Fin T) (j : κ) :
    measuredG HX τ L x t j = (HX *ᵥ dataG L x (t.val + 1)) j + bitVec HX τ x (.inr (j, t)) := by
  simp only [measuredG, bitVec, mulVec, dotProduct]
  rw [← add_assoc, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun q _ => ?_
  rw [dataG_succ, Pi.add_apply, roundFlip_split x q t (τ j q), ← mul_add]
  congr 1
  rw [add_assoc, add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- **The Pauli frame with gates**: in round `t` the frame is moved through the gate `L t`, and
the decoder adds the correction it reads from the measured outcome corrected by that frame. -/
def frameG (decS : (κ → F2) → (κ → F2) × (Q → F2)) (x : ExtLoc Q κ S T → F2) : ℕ → Q → F2
  | 0 => 0
  | t + 1 => if h : t < T then
      L t (frameG decS x t) +
        (decS (measuredG HX τ L x ⟨t, h⟩ + HX *ᵥ L t (frameG decS x t))).2
    else frameG decS x t

/-- **The circuit with gates is the phenomenological model with gates.** After `t ≤ T` rounds
the data plus the frame is the residual `physG` of the rounds with gates on the faults of the
circuit. -/
theorem dataG_add_frameG (hadd : ∀ t u v, L t (u + v) = L t u + L t v)
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) (x : ExtLoc Q κ S T → F2) :
    ∀ t ≤ T, dataG L x t + frameG HX τ L decS x t = physG HX decS L t (faults HX τ x) := by
  intro t
  induction t with
  | zero =>
    intro _
    funext q
    simp [dataG, frameG, physG]
  | succ t ih =>
    intro ht
    have h : t < T := ht
    specialize ih h.le
    have hQ := errQ_slice_faults HX τ x h
    have hC := errC_slice_faults HX τ x h
    have hD : dataG L x (t + 1) = L t (dataG L x t) + fun q => roundFlip x q ⟨t, h⟩ :=
      dataG_succ L x ⟨t, h⟩
    have key1 : L t (physG HX decS L t (faults HX τ x)) + errQ (slice t (faults HX τ x)) =
        dataG L x (t + 1) + L t (frameG HX τ L decS x t) := by
      rw [← ih, hadd, hQ, hD]
      funext q
      simp only [Pi.add_apply]
      ring
    have key2 : HX *ᵥ (dataG L x (t + 1) + L t (frameG HX τ L decS x t)) +
        errC (slice t (faults HX τ x)) =
          measuredG HX τ L x ⟨t, h⟩ + HX *ᵥ L t (frameG HX τ L decS x t) := by
      rw [hC]
      funext j
      simp only [Pi.add_apply, mulVec_add]
      rw [measuredG_eq HX τ L x ⟨t, h⟩ j]
      ring
    change _ = L t (physG HX decS L t (faults HX τ x)) + errQ (slice t (faults HX τ x)) +
      (decS (HX *ᵥ (L t (physG HX decS L t (faults HX τ x)) + errQ (slice t (faults HX τ x))) +
        errC (slice t (faults HX τ x)))).2
    rw [key1, key2]
    simp only [frameG, h, ↓reduceDIte]
    rw [add_assoc]

/-- The total physical error of the circuit with gates: `T` noisy rounds, then a decoding of the
data from its perfect syndrome. -/
def circFinalG (decS : (κ → F2) → (κ → F2) × (Q → F2)) (x : ExtLoc Q κ S T → F2) : Q → F2 :=
  dataG L x T + frameG HX τ L decS x T +
    (decS (HX *ᵥ (dataG L x T + frameG HX τ L decS x T))).2

theorem circFinalG_eq (hadd : ∀ t u v, L t (u + v) = L t u + L t v)
    (decS : (κ → F2) → (κ → F2) × (Q → F2)) (x : ExtLoc Q κ S T → F2) :
    circFinalG HX τ L decS x = physFinalG HX decS L (faults HX τ x) := by
  unfold circFinalG physFinalG
  rw [dataG_add_frameG HX τ L hadd decS x T le_rfl]

/-- A **logical error of the circuit with gates**: its total physical error ends outside `Sb`. -/
def CircLogicalErrorG (Sb : Submodule F2 (Q → F2)) (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (x : ExtLoc Q κ S T → F2) : Prop :=
  circFinalG HX τ L decS x ∉ Sb

noncomputable instance (Sb : Submodule F2 (Q → F2)) (decS : (κ → F2) → (κ → F2) × (Q → F2)) :
    DecidablePred (CircLogicalErrorG (S := S) (T := T) HX τ L Sb decS) :=
  Classical.decPred _

/-- **The logical error of the circuit with gates** is the logical error of the rounds with gates
under the induced law of the faults. -/
theorem prob_circuitG_logicalError_eq (hadd : ∀ t u v, L t (u + v) = L t u + L t v)
    (Sb : Submodule F2 (Q → F2)) (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (w : Finset (ExtLoc Q κ S T) → ℝ) (ad : Finset (ExtLoc Q κ S T) → (ExtLoc Q κ S T → F2) → ℝ) :
    ∑ ω, ∑ x, (if CircLogicalErrorG HX τ L Sb decS (restrictTo ω x) then w ω * ad ω x else 0) =
      ∑ Φ with LogicalErrorG HX Sb decS L Φ,
        inducedWeight w ad (fun ω x => faults HX τ (restrictTo ω x)) Φ := by
  rw [sum_inducedWeight_filter]
  refine sum_congr rfl fun ω _ => sum_congr rfl fun x _ => if_congr ?_ rfl rfl
  unfold CircLogicalErrorG LogicalErrorG
  rw [circFinalG_eq HX τ L hadd]

end SingleShotCirc

namespace SingleShotBlocks

theorem card_row_bdiag_le {β κ Q : Type*} [Fintype β] [DecidableEq β] [Fintype Q]
    {HX : Matrix κ Q F2} {D : ℕ} (hrow : ∀ j, #(univ.filter (HX j · ≠ 0)) ≤ D) (a : β × κ) :
    #(univ.filter ((bdiag HX : Matrix (β × κ) (β × Q) F2) a · ≠ 0)) ≤ D := by
  refine le_trans (card_le_card_of_injOn Prod.snd (fun y hy => ?_) fun y hy y' hy' h => ?_)
    (hrow a.2)
  · rw [Finset.mem_coe, mem_filter] at hy ⊢
    refine ⟨mem_univ _, fun h0 => hy.2 ?_⟩
    simp only [bdiag]
    split_ifs <;> simp [h0]
  · rw [Finset.mem_coe, mem_filter] at hy hy'
    have e1 : a.1 = y.1 := by
      by_contra hne
      exact hy.2 (by simp [bdiag, hne])
    have e2 : a.1 = y'.1 := by
      by_contra hne
      exact hy'.2 (by simp [bdiag, hne])
    exact Prod.ext (e1.symm.trans e2) h

end SingleShotBlocks

namespace HGPSSF

/- Mathlib's `Real.lt` is an unfoldable pattern-matching definition and real powers unfold
through `npowRec`, so checking a strict inequality involving `q ^ 202` can make Lean unfold the
power `202` times. Keep `<` on `ℝ` opaque in this namespace. -/
attribute [local irreducible] Real.instLT

open SingleShotCirc SingleShotBlocks

/-- **The circuit-level threshold with gates**
`p_circ(r, a, d, S) = p_th(r, a, d) ^ (r + 1) / extK (2r) S`. -/
noncomputable def pcircGate (r a d S : ℕ) : ℝ := pthGate r a d ^ (r + 1) / extK (r + r) S

theorem pthGate_le_one {r a d : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) : pthGate r a d ≤ 1 := by
  have hq1 : gateQ r a d ≤ 1 := (min_le_left _ _).trans (thrQ₀_le_one hr)
  exact (min_le_right _ _).trans (pow_le_one₀ (gateQ_pos hr ha).le hq1)

theorem pcircGate_pos {r a d : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (S : ℕ) : 0 < pcircGate r a d S := by
  have := pthGate_pos (d := d) hr ha
  unfold pcircGate extK
  positivity

/-- Below the circuit-level threshold with gates the induced rate is below `p_th(r, a, d)`. -/
theorem extRate_le_pthGate {r a d S : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) {p : ℝ} (hp0 : 0 ≤ p)
    (hp : p ≤ pcircGate r a d S) :
    extRate (r + r) r S p ≤ pthGate r a d ∧ (extK (r + r) S : ℝ) * p ≤ 1 := by
  have hpth := pthGate_pos (d := d) hr ha
  have hK : (0 : ℝ) < extK (r + r) S := by unfold extK; positivity
  have hKp : (extK (r + r) S : ℝ) * p ≤ pthGate r a d ^ (r + 1) := by
    unfold pcircGate at hp
    rwa [le_div_iff₀ hK, mul_comm] at hp
  refine ⟨?_, hKp.trans (pow_le_one₀ hpth.le (pthGate_le_one hr ha))⟩
  unfold extRate
  calc ((extK (r + r) S : ℝ) * p) ^ ((1 : ℝ) / (r + 1))
      ≤ (pthGate r a d ^ (r + 1)) ^ ((1 : ℝ) / (r + 1)) :=
        Real.rpow_le_rpow (mul_nonneg hK.le hp0) hKp (by positivity)
    _ = pthGate r a d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpth.le]
        have : ((r + 1 : ℕ) : ℝ) * ((1 : ℝ) / (r + 1)) = 1 := by
          push_cast
          field_simp
        rw [this, Real.rpow_one]

-- The location space is a nested sum of products.
set_option synthInstance.maxSize 2048 in
/-- **Transversal gates on blocks of the hypergraph product of one code under circuit noise**
(Fawzi–Grospellier–Leverrier, Theorem 1 with Section 2, per code). Let `H` have column and row
weights at most `r`, let the small-set-flip decoder of `hgp H H` satisfy the expansion key at
width `W`, and let `hgp H H` have `Z`-distance at least `W`. Take blocks `β`, block-linear gates
`Ms s` with at most `a ≥ 1` nonzero entries per row and `d ≥ 1` per column, any schedule `τ` of
depth `S` of the extraction circuit of the blocks, any `t ≥ 1` with `(11 + 10 r) t ≤ W`, and
stopped decoder states `decS` of the blocks. Let the faulty locations be local stochastic with
rate `p ≤ p_circ(r, a, d, S)` and do anything (the kernel `ad`). Then the circuit with gates,
Pauli-frame single-shot decoding and a final perfect round has a logical error with probability
at most `(T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t`. -/
theorem hgp_circuit_blocks_gates_threshold {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {S t T : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (β : Type*) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d)
    (τ : β × (κ × ι) → β × Qb κ ι → Fin S)
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    {w : Finset (ExtLoc (β × Qb κ ι) (β × (κ × ι)) S T) → ℝ} {p : ℝ}
    (hw : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hp : p ≤ pcircGate r a d S)
    (ad : Finset (ExtLoc (β × Qb κ ι) (β × (κ × ι)) S T) →
      (ExtLoc (β × Qb κ ι) (β × (κ × ι)) S T → F2) → ℝ)
    (had0 : ∀ ω x, 0 ≤ ad ω x) (had1 : ∀ ω, ∑ x, ad ω x = 1) :
    ∑ ω, ∑ x, (if CircLogicalErrorG (bdiag (hgpHX H H)) τ (fun s => blin (Ms s))
          (bstab (stab H)) decS (restrictTo ω x)
        then w ω * ad ω x else 0) ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb κ ι) ⊕ (β × (κ × ι))) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  have hrow : ∀ j, hammingNorm ((bdiag (hgpHX H H) :
      Matrix (β × (κ × ι)) (β × Qb κ ι) F2).row j) ≤ r + r :=
    fun j => card_row_bdiag_le (card_row_hgpHX_le hcn hrn) j
  have hcol : ∀ q, hammingNorm ((bdiag (hgpHX H H) :
      Matrix (β × (κ × ι)) (β × Qb κ ι) F2).col q) ≤ r :=
    fun q => card_nbr_bdiag_le (card_nbr_hgpHX_le hcn hrn) q
  obtain ⟨hrate', hKp⟩ := extRate_le_pthGate (d := d) hr ha1 hp0 hp
  have hLS := isLocalStochastic_circuitFaults (bdiag (hgpHX H H)) τ hrow hcol hw had0 had1 hp0 hKp
  rw [prob_circuitG_logicalError_eq _ _ _ (fun s => blin_add (Ms s))]
  exact hgp_blocks_gates_threshold hr hkey hdist hcn hrn ht1 ht β Ms ha1 hd1 ha hd decS hdecS hLS
    fun _ => hrate'

-- The location space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **Transversal gates on blocks of hypergraph-product codes under circuit noise**
(a step toward Fawzi–Grospellier–Leverrier, Theorem 1 with Section 2). For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` has a hypergraph product with at least
`(n - c b)²` logical qubits and both distances greater than `A`, such that the following holds.
Take blocks `β`, block-linear gates whose matrices `Ms s` have at most `a ≥ 1` nonzero entries per
row and `d ≥ 1` per column, any schedule `τ` of depth `S` of the extraction circuit of the blocks,
any `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, and stopped decoder states `decS` of the blocks. Let the
faulty locations be local stochastic with rate `p ≤ p_circ(r, a, d, S)` and do anything (the
kernel `ad`). Then the circuit with gates, Pauli-frame single-shot decoding and a final perfect
round has a logical error with probability at most `(T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t`. -/
theorem exists_hgp_circuit_blocks_gates_threshold {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ (S t T : ℕ), 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (Ms : ℕ → Matrix β β F2) (a d : ℕ), 1 ≤ a →
        1 ≤ d → (∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a) →
        (∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) →
      ∀ (τ : SingleShotCSS.BX β c b r → SingleShotCSS.BQ β c b r → Fin S)
        (decS : (SingleShotCSS.BX β c b r → F2) →
          (SingleShotCSS.BX β c b r → F2) × (SingleShotCSS.BQ β c b r → F2)),
        (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
          Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
      ∀ (w : Finset (ExtLoc (SingleShotCSS.BQ β c b r) (SingleShotCSS.BX β c b r) S T) → ℝ)
        (p : ℝ), IsLocalStochastic w (fun _ => p) → 0 ≤ p → p ≤ pcircGate r a d S →
      ∀ (ad : Finset (ExtLoc (SingleShotCSS.BQ β c b r) (SingleShotCSS.BX β c b r) S T) →
          (ExtLoc (SingleShotCSS.BQ β c b r) (SingleShotCSS.BX β c b r) S T → F2) → ℝ),
        (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
        ∑ ω, ∑ x, (if CircLogicalErrorG (bdiag (hgpHX H H)) τ (fun s => blin (Ms s))
              (bstab (stab H)) decS (restrictTo ω x)
            then w ω * ad ω x else 0) ≤
          ((T : ℝ) + 1) * (2 * (Fintype.card (SingleShotCSS.BQ β c b r ⊕
              SingleShotCSS.BX β c b r) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist,
    fun S t T ht1 ht β _ _ Ms a d ha1 hd1 ha hd τ decS hdecS w p hw hp0 hp ad had0 had1 =>
      hgp_circuit_blocks_gates_threshold (by omega) (key40 hUA40 hUB40) hdist
        (fun q => (hcn q).trans_le hc) (fun i => (hrn i).le) ht1 ht β Ms ha1 hd1 ha hd τ decS
        hdecS hw hp0 hp ad had0 had1⟩

end HGPSSF
