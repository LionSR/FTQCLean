/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.CSSCircuit
import FTQCLean.FT.ConstantOverhead.SingleShot.CircuitGates
import FTQCLean.FT.ConstantOverhead.SingleShot.NoisyMeasure

/-!
# Transversal measurements with noisy read-out under circuit noise

This file runs the rounds with gates of `FTQCLean.FT.ConstantOverhead.SingleShot.CircuitGates` under
composite faults (hook errors) and adds transversal measurements of blocks. The physical locations
are those of the circuit, `Λ`, and the read-out bits `RLoc β Q T = Fin (T + 1) × (β × Q)`: bit `q`
of block `i` read after `s` rounds. A faulty read-out location may flip its bit (as the adversary
chooses). The measured bits of a block are its data, corrected by the Pauli frame, plus the read-out
flips (`CircNoisyMeasError`).

The faults of the circuit and the read-out flips together (`noisyFaults`) are the faults of the
phenomenological model with noisy read-out of
`FTQCLean.FT.ConstantOverhead.SingleShot.NoisyMeasure`. Under composite circuit noise they are local
stochastic with the composite rate (`isLocalStochastic_noisyFaults`): a read-out location flips only
its own bit.

## Main statements

* `HGPSSF.pcompGate`: the composite threshold `p_comp(r, a, d, S, s, K')` with gates, and
  `HGPSSF.compRate_le_pthGate`: below it the faults of the rounds have rate at most
  `p_th(r, a, d)`.
* `SingleShotCirc.circNoisyMeasError_iff`: a wrong measured outcome of the circuit is
  `NoisyMeasError` of its faults.
* `SingleShotCirc.isLocalStochastic_noisyFaults`: the faults of the circuit and the read-out
  flips are local stochastic with rate `compRate K' r c S s p`.
* `HGPSSF.exists_hgp_circuit_blocks_gates_noisy_meas_threshold`: blocks of `hgp H H` with
  block-linear gates and transversal measurements with noisy read-out, under composite circuit
  noise below `p_comp(r, a, d, S, s, K')`.
-/

open Finset Matrix Relation SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks

namespace HGPSSF

/- Mathlib's `Real.lt` is an unfoldable pattern-matching definition and real powers unfold
through `npowRec`, so checking a strict inequality involving `q ^ 202` can make Lean unfold the
power `202` times. Keep `<` on `ℝ` opaque in this namespace. -/
attribute [local irreducible] Real.instLT

/-- **The composite circuit-level threshold with gates**
`p_comp(r, a, d, S, s, K') = p_th(r, a, d) ^ (s (r + 1)) / (K' extK (2r) S)`. -/
noncomputable def pcompGate (r a d S s K' : ℕ) : ℝ :=
  pthGate r a d ^ (s * (r + 1)) / ((K' * extK (r + r) S : ℕ) : ℝ)

theorem pcompGate_pos {r a d : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (S s : ℕ) {K' : ℕ} (hK' : 1 ≤ K') :
    0 < pcompGate r a d S s K' := by
  have := pthGate_pos (d := d) hr ha
  have hK : 0 < K' * extK (r + r) S := Nat.mul_pos hK' (by unfold extK; positivity)
  unfold pcompGate
  positivity

/-- Below the composite threshold with gates the induced rate is below `p_th(r, a, d)`. -/
theorem compRate_le_pthGate {r a d S s K' : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) (hs : 1 ≤ s)
    (hK' : 1 ≤ K') {p : ℝ} (hp0 : 0 ≤ p) (hp : p ≤ pcompGate r a d S s K') :
    compRate K' (r + r) r S s p ≤ pthGate r a d ∧ ((K' * extK (r + r) S : ℕ) : ℝ) * p ≤ 1 := by
  have hpth := pthGate_pos (d := d) hr ha
  have hK : (0 : ℝ) < ((K' * extK (r + r) S : ℕ) : ℝ) := by
    have : 0 < K' * extK (r + r) S := Nat.mul_pos hK' (by unfold extK; positivity)
    exact_mod_cast this
  have hKp : ((K' * extK (r + r) S : ℕ) : ℝ) * p ≤ pthGate r a d ^ (s * (r + 1)) := by
    unfold pcompGate at hp
    rwa [le_div_iff₀ hK, mul_comm] at hp
  refine ⟨?_, hKp.trans (pow_le_one₀ hpth.le (pthGate_le_one hr ha))⟩
  unfold compRate
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  calc (((K' * extK (r + r) S : ℕ) : ℝ) * p) ^ ((1 : ℝ) / (s * (r + 1)))
      ≤ (pthGate r a d ^ (s * (r + 1))) ^ ((1 : ℝ) / (s * (r + 1))) :=
        Real.rpow_le_rpow (mul_nonneg hK.le hp0) hKp (by positivity)
    _ = pthGate r a d := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hpth.le]
        have : ((s * (r + 1) : ℕ) : ℝ) * ((1 : ℝ) / (s * (r + 1))) = 1 := by
          push_cast
          field_simp
        rw [this, Real.rpow_one]

end HGPSSF

namespace SingleShotCirc

/-- The read-out locations: bit `q` of block `i` read after `s` rounds. -/
abbrev RLoc (β Q : Type*) (T : ℕ) : Type _ := Fin (T + 1) × (β × Q)

variable {β κ Q : Type*} [Fintype β] [DecidableEq β] [Fintype κ] [Fintype Q] [DecidableEq κ]
  [DecidableEq Q] {S T : ℕ} (HX : Matrix κ Q F2) (τ : β × κ → β × Q → Fin S)
  (L : ℕ → (β × Q → F2) → β × Q → F2) {Λ : Type*} [DecidableEq Λ]
  (eff : Λ → Finset (ExtLoc (β × Q) (β × κ) S T))

/-- The read-out flips on the faulty read-out locations of `ω`. -/
def readFlip (ω : Finset (Λ ⊕ RLoc β Q T)) (y : RLoc β Q T → F2) : RLoc β Q T → F2 :=
  fun l => if Sum.inr l ∈ ω then y l else 0

/-- The faults of the circuit and the read-out flips. -/
noncomputable def noisyFaults (ω : Finset (Λ ⊕ RLoc β Q T))
    (xy : (ExtLoc (β × Q) (β × κ) S T → F2) × (RLoc β Q T → F2)) :
    Finset ((Fin T × ((β × Q) ⊕ (β × κ))) ⊕ RLoc β Q T) :=
  (faults (bdiag HX) τ (restrictTo (ω.toLeft.biUnion eff) xy.1)).disjSum
    (univ.filter fun l => readFlip ω xy.2 l ≠ 0)

/-- A **wrong measured outcome with noisy read-out of the circuit**: the measured bits of block
`m.2` after `m.1` rounds, its data corrected by the frame plus the read-out flips `y`, corrected
by the decoder `decS₁` of one block, end outside `Sb`. -/
def CircNoisyMeasError (Sb : Submodule F2 (Q → F2))
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : Fin (T + 1) × β)
    (x : ExtLoc (β × Q) (β × κ) S T → F2) (y : RLoc β Q T → F2) : Prop :=
  blk (dataG L x m.1 + frameG (bdiag HX) τ L decS x m.1) m.2 + (fun q => y (m.1, (m.2, q))) +
    (decS₁ (HX *ᵥ (blk (dataG L x m.1 + frameG (bdiag HX) τ L decS x m.1) m.2 +
      fun q => y (m.1, (m.2, q))))).2 ∉ Sb

noncomputable instance (Sb : Submodule F2 (Q → F2))
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : Fin (T + 1) × β)
    (x : ExtLoc (β × Q) (β × κ) S T → F2) :
    DecidablePred (CircNoisyMeasError HX τ L Sb decS decS₁ m x) :=
  Classical.decPred _

theorem readout_noisyFaults (m : Fin (T + 1) × β) (ω : Finset (Λ ⊕ RLoc β Q T))
    (xy : (ExtLoc (β × Q) (β × κ) S T → F2) × (RLoc β Q T → F2)) :
    readout m (noisyFaults HX τ eff ω xy) = fun q => readFlip ω xy.2 (m.1, (m.2, q)) := by
  funext q
  simp only [SingleShotBlocks.readout, readF, noisyFaults, inr_mem_disjSum, mem_filter, mem_univ,
    true_and]
  exact F2.ite_ne_zero _

/-- **A wrong measured outcome with noisy read-out of the circuit is `NoisyMeasError` of its
faults.** -/
theorem circNoisyMeasError_iff (hadd : ∀ t u v, L t (u + v) = L t u + L t v)
    (Sb : Submodule F2 (Q → F2)) (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (m : Fin (T + 1) × β)
    (ω : Finset (Λ ⊕ RLoc β Q T))
    (xy : (ExtLoc (β × Q) (β × κ) S T → F2) × (RLoc β Q T → F2)) :
    CircNoisyMeasError HX τ L Sb decS decS₁ m (restrictTo (ω.toLeft.biUnion eff) xy.1)
        (readFlip ω xy.2) ↔
      NoisyMeasError HX Sb decS L decS₁ m (noisyFaults HX τ eff ω xy) := by
  unfold CircNoisyMeasError NoisyMeasError
  rw [readout_noisyFaults, noisyFaults, toLeft_disjSum,
    dataG_add_frameG (bdiag HX) τ L hadd decS _ m.1 (Nat.lt_succ_iff.mp m.1.isLt)]

/-- The faults a physical location can flip: a circuit location its spread, a read-out location
its own bit. -/
noncomputable def spreadR (l : Λ ⊕ RLoc β Q T) :
    Finset ((Fin T × ((β × Q) ⊕ (β × κ))) ⊕ RLoc β Q T) :=
  match l with
  | .inl l => (spreadC (bdiag HX) τ eff l).map Function.Embedding.inl
  | .inr l => {Sum.inr l}

theorem noisyFaults_subset (ω : Finset (Λ ⊕ RLoc β Q T))
    (xy : (ExtLoc (β × Q) (β × κ) S T → F2) × (RLoc β Q T → F2)) :
    noisyFaults HX τ eff ω xy ⊆ ω.biUnion (spreadR HX τ eff) := by
  intro b hb
  rcases b with b | l
  · rw [noisyFaults, inl_mem_disjSum] at hb
    obtain ⟨e, he, hbe⟩ := mem_biUnion.mp
      (faults_restrictTo_biUnion_subset (bdiag HX) τ eff ω.toLeft xy.1 hb)
    exact mem_biUnion.mpr ⟨.inl e, mem_toLeft.mp he, by simp [spreadR, hbe]⟩
  · rw [noisyFaults, inr_mem_disjSum, mem_filter] at hb
    have hl : Sum.inr l ∈ ω := by
      by_contra hn
      exact hb.2 (by simp [readFlip, hn])
    exact mem_biUnion.mpr ⟨.inr l, hl, by simp [spreadR]⟩

-- The location space is a nested sum of products.
set_option synthInstance.maxSize 1024 in
/-- **The faults of the circuit and the read-out flips are local stochastic** under composite
circuit noise of rate `p`, with rate `compRate K' r c S s p`. -/
theorem isLocalStochastic_noisyFaults [Fintype Λ] {r c s K' : ℕ}
    (hrow : ∀ j, hammingNorm ((bdiag HX : Matrix (β × κ) (β × Q) F2).row j) ≤ r)
    (hcol : ∀ q, hammingNorm ((bdiag HX : Matrix (β × κ) (β × Q) F2).col q) ≤ c)
    (hs1 : 1 ≤ s) (hK1 : 1 ≤ K') (hs : ∀ l, #(eff l) ≤ s)
    (hK : ∀ e, #(univ.filter fun l : Λ => e ∈ eff l) ≤ K')
    {w : Finset (Λ ⊕ RLoc β Q T) → ℝ} {p : ℝ} (hw : IsLocalStochastic w fun _ => p)
    {ad : Finset (Λ ⊕ RLoc β Q T) →
      (ExtLoc (β × Q) (β × κ) S T → F2) × (RLoc β Q T → F2) → ℝ}
    (had0 : ∀ ω x, 0 ≤ ad ω x) (had1 : ∀ ω, ∑ x, ad ω x = 1) (hp0 : 0 ≤ p)
    (hp1 : ((K' * extK r S : ℕ) : ℝ) * p ≤ 1) :
    IsLocalStochastic (inducedWeight w ad fun ω xy => noisyFaults HX τ eff ω xy)
      fun _ => compRate K' r c S s p := by
  classical
  have hm0 : 0 < s * (c + 1) := Nat.mul_pos hs1 (Nat.succ_pos c)
  have hK1' : 1 ≤ K' * extK r S := Nat.mul_pos hK1 (by unfold extK; positivity)
  refine isLocalStochastic_inducedWeight hw had0 had1 (spreadR HX τ eff)
    (fun ω xy => noisyFaults_subset HX τ eff ω xy) hm0 (fun l => ?_)
    (mul_nonneg (Nat.cast_nonneg _) hp0) (fun b => ?_) (compRate_nonneg K' r c S s hp0)
    (compRate_le_one K' r c S s hp0 hp1) (compRate_pow K' r c S hs1 hp0).ge
  · rcases l with l | l
    · simp only [spreadR, card_map]
      exact card_spreadC_le (bdiag HX) τ eff hcol hs l
    · simp only [spreadR, card_singleton]
      exact hm0
  · rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ hp0
    rcases b with b | l
    · have hsub : (univ.filter fun l : Λ ⊕ RLoc β Q T => Sum.inl b ∈ spreadR HX τ eff l) ⊆
          (univ.filter fun l : Λ => b ∈ spreadC (bdiag HX) τ eff l).map Function.Embedding.inl := by
        intro l hl
        rw [mem_filter] at hl
        rcases l with l | l
        · simp only [spreadR, mem_map, Function.Embedding.inl_apply, Sum.inl.injEq,
            exists_eq_right] at hl
          simp [hl.2]
        · simp [spreadR] at hl
      have := (card_le_card hsub).trans_eq (card_map _)
      exact_mod_cast this.trans (card_touchC_le (bdiag HX) τ eff hrow hK b)
    · have hsub : (univ.filter fun l' : Λ ⊕ RLoc β Q T => Sum.inr l ∈ spreadR HX τ eff l') ⊆
          {Sum.inr l} := by
        intro l' hl'
        rw [mem_filter] at hl'
        rcases l' with l' | l'
        · simp [spreadR] at hl'
        · simp only [spreadR, mem_singleton, Sum.inr.injEq] at hl'
          simp [hl'.2]
      have := (card_le_card hsub).trans_eq (card_singleton _)
      exact_mod_cast this.trans hK1'

-- The location space is a nested sum of products.
set_option synthInstance.maxSize 1024 in
/-- Under composite circuit noise with read-out faults, **the logical error or a wrong measured
outcome with noisy read-out of the circuit** has the probability of the phenomenological event
under the induced law of the faults. -/
theorem prob_noisy_meas_eq (hadd : ∀ t u v, L t (u + v) = L t u + L t v) [Fintype Λ]
    (Sb : Submodule F2 (Q → F2)) (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (decS₁ : (κ → F2) → (κ → F2) × (Q → F2)) (Meas : Finset (Fin (T + 1) × β))
    (w : Finset (Λ ⊕ RLoc β Q T) → ℝ)
    (ad : Finset (Λ ⊕ RLoc β Q T) →
      (ExtLoc (β × Q) (β × κ) S T → F2) × (RLoc β Q T → F2) → ℝ) :
    ∑ ω, ∑ xy, (if CircLogicalErrorG (bdiag HX) τ L (bstab Sb) decS
          (restrictTo (ω.toLeft.biUnion eff) xy.1) ∨
        ∃ m ∈ Meas, CircNoisyMeasError HX τ L Sb decS decS₁ m
          (restrictTo (ω.toLeft.biUnion eff) xy.1) (readFlip ω xy.2)
        then w ω * ad ω xy else 0) =
      ∑ Φ with (LogicalErrorG (bdiag HX) (bstab Sb) decS L Φ.toLeft ∨
          ∃ m ∈ Meas, NoisyMeasError HX Sb decS L decS₁ m Φ),
        inducedWeight w ad (fun ω xy => noisyFaults HX τ eff ω xy) Φ := by
  classical
  rw [sum_inducedWeight_filter]
  refine sum_congr rfl fun ω _ => sum_congr rfl fun xy _ => if_congr ?_ rfl rfl
  refine or_congr ?_ (exists_congr fun m => and_congr_right fun _ => ?_)
  · unfold CircLogicalErrorG LogicalErrorG
    rw [circFinalG_eq (bdiag HX) τ L hadd, noisyFaults, toLeft_disjSum]
  · exact circNoisyMeasError_iff HX τ L eff hadd Sb decS decS₁ m ω xy

end SingleShotCirc

namespace HGPSSF

open SingleShotCSS

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Transversal gates and transversal measurements with noisy read-out on blocks of
hypergraph-product codes under composite circuit noise.** For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` has a hypergraph product with at least
`(n - c b)²` logical qubits and both distances greater than `A`, such that the following holds.
Take blocks `β`, block-linear gates `blin (Ms s)` with at most `a ≥ 1` nonzero entries per row and
`d ≥ 1` per column, an extraction schedule `τ` of depth `S`, stopped decoder states `decS` of the
blocks and `decS₁` of one block, transversal measurements of block `m.2` after `m.1` rounds for
`m ∈ Meas`, and a physical circuit with locations `Λ` (each acting on at most `s ≥ 1` elementary
locations `eff λ`, each elementary location in at most `K' ≥ 1` of them) together with the
read-out locations. If the faulty locations are local stochastic with rate
`p ≤ p_comp(r, a, d, S, s, K')` and do anything (a kernel `ad`), then for every `t ≥ 1` with
`(11 + 10 r) t ≤ A + 1`, a wrong measured outcome or a final logical error has probability at
most `(T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem exists_hgp_circuit_blocks_gates_noisy_meas_threshold {b r c A : ℕ} (hc121 : 121 ≤ c)
    (hc : c ≤ r) (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(FlipDecoder.nbr H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ (S t T s K' : ℕ), 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 → 1 ≤ s → 1 ≤ K' →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (Ms : ℕ → Matrix β β F2) (a d : ℕ), 1 ≤ a →
        1 ≤ d → (∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a) →
        (∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) →
      ∀ (Meas : Finset (Fin (T + 1) × β)) (τ : BX β c b r → BQ β c b r → Fin S)
        (decS : (BX β c b r → F2) → (BX β c b r → F2) × (BQ β c b r → F2)),
        (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
          Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
      ∀ (decS₁ : (KX c b r → F2) → (KX c b r → F2) × (QG c b r → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
        (eff : Λ → Finset (ExtLoc (BQ β c b r) (BX β c b r) S T)),
        (∀ l, #(eff l) ≤ s) → (∀ e, #(univ.filter fun l : Λ => e ∈ eff l) ≤ K') →
      ∀ (w : Finset (Λ ⊕ RLoc β (QG c b r) T) → ℝ) (p : ℝ),
        IsLocalStochastic w (fun _ => p) → 0 ≤ p → p ≤ pcompGate r a d S s K' →
      ∀ (ad : Finset (Λ ⊕ RLoc β (QG c b r) T) →
          (ExtLoc (BQ β c b r) (BX β c b r) S T → F2) × (RLoc β (QG c b r) T → F2) → ℝ),
        (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
        ∑ ω, ∑ xy, (if CircLogicalErrorG (bdiag (hgpHX H H)) τ (fun s => blin (Ms s))
              (bstab (stab H)) decS (restrictTo (ω.toLeft.biUnion eff) xy.1) ∨
            ∃ m ∈ Meas, CircNoisyMeasError (hgpHX H H) τ (fun s => blin (Ms s)) (stab H) decS
              decS₁ m (restrictTo (ω.toLeft.biUnion eff) xy.1) (readFlip ω xy.2)
            then w ω * ad ω xy else 0) ≤
          ((T : ℝ) + 1) * (2 * (Fintype.card (BQ β c b r ⊕ BX β c b r) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
          #Meas * (2 * (Fintype.card (QG c b r ⊕ KX c b r) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  have hr : 1 ≤ r := by omega
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hmem⟩ :=
    exists_hgp_blocks_gates_noisy_meas_threshold hc121 hc hA
  refine ⟨H, hcn, hrn, hrate, hdistX, hdist, fun S t T s K' ht1 ht hs1 hK1 β _ _ Ms a d ha1 hd1
    ha hd Meas τ decS hdecS decS₁ hdecS₁ Λ _ _ eff hs hK w p hw hp0 hp ad had0 had1 => ?_⟩
  have hcn' : ∀ q, #(FlipDecoder.nbr H q) ≤ r := fun q => (hcn q).le.trans hc
  have hrn' : ∀ i, #(rn H i) ≤ r := fun i => (hrn i).le
  obtain ⟨hrate', hKp⟩ := compRate_le_pthGate (d := d) hr ha1 hs1 hK1 hp0 hp
  rw [prob_noisy_meas_eq (hgpHX H H) τ (fun s => blin (Ms s)) eff (fun s => blin_add (Ms s))
    (stab H) decS decS₁ Meas w ad]
  exact hmem t T ht1 ht β Ms a d ha1 hd1 ha hd Meas decS hdecS decS₁ hdecS₁ _ _
    (isLocalStochastic_noisyFaults (hgpHX H H) τ eff
      (fun j => card_row_bdiag_le (card_row_hgpHX_le hcn' hrn') j)
      (fun q => card_nbr_bdiag_le (card_nbr_hgpHX_le hcn' hrn') q)
      hs1 hK1 hs hK hw had0 had1 hp0 hKp) fun _ => hrate'

end HGPSSF
