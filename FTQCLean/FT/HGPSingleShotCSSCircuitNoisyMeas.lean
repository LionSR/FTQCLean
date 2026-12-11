/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotCircuitNoisyMeas
import FTQCLean.FT.HGPSingleShotNoisyMeasCSS

/-!
# Noisy read-out under composite circuit noise: both Pauli sectors

This file combines `FTQCLean.FT.SingleShotCircuitNoisyMeas` (one sector) with the relabelling of
`FTQCLean.FT.HGPSingleShotNoisyMeasCSS`. It gives the most complete statement of this series: CNOT
circuits on blocks of `hgp H H` with transversal measurements whose read-out is noisy, under
composite circuit noise (hook errors) in both sectors, with a joint adversary.

The physical locations are those of the circuit, `Λ`, and the read-out locations. A fault at
`λ ∈ Λ` acts on the elementary locations `effX λ` of the bit-flip sector and `effZ λ` of the
phase-flip sector. A faulty read-out location may flip its bit in either sector, as the
adversary chooses.

## Main statements

* `SingleShotCSS.prob_noisy_measZ_eq`: the phase-flip sector of the circuit is the bit-flip
  sector of the rounds with gates under the relabelled law of its faults.
* `SingleShotCSS.hgp_css_circuit_blocks_gates_noisy_meas_threshold` (any `H : Matrix κ ι F2`
  with the single-shot key) and its Gallager instance
  `SingleShotCSS.exists_hgp_css_circuit_blocks_gates_noisy_meas_threshold`: below
  `min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))` a wrong measured outcome or a final
  logical error in either sector has probability at most
  `2 ((T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t)`.
-/

open Finset Matrix Relation SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF

namespace SingleShotCSS

section Sector

variable {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ] [DecidableEq ι]
  {H : Matrix κ ι F2}

-- The location space is a nested sum of products.
set_option synthInstance.maxSize 2048 in
/-- The logical error or a wrong measured outcome with noisy read-out of the phase-flip sector of
the circuit is that of the bit-flip sector of the rounds with gates under the relabelled law of
its faults. -/
theorem prob_noisy_measZ_eq {S T : ℕ} (β : Type*) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2) (τ : β × (ι × κ) → β × Qb κ ι → Fin S)
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2)) (Meas : Finset (Fin (T + 1) × β))
    {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    (eff : Λ → Finset (ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T))
    (w : Finset (Λ ⊕ RLoc β (Qb κ ι) T) → ℝ)
    (ad : Finset (Λ ⊕ RLoc β (Qb κ ι) T) →
      (ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T → F2) × (RLoc β (Qb κ ι) T → F2) → ℝ) :
    ∑ ω, ∑ xy, (if CircLogicalErrorG (bdiag (hgpHZ H H)) τ (fun s => blin (Ms s))
          (bstab (stabZ H))
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm ι κ))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι)) decS)
          (restrictTo (ω.toLeft.biUnion eff) xy.1) ∨
        ∃ m ∈ Meas, CircNoisyMeasError (hgpHZ H H) τ (fun s => blin (Ms s)) (stabZ H)
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm ι κ))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv κ ι κ ι)) decS)
          (decR (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι) decS₁) m
          (restrictTo (ω.toLeft.biUnion eff) xy.1) (readFlip ω xy.2)
        then w ω * ad ω xy else 0) =
      ∑ Φ with (LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
            (fun s => blin (Ms s)) Φ.toLeft ∨
          ∃ m ∈ Meas, NoisyMeasError (hgpHX H H) (stab H) decS (fun s => blin (Ms s)) decS₁ m Φ),
        inducedWeight w ad (fun ω xy => noisyFaults (hgpHZ H H) τ eff ω xy)
          ((eR (β := β) (Equiv.prodComm ι κ) (hgpSwapEquiv κ ι κ ι)).symm.finsetCongr Φ) := by
  rw [prob_noisy_meas_eq (hgpHZ H H) τ (fun s => blin (Ms s)) eff (fun s => blin_add (Ms s))
    (stabZ H) _ _ Meas w ad, sum_noisy_meas_blocksZ_eq]

end Sector

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Transversal CNOT circuits with transversal measurements with noisy read-out on blocks of
`hgp H H` under composite circuit noise, both Pauli sectors, for any code with the single-shot
key.** Let `H : Matrix κ ι F2` have bit and check degrees at most `r ≥ 1`, let `hgp H H` satisfy
`SingleShot.Key` with `K = 5` below the width `W` and have `Z`-distance at least `W`.

Take:
* blocks `β`, and block-linear gates whose matrices `Ms s` have at most `a ≥ 1` nonzero entries
  per row and `d ≥ 1` per column (`X` errors propagate by `Ms s`, `Z` errors by `(Ms s)ᵀ`);
* transversal measurements of block `m.2` after `m.1` rounds for `m ∈ Meas`;
* extraction schedules `τX`, `τZ` of depth `S`, and stopped decoder states `decS` of the blocks and
  `decS₁` of one block, relabelled for the second sector;
* a physical circuit with locations `Λ`, a fault at `λ` acting on the elementary locations
  `effX λ` and `effZ λ`, each of at most `s ≥ 1` elements, every elementary location in at most
  `K' ≥ 1` of them, together with the read-out locations.

If the faulty locations are local stochastic with rate
`p ≤ min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))` and do anything (a joint kernel
`ad` over both sectors), then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a wrong measured
outcome or a final logical error in either sector has probability at most
`2 ((T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t)`
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1). -/
theorem hgp_css_circuit_blocks_gates_noisy_meas_threshold {κ ι : Type*} [Fintype κ]
    [Fintype ι] [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {S t T s K' : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (hs1 : 1 ≤ s) (hK1 : 1 ≤ K') (β : Type) [Fintype β]
    [DecidableEq β] (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) (Meas : Finset (Fin (T + 1) × β))
    (τX : β × (κ × ι) → β × Qb κ ι → Fin S) (τZ : β × (ι × κ) → β × Qb κ ι → Fin S)
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    (Λ : Type) [Fintype Λ] [DecidableEq Λ]
    (effX : Λ → Finset (ExtLoc (β × Qb κ ι) (β × (κ × ι)) S T))
    (effZ : Λ → Finset (ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T))
    (hsX : ∀ l, #(effX l) ≤ s) (hsZ : ∀ l, #(effZ l) ≤ s)
    (hKX : ∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K')
    (hKZ : ∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K')
    (w : Finset (Λ ⊕ RLoc β (Qb κ ι) T) → ℝ) {p : ℝ} (hw : IsLocalStochastic w (fun _ => p))
    (hp0 : 0 ≤ p) (hpX : p ≤ pcompGate r a d S s K') (hpZ : p ≤ pcompGate r d a S s K')
    (ad : Finset (Λ ⊕ RLoc β (Qb κ ι) T) →
      ((ExtLoc (β × Qb κ ι) (β × (κ × ι)) S T → F2) × (RLoc β (Qb κ ι) T → F2)) ×
      ((ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T → F2) × (RLoc β (Qb κ ι) T → F2)) → ℝ)
    (had0 : ∀ ω x, 0 ≤ ad ω x) (had1 : ∀ ω, ∑ x, ad ω x = 1) :
    ∑ ω, ∑ x, (if (CircLogicalErrorG (bdiag (hgpHX H H)) τX (fun s => blin (Ms s))
            (bstab (stab H)) decS (restrictTo (ω.toLeft.biUnion effX) x.1.1) ∨
          ∃ m ∈ Meas, CircNoisyMeasError (hgpHX H H) τX (fun s => blin (Ms s)) (stab H) decS
            decS₁ m (restrictTo (ω.toLeft.biUnion effX) x.1.1) (readFlip ω x.1.2)) ∨
        (CircLogicalErrorG (bdiag (hgpHZ H H)) τZ (fun s => blin (Ms s)ᵀ) (bstab (stabZ H))
            (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
              (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
            (restrictTo (ω.toLeft.biUnion effZ) x.2.1) ∨
          ∃ m ∈ Meas, CircNoisyMeasError (hgpHZ H H) τZ (fun s => blin (Ms s)ᵀ) (stabZ H)
            (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
              (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
            (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁) m
            (restrictTo (ω.toLeft.biUnion effZ) x.2.1) (readFlip ω x.2.2))
        then w ω * ad ω x else 0) ≤
      2 * (((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb κ ι) ⊕ (β × (κ × ι))) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
        #Meas * (2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  classical
  obtain ⟨hrateX, hKpX⟩ := compRate_le_pthGate (d := d) hr ha1 hs1 hK1 hp0 hpX
  obtain ⟨hrateZ, _⟩ := compRate_le_pthGate (d := a) hr hd1 hs1 hK1 hp0 hpZ
  -- The marginal kernels of the two sectors.
  set adX : Finset (Λ ⊕ RLoc β (Qb κ ι) T) →
      (ExtLoc (β × Qb κ ι) (β × (κ × ι)) S T → F2) × (RLoc β (Qb κ ι) T → F2) → ℝ :=
    fun ω x => ∑ y, ad ω (x, y)
  set adZ : Finset (Λ ⊕ RLoc β (Qb κ ι) T) →
      (ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T → F2) × (RLoc β (Qb κ ι) T → F2) → ℝ :=
    fun ω y => ∑ x, ad ω (x, y)
  have hX0 : ∀ ω x, 0 ≤ adX ω x := fun ω x => sum_nonneg fun y _ => had0 ω (x, y)
  have hZ0 : ∀ ω y, 0 ≤ adZ ω y := fun ω y => sum_nonneg fun x _ => had0 ω (x, y)
  have hX1 : ∀ ω, ∑ x, adX ω x = 1 := fun ω => by
    rw [← had1 ω]
    exact (Fintype.sum_prod_type (ad ω)).symm
  have hZ1 : ∀ ω, ∑ y, adZ ω y = 1 := fun ω => by
    rw [← had1 ω]
    exact (Fintype.sum_prod_type_right (ad ω)).symm
  set PX : (ExtLoc (β × Qb κ ι) (β × (κ × ι)) S T → F2) × (RLoc β (Qb κ ι) T → F2) →
      Finset (Λ ⊕ RLoc β (Qb κ ι) T) → Prop := fun y ω =>
    CircLogicalErrorG (bdiag (hgpHX H H)) τX (fun s => blin (Ms s)) (bstab (stab H)) decS
        (restrictTo (ω.toLeft.biUnion effX) y.1) ∨
      ∃ m ∈ Meas, CircNoisyMeasError (hgpHX H H) τX (fun s => blin (Ms s)) (stab H) decS decS₁
        m (restrictTo (ω.toLeft.biUnion effX) y.1) (readFlip ω y.2) with hPX
  set PZ : (ExtLoc (β × Qb κ ι) (β × (ι × κ)) S T → F2) × (RLoc β (Qb κ ι) T → F2) →
      Finset (Λ ⊕ RLoc β (Qb κ ι) T) → Prop := fun y ω =>
    CircLogicalErrorG (bdiag (hgpHZ H H)) τZ (fun s => blin (Ms s)ᵀ) (bstab (stabZ H))
        (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
          (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
        (restrictTo (ω.toLeft.biUnion effZ) y.1) ∨
      ∃ m ∈ Meas, CircNoisyMeasError (hgpHZ H H) τZ (fun s => blin (Ms s)ᵀ) (stabZ H)
        (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
          (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
        (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁) m
        (restrictTo (ω.toLeft.biUnion effZ) y.1) (readFlip ω y.2) with hPZ
  -- The union bound.
  have hsplit : ∀ ω, ∑ x, (if PX x.1 ω ∨ PZ x.2 ω then w ω * ad ω x else 0) ≤
      ∑ x, (if PX x ω then w ω * adX ω x else 0) +
      ∑ y, (if PZ y ω then w ω * adZ ω y else 0) := by
    intro ω
    rw [← sum_ite_fst w ad (fun x => PX x ω) ω, ← sum_ite_snd w ad (fun y => PZ y ω) ω,
      ← sum_add_distrib]
    refine sum_le_sum fun x _ => ?_
    exact ite_or_le _ _ (mul_nonneg (hw.nonneg ω) (had0 ω x))
  refine (sum_le_sum fun ω _ => hsplit ω).trans ?_
  rw [sum_add_distrib, two_mul]
  refine add_le_add ?_ ?_
  · simp only [hPX]
    rw [prob_noisy_meas_eq (hgpHX H H) τX (fun s => blin (Ms s)) effX
      (fun s => blin_add (Ms s)) (stab H) decS decS₁ Meas w adX]
    exact hgp_blocks_gates_noisy_meas_threshold hr hkey hdist hcn hrn ht1 ht β Ms ha1 hd1 ha hd Meas
      decS hdecS decS₁ hdecS₁
      (isLocalStochastic_noisyFaults (hgpHX H H) τX effX
        (fun j => card_row_bdiag_le (card_row_hgpHX_le hcn hrn) j)
        (fun q => card_nbr_bdiag_le (card_nbr_hgpHX_le hcn hrn) q)
        hs1 hK1 hsX hKX hw hX0 hX1 hp0 hKpX) fun _ => hrateX
  · simp only [hPZ]
    rw [prob_noisy_measZ_eq β (fun s => (Ms s)ᵀ) τZ decS decS₁ Meas effZ w adZ]
    exact hgp_blocks_gates_noisy_meas_threshold hr hkey hdist hcn hrn ht1 ht β (fun s => (Ms s)ᵀ)
      hd1 ha1 (fun s i => hd s i) (fun s j => ha s j) Meas decS hdecS decS₁ hdecS₁
      (isLocalStochastic_equiv (isLocalStochastic_noisyFaults (hgpHZ H H) τZ effZ
        (fun j => card_row_bdiag_le (fun j' => hammingNorm_row_hgpHZ_le hcn hrn j') j)
        (fun q => card_nbr_bdiag_le (fun q' => hammingNorm_col_hgpHZ_le hcn hrn q') q)
        hs1 hK1 hsZ hKZ hw hZ0 hZ1 hp0 hKpX) _) fun _ => hrateZ


-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Transversal CNOT circuits with transversal measurements with noisy read-out on blocks of
hypergraph-product codes under composite circuit noise, both Pauli sectors.** For
`121 ≤ c ≤ r` and `4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` has a hypergraph product
with at least `(n - c b)²` logical qubits and both distances greater than `A`, such that the
following holds.

Take:
* blocks `β`, and block-linear gates whose matrices `Ms s` have at most `a ≥ 1` nonzero entries
  per row and `d ≥ 1` per column (`X` errors propagate by `Ms s`, `Z` errors by `(Ms s)ᵀ`);
* transversal measurements of block `m.2` after `m.1` rounds for `m ∈ Meas`;
* extraction schedules `τX`, `τZ` of depth `S`, and stopped decoder states `decS` of the blocks and
  `decS₁` of one block, relabelled for the second sector;
* a physical circuit with locations `Λ`, a fault at `λ` acting on the elementary locations
  `effX λ` and `effZ λ`, each of at most `s ≥ 1` elements, every elementary location in at most
  `K' ≥ 1` of them, together with the read-out locations.

If the faulty locations are local stochastic with rate
`p ≤ min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))` and do anything (a joint kernel
`ad` over both sectors), then for every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, a wrong measured
outcome or a final logical error in either sector has probability at most
`2 ((T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t)`. -/
theorem exists_hgp_css_circuit_blocks_gates_noisy_meas_threshold {b r c A : ℕ}
    (hc121 : 121 ≤ c) (hc : c ≤ r) (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ (S t T s K' : ℕ), 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 → 1 ≤ s → 1 ≤ K' →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (Ms : ℕ → Matrix β β F2) (a d : ℕ), 1 ≤ a →
        1 ≤ d → (∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a) →
        (∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) →
      ∀ (Meas : Finset (Fin (T + 1) × β))
        (τX : BX β c b r → BQ β c b r → Fin S) (τZ : BZ β c b r → BQ β c b r → Fin S)
        (decS : (BX β c b r → F2) → (BX β c b r → F2) × (BQ β c b r → F2)),
        (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
          Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
      ∀ (decS₁ : (KX c b r → F2) → (KX c b r → F2) × (QG c b r → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
      ∀ (Λ : Type) [Fintype Λ] [DecidableEq Λ]
        (effX : Λ → Finset (ExtLoc (BQ β c b r) (BX β c b r) S T))
        (effZ : Λ → Finset (ExtLoc (BQ β c b r) (BZ β c b r) S T)),
        (∀ l, #(effX l) ≤ s) → (∀ l, #(effZ l) ≤ s) →
        (∀ e, #(univ.filter fun l : Λ => e ∈ effX l) ≤ K') →
        (∀ e, #(univ.filter fun l : Λ => e ∈ effZ l) ≤ K') →
      ∀ (w : Finset (Λ ⊕ RLoc β (QG c b r) T) → ℝ) (p : ℝ),
        IsLocalStochastic w (fun _ => p) → 0 ≤ p → p ≤ pcompGate r a d S s K' →
        p ≤ pcompGate r d a S s K' →
      ∀ (ad : Finset (Λ ⊕ RLoc β (QG c b r) T) →
          ((ExtLoc (BQ β c b r) (BX β c b r) S T → F2) × (RLoc β (QG c b r) T → F2)) ×
          ((ExtLoc (BQ β c b r) (BZ β c b r) S T → F2) × (RLoc β (QG c b r) T → F2)) → ℝ),
        (∀ ω x, 0 ≤ ad ω x) → (∀ ω, ∑ x, ad ω x = 1) →
        ∑ ω, ∑ x, (if (CircLogicalErrorG (bdiag (hgpHX H H)) τX (fun s => blin (Ms s))
                (bstab (stab H)) decS (restrictTo (ω.toLeft.biUnion effX) x.1.1) ∨
              ∃ m ∈ Meas, CircNoisyMeasError (hgpHX H H) τX (fun s => blin (Ms s)) (stab H) decS
                decS₁ m (restrictTo (ω.toLeft.biUnion effX) x.1.1) (readFlip ω x.1.2)) ∨
            (CircLogicalErrorG (bdiag (hgpHZ H H)) τZ (fun s => blin (Ms s)ᵀ) (bstab (stabZ H))
                (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
                  (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
                (restrictTo (ω.toLeft.biUnion effZ) x.2.1) ∨
              ∃ m ∈ Meas, CircNoisyMeasError (hgpHZ H H) τZ (fun s => blin (Ms s)ᵀ) (stabZ H)
                (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
                  (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
                (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁) m
                (restrictTo (ω.toLeft.biUnion effZ) x.2.1) (readFlip ω x.2.2))
            then w ω * ad ω x else 0) ≤
          2 * (((T : ℝ) + 1) * (2 * (Fintype.card (BQ β c b r ⊕ BX β c b r) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
            #Meas * (2 * (Fintype.card (QG c b r ⊕ KX c b r) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun S t T s K' ht1 ht hs1 hK1 β _ _ Ms a d ha1 hd1
    ha hd Meas τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ w p hw hp0
    hpX hpZ ad had0 had1 => hgp_css_circuit_blocks_gates_noisy_meas_threshold (by omega)
      (key40 hUA40 hUB40) hdist (fun j => (hcn j).trans_le hc) (fun i => (hrn i).le) ht1 ht hs1
      hK1 β Ms ha1 hd1 ha hd Meas τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ w hw
      hp0 hpX hpZ ad had0 had1⟩

end SingleShotCSS
