/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotNoisyMeasure
import FTQCLean.FT.HGPSingleShotMeasCSS
import FTQCLean.FT.HGPSingleShotSwapTransport

/-!
# Transversal measurements with noisy read-out: both Pauli sectors

For a pair of CSS check matrices `HX`, `HZ` with `HZ HXᵀ = 0`, each sector is decoded by the
small-set-flip decoder, and the bound of `HGPSSF.blocks_gates_noisy_meas_threshold` holds in both
sectors; a union bound adds the two. The `Z`-check sector of the blocks of `hgp H H` is the
`X`-check sector relabelled inside each block (`FTQCLean.FT.HGPSingleShotSwapTransport`), so for
`hgp H H` the bound is twice that of one sector.

## Main statements

* `SingleShotCSS.css_blocks_gates_noisy_meas_threshold`: both sectors of blocks of a CSS code with
  block-linear gates and transversal measurements with noisy read-out, for any pair of check
  matrices whose two sectors have the single-shot key.
* `SingleShotCSS.hgp_css_blocks_gates_noisy_meas_threshold`: its instance on `hgp H H`, for any
  `H : Matrix κ ι F2` with the single-shot key.
* `SingleShotCSS.exists_hgp_css_blocks_gates_noisy_meas_threshold`: its Gallager instance.
-/

open Finset Matrix Relation SingleShot SingleShotPerc SingleShotBlocks

namespace SingleShotCSS

open HGPSSF

/-- The faults of the rounds and the read-out flips of the `X`-check sector. -/
abbrev NX (β : Type) (c b r T : ℕ) : Type :=
  (Fin T × (BQ β c b r ⊕ BX β c b r)) ⊕ (Fin (T + 1) × BQ β c b r)

/-- The faults of the rounds and the read-out flips of the `Z`-check sector. -/
abbrev NZ (β : Type) (c b r T : ℕ) : Type :=
  (Fin T × (BQ β c b r ⊕ BZ β c b r)) ⊕ (Fin (T + 1) × BQ β c b r)

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 8192 in
/-- **Transversal CNOT circuits and transversal measurements with noisy read-out on blocks of a
CSS code, both Pauli sectors decoded single-shot.** Let `HX : Matrix KX Q F2` and
`HZ : Matrix KZ Q F2` be check matrices with `HZ HXᵀ = 0`, every qubit in at most `r ≥ 1` checks
of each, every check on at most `2 r` qubits. Bit flips are detected by `HX` up to the span of the
rows of `HZ`, and decoded by small-set-flip runs whose flips are supported on rows of `HZ`; phase
flips symmetrically. Let both sectors satisfy `SingleShot.Key` with `K = 5` below the width `W`,
and let every vector of zero syndrome and weight below `W` be a stabilizer, in both sectors. Take
blocks `β`, block-linear gates whose matrices `Ms s` have at most `a ≥ 1` nonzero entries per row
and `d ≥ 1` per column (`X` errors propagate by `Ms s`, `Z` errors by `(Ms s)ᵀ`), transversal
measurements of block `m.2` after `m.1` rounds for `m ∈ Meas`, and stopped decoder states `decX`,
`decZ` of the blocks and `decX₁`, `decZ₁` of one block, one pair per sector. If the faults of the
rounds and of the read-out, in both sectors, are local stochastic with rates at most
`p_th(r, a, d)` and `p_th(r, d, a)`, then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a wrong
measured outcome or a final logical error in either sector has probability at most
`(T + 1) · 2 |V_B^X| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V^X| / (e Δ_G) · (1/2)^t` plus the same
with the checks of `HZ`, where `V_B` and `V` are the qubits and checks of all blocks and of one
block (Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1). -/
theorem css_blocks_gates_noisy_meas_threshold {Q KX KZ : Type*} [Fintype Q]
    [Fintype KX] [Fintype KZ] [DecidableEq Q] [DecidableEq KX] [DecidableEq KZ]
    {HX : Matrix KX Q F2} {HZ : Matrix KZ Q F2} (hcomm : HZ * HXᵀ = 0) {r W : ℕ} (hr : 1 ≤ r)
    (hcolX : ∀ q, #(univ.filter fun k => HX k q ≠ 0) ≤ r)
    (hrowX : ∀ k, #(univ.filter fun q => HX k q ≠ 0) ≤ 2 * r)
    (hcolZ : ∀ q, #(univ.filter fun k => HZ k q ≠ 0) ≤ r)
    (hrowZ : ∀ k, #(univ.filter fun q => HZ k q ≠ 0) ≤ 2 * r)
    (hdistX : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ LinearCode.ofGenerator HZ)
    (hdistZ : ∀ x, HZ *ᵥ x = 0 → hammingNorm x < W → x ∈ LinearCode.ofGenerator HX)
    (hkeyX : Key HX (fun g => univ.filter (HZ g · ≠ 0)) (LinearCode.ofGenerator HZ) 5 W)
    (hkeyZ : Key HZ (fun g => univ.filter (HX g · ≠ 0)) (LinearCode.ofGenerator HX) 5 W)
    {t T : ℕ} (ht1 : 1 ≤ t) (ht : (11 + 10 * r) * t ≤ W) (β : Type*) [Fintype β]
    [DecidableEq β] (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) (Meas : Finset (Fin (T + 1) × β))
    (decX : (β × KX → F2) → (β × KX → F2) × (β × Q → F2))
    (hdecX : ∀ σ,
      ReflTransGen (Step (bdiag HX) (bgen fun g => univ.filter (HZ g · ≠ 0)) 5) (σ, 0) (decX σ) ∧
        Terminal (bdiag HX) (bgen fun g => univ.filter (HZ g · ≠ 0)) 5 (decX σ))
    (decX₁ : (KX → F2) → (KX → F2) × (Q → F2))
    (hdecX₁ : ∀ σ,
      ReflTransGen (Step HX (fun g => univ.filter (HZ g · ≠ 0)) 5) (σ, 0) (decX₁ σ) ∧
        Terminal HX (fun g => univ.filter (HZ g · ≠ 0)) 5 (decX₁ σ))
    (decZ : (β × KZ → F2) → (β × KZ → F2) × (β × Q → F2))
    (hdecZ : ∀ σ,
      ReflTransGen (Step (bdiag HZ) (bgen fun g => univ.filter (HX g · ≠ 0)) 5) (σ, 0) (decZ σ) ∧
        Terminal (bdiag HZ) (bgen fun g => univ.filter (HX g · ≠ 0)) 5 (decZ σ))
    (decZ₁ : (KZ → F2) → (KZ → F2) × (Q → F2))
    (hdecZ₁ : ∀ σ,
      ReflTransGen (Step HZ (fun g => univ.filter (HX g · ≠ 0)) 5) (σ, 0) (decZ₁ σ) ∧
        Terminal HZ (fun g => univ.filter (HX g · ≠ 0)) 5 (decZ₁ σ))
    {w : Finset (((Fin T × ((β × Q) ⊕ (β × KX))) ⊕ (Fin (T + 1) × (β × Q))) ⊕
      ((Fin T × ((β × Q) ⊕ (β × KZ))) ⊕ (Fin (T + 1) × (β × Q)))) → ℝ}
    {p : ((Fin T × ((β × Q) ⊕ (β × KX))) ⊕ (Fin (T + 1) × (β × Q))) ⊕
      ((Fin T × ((β × Q) ⊕ (β × KZ))) ⊕ (Fin (T + 1) × (β × Q))) → ℝ}
    (h : IsLocalStochastic w p) (hp1 : ∀ l, p l ≤ pthGate r a d)
    (hp2 : ∀ l, p l ≤ pthGate r d a) :
    ∑ Φ with ((LogicalErrorG (bdiag HX) (bstab (LinearCode.ofGenerator HZ)) decX
          (fun s => blin (Ms s)) Φ.toLeft.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError HX (LinearCode.ofGenerator HZ) decX (fun s => blin (Ms s))
          decX₁ m Φ.toLeft) ∨
      (LogicalErrorG (bdiag HZ) (bstab (LinearCode.ofGenerator HX)) decZ
          (fun s => blin (Ms s)ᵀ) Φ.toRight.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError HZ (LinearCode.ofGenerator HX) decZ (fun s => blin (Ms s)ᵀ)
          decZ₁ m Φ.toRight)), w Φ ≤
      (((T : ℝ) + 1) * (2 * (Fintype.card ((β × Q) ⊕ (β × KX)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
        #Meas * (2 * (Fintype.card (Q ⊕ KX) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) +
      (((T : ℝ) + 1) * (2 * (Fintype.card ((β × Q) ⊕ (β × KZ)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
        #Meas * (2 * (Fintype.card (Q ⊕ KZ) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  classical
  -- The degree bounds in the form of the sector theorem.
  have hrowX' : ∀ k, #(univ.filter (HX k · ≠ 0)) ≤ r + r := fun k => (hrowX k).trans_eq (two_mul r)
  have hrowZ' : ∀ k, #(univ.filter (HZ k · ≠ 0)) ≤ r + r := fun k => (hrowZ k).trans_eq (two_mul r)
  have hgenX : ∀ q, #(univ.filter (q ∈ (fun g => univ.filter (HZ g · ≠ 0)) ·)) ≤ r := fun q => by
    simpa only [mem_filter, mem_univ, true_and] using hcolZ q
  have hgenZ : ∀ q, #(univ.filter (q ∈ (fun g => univ.filter (HX g · ≠ 0)) ·)) ≤ r := fun q => by
    simpa only [mem_filter, mem_univ, true_and] using hcolX q
  -- The stabilizers of each sector have zero syndrome.
  have hS0X : ∀ z ∈ LinearCode.ofGenerator HZ, HX *ᵥ z = 0 := fun z hz =>
    LinearCode.mem_ofCheck.1 (LinearCode.ofGenerator_le_ofCheck_iff.2
      (by simpa using congrArg transpose hcomm) hz)
  have hS0Z : ∀ z ∈ LinearCode.ofGenerator HX, HZ *ᵥ z = 0 := fun z hz =>
    LinearCode.mem_ofCheck.1 (LinearCode.ofGenerator_le_ofCheck_iff.2 hcomm hz)
  -- The union bound over the two sectors.
  refine (sum_filter_or_le h.nonneg _ _).trans ?_
  refine add_le_add ?_ ?_
  · rw [← sum_push_filter w Finset.toLeft (fun Φ =>
      LogicalErrorG (bdiag HX) (bstab (LinearCode.ofGenerator HZ)) decX (fun s => blin (Ms s))
          Φ.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError HX (LinearCode.ofGenerator HZ) decX (fun s => blin (Ms s))
          decX₁ m Φ)]
    exact blocks_gates_noisy_meas_threshold hr hS0X hdistX hkeyX hcolX hrowX' hgenX hrowZ' ht1 ht
      β Ms ha1 hd1 ha hd Meas decX hdecX decX₁ hdecX₁ (isLocalStochastic_toLeft h) fun _ => hp1 _
  · rw [← sum_push_filter w Finset.toRight (fun Φ =>
      LogicalErrorG (bdiag HZ) (bstab (LinearCode.ofGenerator HX)) decZ (fun s => blin (Ms s)ᵀ)
          Φ.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError HZ (LinearCode.ofGenerator HX) decZ (fun s => blin (Ms s)ᵀ)
          decZ₁ m Φ)]
    exact blocks_gates_noisy_meas_threshold hr hS0Z hdistZ hkeyZ hcolZ hrowZ' hgenZ hrowX' ht1 ht
      β (fun s => (Ms s)ᵀ) hd1 ha1 (fun s i => hd s i) (fun s j => ha s j) Meas decZ hdecZ decZ₁
      hdecZ₁ (isLocalStochastic_toRight h) fun _ => hp2 _

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 8192 in
/-- **Transversal CNOT circuits and transversal measurements with noisy read-out on blocks of
`hgp H H`, both Pauli sectors, for any code with the single-shot key.** Let `H : Matrix κ ι F2`
have bit and check degrees at most `r ≥ 1`, and let `hgp H H` satisfy `SingleShot.Key` with
`K = 5` below the width `W` and have `Z`-distance at least `W`. Take blocks `β`, block-linear
gates whose matrices `Ms s` have at most `a ≥ 1` nonzero entries per row and `d ≥ 1` per column,
and transversal measurements of block `m.2` after `m.1` rounds for `m ∈ Meas`. If the faults of
the rounds and of the read-out, in both sectors, are local stochastic with rates at most
`p_th(r, a, d)` and `p_th(r, d, a)`, then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a wrong
measured outcome or a final logical error in either sector has probability at most
`2 ((T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t)`
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1). This is
`css_blocks_gates_noisy_meas_threshold` for the checks of `hgp H H`. -/
theorem hgp_css_blocks_gates_noisy_meas_threshold {κ ι : Type*} [Fintype κ] [Fintype ι]
    [DecidableEq κ] [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {t T : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (β : Type) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) (Meas : Finset (Fin (T + 1) × β))
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    (decS₁ : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS₁ : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS₁ σ))
    {w : Finset (((Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι)))) ⊕ (Fin (T + 1) × (β × Qb κ ι))) ⊕
      ((Fin T × ((β × Qb κ ι) ⊕ (β × (ι × κ)))) ⊕ (Fin (T + 1) × (β × Qb κ ι)))) → ℝ}
    {p : ((Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι)))) ⊕ (Fin (T + 1) × (β × Qb κ ι))) ⊕
      ((Fin T × ((β × Qb κ ι) ⊕ (β × (ι × κ)))) ⊕ (Fin (T + 1) × (β × Qb κ ι))) → ℝ}
    (h : IsLocalStochastic w p) (hp1 : ∀ l, p l ≤ pthGate r a d)
    (hp2 : ∀ l, p l ≤ pthGate r d a) :
    ∑ Φ with ((LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
          (fun s => blin (Ms s)) Φ.toLeft.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError (hgpHX H H) (stab H) decS (fun s => blin (Ms s)) decS₁ m
          Φ.toLeft) ∨
      (LogicalErrorG (bdiag (hgpHZ H H)) (bstab (stabZ H))
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
          (fun s => blin (Ms s)ᵀ) Φ.toRight.toLeft ∨
        ∃ m ∈ Meas, NoisyMeasError (hgpHZ H H) (stabZ H)
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
          (fun s => blin (Ms s)ᵀ) (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁)
          m Φ.toRight)), w Φ ≤
      2 * (((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb κ ι) ⊕ (β × (κ × ι))) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
        #Meas * (2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  have hdist' := hdist
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist'
  have hcomm : hgpHZ H H * (hgpHX H H)ᵀ = 0 := by
    simpa using congrArg transpose (hgpHX_mul_hgpHZ_transpose H H)
  -- The phase-flip sector is the bit-flip sector relabelled by the swap of the two factors.
  refine (css_blocks_gates_noisy_meas_threshold hcomm hr (card_nbr_hgpHX_le hcn hrn)
    (fun k => (card_row_hgpHX_le hcn hrn k).trans_eq (two_mul r).symm)
    (hammingNorm_col_hgpHZ_le hcn hrn)
    (fun k => (hammingNorm_row_hgpHZ_le hcn hrn k).trans_eq (two_mul r).symm) hdist'
    (hgp_distZ hdist) hkey (hgp_keyZ hkey) ht1 ht β Ms ha1 hd1 ha hd Meas decS hdecS decS₁ hdecS₁
    _ (hgp_stopped_decR_blocks β hdecS) _ (hgp_stopped_decR hdecS₁) h hp1 hp2).trans_eq ?_
  rw [card_blocks_sum_prodComm, card_sum_prodComm]
  ring


-- The noise space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 8192 in
/-- **Transversal CNOT circuits and transversal measurements with noisy read-out on blocks of
hypergraph-product codes, both Pauli sectors.** For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` has a hypergraph product with at least
`(n - c b)²` logical qubits and both distances greater than `A`, such that the following holds.
Take blocks `β`, block-linear gates whose matrices `Ms s` have at most `a ≥ 1` nonzero entries per
row and `d ≥ 1` per column (`X` errors propagate by `Ms s`, `Z` errors by `(Ms s)ᵀ`), and
transversal measurements of block `m.2` after `m.1` rounds for `m ∈ Meas`. Decode the `X`-check
sector with stopped states `decS` of the blocks and `decS₁` of one block, and the `Z`-check
sector with the same decoders relabelled. If the faults of the rounds and of the read-out, in
both sectors, are local stochastic with rates at most `p_th(r, a, d)` and `p_th(r, d, a)`, then
for every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, a wrong measured outcome or a final logical error
in either sector has probability at most
`2 ((T + 1) · 2 |V_B| / (e Δ_G) · (1/2)^t + |Meas| · 2 |V| / (e Δ_G) · (1/2)^t)`. -/
theorem exists_hgp_css_blocks_gates_noisy_meas_threshold {b r c A : ℕ} (hc121 : 121 ≤ c)
    (hc : c ≤ r) (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ t T : ℕ, 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (Ms : ℕ → Matrix β β F2) (a d : ℕ), 1 ≤ a →
        1 ≤ d → (∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a) →
        (∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) →
      ∀ (Meas : Finset (Fin (T + 1) × β)),
      ∀ (decS : (BX β c b r → F2) → (BX β c b r → F2) × (BQ β c b r → F2)),
        (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
          Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
      ∀ (decS₁ : ((Fin c × Fin b) × (Fin b × Fin r) → F2) →
          ((Fin c × Fin b) × (Fin b × Fin r) → F2) × (Qb (Fin c × Fin b) (Fin b × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS₁ σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS₁ σ)) →
      ∀ (w : Finset (NX β c b r T ⊕ NZ β c b r T) → ℝ) (p : NX β c b r T ⊕ NZ β c b r T → ℝ),
        IsLocalStochastic w p → (∀ l, p l ≤ pthGate r a d) → (∀ l, p l ≤ pthGate r d a) →
        ∑ Φ with ((LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
              (fun s => blin (Ms s)) Φ.toLeft.toLeft ∨
            ∃ m ∈ Meas, NoisyMeasError (hgpHX H H) (stab H) decS (fun s => blin (Ms s)) decS₁ m
              Φ.toLeft) ∨
          (LogicalErrorG (bdiag (hgpHZ H H)) (bstab (stabZ H))
              (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
                (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
              (fun s => blin (Ms s)ᵀ) Φ.toRight.toLeft ∨
            ∃ m ∈ Meas, NoisyMeasError (hgpHZ H H) (stabZ H)
              (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
                (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
              (fun s => blin (Ms s)ᵀ) (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS₁)
              m Φ.toRight)), w Φ ≤
          2 * (((T : ℝ) + 1) * (2 * (Fintype.card (BQ β c b r ⊕ BX β c b r) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
            #Meas * (2 * (Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
              ((Fin c × Fin b) × (Fin b × Fin r))) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun t T ht1 ht β _ _ Ms a d ha1 hd1 ha hd Meas
    decS hdecS decS₁ hdecS₁ w p h hp1 hp2 => hgp_css_blocks_gates_noisy_meas_threshold (by omega)
      (key40 hUA40 hUB40) hdist (fun j => (hcn j).trans_le hc) (fun i => (hrn i).le) ht1 ht β Ms
      ha1 hd1 ha hd Meas decS hdecS decS₁ hdecS₁ h hp1 hp2⟩

end SingleShotCSS
