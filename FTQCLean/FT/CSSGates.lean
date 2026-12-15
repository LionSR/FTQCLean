/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotSwapTransport

/-!
# Transversal CNOT circuits on blocks of a CSS code: both Pauli sectors

A transversal CNOT from block `c` to block `t` copies `X` errors from the control to the target
and `Z` errors from the target to the control. On the blocks, `X` errors propagate by the
block-linear map of a matrix `M` and `Z` errors by that of its transpose `Mᵀ`
(`SingleShotCSS.cnotMat_transpose`). For a pair of CSS check matrices `HX`, `HZ` with
`HZ HXᵀ = 0`, each sector is decoded by the small-set-flip decoder, and the bound of
`HGPSSF.blocks_gates_threshold` holds in both sectors, with the gates `Ms s` in the `X` sector and
the transposed gates in the `Z` sector. The two sectors may have correlated faults; a union bound
adds the two bounds. The `Z`-check sector of the blocks of `hgp H H` is the `X`-check sector
relabelled inside each block (`FTQCLean.FT.HGPSingleShotSwapTransport`), so for `hgp H H` the
bound is twice that of one sector.

## Main statements

* `SingleShotCSS.css_blocks_gates_threshold`: both sectors of blocks of a CSS code with
  block-linear gates, for any pair of check matrices whose two sectors have the single-shot key.
* `SingleShotCSS.hgp_css_blocks_gates_threshold`: its instance on `hgp H H`, for any
  `H : Matrix κ ι F2` with the single-shot key.
* `SingleShotCSS.exists_hgp_css_blocks_gates_threshold`: both sectors of blocks of `hgp H H` with
  block-linear gates, below `min(p_th(r, a, d), p_th(r, d, a))`, for Gallager codes `H`.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 1 and Section 1.
-/

open Finset Matrix Relation SingleShot SingleShotPerc SingleShotBlocks

namespace SingleShotCSS

open HGPSSF

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 2048 in
/-- **Transversal CNOT circuits on blocks of a CSS code, both Pauli sectors decoded single-shot**
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1 and Section 1, per code). Let
`HX : Matrix KX Q F2` and `HZ : Matrix KZ Q F2` be check matrices with `HZ HXᵀ = 0`, every qubit
in at most `r ≥ 1` checks of each, every check on at most `2 r` qubits. Bit flips are detected by
`HX` up to the span of the rows of `HZ`, and decoded by small-set-flip runs whose flips are
supported on rows of `HZ`; phase flips symmetrically. Let both sectors satisfy `SingleShot.Key`
with `K = 5` below the width `W`, and let every vector of zero syndrome and weight below `W` be a
stabilizer, in both sectors. Take blocks `β` and block-linear gates whose matrices `Ms s` have at
most `a ≥ 1` nonzero entries per row and `d ≥ 1` per column (`X` errors propagate by `Ms s`, `Z`
errors by `(Ms s)ᵀ`), and stopped decoder states `decX`, `decZ` of the blocks, one per sector. If
the faults of both sectors, which may be correlated, are local stochastic with rates at most
`p_th(r, a, d)` and `p_th(r, d, a)`, then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a logical
error in either sector after `T` rounds with gates and a final perfect round has probability at
most `(T + 1) · 2 |V^X| / (e Δ_G) · (1/2)^t + (T + 1) · 2 |V^Z| / (e Δ_G) · (1/2)^t`, where `V^X`
and `V^Z` are the qubits and the checks of `HX` and of `HZ` on all blocks. -/
theorem css_blocks_gates_threshold {Q KX KZ : Type*} [Fintype Q] [Fintype KX] [Fintype KZ]
    [DecidableEq Q] [DecidableEq KX] [DecidableEq KZ]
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
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d)
    (decX : (β × KX → F2) → (β × KX → F2) × (β × Q → F2))
    (hdecX : ∀ σ,
      ReflTransGen (Step (bdiag HX) (bgen fun g => univ.filter (HZ g · ≠ 0)) 5) (σ, 0) (decX σ) ∧
        Terminal (bdiag HX) (bgen fun g => univ.filter (HZ g · ≠ 0)) 5 (decX σ))
    (decZ : (β × KZ → F2) → (β × KZ → F2) × (β × Q → F2))
    (hdecZ : ∀ σ,
      ReflTransGen (Step (bdiag HZ) (bgen fun g => univ.filter (HX g · ≠ 0)) 5) (σ, 0) (decZ σ) ∧
        Terminal (bdiag HZ) (bgen fun g => univ.filter (HX g · ≠ 0)) 5 (decZ σ))
    {w : Finset ((Fin T × ((β × Q) ⊕ (β × KX))) ⊕ (Fin T × ((β × Q) ⊕ (β × KZ)))) → ℝ}
    {p : (Fin T × ((β × Q) ⊕ (β × KX))) ⊕ (Fin T × ((β × Q) ⊕ (β × KZ))) → ℝ}
    (h : IsLocalStochastic w p) (hp1 : ∀ l, p l ≤ pthGate r a d)
    (hp2 : ∀ l, p l ≤ pthGate r d a) :
    ∑ Φ with (LogicalErrorG (bdiag HX) (bstab (LinearCode.ofGenerator HZ)) decX
          (fun s => blin (Ms s)) Φ.toLeft ∨
        LogicalErrorG (bdiag HZ) (bstab (LinearCode.ofGenerator HX)) decZ
          (fun s => blin (Ms s)ᵀ) Φ.toRight), w Φ ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card ((β × Q) ⊕ (β × KX)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
      ((T : ℝ) + 1) * (2 * (Fintype.card ((β × Q) ⊕ (β × KZ)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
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
  · rw [← sum_push_filter w Finset.toLeft (LogicalErrorG (bdiag HX)
      (bstab (LinearCode.ofGenerator HZ)) decX fun s => blin (Ms s))]
    exact blocks_gates_threshold hr hS0X hdistX hkeyX hcolX hrowX' hgenX hrowZ' ht1 ht β Ms ha1
      hd1 ha hd decX hdecX (isLocalStochastic_toLeft h) fun _ => hp1 _
  · rw [← sum_push_filter w Finset.toRight (LogicalErrorG (bdiag HZ)
      (bstab (LinearCode.ofGenerator HX)) decZ fun s => blin (Ms s)ᵀ)]
    exact blocks_gates_threshold hr hS0Z hdistZ hkeyZ hcolZ hrowZ' hgenZ hrowX' ht1 ht β
      (fun s => (Ms s)ᵀ) hd1 ha1 (fun s i => hd s i) (fun s j => ha s j) decZ hdecZ
      (isLocalStochastic_toRight h) fun _ => hp2 _

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 2048 in
/-- **Transversal CNOT circuits on blocks of the hypergraph product of one code, both Pauli
sectors** (Fawzi–Grospellier–Leverrier, Theorem 1 and Section 1, per code). Let `H` have column
and row weights at most `r`, let the small-set-flip decoder of `hgp H H` satisfy the expansion key
at width `W`, and let `hgp H H` have `Z`-distance at least `W`. The `X` errors propagate by
`blin (Ms s)` and the `Z` errors by `blin (Ms s)ᵀ`, where `Ms s` has at most `a ≥ 1` nonzero
entries per row and `d ≥ 1` per column. The faults of both sectors may be correlated and are
local stochastic with rates at most `p_th(r, a, d)` and `p_th(r, d, a)`. Then for every `t ≥ 1`
with `(11 + 10 r) t ≤ W`, a logical error in either sector after `T` rounds with gates and a final
perfect round has probability at most `2 (T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. This is
`css_blocks_gates_threshold` for the checks of `hgp H H`. -/
theorem hgp_css_blocks_gates_threshold {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {t T : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (β : Type*) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d)
    (decS : (β × (κ × ι) → F2) → (β × (κ × ι) → F2) × (β × Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ))
    {w : Finset ((Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι)))) ⊕
      (Fin T × ((β × Qb κ ι) ⊕ (β × (ι × κ))))) → ℝ}
    {p : (Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι)))) ⊕
      (Fin T × ((β × Qb κ ι) ⊕ (β × (ι × κ)))) → ℝ}
    (h : IsLocalStochastic w p) (hp1 : ∀ l, p l ≤ pthGate r a d)
    (hp2 : ∀ l, p l ≤ pthGate r d a) :
    ∑ Φ with (LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
          (fun s => blin (Ms s)) Φ.toLeft ∨
        LogicalErrorG (bdiag (hgpHZ H H)) (bstab (stabZ H))
          (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
            (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
          (fun s => blin (Ms s)ᵀ) Φ.toRight), w Φ ≤
      2 * (((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb κ ι) ⊕ (β × (κ × ι))) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  have hdist' := hdist
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist'
  -- The phase-flip sector is the bit-flip sector relabelled by the swap of the two factors.
  refine (css_blocks_gates_threshold (hgpHZ_mul_hgpHX_transpose H) hr
    (card_nbr_hgpHX_le hcn hrn)
    (fun k => (card_row_hgpHX_le hcn hrn k).trans_eq (two_mul r).symm)
    (hammingNorm_col_hgpHZ_le hcn hrn)
    (fun k => (hammingNorm_row_hgpHZ_le hcn hrn k).trans_eq (two_mul r).symm) hdist'
    (hgp_distZ hdist) hkey (hgp_keyZ hkey) ht1 ht β Ms ha1 hd1 ha hd decS hdecS _
    (hgp_stopped_decR_blocks β hdecS) h hp1 hp2).trans_eq ?_
  rw [card_blocks_sum_prodComm]
  ring

-- The noise space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **Transversal CNOT circuits on blocks of hypergraph-product codes, both Pauli sectors**
(Fawzi–Grospellier–Leverrier, Theorem 1 and Section 1). For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` has a hypergraph product with at least
`(n - c b)²` logical qubits and both distances greater than `A`, such that the following holds.
Take blocks `β` and block-linear gates whose matrices `Ms s` have at most `a ≥ 1` nonzero entries
per row and `d ≥ 1` per column (a layer of transversal CNOTs: `a = d = 2`). The `X` errors
propagate by `blin (Ms s)` and the `Z` errors by `blin (Ms s)ᵀ`. The faults of both sectors may be
correlated and are local stochastic with rates at most `p_th(r, a, d)` and `p_th(r, d, a)`. Decode
the `X`-check sector with stopped states `decS` and the `Z`-check sector with the same decoder
relabelled. Then for every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, a logical error in either sector
after `T` rounds with gates and a final perfect round has probability at most
`2 (T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem exists_hgp_css_blocks_gates_threshold {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ t T : ℕ, 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (Ms : ℕ → Matrix β β F2) (a d : ℕ), 1 ≤ a →
        1 ≤ d → (∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a) →
        (∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) →
      ∀ (decS : (BX β c b r → F2) → (BX β c b r → F2) × (BQ β c b r → F2)),
        (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
          Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
      ∀ (w : Finset ((Fin T × (BQ β c b r ⊕ BX β c b r)) ⊕
          (Fin T × (BQ β c b r ⊕ BZ β c b r))) → ℝ)
        (p : (Fin T × (BQ β c b r ⊕ BX β c b r)) ⊕ (Fin T × (BQ β c b r ⊕ BZ β c b r)) → ℝ),
        IsLocalStochastic w p → (∀ l, p l ≤ pthGate r a d) → (∀ l, p l ≤ pthGate r d a) →
        ∑ Φ with (LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
              (fun s => blin (Ms s)) Φ.toLeft ∨
            LogicalErrorG (bdiag (hgpHZ H H)) (bstab (stabZ H))
              (decR (Equiv.prodCongr (Equiv.refl β) (Equiv.prodComm _ _))
                (Equiv.prodCongr (Equiv.refl β) (hgpSwapEquiv _ _ _ _)) decS)
              (fun s => blin (Ms s)ᵀ) Φ.toRight), w Φ ≤
          2 * (((T : ℝ) + 1) * (2 * (Fintype.card (BQ β c b r ⊕ BX β c b r) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun t T ht1 ht β _ _ Ms a d ha1 hd1 ha hd decS hdecS
    w p h hp1 hp2 => hgp_css_blocks_gates_threshold (by omega) (key40 hUA40 hUB40) hdist
      (fun j => (hcn j).trans_le hc) (fun i => (hrn i).le) ht1 ht β Ms ha1 hd1 ha hd decS hdecS
      h hp1 hp2⟩

end SingleShotCSS
