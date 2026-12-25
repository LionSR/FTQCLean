/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotSwapTransport

/-!
# Both Pauli sectors of the single-shot memory of a CSS code

The single-shot memory of `FTQCLean.FT.SingleShotMemory` decodes one Pauli sector: errors
detected by the checks `HX`, up to the stabilizers `S`. A CSS memory must also correct the other
sector. For a pair of CSS check matrices `HX`, `HZ` with `HZ HXᵀ = 0`, each sector is decoded by
the small-set-flip decoder, and the bound of `HGPSSF.memory_threshold` holds in both sectors; a
union bound adds the two. The `Z`-check sector of `hgp H H` is the `X`-check sector relabelled
(`FTQCLean.FT.HGPSingleShotSwapTransport`), so for `hgp H H` the bound is twice that of one
sector.

## Main statements

* `SingleShotCSS.css_memory_threshold`: a CSS memory for any pair of check matrices whose two
  sectors have the single-shot key.
* `SingleShotCSS.hgp_css_memory_threshold`: its instance on `hgp H H`, for any
  `H : Matrix κ ι F2` with the single-shot key.
* `SingleShotCSS.exists_hgp_css_memory_threshold`: **a CSS quantum memory.** Let the faults of
  both sectors (qubit and syndrome errors of each type, possibly correlated with each other) be
  local stochastic with rate at most `p_th(r)`. Decode each sector single-shot with the
  small-set-flip decoder. Then a logical error in either sector after `T` noisy rounds and a final
  perfect round has probability at most `2 (T + 1) · 2 |V| / (e Δ_G) · 2^{-t}`.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 1.
-/

open Finset Matrix Relation SingleShot SingleShotPerc

namespace SingleShotCSS

open HGPSSF

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 2048 in
/-- **A CSS quantum memory, both Pauli sectors decoded single-shot** (Fawzi–Grospellier–
Leverrier, arXiv:1808.03821, Theorem 1, per code). Let `HX : Matrix KX Q F2` and
`HZ : Matrix KZ Q F2` be check matrices with `HZ HXᵀ = 0`, every qubit in at most `r ≥ 1` checks
of each, every check on at most `2 r` qubits. Bit flips are detected by `HX` up to the span of the
rows of `HZ`, and decoded by small-set-flip runs whose flips are supported on rows of `HZ`; phase
flips symmetrically. Let both sectors satisfy `SingleShot.Key` with `K = 5` below the width `W`,
and let every vector of zero syndrome and weight below `W` be a stabilizer, in both sectors. Let
the faults of both sectors (`Φ.toLeft` for the checks `HX`, `Φ.toRight` for the checks `HZ`,
possibly correlated) be local stochastic with rates at most `p_th(r)`, the sectors decoded by the
stopped decoder states `decX` and `decZ`. Then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a
logical error in either sector after `T` noisy rounds and a final perfect round has probability at
most `(T + 1) · 2 |V^X| / (e Δ_G) · (1/2)^t + (T + 1) · 2 |V^Z| / (e Δ_G) · (1/2)^t`, where `V^X`
and `V^Z` are the qubits and the checks of `HX` and of `HZ`. -/
theorem css_memory_threshold {Q KX KZ : Type*} [Fintype Q] [Fintype KX] [Fintype KZ]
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
    {t T : ℕ} (ht1 : 1 ≤ t) (ht : (11 + 10 * r) * t ≤ W)
    (decX : (KX → F2) → (KX → F2) × (Q → F2))
    (hdecX : ∀ σ,
      ReflTransGen (Step HX (fun g => univ.filter (HZ g · ≠ 0)) 5) (σ, 0) (decX σ) ∧
        Terminal HX (fun g => univ.filter (HZ g · ≠ 0)) 5 (decX σ))
    (decZ : (KZ → F2) → (KZ → F2) × (Q → F2))
    (hdecZ : ∀ σ,
      ReflTransGen (Step HZ (fun g => univ.filter (HX g · ≠ 0)) 5) (σ, 0) (decZ σ) ∧
        Terminal HZ (fun g => univ.filter (HX g · ≠ 0)) 5 (decZ σ))
    {w : Finset ((Fin T × (Q ⊕ KX)) ⊕ (Fin T × (Q ⊕ KZ))) → ℝ}
    {p : (Fin T × (Q ⊕ KX)) ⊕ (Fin T × (Q ⊕ KZ)) → ℝ}
    (h : IsLocalStochastic w p) (hp : ∀ l, p l ≤ pth r) :
    ∑ Φ with (LogicalError HX (LinearCode.ofGenerator HZ) decX Φ.toLeft ∨
        LogicalError HZ (LinearCode.ofGenerator HX) decZ Φ.toRight), w Φ ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card (Q ⊕ KX) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) +
      ((T : ℝ) + 1) * (2 * (Fintype.card (Q ⊕ KZ) : ℝ) /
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
  · rw [← sum_push_filter w Finset.toLeft (LogicalError HX (LinearCode.ofGenerator HZ) decX)]
    exact memory_threshold hr hS0X hdistX hkeyX hcolX hrowX' hgenX hrowZ' ht1 ht decX hdecX
      (isLocalStochastic_toLeft h) fun _ => hp _
  · rw [← sum_push_filter w Finset.toRight (LogicalError HZ (LinearCode.ofGenerator HX) decZ)]
    exact memory_threshold hr hS0Z hdistZ hkeyZ hcolZ hrowZ' hgenZ hrowX' ht1 ht decZ hdecZ
      (isLocalStochastic_toRight h) fun _ => hp _

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 2048 in
/-- **A CSS quantum memory on the hypergraph product of one code** (Fawzi–Grospellier–Leverrier,
Theorem 1, per code). Let `H` have column and row weights at most `r`, let the small-set-flip
decoder of `hgp H H` satisfy the expansion key at width `W`, and let `hgp H H` have `Z`-distance at
least `W`. Let the faults of both sectors (`Φ.toLeft` for the `X`-checks `hgpHX H H`, `Φ.toRight`
for the `Z`-checks `hgpHZ H H`, possibly correlated) be local stochastic with rates at most
`p_th(r)`, the first sector decoded by `decS` and the second by the relabelled decoder `decR`.
Then for every `t ≥ 1` with `(11 + 10 r) t ≤ W`, a logical error in either sector after `T` noisy
rounds and a final perfect round has probability at most
`2 (T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. This is `css_memory_threshold` for the checks of
`hgp H H`. -/
theorem hgp_css_memory_threshold {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {t T : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (decS : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS σ))
    {w : Finset ((Fin T × (Qb κ ι ⊕ (κ × ι))) ⊕ (Fin T × (Qb κ ι ⊕ (ι × κ)))) → ℝ}
    {p : (Fin T × (Qb κ ι ⊕ (κ × ι))) ⊕ (Fin T × (Qb κ ι ⊕ (ι × κ))) → ℝ}
    (h : IsLocalStochastic w p) (hp : ∀ l, p l ≤ pth r) :
    ∑ Φ with (LogicalError (hgpHX H H) (stab H) decS Φ.toLeft ∨
        LogicalError (hgpHZ H H) (stabZ H)
          (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS) Φ.toRight), w Φ ≤
      2 * (((T : ℝ) + 1) * (2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  have hdist' := hdist
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist'
  -- The phase-flip sector is the bit-flip sector relabelled by the swap of the two factors.
  refine (css_memory_threshold (hgpHZ_mul_hgpHX_transpose H) hr
    (card_nbr_hgpHX_le hcn hrn)
    (fun k => (card_row_hgpHX_le hcn hrn k).trans_eq (two_mul r).symm)
    (hammingNorm_col_hgpHZ_le hcn hrn)
    (fun k => (hammingNorm_row_hgpHZ_le hcn hrn k).trans_eq (two_mul r).symm) hdist'
    (hgp_distZ hdist) hkey (hgp_keyZ hkey) ht1 ht decS hdecS _ (hgp_stopped_decR hdecS) h
    hp).trans_eq ?_
  rw [card_sum_prodComm]
  ring

-- The noise space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **A CSS quantum memory on hypergraph products of Gallager codes** (Fawzi–Grospellier–
Leverrier, Theorem 1). For `121 ≤ c ≤ r` and `4 · 36^r · r² · A ≤ n = b r`, some Gallager code
`H` (bit degree `c`, check degree `r`) has a hypergraph product with at least `(n - c b)²`
logical qubits and both distances greater than `A`, such that the following holds. The faults
`Φ` of both sectors are labelled by `Φ.toLeft` (qubit errors detected by the `X`-checks
`hgpHX H H`, and their syndrome errors) and `Φ.toRight` (qubit errors detected by the `Z`-checks
`hgpHZ H H`, and their syndrome errors). They may be correlated, and are local stochastic with
rates at most `p_th(r)`. The first sector is decoded by stopped small-set-flip states `decS`,
the second by the same decoder relabelled (`decR`). Then for every `t ≥ 1` with
`(11 + 10 r) t ≤ A + 1`, a logical error in either sector after `T` noisy rounds and a final
perfect round has probability at most `2 (T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem exists_hgp_css_memory_threshold {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ t T : ℕ, 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (decS : ((Fin c × Fin b) × (Fin b × Fin r) → F2) →
          ((Fin c × Fin b) × (Fin b × Fin r) → F2) × (Qb (Fin c × Fin b) (Fin b × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
          Terminal (hgpHX H H) (gen H) 5 (decS σ)) →
      ∀ (w : Finset ((Fin T × (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
            ((Fin c × Fin b) × (Fin b × Fin r)))) ⊕
          (Fin T × (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
            ((Fin b × Fin r) × (Fin c × Fin b))))) → ℝ)
        (p : (Fin T × (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
            ((Fin c × Fin b) × (Fin b × Fin r)))) ⊕
          (Fin T × (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
            ((Fin b × Fin r) × (Fin c × Fin b)))) → ℝ),
        IsLocalStochastic w p → (∀ l, p l ≤ pth r) →
        ∑ Φ with (LogicalError (hgpHX H H) (stab H) decS Φ.toLeft ∨
            LogicalError (hgpHZ H H) (stabZ H)
              (decR (Equiv.prodComm _ _) (hgpSwapEquiv _ _ _ _) decS) Φ.toRight), w Φ ≤
          2 * (((T : ℝ) + 1) * (2 * (Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
              ((Fin c × Fin b) × (Fin b × Fin r))) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t)) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun t T ht1 ht decS hdecS w p h hp =>
    hgp_css_memory_threshold (by omega) (key40 hUA40 hUB40) hdist (fun j => (hcn j).trans_le hc)
      (fun i => (hrn i).le) ht1 ht decS hdecS h hp⟩

end SingleShotCSS
