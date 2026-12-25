/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.SingleShotBlocks
import FTQCLean.FT.HGPSingleShotThreshold

/-!
# Transversal gates between blocks of hypergraph-product codes, with single-shot decoding

Several blocks of the hypergraph product `hgp H H` of a Gallager code `H` store logical qubits.
Between the rounds of noisy syndrome measurement, block-linear gates act on the blocks: a layer of
transversal CNOTs, or more generally `blin M` with at most `a` nonzero entries in each row and at
most `d` in each column of `M`. Each round is decoded once by the small-set-flip decoder.

This file fixes the auxiliary parameters of `SingleShotBlocks.blocks_memory_gates` and obtains an
explicit threshold `p_th(r, a, d) > 0`, depending only on the check degree `r` and on `a` and `d`
(`a = d = 2` for a layer of transversal CNOTs, `SingleShotBlocks.cnotMat_row_le`). Below it, the
`X` error after `T` rounds with gates and a final perfect round lies outside the stabilizers with
probability at most `(T + 1) · 2 |V| / (e Δ_G) · 2^{-t}`, where `V` are the qubits and checks of
all blocks and `(11 + 10 r) t ≤ A + 1`.

`blocks_gates_threshold` states this for any checks with the single-shot key at width `W`
(`(11 + 10 r) t ≤ W`) and bounded degrees; `hgp_blocks_gates_threshold` is its instance on one
hypergraph product `hgp H H`, and `exists_hgp_blocks_gates_threshold` instantiates it on Gallager
codes, with `W = A + 1`.

The constants: `q₀ = 1 / (4 e Δ_G)`, `M = 11 (1 + r)`, `σ = q₀^{2M} / (4 a)`,
`q = min(q₀, σ^d / (4 e))` and `p_th = min(q₀^{2M} / 4, q^{202})`.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 1 and Section 1.
-/

open Finset Matrix Relation SingleShot SingleShotPerc SingleShotBlocks

namespace HGPSSF

/- Mathlib's `Real.lt` is an unfoldable pattern-matching definition and real powers unfold
through `npowRec`, so checking a strict inequality involving `q ^ 202` can make Lean unfold the
power `202` times. Keep `<` on `ℝ` opaque in this file. -/
attribute [local irreducible] Real.instLT

/-- `σ = q₀^{2M} / (4 a)`. -/
noncomputable def gateSigma (r a : ℕ) : ℝ := thrQ₀ r ^ (2 * expM r) / (4 * a)

/-- `q = min(q₀, σ^d / (4 e))`. -/
noncomputable def gateQ (r a d : ℕ) : ℝ := min (thrQ₀ r) (gateSigma r a ^ d / (4 * Real.exp 1))

/-- **The threshold with gates** `p_th(r, a, d) = min(q₀^{2M} / 4, q^{202})`. -/
noncomputable def pthGate (r a d : ℕ) : ℝ := min (thrQ₀ r ^ (2 * expM r) / 4) (gateQ r a d ^ 202)

theorem gateSigma_pos {r a : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) : 0 < gateSigma r a := by
  have := thrQ₀_pos hr
  have : (0 : ℝ) < a := by exact_mod_cast ha
  unfold gateSigma
  positivity

theorem gateSigma_le_one {r a : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) : gateSigma r a ≤ 1 := by
  have h1 : thrQ₀ r ^ (2 * expM r) ≤ 1 := pow_le_one₀ (thrQ₀_pos hr).le (thrQ₀_le_one hr)
  have h2 : (1 : ℝ) ≤ a := by exact_mod_cast ha
  unfold gateSigma
  rw [div_le_one (by positivity)]
  linarith

theorem gateQ_pos {r a d : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) : 0 < gateQ r a d :=
  lt_min (thrQ₀_pos hr) (by have := gateSigma_pos hr ha; positivity)

theorem pthGate_pos {r a d : ℕ} (hr : 1 ≤ r) (ha : 1 ≤ a) : 0 < pthGate r a d :=
  lt_min (by have := thrQ₀_pos hr; positivity) (pow_pos (gateQ_pos hr ha) _)

/-- The numerical hypotheses of `blocks_memory_gates` at the threshold `pthGate r a d`, with the
cluster parameters `q₀ = thrQ₀ r` and `q = gateQ r a d` and the gate parameter
`σ = gateSigma r a`. -/
structure GateBounds (r a d : ℕ) : Prop where
  p_nonneg : 0 ≤ pthGate r a d
  q₀_nonneg : 0 ≤ thrQ₀ r
  q₀_le : thrQ₀ r ≤ 1
  q₀_lt : 2 * Real.exp 1 * (degG r : ℝ) * thrQ₀ r < 1
  q_nonneg : 0 ≤ gateQ r a d
  q_le : gateQ r a d ≤ 1
  q_lt : 2 * Real.exp 1 * (degG r : ℝ) * gateQ r a d < 1
  σ_nonneg : 0 ≤ gateSigma r a
  σ_le : gateSigma r a ≤ 1
  /-- The residual error of a round is within the gate parameter. -/
  residual : 2 * Real.exp 1 * gateQ r a d / (1 - 2 * Real.exp 1 * (degG r : ℝ) * gateQ r a d) ≤
    gateSigma r a ^ d
  /-- The gates leave room for the fresh faults. -/
  gate_add : √((a : ℝ) * gateSigma r a) + √(pthGate r a d) ≤ thrQ₀ r ^ ((1 + 2 * 5) * (1 + r))
  sqrt_p_le : √(pthGate r a d) ≤ thrQ₀ r ^ ((1 + 2 * 5) * (1 + r))
  sqrt_p_le_q : √(pthGate r a d) ≤ gateQ r a d ^ (20 * 5 + 1)

theorem gateBounds {r a d : ℕ} (hr : 1 ≤ r) (ha1 : 1 ≤ a) : GateBounds r a d := by
  set q₀ := thrQ₀ r
  set σ := gateSigma r a
  set q := gateQ r a d
  have hq₀0 : 0 < q₀ := thrQ₀_pos hr
  have hq₀1 : q₀ ≤ 1 := thrQ₀_le_one hr
  have hσ0 : 0 < σ := gateSigma_pos hr ha1
  have hσ1 : σ ≤ 1 := gateSigma_le_one hr ha1
  have hq0 : 0 < q := gateQ_pos hr ha1
  have hqq₀ : q ≤ q₀ := min_le_left _ _
  have hq1 : q ≤ 1 := hqq₀.trans hq₀1
  have hx₀ : 2 * Real.exp 1 * (degG r : ℝ) * q₀ = 1 / 2 := two_e_deg_thrQ₀ hr
  have hx : 2 * Real.exp 1 * (degG r : ℝ) * q ≤ 1 / 2 := by
    rw [← hx₀]
    gcongr
  have hqM : 0 ≤ q₀ ^ expM r / 2 := by positivity
  have hsq : q₀ ^ (2 * expM r) / 4 = (q₀ ^ expM r / 2) ^ 2 := by ring
  have hpthQ : Real.sqrt (pthGate r a d) ≤ q₀ ^ expM r / 2 :=
    sqrt_le_of_le_sq hqM (hsq ▸ min_le_left _ _)
  have hpthD : Real.sqrt (pthGate r a d) ≤ q ^ 101 := by
    refine sqrt_le_of_le_sq (by positivity) ?_
    rw [← pow_mul]
    exact min_le_right _ _
  -- The gate parameter.
  have haσ : Real.sqrt ((a : ℝ) * σ) ≤ q₀ ^ expM r / 2 := by
    refine sqrt_le_of_le_sq hqM (le_of_eq ?_)
    have : (0 : ℝ) < a := by exact_mod_cast ha1
    simp only [σ, gateSigma]
    field_simp
    ring
  -- The residual parameter.
  have hρσ : 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (degG r : ℝ) * q) ≤ σ ^ d := by
    have hden : 1 / 2 ≤ 1 - 2 * Real.exp 1 * (degG r : ℝ) * q := by linarith
    have hq' : q ≤ σ ^ d / (4 * Real.exp 1) := min_le_right _ _
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    calc 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (degG r : ℝ) * q)
        ≤ 2 * Real.exp 1 * q / (1 / 2) := by gcongr
      _ = 4 * Real.exp 1 * q := by ring
      _ ≤ 4 * Real.exp 1 * (σ ^ d / (4 * Real.exp 1)) := by gcongr
      _ = σ ^ d := by field_simp
  have eM : expM r = (1 + 2 * 5) * (1 + r) := by unfold expM; ring
  rw [eM] at haσ hpthQ hqM
  exact ⟨(pthGate_pos hr ha1).le, hq₀0.le, hq₀1, by linarith, hq0.le, hq1, by linarith, hσ0.le, hσ1,
    hρσ, by linarith, by linarith, hpthD⟩

/-- **Transversal gates between blocks of a code with the single-shot key, with single-shot
decoding** (Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1 and Section 1, per code).
Let the checks `HX : Matrix κ Q F2` and the generator supports `G` have degrees at most `r ≥ 1`:
every qubit in at most `r` checks and `r` generators, every check and every generator on at most
`2 r` qubits. Let the stabilizers `S` have zero syndrome, let every vector of zero syndrome and
weight below `W` lie in `S`, and let `HX` satisfy the good-flip hypothesis `SingleShot.Key` with
`K = 5` below `W`. Take any finite set `β` of blocks, block-linear gates `blin (Ms s)` with at
most `a ≥ 1` nonzero entries per row and `d ≥ 1` per column, every `t ≥ 1` with
`(11 + 10 r) t ≤ W`, and stopped decoder states `decS`. If the spacetime faults are local
stochastic with rates at most `p_th(r, a, d)`, the `X` error after `T` rounds with gates and a
final perfect round lies outside the stabilizers with probability at most
`(T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem blocks_gates_threshold {κ Q ι : Type*} [Fintype κ] [Fintype Q] [Fintype ι]
    [DecidableEq κ] [DecidableEq Q] {HX : Matrix κ Q F2} {G : ι → Finset Q}
    {S : Submodule F2 (Q → F2)} {r W : ℕ} (hr : 1 ≤ r) (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S 5 W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ r) (hrow : ∀ k, #(univ.filter (HX k · ≠ 0)) ≤ r + r)
    (hgen : ∀ q, #(univ.filter (q ∈ G ·)) ≤ r) (hsize : ∀ i, #(G i) ≤ r + r) {t T : ℕ}
    (ht1 : 1 ≤ t) (ht : (11 + 10 * r) * t ≤ W) (β : Type*) [Fintype β] [DecidableEq β]
    (Ms : ℕ → Matrix β β F2) {a d : ℕ} (ha1 : 1 ≤ a) (hd1 : 1 ≤ d)
    (ha : ∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a)
    (hd : ∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d)
    (decS : (β × κ → F2) → (β × κ → F2) × (β × Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (bdiag HX) (bgen G) 5) (σ, 0) (decS σ) ∧
      Terminal (bdiag HX) (bgen G) 5 (decS σ))
    {w : Finset (Fin T × ((β × Q) ⊕ (β × κ))) → ℝ} {p : Fin T × ((β × Q) ⊕ (β × κ)) → ℝ}
    (h : IsLocalStochastic w p) (hp : ∀ l, p l ≤ pthGate r a d) :
    ∑ Φ with LogicalErrorG (bdiag HX) (bstab S) decS (fun s => blin (Ms s)) Φ, w Φ ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card ((β × Q) ⊕ (β × κ)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  classical
  set q₀ := thrQ₀ r
  set σ := gateSigma r a
  set q := gateQ r a d
  have hq₀0 : 0 < q₀ := thrQ₀_pos hr
  have hq₀1 : q₀ ≤ 1 := thrQ₀_le_one hr
  have hσ0 : 0 < σ := gateSigma_pos hr ha1
  have hσ1 : σ ≤ 1 := gateSigma_le_one hr ha1
  have hq0 : 0 < q := gateQ_pos hr ha1
  have hqq₀ : q ≤ q₀ := min_le_left _ _
  have hq1 : q ≤ 1 := hqq₀.trans hq₀1
  have hx₀ : 2 * Real.exp 1 * (degG r : ℝ) * q₀ = 1 / 2 := two_e_deg_thrQ₀ hr
  have hx : 2 * Real.exp 1 * (degG r : ℝ) * q ≤ 1 / 2 := by
    rw [← hx₀]
    gcongr
  have hx0 : 0 ≤ 2 * Real.exp 1 * (degG r : ℝ) * q := by positivity
  have hpth0 : 0 < pthGate r a d := pthGate_pos hr ha1
  have hqM : 0 ≤ q₀ ^ expM r / 2 := by positivity
  have hpQ : ∀ s x, p (s, .inl x) ≤ pthGate r a d := fun s x => hp _
  have hpD : ∀ s k, p (s, .inr k) ≤ pthGate r a d := fun s k => hp _
  have hsq : q₀ ^ (2 * expM r) / 4 = (q₀ ^ expM r / 2) ^ 2 := by ring
  have hpthQ : Real.sqrt (pthGate r a d) ≤ q₀ ^ expM r / 2 :=
    sqrt_le_of_le_sq hqM (hsq ▸ min_le_left _ _)
  have hpthD : Real.sqrt (pthGate r a d) ≤ q ^ 101 := by
    refine sqrt_le_of_le_sq (by positivity) ?_
    rw [← pow_mul]
    exact min_le_right _ _
  -- The gate parameter.
  have haσ : Real.sqrt ((a : ℝ) * σ) ≤ q₀ ^ expM r / 2 := by
    refine sqrt_le_of_le_sq hqM (le_of_eq ?_)
    have : (0 : ℝ) < a := by exact_mod_cast ha1
    simp only [σ, gateSigma]
    field_simp
    ring
  -- The residual parameter.
  have hρσ : 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (degG r : ℝ) * q) ≤ σ ^ d := by
    have hden : 1 / 2 ≤ 1 - 2 * Real.exp 1 * (degG r : ℝ) * q := by linarith
    have hq' : q ≤ σ ^ d / (4 * Real.exp 1) := min_le_right _ _
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    calc 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (degG r : ℝ) * q)
        ≤ 2 * Real.exp 1 * q / (1 / 2) := by gcongr
      _ = 4 * Real.exp 1 * q := by ring
      _ ≤ 4 * Real.exp 1 * (σ ^ d / (4 * Real.exp 1)) := by gcongr
      _ = σ ^ d := by field_simp
  have eD : degG r = r * (r + r) + r * (r + r) + r + (r + r) := rfl
  have eM : expM r = (1 + 2 * 5) * (1 + r) := by unfold expM; ring
  rw [eD] at hx₀ hx hρσ
  rw [eM] at haσ hpthQ
  have hq₀M : 0 ≤ q₀ ^ ((1 + 2 * 5) * (1 + r)) := by positivity
  have ht' : (1 + 2 * 5 * (r + 1)) * t ≤ W := by
    have : 1 + 2 * 5 * (r + 1) = 11 + 10 * r := by ring
    rw [this]
    exact ht
  have hG1 : 1 ≤ r * (r + r) + r * (r + r) + r + (r + r) := by
    have := degG_pos hr
    rwa [eD] at this
  have hbound := blocks_memory_gates (K := 5) (Δ := r) hS0 hdist hkey hcol ht' ht1
    (card_neighborFinset_le hcol hrow hgen hsize) hG1 decS hdecS Ms ha1 hd1 ha hd h hpth0.le
    hpth0.le hpQ hpD hq₀0.le hq₀1 (by linarith) hq0.le hq1 (by linarith) hσ0.le hσ1 hρσ
    (by linarith) (by linarith) hpthD
  refine hbound.trans_eq ?_
  rw [eD, hx₀]
  ring

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 2048 in
/-- **Transversal gates between blocks of the hypergraph product of one code, with single-shot
decoding** (Fawzi–Grospellier–Leverrier, Theorem 1 and Section 1, per code). Let `H` have column
and row weights at most `r`, let the small-set-flip decoder of `hgp H H` satisfy the expansion key
at width `W`, and let `hgp H H` have `Z`-distance at least `W`. Take any finite set `β` of blocks,
block-linear gates `blin (Ms s)` with at most `a ≥ 1` nonzero entries per row and `d ≥ 1` per
column, every `t ≥ 1` with `(11 + 10 r) t ≤ W`, and stopped decoder states `decS`. If the
spacetime faults are local stochastic with rates at most `p_th(r, a, d)`, the `X` error after `T`
rounds with gates and a final perfect round lies outside the stabilizers with probability at most
`(T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. This is `blocks_gates_threshold` for `hgp H H`.
-/
theorem hgp_blocks_gates_threshold {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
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
    {w : Finset (Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι)))) → ℝ}
    {p : Fin T × ((β × Qb κ ι) ⊕ (β × (κ × ι))) → ℝ}
    (h : IsLocalStochastic w p) (hp : ∀ l, p l ≤ pthGate r a d) :
    ∑ Φ with LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
        (fun s => blin (Ms s)) Φ, w Φ ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb κ ι) ⊕ (β × (κ × ι))) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  have hdist' := hdist
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist'
  exact blocks_gates_threshold hr (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist' hkey
    (card_nbr_hgpHX_le hcn hrn) (card_row_hgpHX_le hcn hrn) (card_gensOf_le hcn hrn)
    (card_gen_le hcn hrn) ht1 ht β Ms ha1 hd1 ha hd decS hdecS h hp

-- The noise space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 2048 in
/-- **Transversal gates between blocks of hypergraph-product codes, with single-shot decoding**
(a step toward Fawzi–Grospellier–Leverrier, Theorem 1 and Section 1). For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` (bit degree `c`, check degree `r`) has a
hypergraph product with at least `(n - c b)²` logical qubits and both distances greater than `A`,
such that the following holds. Take any finite set `β` of blocks, block-linear gates `blin (Ms s)`
whose matrices have at most `a ≥ 1` nonzero entries per row and `d ≥ 1` per column (a layer of
transversal CNOTs has `a = d = 2`), every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, every number `T` of
rounds and every choice `decS` of stopped decoder states of the blocks. If the spacetime faults
are local stochastic with rates at most `p_th(r, a, d) > 0`, the `X` error after `T` rounds with
gates and a final perfect round lies outside the stabilizers with probability at most
`(T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem exists_hgp_blocks_gates_threshold {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
    (hA : 4 * 36 ^ r * r ^ 2 * A ≤ b * r) :
    ∃ H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2,
      (∀ q, #(cn H q) = c) ∧ (∀ i, #(rn H i) = r) ∧
      (b * r - c * b) ^ 2 ≤ (CSSCode.hgp H H).toStabCode.numLogical ∧
      (CSSCode.hgp H H).XDistGE (A + 1) ∧ (CSSCode.hgp H H).ZDistGE (A + 1) ∧
      ∀ t T : ℕ, 1 ≤ t → (11 + 10 * r) * t ≤ A + 1 →
      ∀ (β : Type) [Fintype β] [DecidableEq β] (Ms : ℕ → Matrix β β F2) (a d : ℕ), 1 ≤ a →
        1 ≤ d → (∀ s i, #(univ.filter fun j => Ms s i j ≠ 0) ≤ a) →
        (∀ s j, #(univ.filter fun i => Ms s i j ≠ 0) ≤ d) →
      ∀ (decS : (β × ((Fin c × Fin b) × (Fin b × Fin r)) → F2) →
          (β × ((Fin c × Fin b) × (Fin b × Fin r)) → F2) ×
            (β × Qb (Fin c × Fin b) (Fin b × Fin r) → F2)),
        (∀ σ, ReflTransGen (Step (bdiag (hgpHX H H)) (bgen (gen H)) 5) (σ, 0) (decS σ) ∧
          Terminal (bdiag (hgpHX H H)) (bgen (gen H)) 5 (decS σ)) →
      ∀ (w : Finset (Fin T × ((β × Qb (Fin c × Fin b) (Fin b × Fin r)) ⊕
          (β × ((Fin c × Fin b) × (Fin b × Fin r))))) → ℝ)
        (p : Fin T × ((β × Qb (Fin c × Fin b) (Fin b × Fin r)) ⊕
          (β × ((Fin c × Fin b) × (Fin b × Fin r)))) → ℝ),
        IsLocalStochastic w p → (∀ l, p l ≤ pthGate r a d) →
        ∑ Φ with LogicalErrorG (bdiag (hgpHX H H)) (bstab (stab H)) decS
            (fun s => blin (Ms s)) Φ, w Φ ≤
          ((T : ℝ) + 1) * (2 * (Fintype.card ((β × Qb (Fin c × Fin b) (Fin b × Fin r)) ⊕
              (β × ((Fin c × Fin b) × (Fin b × Fin r)))) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun t T ht1 ht β _ _ Ms a d ha1 hd1 ha hd decS
    hdecS w p h hp => hgp_blocks_gates_threshold (by omega) (key40 hUA40 hUB40) hdist
      (fun j => (hcn j).trans_le hc) (fun i => (hrn i).le) ht1 ht β Ms ha1 hd1 ha hd decS hdecS
      h hp⟩

end HGPSSF
