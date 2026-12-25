/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotRandom

/-!
# A threshold for the single-shot memory on hypergraph products of Gallager codes

`HGPSSF.exists_hgp_single_shot_memory` bounds the probability of a logical error under
conditions on auxiliary parameters `q₀` and `q`. This file fixes them, depending only on the
check degree `r`, and so obtains an explicit **threshold** `p_th(r) > 0`. If the qubit errors
and the syndrome errors of every round have rates at most `p_th(r)` (local stochastic noise over
spacetime, not necessarily independent), then a logical error after `T` noisy rounds and a final
perfect round has probability at most

  `(T + 1) · 2 |V| / (e Δ_G) · 2^{-t}`,  `Δ_G = 4 r² + 3 r`,

for every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, where `A` is linear in the length `n` of the
classical code. The number of rounds can therefore be any polynomial in `n` while the logical
error stays exponentially small in `n`.

The constants: `M = 11 (1 + r)`, `q₀ = 1 / (4 e Δ_G)` (so that `2 e Δ_G q₀ = 1/2`),
`q = min(q₀, q₀^{2M} / (16 e))` and `p_th = min(q₀^{2M} / 4, q^{202})`.

The threshold theorem is `memory_threshold`, for any checks `HX` with the single-shot key and
bounded degrees; `hgp_memory_threshold` is its instance on `hgp H H` for any `H : Matrix κ ι F2`
with the single-shot key, and `exists_hgp_memory_threshold` its instance on a Gallager code.

Source: O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
quantum expander codes*, arXiv:1808.03821, Theorem 1.
-/

open Finset Matrix Relation SingleShot SingleShotPerc

namespace HGPSSF

/- Mathlib's `Real.lt` is an unfoldable pattern-matching definition and real powers unfold
through `npowRec`, so checking a strict inequality involving `q ^ 202` can make Lean unfold the
power `202` times. Keep `<` on `ℝ` opaque in this file. -/
attribute [local irreducible] Real.instLT

/-- The degree bound `4 r² + 3 r` of the cluster graph. -/
def degG (r : ℕ) : ℕ := r * (r + r) + r * (r + r) + r + (r + r)

/-- The exponent `M = 11 (1 + r)` of the cluster bound. -/
def expM (r : ℕ) : ℕ := 11 * (1 + r)

/-- `q₀ = 1 / (4 e Δ_G)`. -/
noncomputable def thrQ₀ (r : ℕ) : ℝ := 1 / (4 * Real.exp 1 * (degG r : ℝ))

/-- `q = min(q₀, q₀^{2M} / (16 e))`. -/
noncomputable def thrQ (r : ℕ) : ℝ := min (thrQ₀ r) (thrQ₀ r ^ (2 * expM r) / (16 * Real.exp 1))

/-- **The threshold** `p_th = min(q₀^{2M} / 4, q^{202})`. -/
noncomputable def pth (r : ℕ) : ℝ := min (thrQ₀ r ^ (2 * expM r) / 4) (thrQ r ^ 202)

theorem degG_pos {r : ℕ} (hr : 1 ≤ r) : 1 ≤ degG r := by unfold degG; omega

theorem thrQ₀_pos {r : ℕ} (hr : 1 ≤ r) : 0 < thrQ₀ r := by
  have : (1 : ℝ) ≤ degG r := by exact_mod_cast degG_pos hr
  unfold thrQ₀
  positivity

theorem thrQ₀_le_one {r : ℕ} (hr : 1 ≤ r) : thrQ₀ r ≤ 1 := by
  have h1 : (1 : ℝ) ≤ degG r := by exact_mod_cast degG_pos hr
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
  unfold thrQ₀
  rw [div_le_one (by positivity)]
  nlinarith

theorem two_e_deg_thrQ₀ {r : ℕ} (hr : 1 ≤ r) :
    2 * Real.exp 1 * (degG r : ℝ) * thrQ₀ r = 1 / 2 := by
  have h1 : (0 : ℝ) < degG r := by exact_mod_cast degG_pos hr
  unfold thrQ₀
  field_simp
  ring

theorem thrQ_pos {r : ℕ} (hr : 1 ≤ r) : 0 < thrQ r :=
  lt_min (thrQ₀_pos hr) (by have := thrQ₀_pos hr; positivity)

theorem pth_pos {r : ℕ} (hr : 1 ≤ r) : 0 < pth r :=
  lt_min (by have := thrQ₀_pos hr; positivity) (pow_pos (thrQ_pos hr) _)

theorem sqrt_le_of_le_sq {x y : ℝ} (hy : 0 ≤ y) (h : x ≤ y ^ 2) : Real.sqrt x ≤ y := by
  calc Real.sqrt x ≤ Real.sqrt (y ^ 2) := Real.sqrt_le_sqrt h
    _ = y := Real.sqrt_sq hy

/-- **A threshold for the single-shot memory on a code with the single-shot key**
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1). Let the checks `HX : Matrix κ Q F2`
and the generator supports `G` have degrees at most `r ≥ 1`: every qubit in at most `r` checks
and `r` generators, every check and every generator on at most `2 r` qubits. Let the stabilizers
`S` have zero syndrome, let every vector of zero syndrome and weight below `W` lie in `S`, and let
`HX` satisfy the good-flip hypothesis `SingleShot.Key` with `K = 5` below `W`. For every `t ≥ 1`
with `(11 + 10 r) t ≤ W`, every number `T` of rounds, every choice `decS` of stopped decoder
states, and every local stochastic distribution of spacetime faults whose qubit and
syndrome-error rates are at most `p_th(r) > 0`, a logical error after `T` noisy rounds and a final
perfect round has probability at most `(T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem memory_threshold {κ Q ι : Type*} [Fintype κ] [Fintype Q] [Fintype ι] [DecidableEq κ]
    [DecidableEq Q] {HX : Matrix κ Q F2} {G : ι → Finset Q} {S : Submodule F2 (Q → F2)}
    {r W : ℕ} (hr : 1 ≤ r) (hS0 : ∀ z ∈ S, HX *ᵥ z = 0)
    (hdist : ∀ x, HX *ᵥ x = 0 → hammingNorm x < W → x ∈ S) (hkey : Key HX G S 5 W)
    (hcol : ∀ q, #(FlipDecoder.nbr HX q) ≤ r) (hrow : ∀ k, #(univ.filter (HX k · ≠ 0)) ≤ r + r)
    (hgen : ∀ q, #(univ.filter (q ∈ G ·)) ≤ r) (hsize : ∀ i, #(G i) ≤ r + r) {t T : ℕ}
    (ht1 : 1 ≤ t) (ht : (11 + 10 * r) * t ≤ W) (decS : (κ → F2) → (κ → F2) × (Q → F2))
    (hdecS : ∀ σ, ReflTransGen (Step HX G 5) (σ, 0) (decS σ) ∧ Terminal HX G 5 (decS σ))
    {w : Finset (Fin T × (Q ⊕ κ)) → ℝ} {p : Fin T × (Q ⊕ κ) → ℝ}
    (h : IsLocalStochastic w p) (hp : ∀ l, p l ≤ pth r) :
    ∑ Φ with LogicalError HX S decS Φ, w Φ ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card (Q ⊕ κ) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  classical
  set q₀ := thrQ₀ r
  set q := thrQ r
  have hq₀0 : 0 < q₀ := thrQ₀_pos hr
  have hq₀1 : q₀ ≤ 1 := thrQ₀_le_one hr
  have hq0 : 0 < q := thrQ_pos hr
  have hqq₀ : q ≤ q₀ := min_le_left _ _
  have hq1 : q ≤ 1 := hqq₀.trans hq₀1
  have hx₀ : 2 * Real.exp 1 * (degG r : ℝ) * q₀ = 1 / 2 := two_e_deg_thrQ₀ hr
  have hx : 2 * Real.exp 1 * (degG r : ℝ) * q ≤ 1 / 2 := by
    rw [← hx₀]
    gcongr
  have hx0 : 0 ≤ 2 * Real.exp 1 * (degG r : ℝ) * q := by positivity
  have hpth0 : 0 < pth r := pth_pos hr
  have hqM : 0 ≤ q₀ ^ expM r / 2 := by positivity
  -- The rates.
  have hpQ : ∀ s x, p (s, .inl x) ≤ pth r := fun s x => hp _
  have hpD : ∀ s k, p (s, .inr k) ≤ pth r := fun s k => hp _
  have hsq : q₀ ^ (2 * expM r) / 4 = (q₀ ^ expM r / 2) ^ 2 := by ring
  have hpthQ : Real.sqrt (pth r) ≤ q₀ ^ expM r / 2 :=
    sqrt_le_of_le_sq hqM (hsq ▸ min_le_left _ _)
  have hpthD : Real.sqrt (pth r) ≤ q ^ 101 := by
    refine sqrt_le_of_le_sq (by positivity) ?_
    rw [← pow_mul]
    exact min_le_right _ _
  -- The residual parameter.
  have hρ : Real.sqrt (2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (degG r : ℝ) * q)) ≤
      q₀ ^ expM r / 2 := by
    refine sqrt_le_of_le_sq hqM ?_
    have hden : 1 / 2 ≤ 1 - 2 * Real.exp 1 * (degG r : ℝ) * q := by linarith
    have hq' : q ≤ q₀ ^ (2 * expM r) / (16 * Real.exp 1) := min_le_right _ _
    have he : 0 < Real.exp 1 := Real.exp_pos 1
    calc 2 * Real.exp 1 * q / (1 - 2 * Real.exp 1 * (degG r : ℝ) * q)
        ≤ 2 * Real.exp 1 * q / (1 / 2) := by gcongr
      _ = 4 * Real.exp 1 * q := by ring
      _ ≤ 4 * Real.exp 1 * (q₀ ^ (2 * expM r) / (16 * Real.exp 1)) := by gcongr
      _ = (q₀ ^ expM r / 2) ^ 2 := by field_simp; ring
  have eD : degG r = r * (r + r) + r * (r + r) + r + (r + r) := rfl
  have eM : expM r = (1 + 2 * 5) * (1 + r) := by unfold expM; ring
  rw [eD] at hx₀ hx hρ
  rw [eM] at hρ hpthQ
  have hq₀M : 0 ≤ q₀ ^ ((1 + 2 * 5) * (1 + r)) := by positivity
  have ht' : (1 + 2 * 5 * (r + 1)) * t ≤ W := by
    have : 1 + 2 * 5 * (r + 1) = 11 + 10 * r := by ring
    rw [this]
    exact ht
  have hG1 : 1 ≤ r * (r + r) + r * (r + r) + r + (r + r) := by
    have := degG_pos hr
    rwa [eD] at this
  have hbound := single_shot_memory (K := 5) (Δ := r) hS0 hdist hkey hcol ht' ht1
    (card_neighborFinset_le hcol hrow hgen hsize) hG1 decS hdecS h hpth0.le hpth0.le hpQ hpD
    hq₀0.le hq₀1 (by linarith) hq0.le hq1 (by linarith) (by linarith) (by linarith) hpthD
  refine hbound.trans_eq ?_
  rw [eD, hx₀]
  ring

-- The noise space is a nested sum of products.
set_option synthInstance.maxSize 1024 in
/-- **A threshold for the single-shot memory on `hgp H H`, for any code with the single-shot
key** (Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1). Let `H : Matrix κ ι F2` have
bit and check degrees at most `r ≥ 1`, and let `hgp H H` satisfy `SingleShot.Key` with `K = 5`
below the width `W` and have `Z`-distance at least `W`. For every `t ≥ 1` with
`(11 + 10 r) t ≤ W`, every number `T` of rounds, every choice `decS` of stopped decoder states,
and every local stochastic distribution of spacetime faults whose qubit and syndrome-error rates
are at most `p_th(r) > 0`, a logical error after `T` noisy rounds and a final perfect round has
probability at most `(T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. This is `memory_threshold` for
`hgp H H`. -/
theorem hgp_memory_threshold {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] {H : Matrix κ ι F2} {r W : ℕ} (hr : 1 ≤ r)
    (hkey : Key (hgpHX H H) (gen H) (stab H) 5 W) (hdist : (CSSCode.hgp H H).ZDistGE W)
    (hcn : ∀ j, #(cn H j) ≤ r) (hrn : ∀ i, #(rn H i) ≤ r) {t T : ℕ} (ht1 : 1 ≤ t)
    (ht : (11 + 10 * r) * t ≤ W) (decS : (κ × ι → F2) → (κ × ι → F2) × (Qb κ ι → F2))
    (hdecS : ∀ σ, ReflTransGen (Step (hgpHX H H) (gen H) 5) (σ, 0) (decS σ) ∧
      Terminal (hgpHX H H) (gen H) 5 (decS σ))
    {w : Finset (Fin T × (Qb κ ι ⊕ (κ × ι))) → ℝ} {p : Fin T × (Qb κ ι ⊕ (κ × ι)) → ℝ}
    (h : IsLocalStochastic w p) (hp : ∀ l, p l ≤ pth r) :
    ∑ Φ with LogicalError (hgpHX H H) (stab H) decS Φ, w Φ ≤
      ((T : ℝ) + 1) * (2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
          (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  have hdist' := hdist
  simp only [CSSCode.hgp, CSSCode.zDistGE_ofCheck_iff] at hdist'
  exact memory_threshold hr (fun z hz => hgpHX_mulVec_of_mem_stab hz) hdist' hkey
    (card_nbr_hgpHX_le hcn hrn) (card_row_hgpHX_le hcn hrn) (card_gensOf_le hcn hrn)
    (card_gen_le hcn hrn) ht1 ht decS hdecS h hp

-- The noise space is a nested sum of products of `Fin` types.
set_option synthInstance.maxSize 1024 in
/-- **A threshold for the single-shot memory on hypergraph products of Gallager codes**
(a step toward Fawzi–Grospellier–Leverrier, Theorem 1). For `121 ≤ c ≤ r` and
`4 · 36^r · r² · A ≤ n = b r`, some Gallager code `H` (bit degree `c`, check degree `r`) has a
hypergraph product with at least `(n - c b)²` logical qubits and both distances greater than `A`,
such that the following holds. For every `t ≥ 1` with `(11 + 10 r) t ≤ A + 1`, every number `T` of
rounds, every choice `decS` of stopped decoder states, and every local stochastic distribution of
spacetime faults whose qubit and syndrome-error rates are at most `p_th(r) > 0`, a logical error
after `T` noisy rounds and a final perfect round has probability at most
`(T + 1) · 2 |V| / (e Δ_G) · (1/2)^t`. -/
theorem exists_hgp_memory_threshold {b r c A : ℕ} (hc121 : 121 ≤ c) (hc : c ≤ r)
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
      ∀ (w : Finset (Fin T × (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
          ((Fin c × Fin b) × (Fin b × Fin r)))) → ℝ)
        (p : Fin T × (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
          ((Fin c × Fin b) × (Fin b × Fin r))) → ℝ),
        IsLocalStochastic w p → (∀ l, p l ≤ pth r) →
        ∑ Φ with LogicalError (hgpHX H H) (stab H) decS Φ, w Φ ≤
          ((T : ℝ) + 1) * (2 * (Fintype.card (Qb (Fin c × Fin b) (Fin b × Fin r) ⊕
              ((Fin c × Fin b) × (Fin b × Fin r))) : ℝ) /
              (Real.exp 1 * (degG r : ℝ)) * (1 / 2) ^ t) := by
  obtain ⟨H, hcn, hrn, hrate, hdistX, hdist, hUA40, hUB40⟩ :=
    exists_gallager_uniq40 (b := b) hc121 hc hA
  exact ⟨H, hcn, hrn, hrate, hdistX, hdist, fun t T ht1 ht decS hdecS w p h hp =>
    hgp_memory_threshold (by omega) (key40 hUA40 hUB40) hdist (fun j => (hcn j).trans_le hc)
      (fun i => (hrn i).le) ht1 ht decS hdecS h hp⟩

end HGPSSF
