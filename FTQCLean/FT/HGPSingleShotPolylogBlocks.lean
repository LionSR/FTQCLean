/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotOverheadMeas

/-!
# Gottesman's block architecture with single-shot decoding

Gottesman's constant-overhead scheme stores `W` logical qubits in about `W / k` blocks of a code
with `k` logical qubits, where the block size grows only polylogarithmically in `W`. This file
proves that architecture with the hypergraph-product codes of `FTQCLean.FT.HGPSingleShotFamily`
and single-shot decoding. For every large `W` we pick the block index `m = q (⌊log₂ W⌋ + 1)`,
with `q = ⌈β⌉ + 2`, and `B = ⌊W / k_m⌋ + 1` blocks. Then:

* the `B` blocks hold at least `W` logical qubits;
* for any fixed `η > 0`, they use at most `(1 + η) (r² + c²) / (r - c)² · W` data qubits;
* each block has at most `K₀ (⌊log₂ W⌋ + 1)²` data qubits;
* every circuit of transversal CNOTs and noisy transversal measurements on these blocks, of depth
  `T ≤ A W^β`, under composite circuit noise below threshold, fails with probability at most `ε`.

In `FTQCLean.FT.HGPSingleShotOverheadMeas` the number of blocks is at most polynomial in the
block size. Here it is not: `B` is about `W / log² W`, and the failure bound
`2^{-m} = W^{-q}` beats it.

## Main statements

* `SingleShotCSS.exists_css_polylog_blocks_gates_meas`.

Sources:
* D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
  Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Section 5;
* O. Fawzi, A. Grospellier, A. Leverrier, *Constant overhead quantum fault-tolerance with
  quantum expander codes*, arXiv:1808.03821, Theorem 1.
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF

namespace SingleShotCSS

/-- The data qubits of block `m` grow quadratically in `m`. -/
theorem famN_le_sq (c r m q L : ℕ) (hm : m ≤ q * (L + 1)) :
    famN c r m ≤ (4 * 36 ^ r * r ^ 2 * (11 + 10 * r) * (q + 1)) ^ 2 * (r ^ 2 + c ^ 2) *
      (L + 1) ^ 2 := by
  have h1 : m + 1 ≤ (q + 1) * (L + 1) := by nlinarith
  have h2 : famN c r m = (4 * 36 ^ r * r ^ 2 * (11 + 10 * r) * (m + 1)) ^ 2 * (r ^ 2 + c ^ 2) := by
    unfold famN famB
    ring
  rw [h2]
  calc (4 * 36 ^ r * r ^ 2 * (11 + 10 * r) * (m + 1)) ^ 2 * (r ^ 2 + c ^ 2)
      ≤ (4 * 36 ^ r * r ^ 2 * (11 + 10 * r) * ((q + 1) * (L + 1))) ^ 2 * (r ^ 2 + c ^ 2) := by
        gcongr
    _ = _ := by ring

/-- A multiple of `(⌊log₂ W⌋ + 1)²` is at most `δ W` for all large `W`. -/
theorem exists_log_sq_le (K : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ W₀ : ℕ, ∀ W ≥ W₀, (K : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ 2 ≤ δ * W := by
  have h0 : 0 < δ / (2 * (K + 1)) := by positivity
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)).eventually
      (Iic_mem_nhds h0))
  refine ⟨2 ^ L₀, fun W hW => ?_⟩
  have hW0 : W ≠ 0 := by have := Nat.one_le_two_pow (n := L₀); omega
  have h := hL₀ (Nat.log 2 W + 1) (Nat.le_succ_of_le (Nat.le_log_of_pow_le (by norm_num) hW))
  have h2 : (2 : ℝ) ^ Nat.log 2 W ≤ W := by exact_mod_cast Nat.pow_log_le_self 2 hW0
  rw [div_le_iff₀ (by positivity)] at h
  push_cast at h
  calc (K : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ 2
      ≤ (K + 1) * (δ / (2 * (K + 1)) * 2 ^ (Nat.log 2 W + 1)) := by gcongr; linarith
    _ = δ * 2 ^ Nat.log 2 W := by rw [pow_succ]; field_simp
    _ ≤ δ * W := by gcongr

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
-- The proof carries the large failure statement of the blocks through a long arithmetic argument.
set_option linter.longDeclaration false in
/-- **Gottesman's block architecture with single-shot decoding.** Let `121 ≤ c < r`. There are
Gallager codes `H m` whose hypergraph products have at least `k_m` logical qubits and both
distances greater than `A_m`, such that the following holds. Fix gate degrees `a, d ≥ 1`, a
schedule depth `S`, a composite-fault structure `(s, K')`, a rate
`0 ≤ p ≤ min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))`, a polynomial `A W^β` and a
target `ε > 0`, and let `η > 0`. Then there is a constant `K₀` such that every large number `W` of
logical qubits fits in `B` blocks of some `hgp (H m) (H m)`, `W ≤ B k_m`, with at most
`(1 + η) (r² + c²) / (r - c)² · W` data qubits in all and at most `K₀ (⌊log₂ W⌋ + 1)²` data
qubits per block, and for every number `T ≤ A W^β` of rounds every circuit with block-linear gates
and noisy transversal measurements on these blocks fails with probability at most `ε`
(`GatesMeasBound`). -/
theorem exists_css_polylog_blocks_gates_meas {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) :
    ∃ H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2,
      (∀ m, (∀ q, #(cn (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r)) ∧
      (∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical) ∧
      (∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1)) ∧
      ∀ (S s K' a d : ℕ) {p A β ε η : ℝ}, 1 ≤ s → 1 ≤ K' → 1 ≤ a → 1 ≤ d → 0 ≤ p →
        p ≤ pcompGate r a d S s K' → p ≤ pcompGate r d a S s K' → 0 ≤ A → 0 ≤ β → 0 < ε → 0 < η →
      ∃ K₀ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (H m) (H m)).toStabCode.numLogical ∧
        ((B * famN c r m : ℕ) : ℝ) ≤ (1 + η) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) / ((r : ℝ) - c) ^ 2 * W ∧
        famN c r m ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (W : ℝ) ^ β → GatesMeasBound (H m) S T B a d s K' p ε := by
  have hr : 1 ≤ r := by omega
  have hex := fun m => exists_hgp_css_circuit_blocks_gates_noisy_meas_threshold (b := famB r m)
    (A := famA r m) hc121 hcr.le (famA_le r m hr)
  choose H hcn hrn hrate hdX hdZ hmem using hex
  have hk : ∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical := fun m => by
    refine le_trans (le_of_eq ?_) (hrate m)
    unfold famK
    rw [Nat.mul_sub, mul_comm c]
  refine ⟨H, fun m => ⟨hcn m, hrn m⟩, hk, fun m => ⟨hdX m, hdZ m⟩,
    fun S s K' a d p A β ε η hs1 hK1 ha1 hd1 hp0 hpX hpZ hA hβ hε hη => ?_⟩
  -- The exponent `q` and the block-size constant `K₀`.
  set q := ⌈β⌉₊ + 2 with hq
  set K₀ := (4 * 36 ^ r * r ^ 2 * (11 + 10 * r) * (q + 1)) ^ 2 * (r ^ 2 + c ^ 2) with hK₀
  -- The block size `N` is at most `δ W`.
  obtain ⟨W₁, hW₁⟩ := exists_log_sq_le K₀
    (lt_min (lt_min one_pos hη) (by positivity : 0 < ε / (16 * (A + 1))))
  refine ⟨K₀, W₁ + 1, fun W hW => ?_⟩
  set L := Nat.log 2 W
  have hW2L : W < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) W
  set m := q * (L + 1) with hm
  have hNK : famN c r m ≤ K₀ * (L + 1) ^ 2 := famN_le_sq c r m q L le_rfl
  have hW1 : (1 : ℝ) ≤ W := by exact_mod_cast (by omega : 1 ≤ W)
  have hW0r : (0 : ℝ) ≤ W := zero_le_one.trans hW1
  have hNδ : (famN c r m : ℝ) ≤ min (min 1 η) (ε / (16 * (A + 1))) * W :=
    le_trans (by exact_mod_cast hNK) (hW₁ W (by omega))
  have hNmin : (famN c r m : ℝ) ≤ min 1 η * W :=
    hNδ.trans (mul_le_mul_of_nonneg_right (min_le_left _ _) hW0r)
  have hNW : famN c r m ≤ W := by
    have : (famN c r m : ℝ) ≤ W := hNmin.trans (mul_le_of_le_one_left hW0r (min_le_left 1 η))
    exact_mod_cast this
  have hNη : (famN c r m : ℝ) ≤ η * W :=
    hNmin.trans (mul_le_mul_of_nonneg_right (min_le_right 1 η) hW0r)
  have hkm : famK c r m ≤ W := (famK_le_famN c r m).trans hNW
  have hk0 : 0 < famK c r m := famK_pos hcr m
  set k := famK c r m
  obtain ⟨B, hBdef⟩ : ∃ B, B = W / k + 1 := ⟨_, rfl⟩
  refine ⟨m, B, ?_, ?_, hNK, fun T hT => ?_⟩
  · -- Enough logical qubits.
    have h1 : W < W / k * k + k := Nat.lt_div_mul_add hk0
    calc W ≤ B * k := by rw [hBdef, add_mul, one_mul]; omega
      _ ≤ B * (CSSCode.hgp (H m) (H m)).toStabCode.numLogical := Nat.mul_le_mul_left _ (hk m)
  · -- Constant overhead.
    have hrc : (0 : ℝ) < ((r : ℝ) - c) ^ 2 := by
      have : (c : ℝ) < r := by exact_mod_cast hcr
      exact pow_pos (sub_pos.2 this) 2
    have hBk1 : B * k ≤ W + k := by
      have := Nat.div_mul_le_self W k
      rw [hBdef, add_mul, one_mul]
      omega
    have hBk' : ((B * k : ℕ) : ℝ) ≤ W + k := by exact_mod_cast hBk1
    have hkη : (k : ℝ) ≤ η * W := by
      have : (k : ℝ) ≤ famN c r m := by exact_mod_cast famK_le_famN c r m
      exact this.trans hNη
    rw [div_mul_eq_mul_div, le_div_iff₀ hrc]
    have hN := famN_mul c r m hcr.le
    push_cast at hBk' ⊢
    calc (B : ℝ) * famN c r m * ((r : ℝ) - c) ^ 2 = (B : ℝ) * k * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) := by
          rw [mul_assoc, hN]
          ring
      _ ≤ (W + k) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) := by gcongr
      _ ≤ (W + η * W) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) := by gcongr
      _ = (1 + η) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) * W := by ring
  -- The failure probability.
  intro Ms hrowM hcolM Meas τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ w hw ad
    had0 had1
  refine (hmem m S (m + 1) T s K' (by omega) (famA_add_one r m).ge hs1 hK1 (Fin B) Ms a d ha1 hd1
    hrowM hcolM Meas τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ w p hw hp0 hpX hpZ
    ad had0 had1).trans ?_
  set N : ℝ := (famN c r m : ℝ)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hC : 2 * (Fintype.card (BQ (Fin B) c (famB r m) r ⊕ BX (Fin B) c (famB r m) r) : ℝ) /
      (Real.exp 1 * (degG r : ℝ)) ≤ B * (4 * N) := card_noise_blocks_div_le B c hr m
  have hcard1 : 2 * (Fintype.card (QG c (famB r m) r ⊕ KX c (famB r m) r) : ℝ) /
      (Real.exp 1 * (degG r : ℝ)) ≤ 4 * N := card_noise_div_le c hr m
  have hMeas : (#Meas : ℝ) ≤ ((T : ℝ) + 1) * B := by
    have h1 : #Meas ≤ (T + 1) * B := by
      have := card_le_univ Meas
      rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    exact_mod_cast h1
  have hh : (0 : ℝ) ≤ (1 / 2) ^ (m + 1) := by positivity
  -- `(T + 1) B ≤ 2 (A + 1) W^(q - 1)`.
  have hWβ : (W : ℝ) ^ β ≤ (W : ℝ) ^ (⌈β⌉₊) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hW1 (Nat.le_ceil β)
  have hWc : (1 : ℝ) ≤ (W : ℝ) ^ (⌈β⌉₊) := one_le_pow₀ hW1
  have hT1 : (T : ℝ) + 1 ≤ (A + 1) * (W : ℝ) ^ (⌈β⌉₊) := by
    have := mul_le_mul_of_nonneg_left hWβ hA
    calc (T : ℝ) + 1 ≤ A * (W : ℝ) ^ (⌈β⌉₊) + (W : ℝ) ^ (⌈β⌉₊) := by
          linarith only [hT, this, hWc]
      _ = (A + 1) * (W : ℝ) ^ (⌈β⌉₊) := by ring
  have hB2 : (B : ℝ) ≤ 2 * W := by
    have : B ≤ 2 * W := by
      have := Nat.div_le_self W k
      rw [hBdef]
      omega
    exact_mod_cast this
  have hTB : ((T : ℝ) + 1) * B ≤ 2 * (A + 1) * (W : ℝ) ^ (⌈β⌉₊ + 1) := by
    rw [pow_succ]
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    calc ((T : ℝ) + 1) * B ≤ ((A + 1) * (W : ℝ) ^ (⌈β⌉₊)) * (2 * W) :=
          mul_le_mul hT1 hB2 hB0 (by positivity)
      _ = _ := by ring
  -- `W^q (1/2)^(m+1) ≤ 1/2`.
  have hWq : (W : ℝ) ^ q ≤ 2 ^ m := by
    have h : W ^ q < 2 ^ m := by
      calc W ^ q < (2 ^ (L + 1)) ^ q := Nat.pow_lt_pow_left hW2L (by omega)
        _ = 2 ^ m := by rw [← pow_mul, mul_comm]
    exact_mod_cast h.le
  have hhalf : (W : ℝ) ^ q * (1 / 2) ^ (m + 1) ≤ 1 / 2 := by
    calc (W : ℝ) ^ q * (1 / 2) ^ (m + 1) ≤ 2 ^ m * (1 / 2) ^ (m + 1) := by gcongr
      _ = 1 / 2 := by rw [pow_succ, ← mul_assoc, ← mul_pow]; norm_num
  have hNε : 16 * (A + 1) * N ≤ ε * W := by
    have h := hNδ.trans (mul_le_mul_of_nonneg_right (min_le_right _ _) hW0r)
    rwa [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm] at h
  have hY0 : 0 ≤ 2 * (Fintype.card (QG c (famB r m) r ⊕ KX c (famB r m) r) : ℝ) /
      (Real.exp 1 * (degG r : ℝ)) :=
    div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (by positivity)
  generalize 2 * (Fintype.card (BQ (Fin B) c (famB r m) r ⊕ BX (Fin B) c (famB r m) r) : ℝ) /
    (Real.exp 1 * (degG r : ℝ)) = X at hC ⊢
  generalize 2 * (Fintype.card (QG c (famB r m) r ⊕ KX c (famB r m) r) : ℝ) /
    (Real.exp 1 * (degG r : ℝ)) = Y at hcard1 hY0 ⊢
  generalize (1 / 2 : ℝ) ^ (m + 1) = h at hh hhalf ⊢
  generalize (#Meas : ℝ) = M at hMeas ⊢
  clear_value N
  have hT0 : (0 : ℝ) ≤ (T : ℝ) + 1 := by positivity
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have hP := mul_nonneg hT0 hB0
  calc 2 * (((T : ℝ) + 1) * (X * h) + M * (Y * h))
      ≤ 2 * ((T + 1) * (B * (4 * N) * h) + (T + 1) * B * (4 * N * h)) := by gcongr
    _ = (T + 1) * B * (16 * N * h) := by ring
    _ ≤ 2 * (A + 1) * (W : ℝ) ^ (⌈β⌉₊ + 1) * (16 * N * h) := by gcongr
    _ = 2 * (W : ℝ) ^ (⌈β⌉₊ + 1) * h * (16 * (A + 1) * N) := by ring
    _ ≤ 2 * (W : ℝ) ^ (⌈β⌉₊ + 1) * h * (ε * W) := by gcongr
    _ = 2 * ε * (W ^ q * h) := by rw [hq]; ring
    _ ≤ 2 * ε * (1 / 2) := by gcongr
    _ = ε := by ring

end SingleShotCSS
