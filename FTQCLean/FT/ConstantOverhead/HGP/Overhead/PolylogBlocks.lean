/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.OverheadMeas
import FTQCLean.FT.ConstantOverhead.SingleShot.Family
import FTQCLean.FT.ConstantOverhead.HGP.Overhead.Scale

/-!
# Gottesman's block architecture with single-shot decoding

Gottesman's constant-overhead scheme stores `W` logical qubits in about `W / k` blocks of a code
with `k` logical qubits, of block size between `W^α` and `2 W^{α'}` for constants `α, α' < 1`
(`arXiv:1310.2984v3`, §7, lines 633–651, where the number `W` of logical qubits of the computation
is called `k`). This file takes blocks whose size grows only polylogarithmically, and proves that
architecture with the hypergraph-product codes of `FTQCLean.FT.ConstantOverhead.HGP.Family` and
single-shot decoding. The statements separate a count `W` (the logical qubits, against which the
space is measured) from a scale `V` (the block index and the number of rounds), related by
`SingleShotCSS.Scale c e ε V W` of `FTQCLean.FT.ConstantOverhead.HGP.Overhead.Scale`. For such
`V, W` we pick the block index `m = q (⌊log₂ V⌋ + 1)`, with `q = ⌈β⌉ + 2`, and `B = ⌊W / k_m⌋ + 1`
blocks. Then:

* the `B` blocks hold at least `W` logical qubits;
* for any fixed `η > 0`, they use at most `(1 + η) (r² + c²) / (r - c)² · W` data qubits;
* each block has at most `K₀ (⌊log₂ V⌋ + 1)²` data qubits;
* every circuit of transversal CNOTs and noisy transversal measurements on these blocks, of depth
  `T ≤ A V^β`, under composite circuit noise below threshold, fails with probability at most `ε`.

In `FTQCLean.FT.ConstantOverhead.HGP.Overhead.OverheadMeas` the number of blocks is at most
polynomial in the block size. Here it is not: `B` is about `W / log² V`, and the failure bound
`2^{-m} = V^{-q}` beats it once `V` is large against `log² V / ε`.

The argument uses only the properties bundled in `SingleShotCSSFamily` (degree bound `D`,
single-shot key at a width `≥ (11 + 10 D) (m + 1)`, rate `R`, overhead constant `Ω`, block size
`O((m + 1)²)`), so it is proved once for any such family, with data qubits at most
`(1 + η) / R · W` and all qubits, data and syndrome ancillas, at most `(1 + η) Ω W`. The Gallager
codes are an instance (`SingleShotCSS.gallagerSSFamily`), with `D = r`,
`R = (r - c)² / (r² + c²)` and `Ω = (r + c)² / (r - c)²`.

## Main statements

* `SingleShotCSSFamily.polylog_blocks_gates_meas`: the architecture for any family.
* `SingleShotCSS.card_total`, `SingleShotCSS.card_total_mul`: the qubits of one Gallager block,
  data and ancillas.
* `SingleShotCSS.exists_gallager_ss`, `SingleShotCSS.gallagerSSFamily`: the Gallager family.
* `SingleShotCSS.gallager_data_le`, `SingleShotCSS.gallager_total_le`,
  `SingleShotCSS.gallager_block_le`: the bounds of the family theorem in Gallager form.
* `SingleShotCSS.exists_css_polylog_blocks_gates_meas_total`,
  `SingleShotCSS.exists_css_polylog_blocks_gates_meas`: its instance on the Gallager family, with
  and without the syndrome ancillas in the count.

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

/-- `(1/2)^(m+1) · 2^m = 1/2`. -/
theorem half_pow_succ_mul (m : ℕ) : (1 / 2 : ℝ) ^ (m + 1) * 2 ^ m = 1 / 2 := by
  rw [pow_succ, mul_right_comm, ← mul_pow]
  norm_num

/-- A block of `hgp H H` with `H : Matrix (Fin c × Fin b) (Fin b × Fin r) F2` has
`b² (r + c)²` qubits: data qubits and the ancillas of both check types. -/
theorem card_total (c b r : ℕ) :
    Fintype.card (QG c b r) + Fintype.card (KX c b r) + Fintype.card (KZ c b r) =
      b ^ 2 * (r + c) ^ 2 := by
  simp only [QG, KX, KZ, Qb, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
  ring

/-- The qubits of block `m`, data and ancillas, are `(r + c)² / (r² + c²)` times its data
qubits. -/
theorem card_total_mul (c r m : ℕ) :
    ((Fintype.card (QG c (famB r m) r) + Fintype.card (KX c (famB r m) r) +
        Fintype.card (KZ c (famB r m) r) : ℕ) : ℝ) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) =
      (famN c r m : ℝ) * ((r : ℝ) + c) ^ 2 := by
  rw [card_total]
  unfold famN
  push_cast
  ring

/-- Block `m` of the Gallager family has `famN c r m` data qubits. -/
theorem card_qb_famN (c r m : ℕ) :
    Fintype.card (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) = famN c r m :=
  card_qubits c (famB r m) r

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

private theorem polylog_blocks_fail_le {κ ι : Type} [Fintype κ] [Fintype ι]
    {D T B V m q : ℕ} {A β ε : ℝ} (hr : 1 ≤ D) (hA : 0 ≤ A)
    (hW1 : (1 : ℝ) ≤ V) (hW2L : V < 2 ^ (Nat.log 2 V + 1))
    (hq : q = ⌈β⌉₊ + 2) (hm : m = q * (Nat.log 2 V + 1))
    (hT : (T : ℝ) ≤ A * (V : ℝ) ^ β) (hB2 : (B : ℝ) ≤ 2 * V)
    (hNε : 16 * (A + 1) * (Fintype.card (Qb κ ι) : ℝ) ≤ ε * V)
    (Meas : Finset (Fin (T + 1) × Fin B)) :
    2 * (((T : ℝ) + 1) * (2 * (Fintype.card ((Fin B × Qb κ ι) ⊕ (Fin B × (κ × ι))) : ℝ) /
        (Real.exp 1 * (degG D : ℝ)) * (1 / 2 : ℝ) ^ (m + 1)) +
      (#Meas : ℝ) * (2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
        (Real.exp 1 * (degG D : ℝ)) * (1 / 2 : ℝ) ^ (m + 1))) ≤ ε := by
  set N : ℝ := (Fintype.card (Qb κ ι) : ℝ)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have hdeg : (1 : ℝ) ≤ Real.exp 1 * (degG D : ℝ) := by
    have h1 : (1 : ℝ) ≤ degG D := by exact_mod_cast degG_pos hr
    have h2 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp (by norm_num)
    nlinarith
  have hP : (Fintype.card (κ × ι) : ℝ) ≤ N := by
    simp only [N]
    exact_mod_cast card_prod_le_card κ ι
  have hC : 2 * (Fintype.card ((Fin B × Qb κ ι) ⊕ (Fin B × (κ × ι))) : ℝ) /
      (Real.exp 1 * (degG D : ℝ)) ≤ B * (4 * N) := by
    refine (div_le_self (by positivity) hdeg).trans ?_
    rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_prod, Fintype.card_fin]
    push_cast
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    nlinarith
  have hcard1 : 2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
      (Real.exp 1 * (degG D : ℝ)) ≤ 4 * N := by
    refine (div_le_self (by positivity) hdeg).trans ?_
    rw [Fintype.card_sum]
    push_cast
    linarith
  have hMeas : (#Meas : ℝ) ≤ ((T : ℝ) + 1) * B := by
    have h1 : #Meas ≤ (T + 1) * B := by
      have := card_le_univ Meas
      rwa [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at this
    exact_mod_cast h1
  have hh : (0 : ℝ) ≤ (1 / 2) ^ (m + 1) := by positivity
  -- `(T + 1) B ≤ 2 (A + 1) W^(q - 1)`.
  have hWβ : (V : ℝ) ^ β ≤ (V : ℝ) ^ (⌈β⌉₊) := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hW1 (Nat.le_ceil β)
  have hWc : (1 : ℝ) ≤ (V : ℝ) ^ (⌈β⌉₊) := one_le_pow₀ hW1
  have hT1 : (T : ℝ) + 1 ≤ (A + 1) * (V : ℝ) ^ (⌈β⌉₊) := by
    have := mul_le_mul_of_nonneg_left hWβ hA
    calc (T : ℝ) + 1 ≤ A * (V : ℝ) ^ (⌈β⌉₊) + (V : ℝ) ^ (⌈β⌉₊) := by
          linarith only [hT, this, hWc]
      _ = (A + 1) * (V : ℝ) ^ (⌈β⌉₊) := by ring
  have hTB : ((T : ℝ) + 1) * B ≤ 2 * (A + 1) * (V : ℝ) ^ (⌈β⌉₊ + 1) := by
    rw [pow_succ]
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    calc ((T : ℝ) + 1) * B ≤ ((A + 1) * (V : ℝ) ^ (⌈β⌉₊)) * (2 * V) :=
          mul_le_mul hT1 hB2 hB0 (by positivity)
      _ = _ := by ring
  -- `W^q (1/2)^(m+1) ≤ 1/2`.
  have hWq : (V : ℝ) ^ q ≤ 2 ^ m := by
    have h : V ^ q < 2 ^ m := by
      calc V ^ q < (2 ^ (Nat.log 2 V + 1)) ^ q := Nat.pow_lt_pow_left hW2L (by omega)
        _ = 2 ^ m := by rw [← pow_mul, mul_comm, hm]
    exact_mod_cast h.le
  have hhalf : (V : ℝ) ^ q * (1 / 2) ^ (m + 1) ≤ 1 / 2 := by
    calc (V : ℝ) ^ q * (1 / 2) ^ (m + 1) ≤ 2 ^ m * (1 / 2) ^ (m + 1) := by gcongr
      _ = 1 / 2 := by rw [mul_comm]; exact half_pow_succ_mul m
  have hW0' : (0 : ℝ) < V := by linarith
  have hq' : (V : ℝ) ^ q = (V : ℝ) ^ (⌈β⌉₊ + 1) * V := by rw [hq, pow_succ]
  have hY0 : 0 ≤ 2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
      (Real.exp 1 * (degG D : ℝ)) :=
    div_nonneg (mul_nonneg zero_le_two (Nat.cast_nonneg _)) (by positivity)
  generalize 2 * (Fintype.card ((Fin B × Qb κ ι) ⊕ (Fin B × (κ × ι))) : ℝ) /
    (Real.exp 1 * (degG D : ℝ)) = X at hC ⊢
  generalize 2 * (Fintype.card (Qb κ ι ⊕ (κ × ι)) : ℝ) /
    (Real.exp 1 * (degG D : ℝ)) = Y at hcard1 hY0 ⊢
  generalize (1 / 2 : ℝ) ^ (m + 1) = h at hh hhalf ⊢
  generalize (#Meas : ℝ) = M at hMeas ⊢
  clear_value N
  have hT0 : (0 : ℝ) ≤ (T : ℝ) + 1 := by positivity
  have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
  have e1 : ((T : ℝ) + 1) * (X * h) ≤ ((T : ℝ) + 1) * B * (4 * N * h) := by
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hC hh) hT0
    linarith only [this]
  have e2 : M * (Y * h) ≤ ((T : ℝ) + 1) * B * (4 * N * h) :=
    mul_le_mul hMeas (mul_le_mul_of_nonneg_right hcard1 hh) (mul_nonneg hY0 hh)
      (mul_nonneg hT0 hB0)
  have e3 : ((T : ℝ) + 1) * B * h ≤ 2 * (A + 1) * (V : ℝ) ^ (⌈β⌉₊ + 1) * h :=
    mul_le_mul_of_nonneg_right hTB hh
  have e4 : (V : ℝ) ^ (⌈β⌉₊ + 1) * V * h ≤ 1 / 2 := by rw [← hq']; exact hhalf
  have e5 : 2 * (((T : ℝ) + 1) * (X * h) + M * (Y * h)) ≤
      16 * N * (((T : ℝ) + 1) * B * h) := by linarith only [e1, e2]
  have hA1 : (0 : ℝ) ≤ A + 1 := by linarith only [hA]
  have e6 : 16 * N * (((T : ℝ) + 1) * B * h) * V ≤ 16 * (A + 1) * N := by
    have s1 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left e3 (by positivity : (0 : ℝ) ≤ 16 * N)) hW0'.le
    have s2 : 16 * N * (2 * (A + 1) * (V : ℝ) ^ (⌈β⌉₊ + 1) * h) * V =
        32 * (A + 1) * N * ((V : ℝ) ^ (⌈β⌉₊ + 1) * V * h) := by ring
    have s3 := mul_le_mul_of_nonneg_left e4 (by positivity : (0 : ℝ) ≤ 32 * (A + 1) * N)
    linarith only [s1, s2, s3]
  have e7 : 2 * (((T : ℝ) + 1) * (X * h) + M * (Y * h)) * V ≤ ε * V := by
    have := mul_le_mul_of_nonneg_right e5 hW0'.le
    linarith only [this, e6, hNε]
  exact le_of_mul_le_mul_right e7 hW0'

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Gottesman's block architecture with single-shot decoding, for any family.** Let `F` be a
`SingleShotCSSFamily` with degree bound `D`, rate `R` and overhead constant `Ω`. Fix gate degrees
`a, d ≥ 1`, a schedule depth `S`, a composite-fault structure `(s, K')`, a rate
`0 ≤ p ≤ min(p_comp(D, a, d, S, s, K'), p_comp(D, d, a, S, s, K'))` and a polynomial `A V^β`, and
let `η > 0`. Then there are constants `K₀, c, e`, which do not depend on the target `ε`, such
that for every `ε > 0`, every scale `V` and every count `W` with `Scale c e ε V W` (`W ≤ V`,
`c (⌊log₂ V⌋ + 1) ^ e ≤ W` and `c (⌊log₂ V⌋ + 1) ^ e ≤ ε V`), the `W` logical qubits fit in `B`
blocks of some member `hgp (H m) (H m)`, `W ≤ B k_m`, with at most `(1 + η) / R · W` data qubits
and at most `(1 + η) Ω W` qubits in all (data and syndrome ancillas of both check types), at most
`K₀ (⌊log₂ V⌋ + 1)²` data qubits per block, and for every number `T ≤ A V^β` of rounds (any real
`β`) every circuit with block-linear gates and noisy transversal measurements on these blocks
fails with probability at most `ε` (`GatesMeasBound`) (Gottesman, arXiv:1310.2984, Section 5;
Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1). The block index is
`m = (⌈β⌉ + 2) (⌊log₂ V⌋ + 1)` and `B = ⌊W / k_m⌋ + 1`.

The count `W` is the number of logical qubits and measures the space; the scale `V` fixes the
block index and the number of rounds. The source chooses the block size independently of `ε`, and
`ε` enters only through the threshold computation size (arXiv:1310.2984, Section 7,
lines 597–602 and eq. (choosei)); here `ε` enters only through the relation `Scale c e ε V W`.
At `V = W` this is the form "every `W ≥ W₀(ε)`" (`exists_threshold_of_scale`), at
`V = W ⌈1 / ε⌉` the source's form with block size polylogarithmic in `W / ε`
(`Scale.of_ceil`). -/
theorem polylog_blocks_gates_meas (F : SingleShotCSSFamily κ ι D R) (S s K' a d : ℕ)
    {p A β η : ℝ} (hs1 : 1 ≤ s) (hK1 : 1 ≤ K') (ha1 : 1 ≤ a) (hd1 : 1 ≤ d) (hp0 : 0 ≤ p)
    (hpX : p ≤ pcompGate D a d S s K') (hpZ : p ≤ pcompGate D d a S s K') (hA : 0 ≤ A)
    (hη : 0 < η) :
    ∃ K₀ c₀ e₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W → ∃ m B : ℕ,
      W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
      ((B * Fintype.card (Qb (κ m) (ι m)) : ℕ) : ℝ) ≤ (1 + η) / R * W ∧
      ((B * (Fintype.card (Qb (κ m) (ι m)) + Fintype.card (κ m × ι m) +
          Fintype.card (ι m × κ m)) : ℕ) : ℝ) ≤ (1 + η) * F.overhead * W ∧
      Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧
      ∀ T : ℕ, (T : ℝ) ≤ A * (V : ℝ) ^ β → GatesMeasBound (F.H m) S T B a d s K' p ε := by
  have hr : 1 ≤ D := F.one_le_deg
  -- The exponent `q` and the block-size constant `K₀`.
  set q := ⌈β⌉₊ + 2 with hq
  set K₀ := F.sizeConst * (q + 1) ^ 2 with hK₀
  have hmin : 0 < min 1 η := lt_min one_pos hη
  refine ⟨K₀, ⌈(K₀ : ℝ) / min 1 η⌉₊ + ⌈16 * (A + 1) * K₀⌉₊, 2,
    fun ε hε V W hVW => ?_⟩
  set L := Nat.log 2 V with hL
  have hW2L : V < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num) V
  set m := q * (L + 1) with hm
  have hNK : Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (L + 1) ^ 2 := by
    refine (F.card_le m).trans ?_
    have h1 : m + 1 ≤ (q + 1) * (L + 1) := by nlinarith
    calc F.sizeConst * (m + 1) ^ 2 ≤ F.sizeConst * ((q + 1) * (L + 1)) ^ 2 := by gcongr
      _ = K₀ * (L + 1) ^ 2 := by rw [hK₀]; ring
  have hNK' : (Fintype.card (Qb (κ m) (ι m)) : ℝ) ≤ K₀ * ((L : ℝ) + 1) ^ 2 := by
    exact_mod_cast hNK
  have hNmin : (Fintype.card (Qb (κ m) (ι m)) : ℝ) ≤ min 1 η * W :=
    hNK'.trans (hVW.le_count le_rfl hmin.le (Nat.le_add_right _ _) (le_mul_ceil_div _ hmin))
  have hW0r : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  have hNW : Fintype.card (Qb (κ m) (ι m)) ≤ W := by
    have : (Fintype.card (Qb (κ m) (ι m)) : ℝ) ≤ W := hNmin.trans (by
      have := min_le_left 1 η
      nlinarith)
    exact_mod_cast this
  have hW0 : W ≠ 0 := by have := F.card_pos m; omega
  have hVW' : W ≤ V := hVW.le
  have hW1 : (1 : ℝ) ≤ V := by exact_mod_cast (Nat.one_le_iff_ne_zero.mpr hW0).trans hVW'
  have hNη : (Fintype.card (Qb (κ m) (ι m)) : ℝ) ≤ η * W := hNmin.trans (by
    have := min_le_right 1 η
    nlinarith)
  have hkm : F.k m ≤ W := (F.k_le_card m).trans hNW
  have hk0 : 0 < F.k m := F.k_pos m
  set k := F.k m
  obtain ⟨B, hBdef⟩ : ∃ B, B = W / k + 1 := ⟨_, rfl⟩
  refine ⟨m, B, ?_, ?_, ?_, hNK, fun T hT => ?_⟩
  · -- Enough logical qubits.
    have h1 : W < W / k * k + k := Nat.lt_div_mul_add hk0
    calc W ≤ B * k := by rw [hBdef, add_mul, one_mul]; omega
      _ ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical :=
          Nat.mul_le_mul_left _ (F.k_le_numLogical m)
  · -- Constant overhead: data qubits.
    have hBk1 : B * k ≤ W + k := by
      have := Nat.div_mul_le_self W k
      rw [hBdef, add_mul, one_mul]
      omega
    have hBk' : ((B * k : ℕ) : ℝ) ≤ W + k := by exact_mod_cast hBk1
    have hkη : (k : ℝ) ≤ η * W := by
      have : (k : ℝ) ≤ Fintype.card (Qb (κ m) (ι m)) := by exact_mod_cast F.k_le_card m
      linarith
    have hR := F.rate_pos
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    have hN := F.rate_le m
    push_cast at hBk' ⊢
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    calc (B : ℝ) * Fintype.card (Qb (κ m) (ι m)) * R
        = (B : ℝ) * (R * Fintype.card (Qb (κ m) (ι m))) := by ring
      _ ≤ (B : ℝ) * k := mul_le_mul_of_nonneg_left hN hB0
      _ ≤ W + k := hBk'
      _ ≤ W + η * W := by linarith
      _ = (1 + η) * W := by ring
  · -- Constant overhead: data qubits and syndrome ancillas.
    have hBk1 : B * k ≤ W + k := by
      have := Nat.div_mul_le_self W k
      rw [hBdef, add_mul, one_mul]
      omega
    have hBk' : ((B * k : ℕ) : ℝ) ≤ W + k := by exact_mod_cast hBk1
    have hkη : (k : ℝ) ≤ η * W := by
      have : (k : ℝ) ≤ Fintype.card (Qb (κ m) (ι m)) := by exact_mod_cast F.k_le_card m
      linarith
    have hT := F.card_total_le m
    have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
    have hΩ : 0 ≤ F.overhead := by
      refine le_of_mul_le_mul_right ?_ hk0'
      rw [zero_mul]
      exact (Nat.cast_nonneg _).trans hT
    push_cast at hBk' hT ⊢
    have hB0 : (0 : ℝ) ≤ B := Nat.cast_nonneg _
    calc (B : ℝ) * (Fintype.card (Qb (κ m) (ι m)) + Fintype.card (κ m × ι m) +
          Fintype.card (ι m × κ m))
        ≤ (B : ℝ) * (F.overhead * k) := mul_le_mul_of_nonneg_left hT hB0
      _ = F.overhead * ((B : ℝ) * k) := by ring
      _ ≤ F.overhead * (W + η * W) := mul_le_mul_of_nonneg_left (by linarith) hΩ
      _ = (1 + η) * F.overhead * W := by ring
  -- The failure probability.
  intro Ms hrowM hcolM Meas τX τZ decS hdecS decS₁ hdecS₁ Λ _ _ effX effZ hsX hsZ hKX hKZ w hw ad
    had0 had1
  refine (hgp_css_circuit_blocks_gates_noisy_meas_threshold hr (F.key m) (F.zDistGE m)
    (F.card_cn_le m) (F.card_rn_le m) (t := m + 1) (by omega) (F.width_ge m) hs1 hK1 (Fin B) Ms
    ha1 hd1 hrowM hcolM Meas τX τZ decS hdecS decS₁ hdecS₁ Λ effX effZ hsX hsZ hKX hKZ w hw hp0
    hpX hpZ ad had0 had1).trans ?_
  have hB2 : (B : ℝ) ≤ 2 * V := by
    have : B ≤ 2 * V := by
      have := Nat.div_le_self W k
      rw [hBdef]
      omega
    exact_mod_cast this
  have hNε : 16 * (A + 1) * (Fintype.card (Qb (κ m) (ι m)) : ℝ) ≤ ε * V := by
    have h2 := hVW.le_scale (C := 16 * (A + 1) * K₀) (a := 2) le_rfl zero_le_one
      (Nat.le_add_left _ _) (by rw [one_mul]; exact Nat.le_ceil _)
    have hA1 : (0 : ℝ) ≤ A + 1 := by linarith
    calc 16 * (A + 1) * (Fintype.card (Qb (κ m) (ι m)) : ℝ)
        ≤ 16 * (A + 1) * (K₀ * ((L : ℝ) + 1) ^ 2) := by gcongr
      _ = 16 * (A + 1) * K₀ * ((L : ℝ) + 1) ^ 2 := by ring
      _ ≤ 1 * (ε * V) := h2
      _ = ε * V := one_mul _
  exact polylog_blocks_fail_le hr hA hW1 hW2L hq hm hT hB2 hNε Meas


end SingleShotCSSFamily

namespace SingleShotCSS

/-- **The Gallager codes of the constant-overhead family.** For `121 ≤ c < r` there are Gallager
codes `H m` (bit degree `c`, check degree `r`, `famB r m` columns of each type) whose hypergraph
products have at least `famK c r m` logical qubits, both distances greater than `famA r m`, and
`39/40`-unique-neighbour expansion of bits and checks below `famA r m + 1`
(Fawzi–Grospellier–Leverrier, arXiv:1808.03821, §2 and Lemma 18). -/
theorem exists_gallager_ss {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) :
    ∃ H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2,
      (∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r)) ∧
      (∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical) ∧
      (∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1)) ∧
      ∀ m, UniqA40 (H m) (famA r m + 1) ∧ UniqB40 (H m) (famA r m + 1) := by
  have hr : 1 ≤ r := by omega
  have hex := fun m => exists_gallager_uniq40 (b := famB r m) (A := famA r m) hc121 hcr.le
    (famA_le r m hr)
  choose H hcn hrn hrate hdX hdZ hUA hUB using hex
  refine ⟨H, fun m => ⟨hcn m, hrn m⟩, fun m => ?_, fun m => ⟨hdX m, hdZ m⟩,
    fun m => ⟨hUA m, hUB m⟩⟩
  refine le_trans (le_of_eq ?_) (hrate m)
  unfold famK
  rw [Nat.mul_sub, mul_comm c]

/-- The rate `R = (r - c)² / (r² + c²)` of the Gallager family: `R N_m ≤ k_m`. -/
theorem gallager_rate_le {c r : ℕ} (hcr : c < r) (m : ℕ) :
    ((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) *
        (Fintype.card (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) : ℝ) ≤
      (famK c r m : ℝ) := by
  have hpos : (0 : ℝ) < (r : ℝ) ^ 2 + (c : ℝ) ^ 2 := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  rw [card_qb_famN, div_mul_eq_mul_div, div_le_iff₀ hpos, mul_comm, famN_mul c r m hcr.le]

/-- The Gallager block size `N_m = C (m + 1)²`. -/
theorem gallager_card_le (c r m : ℕ) :
    Fintype.card (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) ≤
      (4 * 36 ^ r * r ^ 2 * (11 + 10 * r)) ^ 2 * (r ^ 2 + c ^ 2) * (m + 1) ^ 2 := by
  rw [card_qb_famN]
  unfold famN famB
  exact le_of_eq (by ring)

/-- The Gallager overhead constant `Ω = (r + c)² / (r - c)²`: block `m` has
`Ω k_m` qubits, data and syndrome ancillas. -/
theorem gallager_card_total_le {c r : ℕ} (hcr : c < r) (m : ℕ) :
    ((Fintype.card (QG c (famB r m) r) + Fintype.card (KX c (famB r m) r) +
        Fintype.card (KZ c (famB r m) r) : ℕ) : ℝ) ≤
      ((r : ℝ) + c) ^ 2 / ((r : ℝ) - c) ^ 2 * famK c r m := by
  have hrc : (0 : ℝ) < (r : ℝ) - c := by
    have : (c : ℝ) < r := by exact_mod_cast hcr
    linarith
  refine le_of_eq ?_
  rw [card_total]
  unfold famK
  push_cast [Nat.cast_sub hcr.le]
  field_simp

/-- **The Gallager codes as a `SingleShotCSSFamily`**, with degree bound `D = r`, width
`famA r m + 1`, `k_m = famK c r m`, rate `R = (r - c)² / (r² + c²)` and overhead constant
`Ω = (r + c)² / (r - c)²` (Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1). The
inputs are the facts of `exists_gallager_ss`. -/
noncomputable def gallagerSSFamily {c r : ℕ} (hcr : c < r)
    (H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2)
    (hdeg : ∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r))
    (hk : ∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical)
    (hdist : ∀ m, (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1))
    (hu : ∀ m, UniqA40 (H m) (famA r m + 1) ∧ UniqB40 (H m) (famA r m + 1)) :
    SingleShotCSSFamily (fun m => Fin c × Fin (famB r m)) (fun m => Fin (famB r m) × Fin r) r
      (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) where
  H := H
  one_le_deg := by omega
  card_cn_le m j := ((hdeg m).1 j).le.trans hcr.le
  card_rn_le m i := ((hdeg m).2 i).le
  width m := famA r m + 1
  width_ge m := (famA_add_one r m).ge
  key m := key40 (hu m).1 (hu m).2
  zDistGE := hdist
  k := famK c r
  k_pos := famK_pos hcr
  k_le_numLogical := hk
  rate_pos := by
    have : (c : ℝ) < r := by exact_mod_cast hcr
    have : (0 : ℝ) < (r : ℝ) - c := by linarith
    have : (0 : ℝ) < r := by linarith [(Nat.cast_nonneg c : (0 : ℝ) ≤ c)]
    positivity
  rate_le := gallager_rate_le hcr
  sizeConst := (4 * 36 ^ r * r ^ 2 * (11 + 10 * r)) ^ 2 * (r ^ 2 + c ^ 2)
  card_le := gallager_card_le c r
  overhead := ((r : ℝ) + c) ^ 2 / ((r : ℝ) - c) ^ 2
  card_total_le := gallager_card_total_le hcr

/-- `(1 + η) / R = (1 + η) (r² + c²) / (r - c)²` for the Gallager rate. -/
theorem gallager_div_rate (c r : ℕ) (η W : ℝ) :
    (1 + η) / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * W =
      (1 + η) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) / ((r : ℝ) - c) ^ 2 * W := by
  rw [div_div_eq_mul_div, mul_div_assoc]

/-- The data-qubit bound of `SingleShotCSSFamily.polylog_blocks_gates_meas` for the Gallager
family, in the form `(1 + η) (r² + c²) / (r - c)² · W`. -/
theorem gallager_data_le {c r m B W : ℕ} {η : ℝ}
    (h : ((B * Fintype.card (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) : ℕ) : ℝ) ≤
      (1 + η) / (((r : ℝ) - c) ^ 2 / ((r : ℝ) ^ 2 + (c : ℝ) ^ 2)) * W) :
    ((B * famN c r m : ℕ) : ℝ) ≤ (1 + η) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) / ((r : ℝ) - c) ^ 2 * W := by
  rwa [← card_qb_famN, ← gallager_div_rate]

/-- The total-qubit bound of `SingleShotCSSFamily.polylog_blocks_gates_meas` for the Gallager
family, in the form `(1 + η) (r + c)² / (r - c)² · W`. -/
theorem gallager_total_le {c r m B W : ℕ} {η : ℝ}
    (h : ((B * (Fintype.card (QG c (famB r m) r) + Fintype.card (KX c (famB r m) r) +
        Fintype.card (KZ c (famB r m) r)) : ℕ) : ℝ) ≤
      (1 + η) * (((r : ℝ) + c) ^ 2 / ((r : ℝ) - c) ^ 2) * W) :
    ((B * (Fintype.card (QG c (famB r m) r) + Fintype.card (KX c (famB r m) r) +
        Fintype.card (KZ c (famB r m) r)) : ℕ) : ℝ) ≤
      (1 + η) * ((r : ℝ) + c) ^ 2 / ((r : ℝ) - c) ^ 2 * W := by
  rwa [mul_div_assoc]

/-- The block-size bound of `SingleShotCSSFamily.polylog_blocks_gates_meas` for the Gallager
family, in terms of `famN c r m`. -/
theorem gallager_block_le {c r m K₀ V : ℕ}
    (h : Fintype.card (Qb (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r)) ≤
      K₀ * (Nat.log 2 V + 1) ^ 2) :
    famN c r m ≤ K₀ * (Nat.log 2 V + 1) ^ 2 := by
  rwa [← card_qb_famN]

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Gottesman's block architecture, counting syndrome ancillas**: the instance of
`SingleShotCSSFamily.polylog_blocks_gates_meas` on the Gallager family `gallagerSSFamily`. Let
`121 ≤ c < r`; the codes `H m` are those of `exists_gallager_ss`. For the parameters of
`exists_css_polylog_blocks_gates_meas`, with `K₀, c₀, e₀` not depending on `ε`, for every
`ε > 0` and every scale `V` of a count `W` (`Scale c₀ e₀ ε V W`), the `W` logical qubits fit in
`B` blocks of some `hgp (H m) (H m)`, `W ≤ B k_m`, with at most
`(1 + η) (r² + c²) / (r - c)² · W` data qubits and at most
`(1 + η) (r + c)² / (r - c)² · W` qubits in all (data qubits and the ancillas of both check types),
at most `K₀ (⌊log₂ V⌋ + 1)²` data qubits per block, and every circuit with block-linear gates
and noisy transversal measurements of depth `T ≤ A V^β` fails with probability at most `ε`
(`GatesMeasBound`). The roles of `V` and `W` are those of
`SingleShotCSSFamily.polylog_blocks_gates_meas` (Gottesman, arXiv:1310.2984, Section 7,
lines 597–602 and eq. (choosei)). -/
theorem exists_css_polylog_blocks_gates_meas_total {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) :
    ∃ H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2,
      (∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r)) ∧
      (∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical) ∧
      (∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1)) ∧
      ∀ (S s K' a d : ℕ) {p A β η : ℝ}, 1 ≤ s → 1 ≤ K' → 1 ≤ a → 1 ≤ d → 0 ≤ p →
        p ≤ pcompGate r a d S s K' → p ≤ pcompGate r d a S s K' → 0 ≤ A → 0 ≤ β → 0 < η →
      ∃ K₀ c₀ e₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W → ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (H m) (H m)).toStabCode.numLogical ∧
        ((B * famN c r m : ℕ) : ℝ) ≤ (1 + η) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) / ((r : ℝ) - c) ^ 2 * W ∧
        ((B * (Fintype.card (QG c (famB r m) r) + Fintype.card (KX c (famB r m) r) +
            Fintype.card (KZ c (famB r m) r)) : ℕ) : ℝ) ≤
          (1 + η) * ((r : ℝ) + c) ^ 2 / ((r : ℝ) - c) ^ 2 * W ∧
        famN c r m ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (V : ℝ) ^ β → GatesMeasBound (H m) S T B a d s K' p ε := by
  obtain ⟨H, hdeg, hk, hd, hu⟩ := exists_gallager_ss hc121 hcr
  refine ⟨H, hdeg, hk, hd, fun S s K' a d p A β η hs1 hK1 ha1 hd1 hp0 hpX hpZ hA _ hη => ?_⟩
  obtain ⟨K₀, c₀, e₀, hK₀⟩ := (gallagerSSFamily hcr H hdeg hk (fun m => (hd m).2)
    hu).polylog_blocks_gates_meas S s K' a d hs1 hK1 ha1 hd1 hp0 hpX hpZ hA hη
  refine ⟨K₀, c₀, e₀, fun ε hε V W hVW => ?_⟩
  obtain ⟨m, B, e1, e2, e3, e4, e5⟩ := hK₀ ε hε V W hVW
  exact ⟨m, B, e1, gallager_data_le e2, gallager_total_le e3, gallager_block_le e4, e5⟩

-- The location spaces are nested sums of products of `Fin` types.
set_option synthInstance.maxSize 4096 in
/-- **Gottesman's block architecture with single-shot decoding.** Let `121 ≤ c < r`. There are
Gallager codes `H m` whose hypergraph products have at least `k_m` logical qubits and both
distances greater than `A_m`, such that the following holds. Fix gate degrees `a, d ≥ 1`, a
schedule depth `S`, a composite-fault structure `(s, K')`, a rate
`0 ≤ p ≤ min(p_comp(r, a, d, S, s, K'), p_comp(r, d, a, S, s, K'))` and a polynomial `A V^β`, and
let `η > 0`. Then there are constants `K₀, c₀, e₀`, which do not depend on the target `ε`, such
that for every `ε > 0` and every scale `V` of a count `W` (`Scale c₀ e₀ ε V W`) the `W` logical
qubits fit in `B` blocks of some `hgp (H m) (H m)`, `W ≤ B k_m`, with at most
`(1 + η) (r² + c²) / (r - c)² · W` data qubits in all and at most `K₀ (⌊log₂ V⌋ + 1)²` data
qubits per block, and for every number `T ≤ A V^β` of rounds every circuit with block-linear gates
and noisy transversal measurements on these blocks fails with probability at most `ε`
(`GatesMeasBound`). The count `W` measures the logical qubits and the space, the scale `V` the
block size and the rounds (Gottesman, arXiv:1310.2984, Section 7, lines 597–602 and
eq. (choosei)). -/
theorem exists_css_polylog_blocks_gates_meas {c r : ℕ} (hc121 : 121 ≤ c) (hcr : c < r) :
    ∃ H : ∀ m, Matrix (Fin c × Fin (famB r m)) (Fin (famB r m) × Fin r) F2,
      (∀ m, (∀ q, #(FlipDecoder.nbr (H m) q) = c) ∧ (∀ i, #(rn (H m) i) = r)) ∧
      (∀ m, famK c r m ≤ (CSSCode.hgp (H m) (H m)).toStabCode.numLogical) ∧
      (∀ m, (CSSCode.hgp (H m) (H m)).XDistGE (famA r m + 1) ∧
        (CSSCode.hgp (H m) (H m)).ZDistGE (famA r m + 1)) ∧
      ∀ (S s K' a d : ℕ) {p A β η : ℝ}, 1 ≤ s → 1 ≤ K' → 1 ≤ a → 1 ≤ d → 0 ≤ p →
        p ≤ pcompGate r a d S s K' → p ≤ pcompGate r d a S s K' → 0 ≤ A → 0 ≤ β → 0 < η →
      ∃ K₀ c₀ e₀ : ℕ, ∀ ε : ℝ, 0 < ε → ∀ V W : ℕ, Scale c₀ e₀ ε V W → ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (H m) (H m)).toStabCode.numLogical ∧
        ((B * famN c r m : ℕ) : ℝ) ≤ (1 + η) * ((r : ℝ) ^ 2 + (c : ℝ) ^ 2) / ((r : ℝ) - c) ^ 2 * W ∧
        famN c r m ≤ K₀ * (Nat.log 2 V + 1) ^ 2 ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (V : ℝ) ^ β → GatesMeasBound (H m) S T B a d s K' p ε := by
  obtain ⟨H, hdeg, hk, hd, hmain⟩ := exists_css_polylog_blocks_gates_meas_total hc121 hcr
  refine ⟨H, hdeg, hk, hd, fun S s K' a d p A β η hs1 hK1 ha1 hd1 hp0 hpX hpZ hA hβ hη => ?_⟩
  obtain ⟨K₀, c₀, e₀, hK₀⟩ := hmain S s K' a d hs1 hK1 ha1 hd1 hp0 hpX hpZ hA hβ hη
  exact ⟨K₀, c₀, e₀, fun ε hε V W hVW => (hK₀ ε hε V W hVW).imp fun m => Exists.imp fun B h =>
    ⟨h.1, h.2.1, h.2.2.2⟩⟩

end SingleShotCSS
