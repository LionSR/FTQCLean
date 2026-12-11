/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.HGPSingleShotOverheadStagger
import FTQCLean.FT.Tower.UnencodeSize

/-!
# Overhead `η / R` with the Steane ancilla towers counted

`SingleShotCSSFamily.staggered_overhead` (`FTQCLean.FT.HGPSingleShotOverheadStagger`) bounds the
width of the protocol timeline by `η / R · W + max_k |P k|`, with tower pieces `P k` in pairwise
disjoint windows left as a parameter. Gottesman's argument needs the ancilla factory to occupy
`o(W)` qubits (`arXiv:1310.2984v3`, Section 7, eqs. (34) and (39)). This file closes that term for
the Steane unencoding towers of `FTQCLean.FT.Tower.UnencodeSize`: a pair ancilla on two blocks of
`N` qubits, prepared at level `towerLevel β N`, has at most
`(4 N + 4 N²) (2 ((β + 1) ⌈log₂ N⌉ + 1)) ^ 9` qubits (`Steane.card_lev_cssState_pair_q_le`), and
with the block size `N ≤ K₀ (⌊log₂ W⌋ + 1)²` of the engine this is polylogarithmic in `W`, hence
at most `δ W` for large `W` (`SingleShotCSS.eventually_tower_le`). Running
`staggered_overhead` at `(1 + η) / 2` and absorbing the tower with `δ = (η - 1) / (2 R)` gives the
width bound `η / R · W` (`SingleShotCSSFamily.staggered_overhead_tower`).

## Main statements

* `SingleShotCSS.eventually_mul_log_pow_le`: `C (⌊log₂ W⌋ + 1) ^ e ≤ δ W` eventually.
* `SingleShotCSS.eventually_forall_le_polylog`: a polynomial in a quantity bounded by a polylog of
  `W` is eventually at most `δ W`, uniformly in that quantity.
* `SingleShotCSS.eventually_tower_le`: the tower bound on blocks of polylogarithmic size.
* `SingleShotCSSFamily.staggered_overhead_tower`.

Source: D. Gottesman, *Fault-Tolerant Quantum Computation with Constant Overhead*,
Quantum Inf. Comput. 14, 1338–1372 (2014), `arXiv:1310.2984v3`, Theorem 1, Sections 6–7,
eqs. (34) and (39).
-/

open Finset Matrix Relation Filter SingleShot SingleShotPerc ConstantOverheadCircuit SingleShotCirc
  SingleShotBlocks HGPSSF FTQCLean ExtractionSchedule SingleShotSpace

open FTQCLean.Tower (cssState towerLevel)
open FTQCLean.Tower.Steane (steaneUnenc)

namespace SingleShotCSS

/-- For every constant `C`, exponent `e` and `δ > 0`, eventually `C (⌊log₂ W⌋ + 1) ^ e ≤ δ W`
(the polylogarithmic factor of Gottesman, arXiv:1310.2984, Section 7, eq. (34), is `o(W)`). -/
theorem eventually_mul_log_pow_le (C e : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W : ℕ in atTop, (C : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ e ≤ δ * W := by
  have hC : (0 : ℝ) < C + 1 := by positivity
  set a := δ / (C + 1) with ha
  have ha0 : 0 < a := div_pos hδ hC
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp
    ((tendsto_pow_const_div_const_pow_of_one_lt e (by norm_num : (1 : ℝ) < 2)).eventually
      (Iio_mem_nhds (half_pos ha0)))
  filter_upwards [eventually_ge_atTop (2 ^ L₀)] with W hW
  have hW0 : W ≠ 0 := by have := Nat.one_le_two_pow (n := L₀); omega
  have hLL₀ : L₀ ≤ Nat.log 2 W := Nat.le_log_of_pow_le (by norm_num) hW
  have h2L : (2 : ℝ) ^ Nat.log 2 W ≤ W := by exact_mod_cast Nat.pow_log_le_self 2 hW0
  have h : ((Nat.log 2 W + 1 : ℕ) : ℝ) ^ e / 2 ^ (Nat.log 2 W + 1) < a / 2 :=
    hL₀ (Nat.log 2 W + 1) (by omega)
  push_cast at h
  rw [div_lt_iff₀ (by positivity), pow_succ] at h
  have hlog : ((Nat.log 2 W : ℝ) + 1) ^ e ≤ a * W := by
    calc ((Nat.log 2 W : ℝ) + 1) ^ e ≤ a / 2 * (2 ^ Nat.log 2 W * 2) := h.le
      _ = a * 2 ^ Nat.log 2 W := by ring
      _ ≤ a * W := by gcongr
  have hCa : (C : ℝ) * a ≤ δ := by
    rw [ha, mul_div_assoc', div_le_iff₀ hC]
    nlinarith
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have hW' : (0 : ℝ) ≤ W := Nat.cast_nonneg W
  calc (C : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ e ≤ C * (a * W) := by gcongr
    _ = (C * a) * W := by ring
    _ ≤ δ * W := by gcongr

/-- **A polynomial in a polylogarithmically bounded quantity is eventually at most `δ W`**:
for constants `K₀ a C b` and `δ > 0`, eventually in `W`, every `N ≤ K₀ (⌊log₂ W⌋ + 1) ^ a` has
`C (N + 1) ^ b ≤ δ W` (the ancilla factories on polylogarithmic blocks are `o(W)`, Gottesman,
arXiv:1310.2984, Section 7, eqs. (34) and (39)). -/
theorem eventually_forall_le_polylog (K₀ a C b : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W : ℕ in atTop, ∀ N : ℕ, N ≤ K₀ * (Nat.log 2 W + 1) ^ a →
      ((C * (N + 1) ^ b : ℕ) : ℝ) ≤ δ * W := by
  filter_upwards [eventually_mul_log_pow_le (C * (K₀ + 1) ^ b) (a * b) hδ] with W hW N hN
  have hX : 1 ≤ (Nat.log 2 W + 1) ^ a := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have hN1 : N + 1 ≤ (K₀ + 1) * (Nat.log 2 W + 1) ^ a := by nlinarith
  have hnat : C * (N + 1) ^ b ≤ C * (K₀ + 1) ^ b * (Nat.log 2 W + 1) ^ (a * b) := by
    calc C * (N + 1) ^ b ≤ C * ((K₀ + 1) * (Nat.log 2 W + 1) ^ a) ^ b := by gcongr
      _ = C * (K₀ + 1) ^ b * (Nat.log 2 W + 1) ^ (a * b) := by rw [mul_pow, ← pow_mul]; ring
  calc ((C * (N + 1) ^ b : ℕ) : ℝ)
      ≤ ((C * (K₀ + 1) ^ b * (Nat.log 2 W + 1) ^ (a * b) : ℕ) : ℝ) := by exact_mod_cast hnat
    _ = ((C * (K₀ + 1) ^ b : ℕ) : ℝ) * ((Nat.log 2 W : ℝ) + 1) ^ (a * b) := by push_cast; ring
    _ ≤ δ * W := hW

/-- The tower bound of `Steane.card_lev_cssState_pair_q_le` is a polynomial in `N`:
`(4 N + 4 N²) (2 ((β + 1) ⌈log₂ N⌉ + 1)) ^ e ≤ 8 (2 (β + 1)) ^ e (N + 1) ^ (2 + e)`. -/
theorem tower_bound_le (β e N : ℕ) :
    (4 * N + 4 * N ^ 2) * (2 * ((β + 1) * Nat.clog 2 N + 1)) ^ e ≤
      8 * (2 * (β + 1)) ^ e * (N + 1) ^ (2 + e) := by
  have hc : Nat.clog 2 N ≤ N := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have h1 : 4 * N + 4 * N ^ 2 ≤ 8 * (N + 1) ^ 2 := by nlinarith
  have h2 : 2 * ((β + 1) * Nat.clog 2 N + 1) ≤ 2 * (β + 1) * (N + 1) := by nlinarith
  calc (4 * N + 4 * N ^ 2) * (2 * ((β + 1) * Nat.clog 2 N + 1)) ^ e
      ≤ 8 * (N + 1) ^ 2 * (2 * (β + 1) * (N + 1)) ^ e := by gcongr
    _ = 8 * (2 * (β + 1)) ^ e * (N + 1) ^ (2 + e) := by rw [mul_pow, pow_add]; ring

/-- **The Steane tower of a pair ancilla on polylogarithmic blocks is `o(W)`**: for constants
`K₀ β e` and `δ > 0`, eventually in `W`, every block size `N ≤ K₀ (⌊log₂ W⌋ + 1)²` has
`(4 N + 4 N²) (2 ((β + 1) ⌈log₂ N⌉ + 1)) ^ e ≤ δ W` (Gottesman, arXiv:1310.2984, Section 7,
eqs. (34) and (39); with `e = 9` the bound of `Steane.card_lev_cssState_pair_q_le`). -/
theorem eventually_tower_le (K₀ β e : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ W : ℕ in atTop, ∀ N : ℕ, N ≤ K₀ * (Nat.log 2 W + 1) ^ 2 →
      (((4 * N + 4 * N ^ 2) * (2 * ((β + 1) * Nat.clog 2 N + 1)) ^ e : ℕ) : ℝ) ≤ δ * W := by
  filter_upwards [eventually_forall_le_polylog K₀ 2 (8 * (2 * (β + 1)) ^ e) (2 + e) hδ]
    with W hW N hN
  exact (Nat.cast_le.2 (tower_bound_le β e N)).trans (hW N hN)

end SingleShotCSS

namespace SingleShotCSSFamily

open SingleShotCSS

variable {κ ι : ℕ → Type} [∀ m, Fintype (κ m)] [∀ m, Fintype (ι m)]
  [∀ m, DecidableEq (κ m)] [∀ m, DecidableEq (ι m)] {D : ℕ} {R : ℝ}

-- The location spaces are nested sums of products.
set_option synthInstance.maxSize 4096 in
/-- **Space overhead `η / R` for every `η > 1`, with the Steane ancilla towers counted**
(Gottesman, arXiv:1310.2984, Theorem 1 and Section 7, eqs. (34) and (39); the code family in the
single-shot form of Fawzi–Grospellier–Leverrier, arXiv:1808.03821, Theorem 1).

As `staggered_overhead`, for a `SingleShotCSSFamily` `F` with rate bound `R` and `η > 1`, and a
tower exponent `βt`: there is a stagger period `s ≥ 1` with a positive threshold, and below it,
for every large `W`, there are `m, B` with `W ≤ B k_m` and block size `N ≤ K₀ (⌊log₂ W⌋ + 1)²`
such that, for every family of pair ancillas `V k` (binary codes on two blocks) prepared by their
Steane unencoding towers at level `towerLevel βt N`, placed in pairwise disjoint windows, the
protocol timeline has width at most `η / R · W`; and every teleportation circuit of
`T ≤ A W^β` rounds fails with probability at most `ε`.

**Scope restriction (tower noise not counted):** the failure bound is the engine's
`TeleMeasBound` of `staggered_overhead`, for bare ancillas; the noise of the tower-prepared
ancillas is not accounted for in it. Only the space of the towers is bounded here. -/
theorem staggered_overhead_tower (F : SingleShotCSSFamily κ ι D R) {η : ℝ} (hη : 1 < η)
    (βt : ℕ) :
    ∃ (s : ℕ) (hs : 0 < s),
      (∀ S₀ sc K' : ℕ, 1 ≤ K' → 0 < pcompGate D 2 2 (s * S₀) sc K') ∧
      ∀ (S₀ sc K' : ℕ) {p A β ε : ℝ}, 0 < S₀ → 1 ≤ sc → 1 ≤ K' → 0 ≤ p →
        p ≤ pcompGate D 2 2 (s * S₀) sc K' → 0 ≤ A → 0 < ε →
      ∃ K₀ W₀ : ℕ, ∀ W ≥ W₀, ∃ m B : ℕ,
        W ≤ B * (CSSCode.hgp (F.H m) (F.H m)).toStabCode.numLogical ∧
        Fintype.card (Qb (κ m) (ι m)) ≤ K₀ * (Nat.log 2 W + 1) ^ 2 ∧
        (∀ (Dh T D' : ℕ) {ιT : Type} [Fintype ιT]
          (V : ιT → LinearCode F2 (Qb (κ m) (ι m) ⊕ Qb (κ m) (ι m)))
          (τT : ∀ k, Timeline (steaneUnenc.lev (cssState (V k))
            (towerLevel βt (Fintype.card (Qb (κ m) (ι m))))).circ.Q) {a b : ιT → ℕ},
          (∀ k q, a k ≤ (τT k).birth q ∧ (τT k).death q ≤ b k) →
          (Pairwise fun k l => b k < a l ∨ b l < a k) →
          (((protocolTimeline (Fin B × Qb (κ m) (ι m)) ((κ m × ι m) ⊕ (ι m × κ m)) Dh T S₀ s
              (modSlot hs B) τT).width D' : ℕ) : ℝ) ≤ η / R * W) ∧
        ∀ T : ℕ, (T : ℝ) ≤ A * (W : ℝ) ^ β → TeleMeasBound (F.H m) (s * S₀) T B sc K' p ε := by
  obtain ⟨s, hs, hpos, hmain⟩ := F.staggered_overhead (η := (1 + η) / 2) (by linarith)
  refine ⟨s, hs, hpos, ?_⟩
  intro S₀ sc K' p A β ε hS₀ hsc hK' hp0 hp hA hε
  obtain ⟨K₀, W₀, hW⟩ := hmain S₀ sc K' hS₀ hsc hK' hp0 hp hA hε
  have hR := F.rate_pos
  obtain ⟨W₁, hW₁⟩ := eventually_atTop.1
    (eventually_tower_le K₀ βt 9 (δ := (η - 1) / (2 * R)) (div_pos (by linarith) (by positivity)))
  refine ⟨K₀, max W₀ W₁, fun W hW' => ?_⟩
  obtain ⟨m, B, hk, hblock, hwidth, hfail⟩ := hW W (le_of_max_le_left hW')
  refine ⟨m, B, hk, hblock, fun Dh T D' ιT _ V τT a b hwin hdisj => ?_, hfail⟩
  have h1 := hwidth Dh T D' τT hwin hdisj
  set N := Fintype.card (Qb (κ m) (ι m))
  have hnat : (univ.sup fun k => Fintype.card (steaneUnenc.lev (cssState (V k))
      (towerLevel βt N)).circ.Q) ≤
      (4 * N + 4 * N ^ 2) * (2 * ((βt + 1) * Nat.clog 2 N + 1)) ^ 9 :=
    Finset.sup_le fun k _ =>
      FTQCLean.Tower.Steane.card_lev_cssState_pair_q_le (V k) βt
  have hsup : (((univ.sup fun k => Fintype.card (steaneUnenc.lev (cssState (V k))
      (towerLevel βt N)).circ.Q) : ℕ) : ℝ) ≤ (η - 1) / (2 * R) * W :=
    (Nat.cast_le.2 hnat).trans (hW₁ W (le_of_max_le_right hW') N hblock)
  have he : (1 + η) / 2 / R * W + (η - 1) / (2 * R) * W = η / R * W := by
    field_simp
    ring
  linarith

end SingleShotCSSFamily
