/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Hierarchical.HierarchicalTail
import FTQCLean.FT.LocalDecoder.Latency.StreamingDecoder

/-!
# Real-time decoding with small memory

Decoding the memory on `(ℤ/L)^D` with noisy measurements in real time, with latency at most `7L`. A
decoder that keeps the syndrome of the last `L` rounds needs at least `L` bits per site. The
hierarchical decoder of `HierarchicalTail.lean` needs much less. All results hold for every local
stochastic noise of rate `p = exp(-A)`, `A ≥ 2040 (D+1)`, on data and measurements.

* `exists_stream_hier`: the memory and the latency of the hierarchical decoder.
* `small_memory`: for every number `m` of levels and every `R ≥ K` there is a decoder on a torus of
  side `L ≥ R^((D+1)^m)` with failure probability at most `(T+1) L^D exp(-c_m A L)`, up to a factor
  `2`, and `31 (m+1) R` bits per site. So for every `ε > 0` memory `O(L^ε)` per site is enough for
  failure probability `exp(-Ω(L))`.
* `loglog_memory`: with `m` of order `log log L` the failure probability is at most
  `2 (T+1) L^D exp(-A L / (20 (log₂ L)^a))`, `a` depending on `D` only, and `O(log log L)` bits per
  site are enough.

## What is counted

The memory is the logarithm of the number of states of the whole decoder, divided by the number of
sites; the memory of a block is shared by its sites. The computation in one round and the
communication are not bounded, and the decoder has a clock. The sides `L` are of a special form. The
input is the change of the syndrome from one round to the next, so one more bit per site is needed
for the last outcome. The latency has to be of order `L` for a failure probability `exp(-Ω(L))`, by
`LocalMemoryLower.lean`, for decoders with nearest-neighbour signals.
Compare E. Lake, arXiv:2510.08056, and Selub, Bhardwaj and Lake, arXiv:2609.11457: failure
probability `exp(-c L^β)` with an unspecified `β > 0` for automata that have small memory, bounded
computation and bounded communication at every site.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Memory

open Torus

/-- The memory of the hierarchical decoder. -/
def hierBits (D L₀ : ℕ) : List ℕ → ℕ
  | [] => (12 * L₀ + 1) * L₀ ^ D
  | R :: Rs => (26 * R + 5) * side L₀ (R :: Rs) ^ D + hierBits D L₀ Rs

/-- The latency of the hierarchical decoder. -/
def hierLatency (L₀ : ℕ) : List ℕ → ℕ
  | [] => 6 * L₀
  | R :: Rs => (14 * R + 3) * hierLatency L₀ Rs + (6 * R + 1)

theorem card_reg (D L W : ℕ) [NeZero L] : Fintype.card (Reg D L W) = 2 ^ (W * L ^ D) := by
  have h2 : Fintype.card F2 = 2 := ZMod.card 2
  rw [Fintype.card_fun, Fintype.card_fun, h2, ← pow_mul, Fintype.card_fun, ZMod.card,
    Fintype.card_fin, Fintype.card_fin, mul_comm]

/-- **The hierarchical decoder in real time.** -/
theorem exists_stream_hier (D L₀ T₀ : ℕ) [NeZero L₀] (Rs : List ℕ) :
    ∃ M : Stream D (side L₀ Rs) (rounds T₀ Rs),
      @Fintype.card M.S M.fin = 2 ^ hierBits D L₀ Rs ∧
        M.Computes (hierLatency L₀ Rs) (hier D L₀ T₀ Rs) := by
  induction Rs with
  | nil => exact ⟨localStream D L₀ T₀ L₀, card_reg D L₀ _, localStream_computes L₀⟩
  | cons R Rs ih =>
    obtain ⟨M, hcard, hM⟩ := ih
    refine ⟨composeStream (rounds_cons T₀ R Rs) (Nat.succ_pos _) rfl R M, ?_,
      composeStream_computes hM⟩
    let := M.fin
    change Fintype.card (Reg D (side L₀ (R :: Rs)) (14 * R + 3 + 2 * (6 * R + 1)) × M.S) = _
    rw [Fintype.card_prod, card_reg, hcard, ← pow_add]
    congr 1
    simp only [hierBits]
    ring

theorem hierLatency_le {L₀ : ℕ} (hL₀ : 1 ≤ L₀) (Rs : List ℕ) :
    hierLatency L₀ Rs + 1 ≤ 7 * side L₀ Rs := by
  induction Rs with
  | nil => simp only [hierLatency, side]; omega
  | cons R Rs ih =>
    simp only [hierLatency, side]
    calc (14 * R + 3) * hierLatency L₀ Rs + (6 * R + 1) + 1
        ≤ (14 * R + 3) * (hierLatency L₀ Rs + 1) := by rw [mul_add, mul_one]; omega
      _ ≤ (14 * R + 3) * (7 * side L₀ Rs) := Nat.mul_le_mul_left _ ih
      _ = _ := by ring

/-! ### The choice of the parameters -/

/-- The side of the largest blocks after `m` more levels, if the side now is `B`. -/
def topSide (D R : ℕ) : ℕ → ℕ → ℕ
  | 0, B => B
  | m + 1, B => topSide D R m (B * (14 * (R * B ^ D) + 3))

/-- The parameters: on blocks of side `B` the parameter is `R B^D`, so that the memory per site is
of order `R`. -/
def params (D R : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | m + 1, B => R * B ^ D :: params D R m (B * (14 * (R * B ^ D) + 3))

theorem length_params (D R m B : ℕ) : (params D R m B).length = m := by
  induction m generalizing B with
  | zero => rfl
  | succ m ih => simp only [params, List.length_cons, ih]

theorem le_of_mem_params {D R : ℕ} (m : ℕ) {B : ℕ} (hB : 1 ≤ B) :
    ∀ R' ∈ params D R m B, R ≤ R' := by
  induction m generalizing B with
  | zero => intro R' h; exact absurd h List.not_mem_nil
  | succ m ih =>
    intro R' h
    rcases List.mem_cons.1 h with rfl | h
    · exact Nat.le_mul_of_pos_right _ (Nat.pow_pos hB)
    · exact ih (Nat.mul_pos hB (Nat.succ_pos _)) R' h

theorem topSide_pos {D R : ℕ} (m : ℕ) {B : ℕ} (hB : 1 ≤ B) : 1 ≤ topSide D R m B := by
  induction m generalizing B with
  | zero => exact hB
  | succ m ih => exact ih (Nat.mul_pos hB (Nat.succ_pos _))

/-- The memory per site is `31 (m+1) R`. -/
theorem hierBits_le {D R : ℕ} (hR : 1 ≤ R) (m : ℕ) {B : ℕ} (hB : 1 ≤ B) :
    hierBits D (R * topSide D R m B ^ D) (params D R m B) ≤
      31 * (m + 1) * R * (B * side (R * topSide D R m B ^ D) (params D R m B)) ^ D := by
  induction m generalizing B with
  | zero =>
    simp only [params, hierBits, side, topSide]
    have h1 : 1 ≤ R * B ^ D := Nat.mul_pos hR (Nat.pow_pos hB)
    calc (12 * (R * B ^ D) + 1) * (R * B ^ D) ^ D ≤ 31 * (R * B ^ D) * (R * B ^ D) ^ D :=
          Nat.mul_le_mul_right _ (by omega)
      _ = _ := by rw [mul_pow B]; ring
  | succ m ih =>
    have h1 := ih (B := B * (14 * (R * B ^ D) + 3)) (Nat.mul_pos hB (Nat.succ_pos _))
    simp only [params, hierBits, topSide, side]
    set L₀ := R * topSide D R m (B * (14 * (R * B ^ D) + 3)) ^ D
    set S := side L₀ (params D R m (B * (14 * (R * B ^ D) + 3)))
    have h2 : 1 ≤ R * B ^ D := Nat.mul_pos hR (Nat.pow_pos hB)
    have h3 : (26 * (R * B ^ D) + 5) * ((14 * (R * B ^ D) + 3) * S) ^ D ≤
        31 * R * (B * ((14 * (R * B ^ D) + 3) * S)) ^ D := by
      calc _ ≤ 31 * (R * B ^ D) * ((14 * (R * B ^ D) + 3) * S) ^ D :=
            Nat.mul_le_mul_right _ (by omega)
        _ = _ := by rw [mul_pow B]; ring
    calc _ ≤ 31 * R * (B * ((14 * (R * B ^ D) + 3) * S)) ^ D +
          31 * (m + 1) * R * (B * (14 * (R * B ^ D) + 3) * S) ^ D := Nat.add_le_add h3 h1
      _ = _ := by rw [mul_assoc B]; ring

/-- The side grows doubly exponentially with the number of levels. -/
theorem pow_le_topSide {D R : ℕ} (m : ℕ) (B : ℕ) :
    (R * B ^ D) ^ (D + 1) ^ m ≤ R * topSide D R m B ^ D := by
  induction m generalizing B with
  | zero => simp [topSide]
  | succ m ih =>
    have h1 : (R * B ^ D) ^ (D + 1) ≤ R * (B * (14 * (R * B ^ D) + 3)) ^ D := by
      calc (R * B ^ D) ^ (D + 1) = R * (B * (R * B ^ D)) ^ D := by
            rw [mul_pow B, pow_succ]; ring
        _ ≤ _ := by gcongr; omega
    calc (R * B ^ D) ^ (D + 1) ^ (m + 1) = ((R * B ^ D) ^ (D + 1)) ^ (D + 1) ^ m := by
          rw [← pow_mul, pow_succ' (D + 1) m]
      _ ≤ (R * (B * (14 * (R * B ^ D) + 3)) ^ D) ^ (D + 1) ^ m := Nat.pow_le_pow_left h1 _
      _ ≤ _ := ih _

theorem le_side (L₀ : ℕ) (Rs : List ℕ) : L₀ ≤ side L₀ Rs := by
  induction Rs with
  | nil => exact le_rfl
  | cons R Rs ih => exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

theorem le_rounds (T₀ : ℕ) (Rs : List ℕ) : T₀ + 1 ≤ rounds T₀ Rs + 1 := by
  induction Rs with
  | nil => exact le_rfl
  | cons R Rs ih =>
    rw [rounds_cons]
    exact ih.trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))

/-- **Failure probability `exp(-Ω(L))` with `L^ε` bits per site.** Let `K = 40 (D+1) 3^(D+1)`. For
every number `m` of levels, every `R ≥ K` and every `T₀` there are `L ≥ R^((D+1)^m)`, `T ≥ T₀` and a
decoder for `T + 1` rounds with these properties. In real time it needs at most `31 (m+1) R L^D`
bits in all, and its latency is less than `7L`. For all local stochastic noise of rate `exp(-A)`,
`A ≥ 2040 (D+1)`, it fails with probability at most
`2 (T+1) L^D exp(-A L / (20 (17K)^m))`. -/
theorem small_memory {D : ℕ} (hD : 0 < D) (m : ℕ) {R : ℕ} (hR : lossK D ≤ R) (T₀ : ℕ) :
    ∃ (L T : ℕ) (_ : NeZero L), R ^ (D + 1) ^ m ≤ L ∧ T₀ ≤ T ∧
      ∃ (dec : StDecoder D L T) (M : Stream D L T) (β ℓ : ℕ), M.Computes ℓ dec ∧ ℓ < 7 * L ∧
        @Fintype.card M.S M.fin = 2 ^ β ∧ β ≤ 31 * (m + 1) * R * L ^ D ∧
        ∀ A : ℝ, 2040 * ((D : ℝ) + 1) ≤ A → Suppresses dec (Real.exp (-A))
          (2 * (T + 1) * (L : ℝ) ^ D * Real.exp (-(A * L / (20 * (17 * lossK D) ^ m)))) := by
  have hK : 2 ≤ lossK D := by
    have : 1 ≤ (D + 1) * 3 ^ (D + 1) := Nat.mul_pos (Nat.succ_pos _) (by positivity)
    unfold lossK; omega
  have hR1 : 1 ≤ R := by omega
  set Rs := params D R m 1 with hRs
  set L₀ := R * topSide D R m 1 ^ D with hL₀
  have hL₀R : R ≤ L₀ := Nat.le_mul_of_pos_right _ (Nat.pow_pos (topSide_pos m le_rfl))
  have : NeZero L₀ := ⟨by omega⟩
  obtain ⟨M, hcard, hM⟩ := exists_stream_hier D L₀ T₀ Rs
  refine ⟨side L₀ Rs, rounds T₀ Rs, inferInstance, ?_, Nat.le_of_succ_le_succ (le_rounds T₀ Rs),
    hier D L₀ T₀ Rs, M, _, _, hM, hierLatency_le (by omega) Rs, hcard, ?_, fun A hA => ?_⟩
  · have h1 := pow_le_topSide (D := D) (R := R) m 1
    rw [one_pow, mul_one] at h1
    exact h1.trans (le_side L₀ Rs)
  · have h1 := hierBits_le (D := D) hR1 m (B := 1) le_rfl
    rwa [one_mul] at h1
  · have h1 := suppresses_hier (T₀ := T₀) hD (by omega : 2 ≤ L₀) Rs
      (fun R' h => hR.trans (le_of_mem_params m le_rfl R' h)) hA
    rw [hRs, length_params, ← hRs] at h1
    intro w hw
    refine (h1 w hw).trans ?_
    have h2 : ((T₀ : ℝ) + 1) ≤ rounds T₀ Rs + 1 := by exact_mod_cast le_rounds T₀ Rs
    have h3 : (L₀ : ℝ) ≤ side L₀ Rs := by exact_mod_cast le_side L₀ Rs
    gcongr

/-- **`O(log log L)` bits per site.** For every `D` there are constants `a` and `C` such that for
arbitrarily large `L` and `T` there is a decoder for the torus of side `L` and `T + 1` rounds, which
in real time needs at most `C (log₂ log₂ L + 1)` bits per site and has latency less than `7L`, and
fails with probability at most `2 (T+1) L^D exp(-A L / (20 (log₂ L)^a))` for all local stochastic
noise of rate `exp(-A)`, `A ≥ 2040 (D+1)`. -/
theorem loglog_memory {D : ℕ} (hD : 0 < D) : ∃ a C : ℕ, ∀ X : ℕ,
    ∃ (L T : ℕ) (_ : NeZero L), X ≤ L ∧ X ≤ T ∧
      ∃ (dec : StDecoder D L T) (M : Stream D L T) (β ℓ : ℕ), M.Computes ℓ dec ∧ ℓ < 7 * L ∧
        @Fintype.card M.S M.fin = 2 ^ β ∧ β ≤ C * (Nat.log 2 (Nat.log 2 L) + 1) * L ^ D ∧
        ∀ A : ℝ, 2040 * ((D : ℝ) + 1) ≤ A → Suppresses dec (Real.exp (-A))
          (2 * (T + 1) * (L : ℝ) ^ D *
            Real.exp (-(A * L / (20 * (Nat.log 2 L : ℝ) ^ a)))) := by
  have hK : 2 ≤ lossK D := by
    have : 1 ≤ (D + 1) * 3 ^ (D + 1) := Nat.mul_pos (Nat.succ_pos _) (by positivity)
    unfold lossK; omega
  refine ⟨Nat.clog 2 (17 * lossK D), 31 * lossK D, fun X => ?_⟩
  set a := Nat.clog 2 (17 * lossK D) with ha
  obtain ⟨L, T, hL, h1, h2, dec, M, β, ℓ, h3, h4, h5, h6, h7⟩ :=
    small_memory hD X (le_refl (lossK D)) X
  -- the number of levels is at most `log₂ log₂ L`
  have h8 : 2 ^ X ≤ Nat.log 2 L := by
    refine Nat.le_log_of_pow_le (by norm_num) (le_trans ?_ h1)
    calc 2 ^ 2 ^ X ≤ lossK D ^ 2 ^ X := Nat.pow_le_pow_left hK _
      _ ≤ lossK D ^ (D + 1) ^ X :=
        Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_left (by omega) _)
  have h9 : X ≤ Nat.log 2 (Nat.log 2 L) := Nat.le_log_of_pow_le (by norm_num) h8
  have h10 : X ≤ L := h9.trans ((Nat.log_le_self _ _).trans (Nat.log_le_self _ _))
  refine ⟨L, T, hL, h10, h2, dec, M, β, ℓ, h3, h4, h5, h6.trans ?_, fun A hA w hw => ?_⟩
  · calc 31 * (X + 1) * lossK D * L ^ D = 31 * lossK D * (X + 1) * L ^ D := by ring
      _ ≤ _ := by gcongr
  · refine (h7 A hA w hw).trans ?_
    have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
    have hA0 : 0 ≤ A := by nlinarith
    have h11 : (17 * lossK D) ^ X ≤ Nat.log 2 L ^ a := by
      calc (17 * lossK D) ^ X ≤ (2 ^ a) ^ X :=
            Nat.pow_le_pow_left (Nat.le_pow_clog (by norm_num) _) _
        _ = (2 ^ X) ^ a := by rw [← pow_mul, ← pow_mul, mul_comm]
        _ ≤ _ := Nat.pow_le_pow_left h8 _
    have h12 : (17 * (lossK D : ℝ)) ^ X ≤ (Nat.log 2 L : ℝ) ^ a := by exact_mod_cast h11
    have h13 : (0 : ℝ) < lossK D := by exact_mod_cast (by omega : 0 < lossK D)
    gcongr

end LocalDecoder.Memory
