/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Latency.ToricAutomaton
import FTQCLean.FT.Decoding.UnionFind.DoublingTail

/-!
# A local decoder for the toric code with mean time `O(log L · log log L)`

The automaton `UnionFind.DoublingAutomaton.run` for point syndromes on the torus `(ℤ/L)^D`.

* `doublingDecoder_isLocal`: the output after `n` steps is local with windows of radius `n`, in the
  sense of the lower bound `exists_log_le_mean_time`.
* `doublingDecoder_bounds`: for every local stochastic noise of rate `p ≤ q^58` with
  `16 e D q ≤ 1`, the failure probability is at most `L^D (8 e D q)^L`, and the mean decoding time
  is at most `117 D (log₂ L + 1) (⌈log₂ (56 D)⌉ + ⌈log₂ (log₂ L + 1)⌉)`.
* `doublingDecoder_memory`: labels are at most `|V| (|V| + 1)` and wave variables at most `|V|`, so
  every processor stores `O(log L)` bits.

## Comparison with the sources

E. Lake, *Fast offline decoding with local message-passing automata*, arXiv:2506.03266, proves mean
time `O((log L)^η)`, `η < log_2 13`, with `O(log L)` bits on every site. The automaton of
`FTQCLean/FT/LocalDecoder/Latency/ToricAutomaton.lean` has mean time `O(log² L)`. The lower bound of
`FTQCLean/FT/LocalDecoder/Latency/TorusLogTime.lean` for all local decoders is `c log L`, so with
`O(log L)` bits on every site the bounds now agree up to the factor `log log L`. With unbounded
memory `O(log L)` is reached in `FTQCLean/FT/LocalDecoder/Latency/TorusOptimalTime.lean`. The
threshold obtained here is much smaller than there: the exponent `58` comes from a crude count. As
for the first automaton, the processors have a common clock, and the correction is changed only at
the end of an epoch, which arXiv:2506.03266 does not count as local.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Torus

variable {D L : ℕ} [NeZero L]

/-- The number of stages of the first epoch. -/
def stageNumber (D L : ℕ) : ℕ := Nat.clog 2 (56 * D) + Nat.clog 2 (Nat.log 2 L + 1)

/-- **The decoder**: the output of the automaton with doubling growth after `n` steps. It does not
depend on the noise. -/
noncomputable def doublingDecoder (D L : ℕ) [NeZero L] (n : ℕ) (σ : (Fin D → ZMod L) → F2) :
    (Fin D → ZMod L) × Fin D → F2 :=
  (DoublingAutomaton.run ends noOpen (number D L) σ ∅ (radius D L) (stageNumber D L) n).out

/-- After `n` steps the output is local with windows of radius `n`. -/
theorem doublingDecoder_isLocal (n : ℕ) : IsLocal (window n) (doublingDecoder D L n) := by
  intro σ σ' e h
  exact (DoublingAutomaton.run_same (ends := ends) (O := noOpen) (num := number D L) (σ := σ)
    (ε := ∅) (σ' := σ') (ε' := ∅) (fun _ => not_false) (radius D L) (stageNumber D L) n e.1
      fun w hw => ⟨h w (Or.inl (near_of_within hw)), fun _ _ => Iff.rfl⟩).out (e, false) rfl

/-- **The memory of a processor**: at all times the label is at most `|V| (|V| + 1)` and the wave
variable at most `|V| = L^D`. The rest is a pointer, some bits and the common clock. -/
theorem doublingDecoder_memory (n : ℕ) (σ : (Fin D → ZMod L) → F2) (v : Fin D → ZMod L) :
    let s := DoublingAutomaton.run ends noOpen (number D L) σ ∅ (radius D L) (stageNumber D L) n
    s.cell.lab v ≤ L ^ D * (L ^ D + 1) ∧ s.wave v ≤ L ^ D := by
  have hcard : Fintype.card (Fin D → ZMod L) = L ^ D := by simp
  rw [← hcard]
  exact ⟨DoublingAutomaton.run_lab_le (fun v => (Fintype.equivFin _ v).isLt) _ _ n v,
    DoublingAutomaton.run_wave_le _ _ n v⟩

open Classical in
/-- **A local decoder for the toric code with failure `exp(-Ω(L))` and mean time
`O(log L · log log L)`.** Let the faults be local stochastic with rate `p ≤ q^58`, where
`16 e D q ≤ 1`. There is a time `τ Φ` such that from this time on the output of the automaton does
not change and has the right syndrome; `τ` has mean at most
`117 D (log₂ L + 1) (⌈log₂ (56 D)⌉ + ⌈log₂ (log₂ L + 1)⌉)`; and the residual error winds around the
torus with probability at most `L^D (8 e D q)^L`. -/
theorem doublingDecoder_bounds (hD : 0 < D) (hL : 2 ≤ L)
    {w : Finset ((Fin D → ZMod L) × Fin D) → ℝ}
    {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hpq : p ≤ q ^ 58) (hq : 16 * Real.exp 1 * D * q ≤ 1) :
    ∃ τ : Finset ((Fin D → ZMod L) × Fin D) → ℕ,
      (∀ Φ n, τ Φ ≤ n → Valid ends noOpen (doublingDecoder D L n) Φ ∧
        doublingDecoder D L n (relBd ends noOpen (F2.indicator Φ)) =
          doublingDecoder D L (τ Φ) (relBd ends noOpen (F2.indicator Φ))) ∧
      ∑ Φ, w Φ * τ Φ ≤ 117 * (D : ℝ) * (Nat.log 2 L + 1) *
        (Nat.clog 2 (56 * D) + Nat.clog 2 (Nat.log 2 L + 1)) ∧
      ∑ Φ with F2.indicator Φ + doublingDecoder D L (τ Φ) (relBd ends noOpen (F2.indicator Φ)) ∉
          noWinding D L,
        w Φ ≤ (L : ℝ) ^ D * (8 * Real.exp 1 * D * q) ^ L := by
  -- hide the large power from the arithmetic tactics
  have hpq' : Unit → p ≤ q ^ 58 := fun _ => hpq
  clear hpq
  set R := radius D L with hR
  set J := stageNumber D L with hJdef
  set N := L ^ D with hN
  have hO : ∀ v : Fin D → ZMod L, ¬ noOpen v := fun _ => not_false
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have he : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
  have hcardV : Fintype.card (Fin D → ZMod L) = N := by simp [hN]
  have hcardE : Fintype.card ((Fin D → ZMod L) × Fin D) = N * D := by simp [hN]
  have hfaults : ∀ Φ : Finset ((Fin D → ZMod L) × Fin D), faults (F2.indicator Φ) ∅ ⊆ Φ := by
    intro Φ e he
    by_contra h
    simp [faults, F2.indicator, h] at he
  have hdeg := card_neighbor_le (D := D) (L := L)
  have hΔ1 : 1 ≤ 4 * D := by omega
  set r := 8 * Real.exp 1 * D * q with hr
  have hr0 : 0 ≤ r := by positivity
  have hr2 : r ≤ 1 / 2 := by rw [hr]; linarith
  have hrr : 2 * Real.exp 1 * ((4 * D : ℕ) : ℝ) * q = r := by rw [hr]; push_cast; ring
  have hq1 : q ≤ 1 := by
    have : q ≤ 16 * Real.exp 1 * D * q := by
      have h1 : (1 : ℝ) ≤ 16 * Real.exp 1 * D := by nlinarith
      nlinarith
    linarith
  have hr1 : 2 * Real.exp 1 * ((4 * D : ℕ) : ℝ) * q < 1 := by rw [hrr]; linarith
  have hN1' : 1 ≤ N := Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1'
  -- the common prefactor
  have hpre : ∀ k : ℕ, (Fintype.card ((Fin D → ZMod L) × Fin D) : ℝ) /
      (Real.exp 1 * ((4 * D : ℕ) : ℝ)) * r ^ k / (1 - r) ≤ N * r ^ k := by
    intro k
    rw [hcardE]
    have h1 : ((N * D : ℕ) : ℝ) / (Real.exp 1 * ((4 * D : ℕ) : ℝ)) ≤ N / 2 := by
      rw [div_le_iff₀ (by positivity)]
      push_cast
      have : (N : ℝ) * D * 1 ≤ N * D * (2 * Real.exp 1) := by gcongr; linarith
      nlinarith
    rw [div_le_iff₀ (by linarith)]
    have h2 : (0 : ℝ) ≤ r ^ k := by positivity
    calc _ ≤ (N : ℝ) / 2 * r ^ k := by gcongr
      _ = N * r ^ k * (1 / 2) := by ring
      _ ≤ _ := by gcongr; linarith
  -- the parameters
  have hlog : 1 ≤ Nat.log 2 L := Nat.log_pos (by norm_num) hL
  have hR6 : 6 * D ≤ R := by
    rw [hR, radius]
    calc 6 * D = 3 * D * 2 := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
  have hR1 : 1 ≤ R := by omega
  have hJ : 14 * (R + 1) ≤ 2 ^ J := by
    have h1 : 56 * D ≤ 2 ^ Nat.clog 2 (56 * D) := Nat.le_pow_clog (by norm_num) _
    have h2 : Nat.log 2 L + 1 ≤ 2 ^ Nat.clog 2 (Nat.log 2 L + 1) :=
      Nat.le_pow_clog (by norm_num) _
    calc 14 * (R + 1) ≤ 56 * D * (Nat.log 2 L + 1) := by
          have h3 : 1 ≤ D * (Nat.log 2 L + 1) := Nat.mul_pos hD (Nat.succ_pos _)
          rw [hR, radius]; nlinarith
      _ ≤ 2 ^ Nat.clog 2 (56 * D) * 2 ^ Nat.clog 2 (Nat.log 2 L + 1) := Nat.mul_le_mul h1 h2
      _ = 2 ^ J := by rw [← pow_add, hJdef, stageNumber]
  have hJ1 : 1 ≤ J := by
    by_contra h
    rw [show J = 0 by omega, pow_zero] at hJ
    omega
  refine ⟨fun Φ => DoublingAutomaton.settle ends noOpen (number D L) R J (F2.indicator Φ) ∅,
    fun Φ n hn => ⟨?_,
      (DoublingAutomaton.run_out_settle hO number_injective R J (F2.indicator Φ) ∅ hn).trans
        (DoublingAutomaton.run_out_settle hO number_injective R J (F2.indicator Φ) ∅ le_rfl).symm⟩,
      ?_, ?_⟩
  · -- validity
    change relBd ends noOpen (doublingDecoder D L n (relBd ends noOpen (F2.indicator Φ))) = _
    have h1 := DoublingAutomaton.run_out_settle hO number_injective R J (F2.indicator Φ) ∅ hn
    unfold doublingDecoder
    rw [h1]
    exact DoublingAutomaton.relBd_corrFinal hO number_injective _ _
  · -- mean time
    have h1 := DoublingAutomaton.mean_settle_le (O := noOpen) hO
      (number_injective (D := D) (L := L)) hdeg hΔ1 h hp0 hq0 hq1 (hpq' ()) hr1 hR1 hJ (ζ :=
          F2.indicator)
      (η := fun _ => ∅) hfaults
    refine h1.trans ?_
    rw [hrr]
    have h2 := hpre (R + 1)
    have h3 : (N : ℝ) * r ^ (R + 1) ≤ 1 / (N : ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      have h4 : (N : ℝ) ^ 3 ≤ 2 ^ R := by
        have h5 : L ≤ 2 ^ (Nat.log 2 L + 1) := (Nat.lt_pow_succ_log_self (by norm_num) L).le
        have h6 : N ^ 3 ≤ 2 ^ R := by
          calc N ^ 3 = L ^ (D * 3) := by rw [hN, pow_mul]
            _ ≤ (2 ^ (Nat.log 2 L + 1)) ^ (D * 3) := Nat.pow_le_pow_left h5 _
            _ = 2 ^ R := by rw [← pow_mul, hR, radius]; congr 1; ring
        exact_mod_cast h6
      have h7 : r ^ (R + 1) ≤ (1 / 2) ^ R :=
        (pow_le_pow_left₀ hr0 hr2 _).trans (pow_le_pow_of_le_one (by norm_num) (by norm_num)
          (Nat.le_succ R))
      calc (N : ℝ) * r ^ (R + 1) * N ^ 2 = N ^ 3 * r ^ (R + 1) := by ring
        _ ≤ 2 ^ R * (1 / 2) ^ R := by gcongr
        _ = 1 := by rw [← mul_pow]; norm_num
    have h8 : (DoublingAutomaton.len R J : ℝ) ≤ 18 * R * J := by
      have : DoublingAutomaton.len R J ≤ 18 * R * J := by
        unfold DoublingAutomaton.len
        have h9 : (4 * R + 6) * J ≤ 10 * R * J := Nat.mul_le_mul_right _ (by omega)
        have h10 : R * 1 ≤ R * J := Nat.mul_le_mul_left _ hJ1
        nlinarith
      exact_mod_cast this
    have h9 : (DoublingAutomaton.len (Fintype.card (Fin D → ZMod L))
        (Fintype.card ((Fin D → ZMod L) × Fin D)) : ℝ) ≤ 18 * D * N ^ 2 := by
      have : DoublingAutomaton.len (Fintype.card (Fin D → ZMod L))
          (Fintype.card ((Fin D → ZMod L) × Fin D)) ≤ 18 * D * N ^ 2 := by
        rw [hcardV, hcardE]
        unfold DoublingAutomaton.len
        have h9 : (4 * N + 6) * (N * D) ≤ 10 * N * (N * D) := Nat.mul_le_mul_right _ (by omega)
        have h10 : N * 1 ≤ N * (N * D) := Nat.mul_le_mul_left _ (Nat.mul_pos hN1' hD)
        nlinarith
      exact_mod_cast this
    have hRD : (R : ℝ) = 3 * D * (Nat.log 2 L + 1) := by rw [hR, radius]; push_cast; ring
    have hJJ : (J : ℝ) = Nat.clog 2 (56 * D) + Nat.clog 2 (Nat.log 2 L + 1) := by
      rw [hJdef, stageNumber]; push_cast; ring
    have hDR : 6 * (D : ℝ) ≤ R * J := by
      have : 6 * D ≤ R * J := hR6.trans (Nat.le_mul_of_pos_right _ hJ1)
      exact_mod_cast this
    push_cast
    set A : ℝ := (DoublingAutomaton.len R J : ℝ)
    set B : ℝ := (DoublingAutomaton.len (Fintype.card (Fin D → ZMod L))
        (Fintype.card ((Fin D → ZMod L) × Fin D)) : ℝ)
    have hN2 : (0 : ℝ) < N ^ 2 := by positivity
    have hfin : (A + B) * (1 / (N : ℝ) ^ 2) ≤ 18 * R * J + 18 * D := by
      rw [mul_one_div, div_le_iff₀ hN2]
      have hN2' : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN1
      nlinarith [mul_le_mul_of_nonneg_left hN2' (show (0 : ℝ) ≤ 18 * (R : ℝ) * J by positivity)]
    calc _ ≤ A + (A + B) * (1 / (N : ℝ) ^ 2) := by
          push_cast at h2
          have h12 : 0 ≤ A + B := by positivity
          have h13 := mul_le_mul_of_nonneg_left (h2.trans h3) h12
          linarith
      _ ≤ 39 * (R * J) := by linarith
      _ = _ := by rw [hRD, hJJ]; ring
  · -- failure
    have h1 := DoublingAutomaton.prob_fail_le (O := noOpen) hO
      (number_injective (D := D) (L := L)) hL (fun w hw hw' => mem_noWinding hw hw') hdeg hΔ1 h
      hp0 hq0 hq1 (hpq' ()) hr1
    rw [hrr] at h1
    have h2 := h1.trans (hpre L)
    rw [hN] at h2
    push_cast at h2
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ) h2
    refine mem_filter.2 ⟨mem_univ _, F2.indicator Φ, ∅, hfaults Φ, ?_⟩
    have h3 := (mem_filter.1 hΦ).2
    unfold doublingDecoder at h3
    rwa [DoublingAutomaton.run_out_settle hO number_injective R J (F2.indicator Φ) ∅ le_rfl] at h3

end LocalDecoder.Torus
