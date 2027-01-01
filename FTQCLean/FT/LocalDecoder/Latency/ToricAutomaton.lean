/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.LocalDecoder.Latency.TorusLogTime
import FTQCLean.FT.Decoding.UnionFind.AutomatonTail

/-!
# A local decoder for the toric code: `exp(-Ω(L))` failure and mean time `O(log² L)`

The automaton `UnionFind.Automaton.run` for point syndromes on the torus `(ℤ/L)^D`. A residual error
without syndrome is a logical error if its winding number modulo `2` around some direction does not
vanish.

* `mem_noWinding`: a relative cycle of weight less than `L` has no winding.
* `decoder_isLocal`: the output after `n` steps is local with windows of radius `n`, in the sense of
  the lower bound `exists_log_le_mean_time`.
* `decoder_bounds`: for every local stochastic noise of rate `p ≤ q^6` with `16 e D q ≤ 1`, the
  failure probability is at most `L^D (8 e D q)^L`, and the mean decoding time is at most
  `792 D² (log₂ L + 1)²`.

So for local decoders with unbounded memory the least mean time under independent faults is at
least `c log L`, and this automaton, with labels of `O(log L)` bits, needs `O(log² L)`. With
unbounded memory `O(log L)` is enough (`FTQCLean/FT/LocalDecoder/Latency/TorusOptimalTime.lean`).
Compare E. Lake, arXiv:2506.03266: failure `(p/p_c)^Ω(L^β)` with `β > log_13 2` and mean time
`O((log L)^η)` with `η < log_2 13`.
-/

open Finset Peeling UnionFind

namespace LocalDecoder.Torus

variable {D L : ℕ} [NeZero L]

/-! ### Winding numbers -/

/-- The number modulo `2` of edges of `w` in direction `i` that start in the plane `x i = c`. -/
def flux (i : Fin D) (c : ZMod L) (w : (Fin D → ZMod L) × Fin D → F2) : F2 :=
  ∑ x : Fin D → ZMod L with x i = c, w (x, i)

/-- The vectors whose winding number modulo `2` vanishes in every direction. -/
def noWinding (D L : ℕ) [NeZero L] : Submodule F2 ((Fin D → ZMod L) × Fin D → F2) where
  carrier := {w | ∀ i, flux i 0 w = 0}
  add_mem' {a b} ha hb i := by
    have h1 := ha i
    have h2 := hb i
    unfold flux at h1 h2 ⊢
    simp only [Pi.add_apply, sum_add_distrib, h1, h2, add_zero]
  zero_mem' i := by simp [flux]
  smul_mem' a w hw i := by
    have h1 := hw i
    unfold flux at h1 ⊢
    simp only [Pi.smul_apply, smul_eq_mul, ← mul_sum, h1, mul_zero]

theorem relBd_torus (w : (Fin D → ZMod L) × Fin D → F2) (x : Fin D → ZMod L) :
    relBd ends noOpen w x = ∑ j, (w (x, j) + w (x - Pi.single j 1, j)) := by
  rw [relBd_eq_ite, ite_eq_right not_false, bd_apply, Fintype.sum_prod_type_right]
  refine sum_congr rfl fun j _ => ?_
  simp only [EndpointPairing.mark, ends, Pi.add_apply, mul_add, sum_add_distrib]
  congr 1
  · rw [sum_eq_single_of_mem x (mem_univ _) fun y _ hy => by simp [Ne.symm hy]]
    simp
  · rw [sum_eq_single_of_mem (x - Pi.single j 1) (mem_univ _) fun y _ hy => ?_]
    · simp
    · have : x ≠ y + Pi.single j 1 := fun h => hy (by rw [h, add_sub_cancel_right])
      simp [this]

/-- A cycle crosses all parallel planes with the same parity. -/
theorem flux_eq {w : (Fin D → ZMod L) × Fin D → F2} (hw : relBd ends noOpen w = 0) (i : Fin D)
    (c : ZMod L) : flux i (c - 1) w = flux i c w := by
  have h0 : ∑ x : Fin D → ZMod L with x i = c, relBd ends noOpen w x = 0 := by simp [hw]
  simp only [relBd_torus] at h0
  rw [sum_comm, sum_eq_single_of_mem i (mem_univ _) fun j _ hj => ?_, sum_add_distrib] at h0
  · have h1 : ∑ x : Fin D → ZMod L with x i = c, w (x - Pi.single i 1, i) = flux i (c - 1) w := by
      unfold flux
      refine sum_bij (fun x _ => x - Pi.single i 1) (fun x hx => ?_) (fun x _ y _ h => ?_)
        (fun y hy => ⟨y + Pi.single i 1, ?_, ?_⟩) fun x _ => rfl
      · simp [(mem_filter.1 hx).2]
      · exact sub_left_injective h
      · simp [(mem_filter.1 hy).2]
      · simp
    rw [h1] at h0
    have h2 := congrArg (· + flux i (c - 1) w) h0
    simp only [add_assoc, F2.add_self, add_zero, zero_add] at h2
    exact h2.symm
  · have h1 : ∑ x : Fin D → ZMod L with x i = c, w (x - Pi.single j 1, j) =
        ∑ x : Fin D → ZMod L with x i = c, w (x, j) := by
      refine sum_bij (fun x _ => x - Pi.single j 1) (fun x hx => ?_) (fun x _ y _ h => ?_)
        (fun y hy => ⟨y + Pi.single j 1, ?_, ?_⟩) fun x _ => rfl
      · simp [(mem_filter.1 hx).2, Ne.symm hj]
      · exact sub_left_injective h
      · simp [(mem_filter.1 hy).2, Ne.symm hj]
      · simp
    rw [sum_add_distrib, h1, F2.add_self]

/-- **The distance**: a cycle of weight less than `L` does not wind around the torus. -/
theorem mem_noWinding {w : (Fin D → ZMod L) × Fin D → F2} (hw : relBd ends noOpen w = 0)
    (hL : #(univ.filter (w · ≠ 0)) < L) : w ∈ noWinding D L := by
  intro i
  by_contra hne
  have hall : ∀ n : ℕ, flux i (n : ZMod L) w ≠ 0 := by
    intro n
    induction n with
    | zero => simpa using hne
    | succ n ih =>
      rw [← flux_eq hw i ((n + 1 : ℕ) : ZMod L)]
      simpa using ih
  refine absurd hL (not_lt.2 ?_)
  calc L = #(univ : Finset (ZMod L)) := by rw [Finset.card_univ, ZMod.card]
    _ ≤ #((univ.filter (w · ≠ 0)).image fun e => e.1 i) := by
        refine card_le_card fun c _ => ?_
        have h1 := hall c.val
        rw [ZMod.natCast_zmod_val] at h1
        obtain ⟨x, hx, hwx⟩ := exists_ne_zero_of_sum_ne_zero h1
        exact mem_image.2 ⟨(x, i), mem_filter.2 ⟨mem_univ _, hwx⟩, (mem_filter.1 hx).2⟩
    _ ≤ _ := card_image_le

/-! ### The degree -/

open Classical in
theorem card_neighbor_le (e : (Fin D → ZMod L) × Fin D) :
    #((edgeGraph (ends (D := D) (L := L)) noOpen).neighborFinset e) ≤ 4 * D := by
  have hsub : (edgeGraph (ends (D := D) (L := L)) noOpen).neighborFinset e ⊆
      (univ : Finset ((Bool × Bool) × Fin D)).image fun a =>
        ((if a.1.1 then (ends e).1 else (ends e).2) - (if a.1.2 then Pi.single a.2 1 else 0),
          a.2) := by
    intro f hf
    rw [SimpleGraph.mem_neighborFinset] at hf
    obtain ⟨-, w, -, h1, h2⟩ := hf
    obtain ⟨y, j⟩ := f
    rw [mem_image]
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · refine ⟨((true, false), j), mem_univ _, ?_⟩
      have h2' : y = w := h2
      simp [h1, h2']
    · refine ⟨((true, true), j), mem_univ _, ?_⟩
      have h2' : y + Pi.single j 1 = w := h2
      simp [h1, ← h2']
    · refine ⟨((false, false), j), mem_univ _, ?_⟩
      have h2' : y = w := h2
      simp [h1, h2']
    · refine ⟨((false, true), j), mem_univ _, ?_⟩
      have h2' : y + Pi.single j 1 = w := h2
      simp [h1, ← h2']
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  simp

/-! ### The decoder -/

/-- The parameter of the first epoch: `R = 3 D (log₂ L + 1)`. -/
def radius (D L : ℕ) : ℕ := 3 * D * (Nat.log 2 L + 1)

/-- The identity numbers of the vertices. -/
noncomputable def number (D L : ℕ) [NeZero L] (v : Fin D → ZMod L) : ℕ := Fintype.equivFin _ v

theorem number_injective : Function.Injective (number D L) :=
  Fin.val_injective.comp (Fintype.equivFin _).injective

/-- **The decoder**: the output of the automaton after `n` steps. It does not depend on the
noise. -/
noncomputable def decoder (D L : ℕ) [NeZero L] (n : ℕ) (σ : (Fin D → ZMod L) → F2) :
    (Fin D → ZMod L) × Fin D → F2 :=
  (Automaton.run ends noOpen (number D L) σ ∅ (radius D L) (3 * radius D L) n).out

omit [NeZero L] in
theorem near_of_within {n : ℕ} {v w : Fin D → ZMod L}
    (h : Automaton.Within ends noOpen n v w) : Near n v w := by
  induction h with
  | refl n v => exact near_refl _ _
  | @step n h w _ _ ih =>
    have h1 : Near 1 (endOf ends h) (endOf ends (ClusterAutomaton.mirror h)) := by
      obtain ⟨e, b⟩ := h
      cases b
      · exact near_ends e
      · exact (near_ends e).symm
    exact (h1.trans ih).mono (by omega)

/-- After `n` steps the output is local with windows of radius `n`. -/
theorem decoder_isLocal (n : ℕ) : IsLocal (window n) (decoder D L n) := by
  intro σ σ' e h
  exact (Automaton.run_same (ends := ends) (O := noOpen) (num := number D L) (σ := σ) (ε := ∅)
    (σ' := σ') (ε' := ∅) (radius D L) (3 * radius D L) n e.1 not_false fun w hw =>
      ⟨h w (Or.inl (near_of_within hw)), fun _ _ => Iff.rfl⟩).out (e, false) rfl

open Classical in
/-- **A local decoder for the toric code with failure `exp(-Ω(L))` and mean time `O(log² L)`.** Let
the faults be local stochastic with rate `p ≤ q^6`, where `16 e D q ≤ 1`. There is a time `τ Φ` such
that from this time on the output of the automaton does not change and has the right syndrome;
`τ` has mean at most `792 D² (log₂ L + 1)²`; and the residual error winds around the torus with
probability at most `L^D (8 e D q)^L`. -/
theorem decoder_bounds (hD : 0 < D) (hL : 2 ≤ L) {w : Finset ((Fin D → ZMod L) × Fin D) → ℝ}
    {p q : ℝ} (h : IsLocalStochastic w (fun _ => p)) (hp0 : 0 ≤ p) (hq0 : 0 ≤ q)
    (hpq : p ≤ q ^ 6) (hq : 16 * Real.exp 1 * D * q ≤ 1) :
    ∃ τ : Finset ((Fin D → ZMod L) × Fin D) → ℕ,
      (∀ Φ n, τ Φ ≤ n → Valid ends noOpen (decoder D L n) Φ ∧
        decoder D L n (relBd ends noOpen (F2.indicator Φ)) =
          decoder D L (τ Φ) (relBd ends noOpen (F2.indicator Φ))) ∧
      ∑ Φ, w Φ * τ Φ ≤ 792 * (D : ℝ) ^ 2 * (Nat.log 2 L + 1) ^ 2 ∧
      ∑ Φ with F2.indicator Φ + decoder D L (τ Φ) (relBd ends noOpen (F2.indicator Φ)) ∉ noWinding D
          L, w Φ ≤
        (L : ℝ) ^ D * (8 * Real.exp 1 * D * q) ^ L := by
  set R := radius D L with hR
  set N := L ^ D with hN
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
  have hN1 : (1 : ℝ) ≤ N := by
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (pow_ne_zero _ (by omega))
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
  have hR1 : 1 ≤ R := by
    rw [hR, radius]
    exact Nat.one_le_iff_ne_zero.2 (by positivity)
  refine ⟨fun Φ => Automaton.settle ends noOpen (number D L) R (3 * R) (F2.indicator Φ) ∅,
    fun Φ n hn => ⟨Automaton.relBd_run_settle number_injective R (3 * R) (F2.indicator Φ) ∅ hn,
      (Automaton.run_out_settle number_injective R (3 * R) (F2.indicator Φ) ∅ hn).trans
        (Automaton.run_out_settle number_injective R (3 * R) (F2.indicator Φ) ∅ le_rfl).symm⟩, ?_,
            ?_⟩
  · -- mean time
    have h1 := Automaton.mean_settle_le (O := noOpen) (number_injective (D := D) (L := L)) hdeg hΔ1
      h hp0 hq0 hq1 hpq hr1 hR1 (ζ := F2.indicator) (η := fun _ => ∅) hfaults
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
    have h8 : (Automaton.len R (3 * R) : ℝ) ≤ 32 * R ^ 2 := by
      have : Automaton.len R (3 * R) ≤ 32 * R ^ 2 := by unfold Automaton.len; nlinarith
      exact_mod_cast this
    have h9 : (Automaton.len (Fintype.card (Fin D → ZMod L))
        (Fintype.card (((Fin D → ZMod L) × Fin D) × Bool)) : ℝ) ≤ 24 * D * N ^ 2 := by
      have hN1' : 1 ≤ N := by exact_mod_cast hN1
      have : Automaton.len (Fintype.card (Fin D → ZMod L))
          (Fintype.card (((Fin D → ZMod L) × Fin D) × Bool)) ≤ 24 * D * N ^ 2 := by
        rw [Fintype.card_prod, hcardV, hcardE, Fintype.card_bool]
        unfold Automaton.len
        have hND : 1 ≤ N * D := Nat.mul_pos hN1' hD
        calc (3 * N + 5) * (N * D * 2 + 1) ≤ (8 * N) * (3 * (N * D)) :=
              Nat.mul_le_mul (by omega) (by omega)
          _ = _ := by ring
      exact_mod_cast this
    have hRD : (R : ℝ) = 3 * D * (Nat.log 2 L + 1) := by rw [hR, radius]; push_cast; ring
    have hDR : (D : ℝ) ≤ R ^ 2 := by
      have h10 : D ≤ R := by
        rw [hR, radius]; nlinarith [Nat.zero_le (Nat.log 2 L), Nat.zero_le (D * Nat.log 2 L)]
      have : D ≤ R ^ 2 := h10.trans (Nat.le_self_pow (by norm_num) R)
      exact_mod_cast this
    push_cast
    set A : ℝ := (Automaton.len R (3 * R) : ℝ)
    set B : ℝ := (Automaton.len (Fintype.card (Fin D → ZMod L))
        (Fintype.card (((Fin D → ZMod L) × Fin D) × Bool)) : ℝ)
    have hN2 : (0 : ℝ) < N ^ 2 := by positivity
    have hfin : (A + B) * (1 / (N : ℝ) ^ 2) ≤ 32 * R ^ 2 + 24 * D := by
      rw [mul_one_div, div_le_iff₀ hN2]
      have hN2' : (1 : ℝ) ≤ N ^ 2 := one_le_pow₀ hN1
      nlinarith [mul_le_mul_of_nonneg_left hN2' (show (0 : ℝ) ≤ 32 * (R : ℝ) ^ 2 by positivity)]
    calc _ ≤ A + (A + B) * (1 / (N : ℝ) ^ 2) := by
          push_cast at h2
          have h12 : 0 ≤ A + B := by positivity
          have h13 := mul_le_mul_of_nonneg_left (h2.trans h3) h12
          linarith
      _ ≤ 88 * R ^ 2 := by linarith
      _ = _ := by rw [hRD]; ring
  · -- failure
    have h1 := Automaton.prob_run_fail_le (O := noOpen) (number_injective (D := D) (L := L)) hL
      (fun w hw hw' => mem_noWinding hw hw') hdeg hΔ1 h hp0 hq0 hq1 hpq hr1 R (3 * R)
    rw [hrr] at h1
    have h2 := h1.trans (hpre L)
    rw [hN] at h2
    push_cast at h2
    refine le_trans (sum_le_sum_of_subset_of_nonneg (fun Φ hΦ => ?_) fun Φ _ _ => h.nonneg Φ) h2
    refine mem_filter.2 ⟨mem_univ _, F2.indicator Φ, ∅, _, hfaults Φ, le_rfl, ?_⟩
    rw [Automaton.run_out_final number_injective R (3 * R) le_rfl]
    have h3 := (mem_filter.1 hΦ).2
    unfold decoder at h3
    rwa [Automaton.run_out_settle number_injective R (3 * R) (F2.indicator Φ) ∅ le_rfl] at h3

end LocalDecoder.Torus
