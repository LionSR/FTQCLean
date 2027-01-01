/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Overview
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite examples of the reliability bounds

The damping tests use the same noise strength, width and target error.
The positive result concerns a classical bit. The impossibility results allow
any intermediate control channels on the eight qubits.
-/

open Matrix LinearCode Reliability
open scoped Kronecker

namespace ReliabilityTests

section Subsystem

open Reliability.Majority

/-- The gauge has 62 qubits. The proposed Singleton inequality counts them
together with the logical qubit and would require 63 ≤ 62. -/
example : OneClean (Sites (Fin 7)) 2 ∧ ¬ (1 + 62 + 2 * 2 ≤ 64 + 2) :=
  ⟨example64, by decide⟩

/-- One decoder, given by the inverse of the encoder, for a coherent sum
of arbitrary single-site errors on the 29 by 29 square. -/
example :
    let I := Sites (Fin 28)
    ∃ U : Matrix (I → F2) (F2 × F2 × Rest I) ℂ, U.IsUnitaryBetween ∧
      let W := U * ((1 : Matrix F2 F2 ℂ) ⊗ₖ basisInclusion (start I))
      SubsystemDistance W 3 ∧
      ∀ E ∈ siteErrors (fun _ : I ↦ F2) 1, ∃ B : Matrix (F2 × Rest I) (Rest I) ℂ,
        Uᴴ * E * W = (1 : Matrix F2 F2 ℂ) ⊗ₖ B :=
  example841.unitary (by simp [Sites]) (by decide)

/-- Even codes with no stabilizer structure need at least 810 sites
to reach distance ten with one clean auxiliary qubit. -/
example {ι G : Type} [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G] [Nonempty G]
    {W : Matrix (ι → F2) (F2 × G) ℂ} (hd : SubsystemDistance W 10)
    (hf : 2 ^ Fintype.card ι ≤ 4 * Fintype.card G) : 810 ≤ Fintype.card ι := by
  apply hd.one_clean_bound (by decide)
  rw [show Fintype.card F2 = 2 from ZMod.card _]
  omega

end Subsystem

section UnknownSites

open Reliability.Majority Reliability.ExactMemory.LocalFaults

/-- All 6,841 sites are vulnerable. Use the 29 by 29 square to protect
one qubit and restore its clean auxiliary qubit from the other sites. -/
example : Reliable F2 (Sites (Fin 28) ⊕ Fin 6000) 1 (List.replicate 1000 1) :=
  clean_steps (t := 1) (w := 1) (p := 1000) example841 (by simp [Sites])
    Nat.one_pos (by rw [Fintype.card_fin])

/-- Every burst has to meet the ordinary code bound. The total volume
bound alone would allow this burst. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (hi : Fintype.card ι = 10) :
    ¬ Reliable F2 ι 1 [1, 2, 1] := by
  intro h
  have hh := h.burst (t := 2) (by simp)
  omega

/-- For this duration even twice the width of the controlled construction
is insufficient for any code with no intermediate intervention. -/
example : Feasible 23517853645056 10000000000000 ∧
    ∀ (ι : Type) [Fintype ι] [DecidableEq ι], Fintype.card ι ≤ 2 * 23517853645056 →
      ∀ ts : List ℕ, ts.sum = 10000000000000 → ¬ Passive F2 ι 1 ts := by
  constructor
  · exact feasible_groups (t := 100) (p := 100000000000) (w := 10)
      (by decide) (by decide) (by decide)
  intro ι _ _ hi ts ht h
  have hh := h.six_mul_le
  omega

/-- A saving of a factor 2.99 holds for all sufficiently long durations,
with no locality assumption on the passive decoder. -/
example : ∀ᶠ T : ℕ in Filter.atTop, ∀ (ι : Type) [Fintype ι] [DecidableEq ι],
    Passive F2 ι 1 (List.replicate T 1) → (2.99 : ℝ) * minimumWidth T < Fintype.card ι :=
  width_saving (by norm_num)

/-- Four bursts are too few, although the volume bound alone permits
this duration and the individual Rains bounds permit four equal bursts. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (hi : Fintype.card ι = 2097152)
    {ts : List ℕ} (ht : ts.sum = 1041000)
    {s : Controls ι ts} {W : Matrix (Harper.Word ι) (F2 × Fin 1) ℂ}
    (h : DecodesHistories W s) : 4 ≤ s.interventions := by
  by_contra! hle
  have he : s.interventions + 1 ≤ 4 := by omega
  have hh := h.duration Nat.one_pos
    ((Nat.mul_le_mul_left _ (Nat.pow_le_pow_left he 6)).trans (by rw [hi]))
  have hl := hh.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_left (by omega : s.interventions + 2 ≤ 5) 3))
  rw [hi, ht] at hl
  exact (by decide : ¬ 2097152 ≤ 5 ^ 3 * (2097152 - 2 * 1041000)) hl

open Reliability.ExactMemory

/-- On five sites one cannot anticipate the second reset by supplying
its budget in the first round. The two schedules cost the same. -/
example :
    Defends F2 1 ([4, 4, 0].map (fresh (tp (Fin 5) 1))) ∧
    ¬ Defends F2 1 ([5, 3, 0].map (fresh (tp (Fin 5) 1))) := by
  rw [Five.defends, Five.defends]
  decide

/-- On 841 sites one clean qubit each time suffices. No other gauge
qubit ever has to be initialized. -/
example (k : ℕ) :
    (∀ n, Defends F2 (Fintype.card (Rest (Sites (Fin 28))))
      (List.replicate n (fresh (tp (Sites (Fin 28)) 1) k))) ↔ 0 < k :=
  clean_supply_iff example841 (by simp [Sites]) Nat.one_pos Fintype.card_pos le_rfl

/-- On 512 sites a fresh qubit between bursts of four faults does not
suffice even for a single logical qubit with pure initial auxiliaries. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (hi : Fintype.card ι = 512) :
    ¬ ∀ n, Defends F2 1 (List.replicate n (fresh (tp ι 4) 1)) := by
  intro h
  have hh := repeated_width h (by decide)
  rw [hi] at hh
  exact (by decide : ¬ (2 * 4 + 1) * (2 * 4) ^ 2 ≤ 512) hh

end UnknownSites

section Resets

open Reliability.ExactMemory Reliability.ExactMemory.LocalFaults.Supply

/-- On one thousand sites, three supplies totaling 24 fresh qubits
cannot buy a lifetime of 661 rounds with one fault per round. The
same bound holds if the controller also chooses how to group faults. -/
example {ι : Type} [Fintype ι] [DecidableEq ι] (hi : Fintype.card ι = 1000)
    {s : List (ℕ × ℕ)} (hc : qubits s ≤ 24) (hl : occasions s ≤ 3)
    (hs : Defends F2 1 (s.map (stage ι))) : faults s ≤ 660 := by
  have hh := duration_sqrt hs
  rw [hi, show midpoint 1000 = 499 by decide] at hh
  have h₁ : (qubits s : ℝ) ≤ 24 := by exact_mod_cast hc
  have h₂ : (occasions s : ℝ) ≤ 3 := by exact_mod_cast hl
  have hu : Real.sqrt (((1000 : ℕ) + (1 : ℝ)) * Real.log 2 * qubits s * occasions s / 2) <
      159 := by
    rw [Real.sqrt_lt' (by norm_num)]
    have he := Real.log_two_lt_d9.le
    refine lt_of_le_of_lt (b := ((1000 : ℝ) + 1) * 0.6931471808 * 24 * 3 / 2) ?_ (by norm_num)
    push_cast
    gcongr
  have h₃ : (faults s : ℝ) < 661 := by
    push_cast at hh hu
    linarith only [hh, hu, h₂, Nat.cast_nonneg (α := ℝ) (Harper.radius 1000 1)]
  exact Nat.le_of_lt_succ (by exact_mod_cast h₃)

/-- A finite form of the small-supply lower bound. The parameters
here illustrate how far into the asymptotic range this estimate asks
one to go. The interval ends with exactly one supply. -/
example :
    (0.576 : ℝ) * Real.sqrt ((10 ^ 48 : ℝ) * 10 ^ 41) ≤ spacing (10 ^ 48) (10 ^ 41) := by
  have hh := spacing_small (K := 1000) (n := 10 ^ 48) (k := 10 ^ 41) (v := 0.58)
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num)
    (by push_cast; linarith only [Real.log_two_gt_d9])
  rw [show (0.58 : ℝ) - 4 / (1000 : ℕ) = 0.576 by norm_num] at hh
  simpa only [Nat.cast_pow, Nat.cast_ofNat] using hh

end Resets

section Clock

open Reliability.ExactMemory Reliability.ExactMemory.MeasuredClock

/-- Four physical qubits. Seven clock advances are possible. Even when
each control can use the whole register, the eighth round is impossible. -/
example :
    Protects Bool 1 (List.replicate 7 (MeasuredClock.round 7)) ∧
    ¬ Protects Bool 1 (List.replicate 8 (MeasuredClock.round 7)) :=
  ⟨(lifetime (by decide)).mpr (by decide), fun h ↦
    (by decide : ¬ 1 + 8 ≤ 7 + 1) ((lifetime (by decide)).mp h)⟩

/-- The same register can store indefinitely with one fresh qubit every
four rounds. The whole four-round protocol returns the code to itself. -/
example : Returns Bool 4 ([0, 0, 0, 1].map (supplied 7)) := by
  apply returns_iff.mpr
  refine stores_cons.mpr ⟨5, supplied_step_iff.mpr (by decide), ?_⟩
  refine stores_cons.mpr ⟨6, supplied_step_iff.mpr (by decide), ?_⟩
  refine stores_cons.mpr ⟨7, supplied_step_iff.mpr (by decide), ?_⟩
  refine stores_cons.mpr ⟨4, supplied_step_iff.mpr (by decide), ?_⟩
  exact stores_nil.mpr ⟨fits_iff.mpr (by decide), le_rfl⟩

/-- With seven clock positions the gain is three rounds per fresh qubit.
The impossibility statement covers all allocations of the supply. -/
example (n : ℕ) :
    (∃ ks : List ℕ, ks.length = n ∧ ks.sum ≤ 3 ∧ Protects Bool 2 (ks.map (supplied 6))) ↔
      n ≤ 14 := by
  rw [supply_iff (by decide) (by decide)]
  omega

/-- No longer return protocol can beat the mean of one qubit per
four rounds. The prefix of every length meets this same budget. -/
example : OptimalPeriod Bool (tp 7) 4 [0, 0, 0, 1] :=
  MeasuredClock.optimal (by decide : 0 < 7)

/-- Free decoding allows the final period to end with a full gauge.
At 399 rounds, 98 fresh qubits suffice and 97 do not. -/
example (C : ℕ) :
    (∃ ks : List ℕ, ks.length = 399 ∧ ks.sum ≤ C ∧ Protects Bool 1 (ks.map (supplied 7))) ↔
      98 ≤ C := by
  rw [supply_iff (by decide) (by decide)]
  omega

/-- At a proposed rate of one qubit per five rounds the four-qubit
register already fails the finite test. -/
example : ¬ Affordable Bool (tp 7) 1 5 0 121 := by
  rintro ⟨r, hr, hc, hp⟩
  have ht := (supply_iff (by decide : 0 < 1) (by decide : 1 ≤ 7)
    (n := 121) (C := r.sum)).mp ⟨r, hr, le_rfl, hp⟩
  omega

/-- For any four-qubit channel with no unitary return, matching the
clock forces the same one-step profile on gauges four through seven. -/
example {N : KrausFamily (Space 7) (Space 7)} (hn : N.IsTP)
    (h : ∀ g, ¬ Returns Bool g [fresh hn 0]) :
    (∀ n, Affordable Bool hn 1 4 0 n) ↔ UnitGrowth Bool N 4 4 := by
  rw [minimum_positive_iff h (by decide) (by rw [capacity]), capacity]
  constructor
  · rintro ⟨a, h₁, h₂, hu⟩
    rwa [show a = 4 by omega] at hu
  · exact fun hu ↦ ⟨4, le_rfl, le_rfl, hu⟩

end Clock

section Damping

open Reliability.Bath

example : Stores (noise (damping (1 / 2)) 8) 128 (1 / 4) :=
  (damping_lifetime (n := 8) (p := 1 / 2) (ε := 1 / 4)
    (by decide) (by norm_num) (by norm_num) (by norm_num) 128).1 (by norm_num)

private theorem time_bound {T : ℕ} (h : 1 - 2 * (1 / 4 : ℝ) ≤
    Real.sqrt (1 - (1 / 2 : ℝ) ^ 8) ^ T) : T < 512 := by
  have ht := time_from_contraction (by norm_num) (by norm_num) (by norm_num) h
  have hl := Real.log_lt_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num) (by norm_num)
  rw [show (1 : ℝ) - 2 * (1 / 4) = 2⁻¹ by norm_num, Real.log_inv] at ht
  rw [le_div_iff₀ (by norm_num)] at ht
  norm_num at ht
  have : (T : ℝ) < 512 := by linarith only [ht, hl]
  exact_mod_cast this

example : ¬ Stores (noise (damping (1 / 2)) 8) 512 (1 / 4) := by
  intro h
  exact (lt_irrefl 512) (time_bound (damping_bit (by norm_num) (by norm_num) h))

example {C : ℕ → KrausFamily (Wires 8) (Wires 8)} (hc : ∀ t, (C t).IsTP)
    {E : KrausFamily Q (Wires 8)} {D : KrausFamily (Wires 8) Q} (he : E.IsTP) (hd : D.IsTP) :
    fidelity (D.map.comp ((runMap C (fun _ ↦ noise (damping (1 / 2)) 8) 512).comp E.map)) <
      3 / 4 := by
  by_contra! h
  rw [show (3 : ℝ) / 4 = 1 - 1 / 4 by norm_num] at h
  exact (lt_irrefl 512) (time_bound (damping_qubit (by norm_num) (by norm_num) hc he hd 512 h))

end Damping

/-- Two depolarizing sites of Bloch contraction one half, with arbitrary input. -/
example (h : ℝ) : Inverse.Moment (Inverse.copies (1 / 2) 2) h ↔ 256 / 9 ≤ h := by
  rw [Inverse.optimal (by norm_num) (by norm_num)]
  norm_num

/-- A list of 1024 words of any length needs at most eleven parity queries. -/
example {ι : Type} [Fintype ι] (S : Finset (ι → F2)) (h : S.card ≤ 1024) :
    Parity.Separates 11 S :=
  Parity.one_more (h := 10) S h

section Transversal

open Reliability.Cubature.Sixteen

/-- Apply T on the second logical qubit alone. -/
example (b c : Bool) (x : Finset (Fin 16)) :
    (∏ i ∈ x, ZMod.stdAddChar (row2 i)) * encode (b, true, c) x =
      ZMod.stdAddChar (1 : ZMod 8) * encode (b, true, c) x := by
  simpa [dot, F, logical, Masked.bit] using address (0, 1, 0) (b, true, c) x

/-- A two-site error cannot mix these logical basis vectors. -/
example (K : Finset (Fin 16) → Finset (Fin 16) → ℂ)
    (hK : Cubature.actsOn {0, 15} K) :
    Cubature.entry (encode (true, false, false)) (encode (false, true, true)) K = 0 := by
  rw [detect _ _ _ (by decide) K hK, ite_eq_right (by decide)]

end Transversal

end ReliabilityTests
