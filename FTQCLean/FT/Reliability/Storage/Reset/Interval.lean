/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: OpenAI GPT-6 (Codex)
-/
import FTQCLean.FT.Reliability.Storage.Reset.Gain
import FTQCLean.FT.Reliability.Storage.LastSupply
import FTQCLean.FT.Reliability.Storage.CleanBlocks

/-!
# One supply at the end of each interval

The controller admits k fresh qubits only after the last fault in
the interval. Unitary operations within the interval are allowed.
An initial gauge large enough that 2^k copies fill the register
allows any such successful storage protocol to repeat indefinitely.
-/

open Matrix

namespace Reliability.ExactMemory.LocalFaults.Supply

open Harper

variable {ι η : Type} [Fintype ι] [DecidableEq ι] [Fintype η] [DecidableEq η]
  {n g T t r k w b : ℕ}

/-- T rounds of single-site faults and a single supply k after the
last of them. At T = 0 take the empty schedule. -/
def interval (T k : ℕ) : List (ℕ × ℕ) :=
  match T with
  | 0 => []
  | v + 1 => List.replicate v (1, 0) ++ [(1, k)]

theorem counts (hT : 0 < T) (hk : 0 < k) :
    faults (interval T k) = T ∧ qubits (interval T k) = k ∧ occasions (interval T k) = 1 := by
  cases T with
  | zero => omega
  | succ v => simp [faults, interval, qubits, occasions, Nat.nz, hk.ne']

theorem repeat_iff (hT : 0 < T) :
    Returns F2 g ((interval T k).map (stage ι)) ↔
      Stores F2 g (List.replicate T (round ι 1)) (g * 2 ^ k) := by
  cases T with
  | zero => omega
  | succ v =>
    simp only [interval, List.map_append, List.map_replicate, List.map_singleton, stage]
    rw [returns_last]
    conv_rhs => rw [List.replicate_add]
    rfl

/-- Sufficient dimension of the initial gauge allows a return
without any further restriction on the terminal support. -/
theorem repeat_of_reliable (hT : 0 < T)
    (hs : Reliable F2 ι g (List.replicate T 1))
    (hk : 2 ^ Fintype.card ι ≤ 2 * (g * 2 ^ k)) :
    Returns F2 g ((interval T k).map (stage ι)) := by
  rw [repeat_iff hT]
  have hh := protects_iff.mp hs.protects
  rw [List.map_replicate] at hh
  refine hh.relax ?_
  simp only [Word, Fintype.card_fun, F2, ZMod.card]
  omega

/-- The more restrictive optimization using exactly k qubits
at the end of one interval of T single-site faults. -/
def Regular (n k T : ℕ) : Prop :=
  T = 0 ∨ 0 < k ∧ ∃ (ι : Type) (_ : Fintype ι) (_ : DecidableEq ι) (g : ℕ),
    Fintype.card ι = n ∧ Returns F2 g ((interval T k).map (stage ι))

/-- The longest equal interval that can be repeated. -/
noncomputable def spacing (n k : ℕ) : ℕ := sSup {T | Regular n k T}

theorem Regular.achievable (h : Regular n k T) : Achievable n k T := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · exact Or.inl (Nat.cast_zero)
  obtain ⟨hk, ι, _, _, g, rfl, hr⟩ := h.resolve_left hT.ne'
  obtain ⟨hf, hp, he⟩ := counts hT hk
  exact Or.inr ⟨ι, inferInstance, inferInstance, g, _, rfl, hr, by omega, by rw [he, hp, mul_one],
    by rw [he, hf, Nat.cast_one, div_one]⟩

theorem regular_bounded (n k : ℕ) : BddAbove {T | Regular n k T} := by
  refine ⟨midpoint n, fun T h ↦ ?_⟩
  exact_mod_cast (Regular.achievable h).half

theorem longest (n k : ℕ) : Regular n k (spacing n k) :=
  Nat.sSup_mem ⟨0, Or.inl rfl⟩ (regular_bounded n k)

theorem Regular.le_spacing (h : Regular n k T) : T ≤ spacing n k :=
  le_csSup (regular_bounded n k) h

theorem spacing_le_gain (n k : ℕ) : (spacing n k : ℝ) ≤ gain n k :=
  (longest n k).achievable.le_gain

/-- A ball in the idle register and a single clean qubit on the
active sites are the only initial restrictions. -/
theorem repeat_ball (hc : Majority.OneClean ι (2 * t + 1)) (hι : 2 ≤ Fintype.card ι)
    (hw : 0 < w) (hT : 0 < b * t)
    (hk : 2 ^ (Fintype.card η + 1) ≤ hammingBallCard 2 (Fintype.card η) r * 2 ^ k)
    (hb : (r + b * (t + w)) * (2 * w + 1) ≤ w * Fintype.card η) :
    Returns F2 (Fintype.card (Majority.Rest ι) * hammingBallCard 2 (Fintype.card η) r)
      ((interval (b * t) k).map (stage (ι ⊕ η))) := by
  have hp := Nat.mul_pos (Fintype.card_pos (α := Majority.Rest ι))
    (hammingBallCard_pos 2 (Fintype.card η) r)
  apply repeat_of_reliable hT (clean_steps_at hc hι hw hp le_rfl hb)
  rw [Fintype.card_sum]
  have hm : Fintype.card (Majority.Rest ι) = 2 ^ (Fintype.card ι - 2) := by
    simp [Majority.Rest, F2, ZMod.card]
  calc
    _ = 2 * (Fintype.card (Majority.Rest ι) * 2 ^ (Fintype.card η + 1)) := by
      rw [hm, ← pow_add, ← pow_succ', show Fintype.card ι - 2 + (Fintype.card η + 1) + 1 =
        Fintype.card ι + Fintype.card η by omega]
    _ ≤ 2 * (Fintype.card (Majority.Rest ι) *
        (hammingBallCard 2 (Fintype.card η) r * 2 ^ k)) := by gcongr
    _ = _ := by rw [mul_assoc (Fintype.card (Majority.Rest ι))]

/-- A finite lower bound on gain, attained using equal intervals
and a fixed supply after each interval. -/
theorem spacing_lower (hw : 0 < w) (ha : activeSize t ≤ n) (hp : 0 < k)
    (hk : 2 ^ (n - activeSize t + 1) ≤ hammingBallCard 2 (n - activeSize t) r * 2 ^ k)
    (hb : (r + b * (t + w)) * (2 * w + 1) ≤ w * (n - activeSize t)) :
    b * t ≤ spacing n k := by
  rcases Nat.eq_zero_or_pos (b * t) with hz | hT
  · rw [hz]; exact Nat.zero_le _
  obtain ⟨I, _, _, hi, hI, hc⟩ := active_square t
  have hr := repeat_ball (η := Fin (n - activeSize t)) (r := r) (k := k) hc hI hw hT
    (by simpa only [Fintype.card_fin] using hk) (by simpa only [Fintype.card_fin] using hb)
  exact Regular.le_spacing (Or.inr ⟨hp, I ⊕ Fin (n - activeSize t), inferInstance,
    inferInstance, _, by rw [Fintype.card_sum, Fintype.card_fin, hi, Nat.add_sub_of_le ha], hr⟩)

end Reliability.ExactMemory.LocalFaults.Supply
