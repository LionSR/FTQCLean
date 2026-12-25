/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.CircuitMemory.Memory

/-!
# The footprint of a detector

A fault mechanism of round `r` can only trigger detectors of round `r` or `r + 1` (or the final
detectors when `r = T`), and only detectors of checks next to it. This file defines the relation
between detectors and locations; `FT/CircuitTV/Locality.lean` proves that a nonzero entry of the
check matrix of the detector error model implies it.

## Main definitions

* `CSSExtraction.mechLoc`: the round and the location of a fault mechanism.
* `CSSExtraction.RoundOK`: the rounds of mechanisms that can trigger a detector.
* `CSSExtraction.Nb`: the locations next to a `Z`-check.
* `CSSExtraction.Rel`: both together.
-/

open Matrix FlatCircuit

namespace CSSExtraction

variable {V : Type} {S : Sched V} {T : ℕ} [DecidableEq V] [Fintype V]

/-- The rounds `r` of mechanisms that can trigger a detector of round `t`: `t - 1` and `t` for
the comparison detectors, `T` for the final detectors. -/
def RoundOK (t : Fin (T + 2)) (r : Fin (T + 1)) : Prop :=
  if t.val ≤ T then r.val = t.val ∨ r.val + 1 = t.val else r.val = T

instance (t : Fin (T + 2)) (r : Fin (T + 1)) : Decidable (RoundOK t r) := by
  unfold RoundOK; infer_instance

/-! ### Steps and rounds -/

omit [DecidableEq V] [Fintype V] in
theorem step_le_of_round {o : ℕ} (ho : o < S.K) (r₀ : Fin (T + 1)) :
    o + S.K * r₀.val ≤ (T + 1) * S.K := by
  have h1 : S.K * r₀.val ≤ S.K * T := Nat.mul_le_mul_left _ (by omega)
  have h2 : (T + 1) * S.K = S.K * T + S.K := by ring
  omega

omit [DecidableEq V] [Fintype V] in
theorem step_le_iff {o : ℕ} (ho : o < S.K) (r₀ r : Fin (T + 1)) (σ : RSlot S) :
    o + S.K * r₀.val ≤ off σ + S.K * r.val ↔
      r₀.val < r.val ∨ (r₀.val = r.val ∧ o ≤ off σ) :=
  le_iff_of_off ho (off_lt σ)

/-- Two `X`- and `Z`-checks *touch* if they share a scheduled qubit. -/
def TouchX (S : Sched V) (a : Fin S.nX) (b : Fin S.nZ) : Prop :=
  ∃ k k' q, S.sX a k = some q ∧ S.sZ b k' = some q

/-! ### Locations of mechanisms -/

/-- The location of a fault mechanism: a data qubit, an `X`- or `Z`-check slot, or an `X`- or
`Z`-check. -/
abbrev Loc (V : Type) (S : Sched V) : Type :=
  V ⊕ (Fin S.nX × Fin S.W) ⊕ (Fin S.nZ × Fin S.W) ⊕ Fin S.nX ⊕ Fin S.nZ

/-- The round and the location of a fault mechanism. -/
def mechLoc : Mech V S.nX S.nZ S.W T → Fin (T + 1) × Loc V S
  | .idle r q _ => (r, Sum.inl q)
  | .xg r a k _ _ => (r, Sum.inr (Sum.inl (a, k)))
  | .zg r b k _ _ => (r, Sum.inr (Sum.inr (Sum.inl (b, k))))
  | .prepX r a _ => (r, Sum.inr (Sum.inr (Sum.inr (Sum.inl a))))
  | .prepZ r b _ => (r, Sum.inr (Sum.inr (Sum.inr (Sum.inr b))))
  | .roZ r b => (r, Sum.inr (Sum.inr (Sum.inr (Sum.inr b))))
  | .roF q => (Fin.last T, Sum.inl q)

/-- A `Z`-check slot *touches* check `b` if it is a slot of `b` or its qubit is scheduled in
`b`. -/
def TouchZ (S : Sched V) (b' : Fin S.nZ) (k : Fin S.W) (b : Fin S.nZ) : Prop :=
  b' = b ∨ ∃ q k', S.sZ b' k = some q ∧ S.sZ b k' = some q

/-- The locations next to `Z`-check `b`. -/
def Nb (b : Fin S.nZ) : Loc V S → Prop
  | Sum.inl q => ∃ k, S.sZ b k = some q
  | Sum.inr (Sum.inl (a, _)) => TouchX S a b
  | Sum.inr (Sum.inr (Sum.inl (b', k))) => TouchZ S b' k b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inl a))) => TouchX S a b
  | Sum.inr (Sum.inr (Sum.inr (Sum.inr b'))) => b' = b

/-- The footprint relation between detectors and labelled locations. -/
def Rel (d : Fin (T + 2) × Fin S.nZ) (l : Fin (T + 1) × Loc V S) : Prop :=
  RoundOK d.1 l.1 ∧ Nb d.2 l.2

omit [DecidableEq V] [Fintype V] in
theorem ne_zero_or_of_add {x y : F2} (h : x + y ≠ 0) : x ≠ 0 ∨ y ≠ 0 := by
  by_contra h'
  push Not at h'
  rw [h'.1, h'.2, add_zero] at h
  exact h rfl

omit [DecidableEq V] [Fintype V] in
theorem off_xs_succ_lt (a : Fin S.nX) (k : Fin S.W) :
    off (Sum.inl (a, k) : RSlot S) + 1 < S.K := by
  have h1 := off_xs_lt (S := S) a k
  have h2 := off_lt (Sum.inr (Sum.inr (Sum.inl a)) : RSlot S)
  rw [off_xm] at h2
  omega

omit [DecidableEq V] [Fintype V] in
theorem off_zs_succ_lt (b : Fin S.nZ) (k : Fin S.W) :
    off (Sum.inr (Sum.inl (b, k)) : RSlot S) + 1 < S.K := by
  have h1 := off_zs_lt (S := S) b k
  have h2 := off_lt (Sum.inr (Sum.inr (Sum.inr b)) : RSlot S)
  rw [off_zm] at h2
  omega

end CSSExtraction
