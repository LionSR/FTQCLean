/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Machine.Transport.InstrumentLimit

/-!
# Counting early successes without assuming a time limit

A passive classical record keeps the executed operations. This makes
the event of return by pulse `L` observable even for controllers that
discard their own clock. There is no upper bound on the cost of an
individual branch in the theorem.
-/

open Finset Matrix Real
open scoped Matrix.Norms.Frobenius

namespace AtomArray.Transport.PhaseNoise.InstrumentTree

variable {A Ω δ I : Type} [Fintype A] [DecidableEq A] [Fintype δ] [DecidableEq δ]
  {params : Params} {c : Conf A} {κ : SiteLaw A} {ν : Conf A → PhaseNoise A}
  {K : κ.Split ν params} {r β d u v e L : ℕ} {H : ℕ → ℕ} {f : Ω → δ ↪ A}
  {p : InstrumentTree A Ω} {X : Matrix (A → F2) I ℂ} {T : Result f I → ℝ}
  {C : StabCode δ} {η Z x T₂ : ℝ}

/-- Copy the executed operations to a classical log, starting after
the prefix `σ`. The log has no effect on any quantum transition. -/
def record : InstrumentTree A Ω → List (Op A) → InstrumentTree A (List (Op A) × Ω)
  | .stop ω, σ => .stop (σ, ω)
  | .act o M next, σ => .act o M fun j i => record (next j i) (σ ++ [o])

theorem Valid.recorded (h : Valid params r u H c p) (σ : List (Op A)) :
    Valid params r u H c (record p σ) := by
  induction h generalizing σ with
  | stop => rw [record]; exact .stop ..
  | act hv hm ht hs _ ih =>
    rw [record]
    exact .act hv hm ht hs fun j i => ih j i _

omit [DecidableEq δ] in
theorem Branch.recorded {s σ : List (Op A)} {R : List (MaskedLayer A)}
    {y : Result (fun z : List (Op A) × Ω => f z.2) I}
    (h : Branch K (fun z => f z.2) (record p s) c X y σ R) :
    y.out.1 = s ++ σ := by
  induction p generalizing c X s σ R with
  | stop ω =>
    rw [record] at h
    cases h
    exact (List.append_nil _).symm
  | act o M next ih =>
    rw [record] at h
    cases h with
    | act j i h => simpa using ih j i h

/-- Restrict a test by a budget for any additive operation cost. -/
noncomputable def early (cost : Op A → ℕ) (L : ℕ) (T : Result f I → ℝ)
    (y : Result (fun z : List (Op A) × Ω => f z.2) I) : ℝ :=
  if (y.out.1.map cost).sum ≤ L then T ⟨y.out.2, y.bits, y.amplitude⟩ else 0

variable [Fintype I]

omit [DecidableEq δ] [Fintype I] in
theorem Branch.cost_le {cost : Op A → ℕ} {σ : List (Op A)} {R : List (MaskedLayer A)}
    {y : Result (fun z : List (Op A) × Ω => f z.2) I}
    (hy : Branch K (fun z => f z.2) (record p []) c X y σ R)
    (h : 0 < early cost L T y) : (σ.map cost).sum ≤ L := by
  by_contra hlate
  unfold early at h
  rw [ite_eq_right] at h
  · exact lt_irrefl _ h
  rw [hy.recorded, List.nil_append]
  exact hlate

/-- Input-normalized mass passing `T` by cost `L`. -/
noncomputable def byCost (cost : Op A → ℕ) (κ : SiteLaw A) (params : Params) (f : Ω → δ ↪ A)
    (T : Result f I → ℝ) (L : ℕ) (p : InstrumentTree A Ω) (c : Conf A)
    (X : Matrix (A → F2) I ℂ) : ℝ :=
  integrate κ params (fun z : List (Op A) × Ω => f z.2) (early cost L T) (record p []) c X /
    ‖X‖ ^ 2

/-- Input-normalized mass passing `T` by pulse `L`. -/
noncomputable def byPulse (κ : SiteLaw A) (params : Params) (f : Ω → δ ↪ A)
    (T : Result f I → ℝ) (L : ℕ) (p : InstrumentTree A Ω) (c : Conf A)
    (X : Matrix (A → F2) I ℂ) : ℝ :=
  byCost pulsing κ params f T L p c X

/-- **Success by a deadline.** This holds simultaneously for every
pulse count below the geometric limit, on every finite experiment. -/
theorem Valid.byPulse_le (hv : Valid params r u (fun t => v * t ^ e) c p)
    (hτ : 0 < T₂) (hκ : κ.OnMovers T₂) (hu : 0 < u) (he : 0 < e)
    (hp : Function.Injective c.pos) (hsep : 0 < params.minSep)
    (hX : Seed β X) (hx : X ≠ 0) (hr : 1 ≤ r) (hd : C.DistGE d) (hd' : 2 ≤ d)
    (hη : 0 ≤ η) (hZ : Z * (r * log 2) ≤ C.numLogical * η) (hZ' : 0 < Z)
    (hdisc : 0 < x) (hT : ∀ ω a, MatrixScore C η x (fun Y => T ⟨ω, a, Y⟩))
    (hcap : 2304 * (Feedback.transportRange params (coherentLength u v e T₂)) ^ 2 *
      L ^ 2 * Fintype.card A * Fintype.card δ ≤ Z ^ 2 * d) :
    let n : ℝ := Fintype.card δ
    exp (Z * d / (16 * n) * log 2) * byPulse κ params f T L p c X ≤
      2 ^ β / x * (1 + Fintype.card A * Z * d / (12 * n)) := by
  refine (hv.recorded []).pulses hτ hκ hu he hp hsep hX hx hr hd hd' hη hZ hZ' hdisc
    (T := early pulsing L T) (fun w a => (hT w.2 a).accept ((w.1.map pulsing).sum ≤ L)) ?_ hcap
  exact fun _ _ _ hy h => hy.cost_le h

end AtomArray.Transport.PhaseNoise.InstrumentTree
