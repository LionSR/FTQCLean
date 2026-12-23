/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.FowlerCircuit.KindRates
import FTQCLean.FT.FowlerCircuit.PlanarSignature
import FTQCLean.FT.FowlerCircuit.WalkWeight

/-!
# Bounds for the rates of the lines of both matching graphs

For the circuit of `PlanarFaults.lean` this file proves that a line in the interior of the matching
graph of the `Z`-checks or of the `X`-checks has at most the rate given by `zRate` or `xRate` for
its type. The lines at the left and right boundary of the graph collect in addition the errors of
qubits that rest in one of the `CNOT` layers; for them the bound holds up to a factor `4`.

## Main definitions

* `PlanarCode.GateOnX`, `PlanarCode.RestOnX`, `PlanarCode.RestOnZ`: the kinds of errors on a line.

## Main results

* `PlanarCode.Fault.eq_of_kind_lineX`: on every line of the graph of the `X`-checks, the errors are
  determined by their kinds.
* `PlanarCode.sum_rate_line_le_zRate`, `PlanarCode.sum_rate_lineX_le_xRate`: **the rates of the
  lines** of the two graphs.
-/

open Finset

namespace PlanarCode

variable {m C T : ℕ} {cyc : Cycle}

/-! ### The graph of the `Z`-checks -/

/-- The kinds of resting boundary qubits whose errors occur on a line of the graph of the
`Z`-checks: the type of the qubit (`true` for an ancilla) and the layer. The diagonal lines have
such errors only at the left and right boundary. -/
def RestOnZ : Line m C T → Bool → Fin 4 → Prop
  | .h i _ t, false, 0 => i.val = m ∧ t.val < T
  | .h i _ t, false, 3 => i.val = 0 ∧ 0 < t.val
  | .s i _ _, true, 0 => i.val = 0
  | .s i _ _, true, 3 => i.val = m
  | .hs _ c _, false, 1 => c.val = C
  | .hs _ c _, false, 2 => c.val = 0
  | .ds _ c _, true, 1 => c.val = 0
  | .ds _ c _, true, 2 => c.val = C
  | _, _, _ => False

theorem restOnZ_of_line (r : Fin T) (ρ : Rest m C) : RestOnZ (ρ.line r) ρ.isAnc ρ.layer := by
  cases ρ <;> simp [RestOnZ, Rest.line, Rest.isAnc, Rest.layer]

theorem kindIn_of_line {μ : Fault cyc m C T} {e : Line m C T} (h : μ.line = some e) :
    KindIn false (IdleOn e) (AncOn e) (FinalOn e) (GateOn e) (RestOnZ e) μ.kind := by
  have hk := kindOn_of_line h
  cases μ with
  | rest r ρ τ =>
    simp only [Fault.line, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    exact ⟨restOnZ_of_line r ρ, h1⟩
  | _ => exact hk

/-- A time is the last one or not. -/
theorem time_cases {t : ℕ} (ht : t < T + 1) :
    ((t < T) = True ∧ (t = T) = False) ∨ ((t < T) = False ∧ (t = T) = True) := by
  simp only [eq_iff_iff, iff_true, iff_false]
  omega

/-- **The rates of the lines of the matching graph of the `Z`-checks**: the bound `zRate` for a line
in the interior, and four times this bound for every line. There must be at least two rows of
`Z`-checks: otherwise their ancillas rest in two of the four `CNOT` layers. -/
theorem sum_rate_line_le_zRate (hm : 1 ≤ m) {p : ℝ} (hp : 0 ≤ p) (e : Line m C T) :
    (Fowler.IsInterior ends IsLeft IsRight e →
      ∑ μ : Fault cyc m C T with μ.line = some e, μ.rate p ≤ zRate cyc e.kind e.extreme * p) ∧
    ∑ μ : Fault cyc m C T with μ.line = some e, μ.rate p ≤
      4 * (zRate cyc e.kind e.extreme * p) := by
  have h0 : ∑ μ : Fault cyc m C T with μ.line = some e, μ.rate p ≤
      kindTotal cyc p (IdleOn e) (AncOn e) (FinalOn e) (GateOn e) (RestOnZ e) :=
    sum_rate_le_kindTotal false hp
      (fun μ hμ ν hν => Fault.eq_of_kind (mem_filter.1 hμ).2 (mem_filter.1 hν).2) _ _ _ _
      (not_gateOn_false e) fun μ hμ => kindIn_of_line (mem_filter.1 hμ).2
  have h1 : 0 ≤ (cyc.prep : ℝ) * p := by positivity
  have h2 : 0 ≤ (cyc.single : ℝ) * p := by positivity
  have key : ∀ {K : ℝ}, K ≤ zRate cyc e.kind e.extreme * p →
      ∑ μ : Fault cyc m C T with μ.line = some e, μ.rate p ≤ K →
      (Fowler.IsInterior ends IsLeft IsRight e →
        ∑ μ : Fault cyc m C T with μ.line = some e, μ.rate p ≤ zRate cyc e.kind e.extreme * p) ∧
      ∑ μ : Fault cyc m C T with μ.line = some e, μ.rate p ≤
        4 * (zRate cyc e.kind e.extreme * p) := by
    intro K hK h
    have h3 := mul_nonneg (zRate_nonneg cyc e.kind e.extreme) hp
    exact ⟨fun _ => h.trans hK, by linarith⟩
  simp only [kindTotal, Fintype.sum_bool, Fin.sum_univ_four] at h0
  cases e with
  | h i c t =>
    refine key ?_ h0
    simp only [IdleOn, AncOn, GateOn, RestOnZ, FinalOn, Line.kind, zRate]
    by_cases h0 : 0 < t.val <;>
      rcases row_cases hm i.isLt with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      rcases time_cases t.isLt with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
      simp only [a, b, c, d, a', b', h0, and_self, and_true, and_false, ↓reduceIte] <;>
      linarith
  | v i c t =>
    refine key ?_ h0
    simp only [IdleOn, AncOn, GateOn, RestOnZ, FinalOn, Line.kind, zRate, ↓reduceIte]
    by_cases h0 : 0 < t.val <;> rcases time_cases t.isLt with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
      simp only [a', b', h0, ↓reduceIte] <;> linarith
  | s i c t =>
    refine key ?_ h0
    simp only [IdleOn, AncOn, GateOn, RestOnZ, FinalOn, Line.kind, Line.extreme, ↓reduceIte]
    rcases row_cases hm i.isLt with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      simp only [a, b, c, d, or_true, true_or, or_self, decide_true, decide_false, zRate,
        ↓reduceIte] <;> linarith
  | vs i c t =>
    refine key ?_ h0
    simp only [IdleOn, AncOn, GateOn, RestOnZ, FinalOn, Line.kind, zRate, ↓reduceIte]
    linarith
  | hs i c t =>
    simp only [IdleOn, AncOn, GateOn, RestOnZ, FinalOn, ↓reduceIte] at h0
    simp only [Fowler.IsInterior, ends, IsLeft, IsRight, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ, Fin.val_zero, Fin.val_last, Line.kind, zRate]
    constructor
    · rintro ⟨h3, -, -, h4⟩
      rw [ite_eq_right h3, ite_eq_right fun h => h4 (by omega)] at h0
      linarith
    · split_ifs at h0 <;> linarith
  | ds i c t =>
    simp only [IdleOn, AncOn, GateOn, RestOnZ, FinalOn, ↓reduceIte] at h0
    simp only [Fowler.IsInterior, ends, IsLeft, IsRight, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ, Fin.val_zero, Fin.val_last, Line.kind, zRate]
    constructor
    · rintro ⟨-, h4, h3, -⟩
      rw [ite_eq_right h3, ite_eq_right fun h => h4 (by omega)] at h0
      linarith
    · split_ifs at h0 <;> linarith

/-! ### The graph of the `X`-checks -/

theorem lineX_zW_eq_some {r : Fin T} {i : Fin (m + 1)} {c : Fin C} {e : Line C m T} :
    (Gate.zW i c).lineX r true true = some e ↔
      ∃ j : Fin m, i = j.succ ∧ Line.v c j r.castSucc = e := by
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [Gate.lineX, Fin.ext_iff]
  · simp [Gate.lineX]

theorem lineX_zE_eq_some {r : Fin T} {i : Fin (m + 1)} {c : Fin C} {e : Line C m T} :
    (Gate.zE i c).lineX r true false = some e ↔
      ∃ j : Fin m, i = j.castSucc ∧ Line.v c j r.succ = e := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp only [Gate.lineX, Fin.lastCases_last, reduceCtorEq, false_iff, not_exists, not_and]
    intro j hj
    exact absurd hj (Fin.castSucc_lt_last j).ne'
  · simp [Gate.lineX]

/-- The gate, given its line in the graph of the `X`-checks, the types of its check and its error,
and its layer. -/
theorem Gate.eq_of_lineX {r r' : Fin T} {g g' : Gate m C} {x y : Bool} {e : Line C m T}
    (h : g.lineX r x y = some e) (h' : g'.lineX r' x y = some e) (hX : g.isX = g'.isX)
    (hl : g.layer = g'.layer) : r = r' ∧ g = g' := by
  cases g <;> cases g' <;> simp only [Gate.isX, Gate.layer, reduceCtorEq] at hX hl
  case zW.zW i c i' c' =>
    by_cases hxy : x = true ∧ y = true
    · obtain ⟨rfl, rfl⟩ := hxy
      obtain ⟨j, rfl, rfl⟩ := lineX_zW_eq_some.1 h
      obtain ⟨j', rfl, h2⟩ := lineX_zW_eq_some.1 h'
      simp_all [Fin.ext_iff]
    · cases x <;> cases y <;>
        simp only [Gate.lineX, reduceCtorEq, Option.some.injEq] at h h' <;>
        first
        | exact absurd ⟨rfl, rfl⟩ hxy
        | (subst h; simp_all [Fin.ext_iff])
  case zE.zE i c i' c' =>
    by_cases hxy : x = true ∧ y = false
    · obtain ⟨rfl, rfl⟩ := hxy
      obtain ⟨j, rfl, rfl⟩ := lineX_zE_eq_some.1 h
      obtain ⟨j', rfl, h2⟩ := lineX_zE_eq_some.1 h'
      simp_all [Fin.ext_iff]
    · cases x <;> cases y <;>
        simp only [Gate.lineX, reduceCtorEq, Option.some.injEq] at h h' <;>
        first
        | exact absurd ⟨rfl, rfl⟩ hxy
        | (subst h; simp_all [Fin.ext_iff])
  all_goals first
    | exact absurd hl (by decide)
    | cases x <;> cases y <;>
        simp only [Gate.lineX, reduceCtorEq, Option.some.injEq] at h h' <;>
        (subst h; simp_all [Fin.ext_iff])

/-- The resting qubit, given its line in the graph of the `X`-checks, its type and its layer. -/
theorem Rest.eq_of_lineX {r r' : Fin T} {ρ ρ' : Rest m C} {e : Line C m T}
    (h : ρ.lineX r = some e) (h' : ρ'.lineX r' = some e)
    (hX : ρ.isAnc = ρ'.isAnc) (hl : ρ.layer = ρ'.layer) : r = r' ∧ ρ = ρ' := by
  cases ρ <;> cases ρ' <;> simp only [Rest.isAnc, Rest.layer, reduceCtorEq] at hX hl <;>
    first
    | exact absurd hl (by decide)
    | (simp only [Rest.lineX, reduceCtorEq] at h; done)
    | (simp only [Rest.lineX, Option.some.injEq] at h h'
       subst h
       simp_all [Fin.ext_iff])

theorem ancLineX_injective {r r' : Fin T} {a a' : Anc m C} {e : Line C m T}
    (h : ancLineX r a = some e) (h' : ancLineX r' a' = some e) : r = r' ∧ a = a' := by
  rcases a with a | a <;> rcases a' with a' | a' <;>
    simp only [ancLineX, reduceCtorEq, Option.some.injEq] at h h'
  subst h
  simp_all [Prod.ext_iff]

theorem dataLineX_injective {t t' : Fin (T + 1)} {q q' : Data m C}
    (h : dataLineX t q = dataLineX t' q') : t = t' ∧ q = q' := by
  rcases q with q | q <;> rcases q' with q' | q' <;> simp_all [dataLineX, Prod.ext_iff]

/-- **On every line of the graph of the `X`-checks, the errors are determined by their kinds.** -/
theorem Fault.eq_of_kind_lineX {μ ν : Fault cyc m C T} {e : Line C m T} (h : μ.lineX = some e)
    (h' : ν.lineX = some e) (hk : μ.kind = ν.kind) : μ = ν := by
  cases μ <;> cases ν <;>
    simp only [Fault.kind, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Prod.mk.injEq] at hk
  case idle.idle r i q τ r' i' q' τ' =>
    obtain ⟨rfl, rfl⟩ := hk
    simp only [Fault.lineX, Option.ite_none_right_eq_some, Option.some.injEq] at h h'
    obtain ⟨h1, h2⟩ := dataLineX_injective (h.2.trans h'.2.symm)
    rw [Fin.castSucc_inj.1 h1, h2]
  case prep.prep r i a r' i' a' =>
    obtain ⟨h1, h2⟩ := ancLineX_injective h h'
    rw [h1, h2, hk]
  case before.before r i a τ r' i' a' τ' =>
    simp only [Fault.lineX, Option.ite_none_right_eq_some] at h h'
    obtain ⟨h1, h2⟩ := ancLineX_injective h.2 h'.2
    rw [h1, h2, hk.1, hk.2]
  case cnot.cnot r g τ r' g' τ' =>
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hk
    obtain ⟨h3, h4⟩ := Gate.eq_of_lineX h h' h1 h2
    rw [h3, h4]
  case rest.rest r ρ τ r' ρ' τ' =>
    obtain ⟨⟨h1, h2⟩, rfl⟩ := hk
    simp only [Fault.lineX, Option.ite_none_right_eq_some] at h h'
    obtain ⟨h3, h4⟩ := Rest.eq_of_lineX h.2 h'.2 h1 h2
    rw [h3, h4]
  case after.after r i a τ r' i' a' τ' =>
    simp only [Fault.lineX, Option.ite_none_right_eq_some] at h h'
    obtain ⟨h1, h2⟩ := ancLineX_injective h.2 h'.2
    rw [h1, h2, hk.1, hk.2]
  case outcome.outcome r a r' a' =>
    obtain ⟨h1, h2⟩ := ancLineX_injective h h'
    rw [h1, h2]
  case final.final q q' =>
    rw [(dataLineX_injective ((Option.some.injEq _ _).mp (h.trans h'.symm))).2]

/-- The kinds of errors after a gate that occur on a line of the graph of the `X`-checks: the type
of the check (`true` for an `X`-check), the layer of the gate, and whether the error has a `Z` part
on the ancilla and on the data qubit. -/
def GateOnX : Line C m T → Bool → Fin 4 → Bool → Bool → Prop
  | .h _ _ t, true, 0, true, true => t.val < T
  | .h _ _ t, true, 3, false, true => 0 < t.val
  | .v _ _ t, false, 0, true, false => t.val < T
  | .v _ _ t, false, 0, false, true => t.val < T
  | .v _ _ t, false, 1, true, true => t.val < T
  | .v _ _ t, false, 2, true, false => 0 < t.val
  | .v _ _ t, false, 3, false, true => 0 < t.val
  | .v _ _ t, false, 3, true, true => 0 < t.val
  | .v _ _ t, true, 1, true, true => t.val < T
  | .v _ _ t, true, 2, false, true => 0 < t.val
  | .s _ _ _, true, 0, true, false => True
  | .s r _ _, true, 1, true, false => 0 < r.val
  | .s r _ _, true, 2, true, false => r.val < C
  | .s _ _ _, true, 3, true, false => True
  | .hs _ _ _, true, 0, false, true => True
  | .hs _ _ _, true, 3, true, true => True
  | .hs r _ _, false, 1, false, true => r.val < C
  | .hs r _ _, false, 2, false, true => 0 < r.val
  | .vs _ _ _, true, 1, false, true => True
  | .vs _ _ _, true, 2, true, true => True
  | .ds _ _ _, false, 1, true, false => True
  | .ds _ _ _, false, 2, true, true => True
  | _, _, _, _, _ => False

/-- The kinds of resting boundary qubits whose errors occur on a line of the graph of the
`X`-checks: the type of the qubit (`true` for an ancilla) and the layer. -/
def RestOnX : Line C m T → Bool → Fin 4 → Prop
  | .h _ c _, false, 3 => c.val = 0
  | .s r _ _, true, 1 => r.val = 0
  | .s r _ _, true, 2 => r.val = C
  | .hs _ c _, false, 0 => c.val = m
  | .hs r _ _, false, 1 => r.val = C
  | .hs r _ _, false, 2 => r.val = 0
  | _, _, _ => False

theorem not_gateOnX_false (e : Line C m T) (b : Bool) (k : Fin 4) :
    ¬ GateOnX e b k false false := by
  cases e <;> cases b <;> fin_cases k <;> simp [GateOnX]

theorem gateOnX_of_lineX {r : Fin T} {g : Gate m C} {x y : Bool} {e : Line C m T}
    (h : g.lineX r x y = some e) : GateOnX e g.isX g.layer x y := by
  have hr := r.isLt
  cases g
  case zW i c =>
    by_cases hxy : x = true ∧ y = true
    · obtain ⟨rfl, rfl⟩ := hxy
      obtain ⟨j, rfl, rfl⟩ := lineX_zW_eq_some.1 h
      simp [GateOnX, Gate.isX, Gate.layer]
    · cases x <;> cases y <;>
        simp only [Gate.lineX, reduceCtorEq, Option.some.injEq] at h <;>
        first
        | exact absurd ⟨rfl, rfl⟩ hxy
        | (subst h; simp [GateOnX, Gate.isX, Gate.layer])
  case zE i c =>
    by_cases hxy : x = true ∧ y = false
    · obtain ⟨rfl, rfl⟩ := hxy
      obtain ⟨j, rfl, rfl⟩ := lineX_zE_eq_some.1 h
      simp [GateOnX, Gate.isX, Gate.layer]
    · cases x <;> cases y <;>
        simp only [Gate.lineX, reduceCtorEq, Option.some.injEq] at h <;>
        first
        | exact absurd ⟨rfl, rfl⟩ hxy
        | (subst h; simp [GateOnX, Gate.isX, Gate.layer])
  all_goals
    cases x <;> cases y <;>
      simp only [Gate.lineX, reduceCtorEq, Option.some.injEq] at h <;>
      (subst h; simp [GateOnX, Gate.isX, Gate.layer])

theorem restOnX_of_lineX {r : Fin T} {ρ : Rest m C} {e : Line C m T} (h : ρ.lineX r = some e) :
    RestOnX e ρ.isAnc ρ.layer := by
  cases ρ <;> simp only [Rest.lineX, reduceCtorEq, Option.some.injEq] at h <;>
    (subst h; simp [RestOnX, Rest.isAnc, Rest.layer])

theorem ancOn_of_lineX {r : Fin T} {a : Anc m C} {e : Line C m T} (h : ancLineX r a = some e) :
    AncOn e := by
  rcases a with a | a <;> simp only [ancLineX, reduceCtorEq, Option.some.injEq] at h
  subst h
  trivial

theorem kindIn_of_lineX {μ : Fault cyc m C T} {e : Line C m T} (h : μ.lineX = some e) :
    KindIn true (IdleOn e) (AncOn e) (FinalOn e) (GateOnX e) (RestOnX e) μ.kind := by
  cases μ with
  | idle r i q τ =>
    simp only [Fault.lineX, Option.ite_none_right_eq_some, Option.some.injEq] at h
    obtain ⟨h1, rfl⟩ := h
    refine ⟨?_, h1⟩
    rcases q with q | q <;> simp [dataLineX, IdleOn]
  | prep r i a => exact ancOn_of_lineX h
  | before r i a τ =>
    simp only [Fault.lineX, Option.ite_none_right_eq_some] at h
    exact ⟨ancOn_of_lineX h.2, h.1⟩
  | cnot r g τ => exact gateOnX_of_lineX h
  | rest r ρ τ =>
    simp only [Fault.lineX, Option.ite_none_right_eq_some] at h
    exact ⟨restOnX_of_lineX h.2, h.1⟩
  | after r i a τ =>
    simp only [Fault.lineX, Option.ite_none_right_eq_some] at h
    exact ⟨ancOn_of_lineX h.2, h.1⟩
  | outcome r a => exact ancOn_of_lineX h
  | final q =>
    simp only [Fault.lineX, Option.some.injEq] at h
    subst h
    rcases q with q | q <;> simp [dataLineX, KindIn, Fault.kind, FinalOn]

/-- **The rates of the lines of the matching graph of the `X`-checks**: the bound `xRate` for a line
in the interior, and four times this bound for every line. There must be at least two columns of
`X`-checks: otherwise their ancillas rest in two of the four `CNOT` layers. -/
theorem sum_rate_lineX_le_xRate (hC : 1 ≤ C) {p : ℝ} (hp : 0 ≤ p) (e : Line C m T) :
    (Fowler.IsInterior endsX IsLeft IsRight e →
      ∑ μ : Fault cyc m C T with μ.lineX = some e, μ.rate p ≤ xRate cyc e.kind e.extreme * p) ∧
    ∑ μ : Fault cyc m C T with μ.lineX = some e, μ.rate p ≤
      4 * (xRate cyc e.kind e.extreme * p) := by
  have h0 : ∑ μ : Fault cyc m C T with μ.lineX = some e, μ.rate p ≤
      kindTotal cyc p (IdleOn e) (AncOn e) (FinalOn e) (GateOnX e) (RestOnX e) :=
    sum_rate_le_kindTotal true hp
      (fun μ hμ ν hν => Fault.eq_of_kind_lineX (mem_filter.1 hμ).2 (mem_filter.1 hν).2) _ _ _ _
      (not_gateOnX_false e) fun μ hμ => kindIn_of_lineX (mem_filter.1 hμ).2
  have h1 : 0 ≤ (cyc.prep : ℝ) * p := by positivity
  have h2 : 0 ≤ (cyc.single : ℝ) * p := by positivity
  have key : ∀ {K : ℝ}, K ≤ xRate cyc e.kind e.extreme * p →
      ∑ μ : Fault cyc m C T with μ.lineX = some e, μ.rate p ≤ K →
      (Fowler.IsInterior endsX IsLeft IsRight e →
        ∑ μ : Fault cyc m C T with μ.lineX = some e, μ.rate p ≤ xRate cyc e.kind e.extreme * p) ∧
      ∑ μ : Fault cyc m C T with μ.lineX = some e, μ.rate p ≤
        4 * (xRate cyc e.kind e.extreme * p) := by
    intro K hK h
    have h3 := mul_nonneg (xRate_nonneg cyc e.kind e.extreme) hp
    exact ⟨fun _ => h.trans hK, by linarith⟩
  simp only [kindTotal, Fintype.sum_bool, Fin.sum_univ_four] at h0
  cases e with
  | h r c t =>
    simp only [IdleOn, AncOn, GateOnX, RestOnX, FinalOn, ↓reduceIte] at h0
    simp only [Fowler.IsInterior, endsX, ends, IsLeft, IsRight, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ, Fin.val_zero, Fin.val_last, Line.kind, xRate]
    constructor
    · rintro ⟨h3, -, -, -⟩
      rw [ite_eq_right (c := c.val = 0) h3] at h0
      rcases time_cases t.isLt with ⟨a', b'⟩ | ⟨a', b'⟩ <;> simp only [a', b', ↓reduceIte] at h0 <;>
        split_ifs at h0 <;> linarith
    · rcases time_cases t.isLt with ⟨a', b'⟩ | ⟨a', b'⟩ <;> simp only [a', b', ↓reduceIte] at h0 <;>
        split_ifs at h0 <;> linarith
  | v r c t =>
    refine key ?_ h0
    simp only [IdleOn, AncOn, GateOnX, RestOnX, FinalOn, Line.kind, xRate, ↓reduceIte]
    by_cases h0 : 0 < t.val <;> rcases time_cases t.isLt with ⟨a', b'⟩ | ⟨a', b'⟩ <;>
      simp only [a', b', h0, ↓reduceIte] <;> linarith
  | s r c t =>
    refine key ?_ h0
    simp only [IdleOn, AncOn, GateOnX, RestOnX, FinalOn, Line.kind, Line.extreme, ↓reduceIte]
    rcases row_cases hC r.isLt with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
      simp only [a, b, c, d, or_true, true_or, or_self, decide_true, decide_false, xRate,
        ↓reduceIte] <;> linarith
  | vs r c t =>
    refine key ?_ h0
    simp only [IdleOn, AncOn, GateOnX, RestOnX, FinalOn, Line.kind, xRate, ↓reduceIte]
    linarith
  | hs r c t =>
    simp only [IdleOn, AncOn, GateOnX, RestOnX, FinalOn, ↓reduceIte] at h0
    simp only [Fowler.IsInterior, endsX, ends, IsLeft, IsRight, Fin.ext_iff, Fin.val_castSucc,
      Fin.val_succ, Fin.val_zero, Fin.val_last, Line.kind, Line.extreme]
    constructor
    · rintro ⟨-, -, -, h4⟩
      rw [ite_eq_right (c := c.val = m) fun h => h4 (by omega)] at h0
      rcases row_cases hC r.isLt with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
        simp only [a, b, c, d, or_true, true_or, or_self, decide_true, decide_false, xRate,
          ↓reduceIte] at h0 ⊢ <;> linarith
    · rcases row_cases hC r.isLt with ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ | ⟨a, b, c, d⟩ <;>
        simp only [a, b, c, d, or_true, true_or, or_self, decide_true, decide_false, xRate,
          ↓reduceIte] at h0 ⊢ <;> split_ifs at h0 <;> linarith
  | ds r c t =>
    refine key ?_ h0
    simp only [IdleOn, AncOn, GateOnX, RestOnX, FinalOn, Line.kind, xRate, ↓reduceIte]
    linarith

end PlanarCode
