/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.BitMachine.Iteration
import FTQCLean.FT.AharonovBenOr.BitMachine.Choose

/-!
# A polynomial-time rule for bounded iteration

A polynomial bound on each intermediate description is required
up to the actual stopping index. The clock includes the cost of
computing the starting state and the unary counter.
-/

namespace FTQCLean.AharonovBenOr.FinitePrecision.BitTime

noncomputable section

open Turing StateTransition Polynomial

variable {α β γ δ ι : Type} {i j k l m n r t : ℕ}

open Lane Block

variable {a : α → Bits} {b : β → Bits} {c : γ → Bits} {d : δ → Bits}

variable {n : α → ℕ} {s : α → ℕ → β}

theorem Fast.iterate {f : β → β} {r : α → ℕ}
    (hn : Fast a unary n) (hz : Fast a b fun x => s x 0)
    (hf : Fast b b f) (he : ∀ x i, i < n x → f (s x i) = s x (i + 1))
    (hr : Bound (length a) r) (hl : ∀ x i, i ≤ n x → (b (s x i)).length ≤ r x) :
    Fast a b fun x => s x (n x) := by
  have hc : Bound (length a) n := hn.size.mono (by simp)
  obtain ⟨_, A, t, ht, ha⟩ := hn.pair hz
  obtain ⟨_, P, u, ⟨p, hp⟩, h⟩ := hf
  have hb : Bound (length a) (fun x => p.eval (r x)) :=
    hr.trans ⟨p, fun _ => le_rfl⟩
  have hb' := (hc.trans (Bound.affine _ 5 3)).add
    (hc.mul (hb.add (Bound.const _ 2))).succ
  refine ⟨hr.mono (fun x => hl x _ le_rfl), A.seq (Block.iterate P), _,
    ht.add hb'.succ, fun x y => ?_⟩
  refine (ha x y).seq (Runs.iterate (n x) (p.eval (r x)) y (fun i => b (s x i)) ?_)
  intro i hi z
  rw [← he x i hi]
  exact (h _ _).mono ((hp _).trans (monotone_eval _ (hl x i hi.le)))

theorem Fast.iterate_with {f : α → β → β} {r : α → ℕ}
    (hn : Fast a unary n) (hz : Fast a b fun x => s x 0)
    (hf : Fast₂ a b b f) (he : ∀ x i, i < n x → f x (s x i) = s x (i + 1))
    (hr : Bound (length a) r) (hl : ∀ x i, i ≤ n x → (b (s x i)).length ≤ r x) :
    Fast a b fun x => s x (n x) := by
  have h : Fast (both a b) (both a b) (fun p => (p.1, f p.1 p.2)) :=
    Fast.fst.pair hf
  have hs := ((Bound.const _ 2).mul (Bound.same (length a))).succ.add hr
  have hh := Fast.iterate (s := fun x i => (x, s x i)) hn
    ((Fast.identity a).pair hz) h (fun x i hi => Prod.ext rfl (he x i hi)) hs
    (fun x i hi => by
      rw [both, pair_length]
      exact Nat.add_le_add_left (hl x i hi) _)
  exact Fast.snd.comp hh

end

end FTQCLean.AharonovBenOr.FinitePrecision.BitTime
