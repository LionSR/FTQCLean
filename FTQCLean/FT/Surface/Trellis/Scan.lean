/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Trellis.Scan.Book

/-!
# Exact prefix costs with no traceback

Both estimates hold for arbitrary saturation capacity. Every
compatible prefix bounds its entry from above. Conversely each
finite entry is realized by a prefix with exactly that cost.
The realizing prefixes in the proof never enter the state.
-/

open Finset Matrix

namespace SurfaceComputation.Frontier

variable {N : ℕ} {Q L O V : Type} [Fintype Q] [Fintype O] [Fintype V]
    {D : DistProblem (Fin N × Q) O V} (B : Port D L)

def Port.key (i : ℕ) (f : Word V) : Key Q L := (row D i f, B.signal f)

noncomputable def Port.scan (k : ℕ) (y : Word (Fin N × Q)) : ℕ → Book Q L k
  | 0 => emptyBook Q L k
  | i + 1 => B.update i (Port.scan k y i) (atTime y i)

variable {k i : ℕ} {y : Word (Fin N × Q)}

theorem Port.lower {f : Word V} (h : B.Ready y i f) :
    (B.scan k y i (B.key i f)).val ≤ hammingNorm f := by
  induction i generalizing f with
  | zero =>
    have e : f = 0 := funext fun v => h.1 v (Nat.zero_le _)
    simp [Port.scan, emptyBook, clip, Port.key, e, row_zero]
  | succ i ih =>
    obtain ⟨a, x, ha, r, rfl⟩ := B.split h
    let s := B.key (i + 1) (a + B.wire x)
    have e : row D (i + 1) (B.wire x) = s.1 := by
      simp only [s, Port.key, row_add, B.silent ha.1 (Nat.lt_succ_self i), zero_add]
    have u : B.incoming (atTime y i) s x = B.key i a := by
      simp only [s, Port.key, Port.incoming, map_add, add_assoc, F2.vec_add_self,
        add_zero, r]
    have t := B.test (B.scan k y i) (atTime y i) s x e
    rw [u] at t
    rw [Port.scan, B.cost ha.1 x]
    exact t.trans (Nat.add_le_add_right (ih ha) _)

theorem Port.attained (s : Key Q L) (h : (B.scan k y i s).val ≤ k) :
    ∃ f, B.Ready y i f ∧ B.key i f = s ∧ (B.scan k y i s).val = hammingNorm f := by
  induction i generalizing s with
  | zero =>
    have e : s = 0 := by
      by_contra ne
      simp [Port.scan, emptyBook, clip, ne] at h
    refine ⟨0, ⟨fun _ _ => rfl, fun _ lt => (Nat.not_lt_zero _ lt).elim⟩, ?_, ?_⟩
    · simp [Port.key, e, row_zero]
    simp [e, Port.scan, emptyBook, clip]
  | succ i ih =>
    rw [Port.scan] at h ⊢
    obtain ⟨x, hx, e⟩ := B.winner _ _ s h
    have j : (B.scan k y i (B.incoming (atTime y i) s x)).val ≤ k := by omega
    obtain ⟨a, ha, u, z⟩ := ih _ j
    have r := congrArg Prod.fst u
    have v := congrArg Prod.snd u
    simp only [Port.key, Port.incoming] at r v
    refine ⟨a + B.wire x, B.append ha x r, Prod.ext ?_ ?_, ?_⟩
    · simp only [Port.key, row_add, B.silent ha.1 (Nat.lt_succ_self i), zero_add, hx]
    · simp only [Port.key, map_add, v, add_assoc, F2.vec_add_self, add_zero]
    rw [e, z, B.cost ha.1]

end SurfaceComputation.Frontier
