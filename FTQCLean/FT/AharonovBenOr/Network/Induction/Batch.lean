/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Network.Induction.Layouts
import FTQCLean.FT.AharonovBenOr.Network.Induction.Stripe

/-!
# Parallel programs with one global occurrence count

At every branch of a synchronized array of subcircuits, the
resulting matrix is a tensor and the sum of actual branch costs is
the actual cost. No assumption on the fault law enters this proof.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction

noncomputable section

variable {Q A B C D S : Ports} {G : Alphabet Q}
    {T W X Y Z I J H K : Type}

namespace Program

variable {L : Layout Q X} {M : Layout Q Y}
    [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] {t : ℕ}

structure Batch (P : I → Program G L M) (t : ℕ) where
  program : Program G (L.many I) (M.many I)
  time : program.time = t
  factors : ∀ {n F}, program.act n F →
    ∃ (k : I → ℕ) (A : I → Matrix Y X ℂ),
      (∑ i, k i) = n ∧ (∀ i, (P i).act (k i) (A i)) ∧ F = Matrix.piKron A

namespace Batch

def single (P : Unit → Program G L M) (ht : ∀ i, (P i).time = t) : Batch P t where
  program := (P ()).route (Wiring.only L) (Wiring.only M)
  time := ht ()
  factors h := by
    obtain ⟨A, ha, rfl⟩ := route_act h
    refine ⟨fun _ => _, fun _ => A, ?_, fun _ => ha, ?_⟩
    · rw [Fintype.sum_unique]
    ext x y
    rw [Matrix.piKron_apply, Fintype.prod_unique]
    rfl

def pair (P : I ⊕ J → Program G L M)
    (u : Batch (fun i => P (.inl i)) t) (v : Batch (fun j => P (.inr j)) t) : Batch P t where
  program := (u.program.par v.program (u.time.trans v.time.symm)).route
    (Wiring.append I J L) (Wiring.append I J M)
  time := (par_time _ _ _).trans u.time
  factors h := by
    obtain ⟨_, hP, rfl⟩ := route_act h
    obtain ⟨a, b, _, _, rfl, ha, hb, rfl⟩ := par_act hP
    obtain ⟨k, A, rfl, hk, rfl⟩ := u.factors ha
    obtain ⟨l, B, rfl, hl, rfl⟩ := v.factors hb
    refine ⟨Sum.elim k l, Sum.elim A B, ?_, ?_, ?_⟩
    · rw [Fintype.sum_sum_type]
      rfl
    · rintro (i | j)
      · exact hk i
      exact hl j
    ext x y
    rw [Matrix.piKron_apply, Fintype.prod_sum_type]
    rfl

def changeOrder (P : I → Program G L M) (e : I ≃ J)
    (u : Batch (fun j => P (e.symm j)) t) : Batch P t where
  program := u.program.route (Wiring.reindex e L) (Wiring.reindex e M)
  time := u.time
  factors h := by
    obtain ⟨_, ha, rfl⟩ := route_act h
    obtain ⟨k, A, rfl, hk, rfl⟩ := u.factors ha
    refine ⟨k ∘ e, A ∘ e, Equiv.sum_comp e k, ?_, ?_⟩
    · intro i
      have hv := hk (e i)
      rwa [Equiv.symm_apply_apply] at hv
    ext x y
    rw [Matrix.submatrix_apply, Matrix.piKron_apply, Matrix.piKron_apply,
      ← Equiv.prod_comp e]
    refine prod_congr rfl fun i _ => ?_
    change A (e i) (x (e.symm (e i))) (y (e.symm (e i))) = _
    rw [Equiv.symm_apply_apply]
    rfl

def stripes : ∀ (n : ℕ) (P : stripe n → Program G L M),
    (∀ i, (P i).time = t) → Batch P t
  | 0, P, h => single P h
  | n + 1, P, h =>
    pair (I := stripe n) (J := Unit) P
      (stripes n (fun i => P (.inl i)) (fun i => h (.inl i)))
      (single (fun i => P (.inr i)) (fun i => h (.inr i)))

def assemble [Nonempty I] (P : I → Program G L M) (ht : ∀ i, (P i).time = t) : Batch P t :=
  letI : Nonempty (Ports.of I).Carrier := inferInstanceAs (Nonempty I)
  let e : I ≃ stripe (Fintype.card (Ports.of I) - 1) := stripeOrder (Ports.of I)
  changeOrder P e (stripes _ _ (fun i => ht (e.symm i)))

end Batch

end Program

end

end FTQCLean.AharonovBenOr.LevelReduction
