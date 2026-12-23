/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Code.GateSpread

/-!
# A unit-spread gate rectangle with arbitrary incoming blocks

The compiler spends r extra recovery passes to get a comparison that
is valid on the whole input space, even along a bad adjacent rectangle.
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

variable {W : Target.SetUp Q}

namespace Definition20

variable (h : Definition20 G W S q 1)

def guarded (r : ℕ) (g : W.letters) :=
  rectangle (passes h.recovery r) (h.procedure g) h.universal.fan_in

theorem parallel_reset (r : ℕ) (A : Ports) [Nonempty A]
    (hn : n ≤ r) (hk : k + n ≤ q) {M : Act Q (grid A S) (grid A S)}
    (hm : Branch (parallelRecovery (passes h.recovery r) A) n M) :
    ∃ (w : A → ℕ) (L : A → Act Q one S) (T : A → Act Q S one),
      (∑ i, w i) = n ∧ (∀ i, Reads h.code k (L i)) ∧ (∀ i, T i ∈ sector h.code (w i)) ∧
      blocks M = bank (fun i => outputBlock (T i)) * bank (fun i => inputBlock (L i)) := by
  let _ := h.universal.alphabet_size
  obtain ⟨w, H, rfl, hh, he⟩ := (parallel_runs _ A).split hm
  have lt : ∀ i, w i ≤ ∑ j, w j :=
    fun i => single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)
  choose L T hl ht e using fun i => h.noisy_reset ((lt i).trans hn)
    ((Nat.add_le_add_left (lt i) k).trans hk) (hh i)
  refine ⟨w, L, T, rfl, hl, ht, ?_⟩
  rw [he, bank_mul, funext e]
  exact congrArg (bank (A := A) (Q := words S Q) (X := words S Q))
    (funext fun i => (block_product _ _).symm)

theorem gate_branch (g : W.letters) (hr : k ≤ r) (hq : 2 * k ≤ q)
    {Y : Space Q W.arity W.arity} (hg : g.val.val ∈ Y) (hn : n ≤ k)
    {M : Act Q (grid W.arity S) (grid W.arity S)} (hm : Branch (h.guarded r g) n M) :
    blocks M ∈ (cut h.code k).through (Clean W.arity) (Clean W.arity) Y := by
  let _ := h.universal.alphabet_size
  let _ := h.universal.fan_in
  obtain ⟨a, b, P, R, rfl, hp, hr', rfl⟩ := hm
  obtain ⟨w, L, T, he, hl, ht, hv⟩ :=
    h.parallel_reset r W.arity (k := k) (n := a) (by omega) (by omega) hp
  rw [blocks_mul, hv, ← Matrix.mul_assoc]
  refine through_sent ?_ hl
  have hy := (h.gateSpread rfl g).columns hg (h.realizes g) hr' ht
    (show b + ∑ i, w i ≤ k by omega) (by omega)
  rwa [mul_one] at hy

end Definition20

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
