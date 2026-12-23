/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Book.RepeatedCode

/-!
# Eliminating arbitrarily many levels including interfaces with bad children
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q ρ : ℕ}

open scoped ComplexOrder

variable {P : Book G S m} {c : Code Q S} {v : Script H S S}

theorem nested_cut {I J K L R T : Type} [Fintype J] [Fintype K] [Fintype L] [Fintype R]
    (a : Matrix I J ℂ) (b : Matrix J K ℂ) (x : Matrix K L ℂ)
    (d : Matrix L R ℂ) (e : Matrix R T ℂ) {U : Submodule ℂ (Matrix I T ℂ)}
    (h : a * (b * x * d) * e ∈ U) : a * b * x * (d * e) ∈ U := by
  simpa only [Matrix.mul_assoc] using h

theorem Corrects.recursive (hc : Corrects c q v) (hk : ρ ≤ q)
    (hp : P.LocalRule (cut c ρ) k) (x : Q) (r : ℕ)
    (u : Net G J A B) (a : J → Labels m r) :
    ∀ M ∈ (P.compile r u).path (flatten m r a), ∀ i j,
      (repeatedRead c v r B).op i * M * (repeatedEncode c r A).op j ∈
        u.path (fun y => Labels.bad k (a y)) := by
  induction r generalizing J A B with
  | zero =>
    intro M hm i j
    let N : Act Q B A := M
    change (1 : Act Q B B) * N * (1 : Act Q A A) ∈ u.path (fun i => a i)
    rw [Matrix.one_mul, Matrix.mul_one]
    exact hm
  | succ r ih =>
    intro M hm i j
    have hu := ih (P.grow u) (descendants a) M hm i.2 j.1
    have ht := hp.reduce x _ _ hu (fun s => hc.use_reads hk (i.1 s))
      (fun _ => code_writes c ρ)
    have he (N : Act Q (grid B S) (grid A S)) :
        (compareBlocks c v B).op i.1 * N * c.columns A =
        bank (fun z : B => (useBlock c v).op (i.1 z)) * blocks N *
          bank (fun _ : A => outputBlock c.embed) := by
      rw [compare_matrix, group_columns]
    rw [promote_descendants, ← he] at ht
    exact nested_cut _ _ _ _ _ ht

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
