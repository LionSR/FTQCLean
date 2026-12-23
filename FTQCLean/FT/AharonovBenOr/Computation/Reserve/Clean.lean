/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Reserve.Program
import FTQCLean.FT.AharonovBenOr.Computation.Code.GateSpread

/-!
# Exact factorization of a clean rectangle on the entire input space
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

open Target

namespace Reserve

variable {W : SetUp Q} {c : Code Q S} {D : Type}

def encoded (c : Code Q S) (A : Ports) : Matrix (Wire A (words S Q)) (Wire A Q) ℂ :=
  bank (fun _ : A => outputBlock c.embed)

variable (h : Definition20 G W S q ℓ)

theorem clean_procedure (g : W.letters) {M : Act Q (grid W.arity S) (grid W.arity S)}
    (hm : Branch (h.procedure g) 0 M) :
    ∃ z : ℂ, blocks M * encoded h.code W.arity =
      z • (encoded h.code W.arity * g.val.val) := by
  obtain ⟨j, rfl⟩ := clean_branch hm
  let V := h.code.columns W.arity * g.val.val
  let L := Submodule.span ℂ ({V} : Set (Act Q (grid W.arity S) W.arity))
  have he := channel_span (h.realizes g).channel (U := L)
    (fun _ => Submodule.subset_span (Set.mem_singleton _)) (j, ())
  obtain ⟨z, hz⟩ := Submodule.mem_span_singleton.mp he
  change z • (h.code.columns W.arity * g.val.val) =
    (h.procedure g).ideal.op j * h.code.columns W.arity at hz
  have hh := congrArg groupOutputs hz.symm
  rw [group_mul, group_columns] at hh
  refine ⟨z, hh.trans ?_⟩
  rw [← show groupOutputs (h.code.columns W.arity) = encoded h.code W.arity from
    group_columns _ _, ← group_right]
  rfl

theorem clean_run (g : W.letters) {M : Act (words S Q) W.arity W.arity}
    (hm : (run h g).act 0 M) :
    ∃ (L : W.arity → Act Q one S) (z : ℂ), (∀ i, Reads h.code q (L i)) ∧
      M = z • (encoded h.code W.arity * g.val.val * bank (fun i => inputBlock (L i))) := by
  let _ := h.universal.fan_in
  let _ := h.universal.alphabet_size
  obtain ⟨_, ⟨a, b, X, Y, hab, hx, hy, rfl⟩, rfl⟩ := run_act h g hm
  obtain ⟨rfl, rfl⟩ := Nat.add_eq_zero_iff.mp hab
  obtain ⟨w, U, hw, hu, he⟩ := (parallel_runs h.recovery W.arity).split hx
  have hz (i : W.arity) : w i = 0 := Nat.eq_zero_of_le_zero
    ((single_le_sum (f := w) (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hw.le)
  choose L hl hL using fun i => clean_reset h.corrects h.range le_rfl (hz i ▸ hu i :
    Branch h.recovery 0 (U i))
  obtain ⟨z, hz'⟩ := clean_procedure h g hy
  refine ⟨L, z, hl, ?_⟩
  have hU : bank (Q := words S Q) (X := words S Q) U =
      encoded h.code W.arity * bank (fun i => inputBlock (L i)) := by
    rw [encoded, bank_mul, funext hL]
    exact congrArg bank (funext fun i => (block_product _ _).symm)
  rw [blocks_mul, he, hU, ← Matrix.mul_assoc, hz', Matrix.smul_mul]

end Reserve

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
