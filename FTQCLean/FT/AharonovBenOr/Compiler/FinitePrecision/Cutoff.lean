/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Queries
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Tape

/-!
# All access to descriptions uses a polynomial number of bits
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.FinitePrecision

noncomputable section

open scoped Matrix.Norms.L2Operator
open SolovayKitaev

variable {d n j k a b c m : ℕ} {Γ : Type}

local notation "N" => Fin d
local notation "Mat" => Matrix (Fin d) (Fin d) ℂ
local notation "SU" => Matrix.specialUnitaryGroup (Fin d) ℂ

namespace Data

variable {q : Data Γ d} {x x' : Input Γ d} {y y' : ℕ → Grid d}

theorem advance_agree (hb : 1 ≤ q.b) (hx : ∀ i ≤ q.cutoff k, x i = x' i)
    (hy : ∀ i ≤ q.cutoff k, y i = y' i) (hn : n ≤ k) {w : Word Γ}
    (hw : w.length ≤ q.size k) :
    q.advance x y n w = q.advance x' y' n w := by
  have he := (q.stage_le_size n).trans (q.size_mono hn)
  have hs : Short ((q.table x n).map (· ++ w)) (2 * q.size k) := by
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    rw [List.length_append, two_mul]
    exact Nat.add_le_add ((short_table hb x n u hu).trans he) hw
  unfold advance
  rw [← table_agree hb hx hn, hy (n + q.b) (by unfold cutoff; omega)]
  apply select_congr hx hs
  unfold cutoff
  omega

theorem compile_agree (hb : 1 ≤ q.b) (hx : ∀ i ≤ q.cutoff k, x i = x' i)
    (hy : ∀ i ≤ q.cutoff k, y i = y' i) (hn : n ≤ k) :
    q.compile x y n = q.compile x' y' n := by
  induction n with
  | zero => exact advance_agree hb hx hy hn (Nat.zero_le _)
  | succ n ih =>
    have hl := Nat.le_of_succ_le hn
    rw [compile, compile, ← ih hl]
    exact advance_agree hb hx hy hn ((short_output hb x y n).trans (q.size_mono hl))

theorem run_packet {q : Data (Fin m) d} (hb : 1 ≤ q.b) (x : Input (Fin m) d)
    (y : ℕ → Grid d) (k : ℕ) :
    machine q (packet x y k (q.cutoff k)) = q.compile x y k :=
  compile_agree hb (fun _ hi => packet_x x y k hi) (fun _ hi => packet_y x y k hi) le_rfl

end Data

end

end FTQCLean.AharonovBenOr.FinitePrecision
