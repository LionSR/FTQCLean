/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Compiler.FinitePrecision.Resource

/-!
# An explicit precision cutoff for all generated tables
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

theorem pick_congr {f h : Word Γ → Bool} {l : Table Γ}
    (hc : ∀ w ∈ l, f w = h w) : pick f l = pick h l := by
  induction l with
  | nil => rfl
  | cons w t ih =>
    rw [pick, pick, hc w List.mem_cons_self, ih fun u hu => hc u (List.mem_cons_of_mem _ hu)]

theorem select_congr {x x' : Input Γ d} {l : Table Γ} {r : ℕ} {Y : Grid d}
    (hx : ∀ i ≤ r, x i = x' i) (ht : Short l m) (hs : k + b + m ≤ r) :
    select x b k Y l = select x' b k Y l := by
  apply pick_congr
  intro w hw
  have he := hx (bits b k w.length) ((Nat.add_le_add_left (ht w hw) _).trans hs)
  simp only [evaluate, he]

namespace Data

variable {q : Data Γ d} {x x' : Input Γ d}

def cutoff (q : Data Γ d) (k : ℕ) := k + 3 * q.b + 2 * q.size k

theorem next_agree (hb : 1 ≤ q.b) (hx : ∀ i ≤ q.cutoff k, x i = x' i) (hn : n ≤ k)
    (hs : q.tables x n = q.tables x' n) :
    q.next x n (q.tables x n) = q.next x' n (q.tables x' n) := by
  rw [← hs, next, next]
  split
  · rfl
  next h =>
    unfold retain
    apply List.map_congr_left
    intro offset _
    apply select_congr hx (every_trial hb x (le_of_not_gt h))
    have he := (q.stage_le_size n).trans (q.size_mono hn)
    unfold cutoff
    omega

theorem tables_agree (hb : 1 ≤ q.b) (hx : ∀ i ≤ q.cutoff k, x i = x' i) (hn : n ≤ k) :
    q.tables x n = q.tables x' n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have he := ih (by omega)
    exact congrArg₂ (· ++ ·) he (congrArg (fun t => [t]) (next_agree hb hx (by omega) he))

theorem table_agree (hb : 1 ≤ q.b) (hx : ∀ i ≤ q.cutoff k, x i = x' i) (hn : n ≤ k) :
    q.table x n = q.table x' n :=
  next_agree hb hx hn (tables_agree hb hx hn)

end Data

end

end FTQCLean.AharonovBenOr.FinitePrecision
