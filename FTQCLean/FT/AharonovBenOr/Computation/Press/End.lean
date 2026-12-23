/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.AharonovBenOr.Computation.Press.Stage

/-!
# The terminal ballot file extracted independently of protected input panels
-/

open scoped Kronecker
open Matrix Finset

namespace FTQCLean.AharonovBenOr.LevelReduction.ComputationCode

noncomputable section

variable {Q A B C F S X Y R T U V : Ports} {G H K : Alphabet Q} {J I O L : Type}
    {s t w d m k r b n ℓ q : ℕ}

open scoped ComplexOrder

namespace Press

open Stored CircuitCode FinitePrecision.BitTime

variable {x : Q} {ε μ : ℝ} {W : Target.SetUp Q}

variable (P : Book G S m) (R : Reader G S m)

def tailTape (r n : ℕ) :=
  ((CircuitCode.pass P R R)^[r] ((0, n), [], [])).2.2

theorem tail_fast {m' : ℕ} {D : Type} {a : D → Bits} (e : G.Symbol ≃ Fin m')
    {r n : D → ℕ} (hr : Fast a unary r)
    (hb : Bound (length a) (fun d => 2 ^ r d)) (hn : Fast a unary n) :
    Fast a (file (symbol e)) (fun d => tailTape P R (r d) (n d)) :=
  Fast.snd.comp (Fast.snd.comp (levels_fast P R R e
    (((Fast.const 0).pair hn).pair ((Fast.const []).pair (Fast.const []))) hr hb))

variable [Nonempty S] [Nonempty B]

theorem tail_script {v : Terminal G J B} {y : B → ℕ} {l : List (Token G.Symbol)}
    (hy : Numbering (A := B) y) (hv : tailFile v y l) (r i : ℕ) (u : List (Token G.Symbol)) :
    tailFile (v.compile P R r) (regionOrder S r y)
      ((CircuitCode.pass P R R)^[r] ((i, Fintype.card B), u, l)).2.2 := by
  induction r generalizing J B i u l with
  | zero => exact hv
  | succ r ih =>
    have hh := ih (hy.blocks S) (hv.more P R hy) (i * Fintype.card S)
      (panelFile R i ++ growFile P u ++ [CircuitCode.serial])
    rw [grid_card] at hh
    rw [Function.iterate_succ_apply]
    exact hh

theorem last_script {u : Net G J A B} {y : B → ℕ}
    (hy : Numbering (A := B) y)
    {d : Net G (sites m r (J ⊕ B)) (region S r B) (region S r B)}
    (hd : (Release.tail P R r u).body = some d) :
    Spells d (regionOrder S r y) (regionOrder S r y) (tailTape P R r (Fintype.card B)) := by
  have hh : tailFile (Terminal.root G (Release.leaf J B)) y [] := rfl
  have hv : tailFile (Release.tail P R r u) (regionOrder S r y)
      (tailTape P R r (Fintype.card B)) := tail_script P R hy hh r 0 []
  rwa [tailFile, hd] at hv

end Press

end

end FTQCLean.AharonovBenOr.LevelReduction.ComputationCode
