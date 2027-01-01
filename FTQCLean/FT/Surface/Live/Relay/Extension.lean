/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Live.Relay.Strip

/-!
# Transport through strip preparation and noisy growth

Catastrophic growth histories are charged by the original two
spacetime decoders. To use their witnesses, extend the inherited
Pauli by zero to the new wires. Its support enters the first data
slot. The destructive terminal contributes at the last slot.
-/

open Finset Matrix ZFrame SurfaceComputation PatchRegister SurfaceUniversal

namespace LatticeSurgery.Seam.Parallel.Register.Factory.Relay

open Logical Bell

namespace Strip

open CodeGrowth
open Memory.Extraction (Round Ledger finalMark)

section Add

variable {P Q : Type}

open scoped Classical in
noncomputable def extendWord (e : Q ↪ P) (v : Q → F2) (p : P) :=
  if h : ∃ q, e q = p then v h.choose else 0

theorem extend_at (e : Q ↪ P) (v : Q → F2) : extendWord e v ∘ e = v := by
  funext q
  have h : ∃ r, e r = e q := ⟨q, rfl⟩
  simp only [Function.comp_apply, extendWord, dite_eq_left h]
  rw [e.injective h.choose_spec]

theorem extend_new (e : Q ↪ P) (v : Q → F2) (p : P) (h : IsNew e p) :
    extendWord e v p = 0 :=
  dite_eq_right (fun t => h t.choose t.choose_spec)

theorem extend_has (e : Q ↪ P) (v : Q → F2) {p : P} (h : extendWord e v p ≠ 0) :
    ∃ q, e q = p ∧ v q ≠ 0 := by
  unfold extendWord at h
  split at h
  · next e' => exact ⟨_, e'.choose_spec, h⟩
  · contradiction

noncomputable def push (e : Q ↪ P) (a : Bell.Mask Q) : Bell.Mask P :=
  (extendWord e a.1, extendWord e a.2)

variable [Fintype P] [DecidableEq P] [Fintype Q] [DecidableEq Q]

theorem fresh_pa (e : Q ↪ P) (b : Bool) (a : Bell.Mask Q) :
    Expansion.fresh e b * pa a = pa (push e a) * Expansion.fresh e b := by
  rw [Expansion.fresh, Matrix.smul_mul, Matrix.mul_smul]
  congr 1
  apply Matrix.mulVec_injective
  funext ψ
  simp only [pa, W, push, ← Matrix.mulVec_mulVec]
  rw [zph_prep e b _ (Or.inr (extend_new e a.2)),
    shift_prep e b _ (Or.inr (extend_new e a.1)), extend_at, extend_at]

end Add

variable {P X Z : Type} [Fintype P] [DecidableEq P] [Fintype X] [DecidableEq X]
  [Fintype Z] {T : ℕ}

abbrev Tape (P X Z : Type) (T : ℕ) := Expansion.Reports X Z T × Bell.Mask P

variable (G : Growth P X Z) (x : FrameDem.Fault P Z T → F2) (z : FrameDem.Fault P X T → F2)

noncomputable def prefixOp (o : Expansion.Reports X Z T) (i : Fin (T + 1)) :=
  G.rounds x z (fun j => (o j).1) (fun j => (o j).2) i

theorem prefix_scale (o : Expansion.Reports X Z T) (a b : Bell.Mask P) (i : Fin (T + 1)) :
    Scales (prefixOp G x z o i * pa a)
      (prefixOp G (edges x a.1 b.1) (edges z a.2 b.2) o i) := by
  unfold prefixOp
  induction i using Fin.induction with
  | zero =>
    simp only [Growth.rounds, Fin.induction_zero, Growth.round, edges_flip]
    rw [Matrix.mul_assoc]
    exact (pa_mul (FrameDem.data x 0, FrameDem.data z 0) a).left _
  | succ j ih =>
    simp only [Growth.rounds, Fin.induction_succ, Growth.round, edges_succ, edges_flip] at ih ⊢
    rw [Matrix.mul_assoc]
    exact ih.left _

noncomputable def finishOp (o : Expansion.Reports X Z T) :=
  pa (FrameDem.data x (Fin.last (T + 1)), FrameDem.data z (Fin.last (T + 1))) *
    prefixOp G x z o (Fin.last T)

theorem finish_scale (o : Expansion.Reports X Z T) (a b : Bell.Mask P) :
    Scales (pa b * (finishOp G x z o * pa a))
      (finishOp G (edges x a.1 b.1) (edges z a.2 b.2) o) := by
  rw [finishOp, finishOp, edges_last, edges_last, Matrix.mul_assoc]
  refine (pa_group ..).trans ?_
  rw [add_comm b]
  exact (prefix_scale G x z o a b _).left _

variable [DecidableEq Z]
variable (F : Round P Z X) (f : Ledger P Z X T)

noncomputable def before (o : Expansion.Reports X Z T) :=
  pa (fun q => (finalMark f q).1, fun q => (finalMark f q).2) *
    F.run f o (Fin.last T)

theorem before_tp : Kraus.IsTP (before F f) :=
  tp_correct (F.repeated f)
    (A := fun _ => pa (fun q => (finalMark f q).1, fun q => (finalMark f q).2))
      (fun _ => pa_iso _)

theorem before_scale (hz : F.sz.check = G.HZ) (hx : F.sx.check = G.HX)
    (o : Expansion.Reports X Z T) :
    Scales (before F f o) (finishOp G (F.xHistory f) (F.zHistory f) o) := by
  rw [before, F.growth_through f G hz hx, Matrix.mul_smul, finishOp, Round.x_end, Round.z_end]
  exact ⟨_, rfl⟩

variable (dx : Decoder (prob G.HZ G.oldZ G.zL T)) (dz : Decoder (prob G.HX G.oldX G.xL T))
  (d : Bell.Draw P)

noncomputable def decode (o : Expansion.Reports X Z T) (r : Bell.Mask P) : Bell.Mask P :=
  (corr G.HZ G.oldZ G.zL G.gZ dx (fun j => (o j).1) (words G.toCode r).1,
   corr G.HX G.oldX G.xL G.gX dz (fun j => (o j).2) (words G.toCode r).2)

noncomputable def circuit (r : Tape P X Z T) :=
  terminal G.toCode d (decode G dx dz r.1) r.2 * before F f r.1

theorem complete : Kraus.IsTP (circuit G F f dx dz d) :=
  tp_pair (before_tp F f)
    (L := fun o => terminal G.toCode d (decode G dx dz o)) (fun _ => terminal_tp _ _ _)

def view (r : Tape P X Z T) : Expansion.Tape X Z T := (r.1, words G.toCode r.2)

theorem circuit_scale (hz : F.sz.check = G.HZ) (hx : F.sx.check = G.HX)
    (a : Bell.Mask P) (r : Tape P X Z T) :
    Scales (circuit G F f dx dz d r * pa a)
      (pa d.release * Expansion.op G (edges (F.xHistory f) a.1 d.arrive.1)
        (edges (F.zHistory f) a.2 d.arrive.2) dx dz (view G r)) := by
  have eq := (((before_scale G F f hz hx r.1).right (pa a)).left (pa d.arrive)).trans
    (finish_scale G _ _ r.1 a d.arrive)
  rw [circuit, Matrix.mul_assoc]
  refine ((terminal_scale G.toCode d (decode G dx dz r.1) r.2).right _).trans ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
  exact ((eq.left (sector G.toCode r.2)).left (pa (decode G dx dz r.1 r.2))).left _

end Strip

end LatticeSurgery.Seam.Parallel.Register.Factory.Relay
