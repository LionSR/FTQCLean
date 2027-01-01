/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Surface.Register.Parallel.Readout

/-!
# Trace preservation of a corrected parallel merge

For each fixed history of Pauli insertions and report flips, sum the Kraus
effects over both tapes, the bridge readout and the two final syndromes.
The fault history is fixed before those outcomes are generated. The two
frame updates may use all the previously observed bits.
-/

open Finset Matrix ZFrame SurfaceComputation
open Toric.Extraction (sign_add)
open LatticeSurgery.Seam.Noise (DataBits bridgeRead)
open LatticeSurgery.Seam.Persistent (shift)

namespace LatticeSurgery.Seam.Parallel

section Rounds

variable {X Y I : Type} [Fintype Y] [DecidableEq X] [Fintype I] {n : ℕ}

noncomputable def runPrefix (A : Matrix Y X ℂ) (K : Fin (n + 1) → I → Matrix Y Y ℂ)
    (r : Fin (n + 1) → I) (i : Fin (n + 1)) : Matrix Y X ℂ :=
  Fin.induction (motive := fun _ => Matrix Y X ℂ) (K 0 (r 0) * A)
    (fun j B => K j.succ (r j.succ) * B) i

omit [DecidableEq X] [Fintype I] in
private theorem runPrefix_prefix (A : Matrix Y X ℂ) (K : Fin (n + 2) → I → Matrix Y Y ℂ)
    (r : Fin (n + 1) → I) (s : I) (i : Fin (n + 1)) :
    runPrefix A K (Fin.snoc (α := fun _ => I) r s) i.castSucc =
      runPrefix A (fun j => K j.castSucc) r i := by
  induction i using Fin.induction with
  | zero =>
    change K (Fin.castSucc (0 : Fin (n + 1)))
      (Fin.snoc (α := fun _ => I) r s (Fin.castSucc 0)) * A = _
    rw [Fin.snoc_castSucc]
    rfl
  | succ j ih =>
    change K j.succ.castSucc (Fin.snoc (α := fun _ => I) r s j.succ.castSucc) *
      runPrefix A K (Fin.snoc (α := fun _ => I) r s) j.castSucc.castSucc = _
    rw [Fin.snoc_castSucc, ih]
    rfl

theorem tp_runPrefix [DecidableEq Y] (A : Matrix Y X ℂ) (iso : Aᴴ * A = 1)
    (K : Fin (n + 1) → I → Matrix Y Y ℂ) (tp : ∀ i, Kraus.IsTP (K i)) :
    Kraus.IsTP fun r => runPrefix A K r (Fin.last n) := by
  induction n with
  | zero =>
    exact tp_relabel (tp_after (tp 0) iso) (Equiv.funUnique (Fin 1) I)
  | succ n ih =>
    unfold Kraus.IsTP
    rw [← (Fin.snocEquiv fun _ => I).sum_comp, Fintype.sum_prod_type, sum_comm]
    refine Eq.trans (sum_congr rfl fun r _ => ?_)
      (show ∑ r, _ = _ from ih (fun j => K j.castSucc) (fun j => tp j.castSucc))
    refine Eq.trans (sum_congr rfl fun s _ => ?_) (effect_after (tp (Fin.last (n + 1))) _)
    have step : runPrefix A K (Fin.snoc (α := fun _ => I) r s) (Fin.last (n + 1)) =
        K (Fin.last (n + 1)) s * runPrefix A (fun j => K j.castSucc) r (Fin.last n) := by
      change K (Fin.last (n + 1)) (Fin.snoc (α := fun _ => I) r s (Fin.last (n + 1))) *
        runPrefix A K (Fin.snoc (α := fun _ => I) r s) (Fin.last n).castSucc = _
      rw [Fin.snoc_last, runPrefix_prefix]
    simp only [Fin.snocEquiv_apply, step]

end Rounds

variable {m T : ℕ}

abbrev Reports (m T : ℕ) := Fin (T + 1) → Word m × (SurfaceMergeXCheck m → F2)

abbrev Outcomes (m T : ℕ) :=
  ((Reports m T × (Fin m → F2)) × Early.OldWord m) × (SurfaceMergeXCheck m → F2)

def Record.equiv (m T : ℕ) : Record m T ≃ Outcomes m T where
  toFun r := (((fun i => (r.o i, r.xo i), r.t), r.w), r.wx)
  invFun v := ⟨fun i => (v.1.1.1 i).1, fun i => (v.1.1.1 i).2, v.1.1.2, v.1.2, v.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

-- Resolve the iterated products with the project's bounded search depth.
local instance reportPair : Fintype (Word m × (SurfaceMergeXCheck m → F2)) :=
  instFintypeProd _ _

noncomputable local instance reportTape : Fintype (Reports m T) := by
  unfold Reports
  infer_instance

noncomputable local instance bridgeTape : Fintype (Reports m T × (Fin m → F2)) :=
  instFintypeProd _ _

noncomputable local instance syndromeTape :
    Fintype ((Reports m T × (Fin m → F2)) × Early.OldWord m) :=
  instFintypeProd _ _

noncomputable local instance outcomeFintype : Fintype (Outcomes m T) :=
  instFintypeProd _ _

noncomputable instance recordFintype (m T : ℕ) : Fintype (Record m T) :=
  Fintype.ofEquiv _ (Record.equiv m T).symm

namespace Faults

private noncomputable def oneRound (f : Faults m T) (i : Fin (T + 1))
    (s : Word m × (SurfaceMergeXCheck m → F2)) :=
  xMeas (surfaceMergeHX m) (s.2 + FrameDem.flip f.extra i) *
    (zph (FrameDem.data f.extra i.castSucc) * measured (f.scan i) s.1)

private theorem tp_round (f : Faults m T) (i : Fin (T + 1)) :
    Kraus.IsTP (f.oneRound i) := by
  have a := tp_correct (tp_measured (f.scan i))
    (A := fun _ => zph (FrameDem.data f.extra i.castSucc)) (fun _ =>
      (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  have b := tp_relabel (tp_xMeas (surfaceMergeHX m)) (Equiv.addRight (FrameDem.flip f.extra i))
  exact tp_pair a (L := fun _ v => xMeas (surfaceMergeHX m) (v + FrameDem.flip f.extra i))
    (fun _ => b)

/-- The recorded physical operation, including both frame decoders, is
trace preserving on arbitrary patch inputs, for every fixed fault history. -/
theorem tp_corrected (f : Faults m T) : Kraus.IsTP f.corrected := by
  have a := tp_runPrefix (attach m) (LatticeSurgery.Seam.attach_isometry m) f.oneRound f.tp_round
  have b := tp_correct a (A := fun _ => zph (FrameDem.data f.extra (Fin.last (T + 1))))
    (fun _ => (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  have c := tp_pair b (L := fun _ => @bridgeRead m) (fun _ => tp_bridgeRead m)
  have d := tp_correct c (A := fun v => Pauli.toMatrix (Split.frame v.2))
    (fun _ => (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  have e := tp_correct d (A := fun _ => shift f.terminal) (fun _ =>
    (Matrix.conjTranspose_mul_of_mem_unitaryGroup (Pauli.toMatrix_mem_unitaryGroup _)))
  have g := tp_pair e (L := fun v => frameKraus (Frontier.inherited m T).decoder
    (fun i => (v.1 i).1)) (fun _ => tp_frame _ _)
  have k := tp_pair g (L := fun v => zFrameKraus (Frontier.split m T).decoder
    (fun i => (v.1.1 i).2)) (fun _ => tp_zFrame _ _)
  exact tp_relabel k (Record.equiv m T)

end Faults

end LatticeSurgery.Seam.Parallel
