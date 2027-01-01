/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Flag.Schedules.LocationCircuit

/-!
# The flagged measurement circuit, gate by gate

`FTQCLean.FT.Flag.Schedules.LocationCircuit` describes the flagged measurement circuit by the summed
effects of its single location faults (`LocationFlagCircuit.dataEff`, `bitEff`, `flagEff`). This
file derives these effects from the circuit itself: it runs the circuit gate by gate on a Pauli
frame of the data, the ancilla and the flag, inserting the fault of each location right after it,
and shows that the final frame is the one of `LocationFlagCircuit.gadget`.

## The model

A frame (`PauliFrame.FFrame`) is a Pauli error on the data together with the `X` and `Z` parts
on the ancilla `a` and on the flag `f`. The gates act by conjugation:

* the controlled Pauli `C(a → P)` with `P` on one data qubit maps `X_a` to `X_a P` and a data
  error `Q` to `Q Z_a^{ω(Q, P)}`, and fixes `Z_a` (`LocationFlagCircuit.act`, `.ctrl`);
* the flag gate `CNOT(a → f)` maps `X_a` to `X_a X_f` and `Z_f` to `Z_a Z_f`, and fixes `Z_a` and
  `X_f` (`.flag`).

The circuit is the schedule `FLoc.events`: the two preparations, the controlled gates in
order with the first flag gate after gate `0` and the second after gate `w - 2`, and the two
measurements. A fault at a location is a frame on its qubits (`LocationFlagCircuit.faultFrame`),
added after the gate of the location; a measurement fault is a Pauli operator right before the
measurement. The `X` measurement of `a` reports the `Z` part of the final frame on `a`, the `Z`
measurement of `f` its `X` part on `f`.

All gates are controlled by `a`, so `X_a` and `Z_f` are invariants and the effect of a list of
gates depends only on how often each gate occurs (`LocationFlagCircuit.run_eq`). The run of the
noisy circuit is the run of the ideal circuit on the input plus the run of the gates after each
location on its fault (`LocationFlagCircuit.noisy_eq`). The facts about the schedule that remain
(which gates come after which location) are finite and checked by `decide` for the widths used by
the codes of the library.

## Main statements

* `PauliFrame.LocationFlagCircuit.run_eq`: the closed form of the action of a list of gates.
* `PauliFrame.LocationFlagCircuit.noisyRun_eq_gadget`: for a schedule with the expected order of
  gates, the noisy run gives the data error, the outcome and the flag of
  `LocationFlagCircuit.gadget`.
* `PauliFrame.LocationFlagCircuit.scheduleOK_four`, `scheduleOK_six`, `scheduleOK_eight`: the
  schedule of the circuits of widths `4`, `6` and `8` has the expected order.

Source: R. Chao and B. W. Reichardt, *Quantum error correction with only two extra qubits*,
Phys. Rev. Lett. 121, 050502 (2018), arXiv:1705.02329, Figure 1.
-/

open Finset

namespace PauliFrame

section FlagPropagation

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {w : ℕ}

/-- A Pauli frame of the flagged circuit: the error on the data and the `X`, `Z` parts on the
ancilla and on the flag. -/
@[ext]
structure FFrame (ι : Type*) [Fintype ι] where
  /-- The data error. -/
  data : Symp ι F2
  /-- The `X` part on the ancilla. -/
  xa : F2
  /-- The `Z` part on the ancilla. -/
  za : F2
  /-- The `X` part on the flag. -/
  xf : F2
  /-- The `Z` part on the flag. -/
  zf : F2

namespace FFrame

instance : Add (FFrame ι) := ⟨fun F G => ⟨F.data + G.data, F.xa + G.xa, F.za + G.za,
  F.xf + G.xf, F.zf + G.zf⟩⟩

instance : Zero (FFrame ι) := ⟨⟨0, 0, 0, 0, 0⟩⟩

omit [DecidableEq ι] in
@[simp] theorem add_data (F G : FFrame ι) : (F + G).data = F.data + G.data := rfl
omit [DecidableEq ι] in
@[simp] theorem add_xa (F G : FFrame ι) : (F + G).xa = F.xa + G.xa := rfl
omit [DecidableEq ι] in
@[simp] theorem add_za (F G : FFrame ι) : (F + G).za = F.za + G.za := rfl
omit [DecidableEq ι] in
@[simp] theorem add_xf (F G : FFrame ι) : (F + G).xf = F.xf + G.xf := rfl
omit [DecidableEq ι] in
@[simp] theorem add_zf (F G : FFrame ι) : (F + G).zf = F.zf + G.zf := rfl
omit [DecidableEq ι] in
@[simp] theorem zero_data : (0 : FFrame ι).data = 0 := rfl
omit [DecidableEq ι] in
@[simp] theorem zero_xa : (0 : FFrame ι).xa = 0 := rfl
omit [DecidableEq ι] in
@[simp] theorem zero_za : (0 : FFrame ι).za = 0 := rfl
omit [DecidableEq ι] in
@[simp] theorem zero_xf : (0 : FFrame ι).xf = 0 := rfl
omit [DecidableEq ι] in
@[simp] theorem zero_zf : (0 : FFrame ι).zf = 0 := rfl

instance : AddCommMonoid (FFrame ι) where
  add_assoc F G H := by ext <;> simp [add_assoc]
  zero_add F := by ext <;> simp
  add_zero F := by ext <;> simp
  add_comm F G := by ext <;> simp [add_comm]
  nsmul := nsmulRec

/-- The data error, as an additive map. -/
def dataHom : FFrame ι →+ Symp ι F2 := ⟨⟨data, rfl⟩, fun _ _ => rfl⟩

/-- The `Z` part on the ancilla, as an additive map. -/
def zaHom : FFrame ι →+ F2 := ⟨⟨za, rfl⟩, fun _ _ => rfl⟩

/-- The `X` part on the flag, as an additive map. -/
def xfHom : FFrame ι →+ F2 := ⟨⟨xf, rfl⟩, fun _ _ => rfl⟩

omit [DecidableEq ι] in
theorem sum_data {α : Type*} (s : Finset α) (f : α → FFrame ι) :
    (∑ a ∈ s, f a).data = ∑ a ∈ s, (f a).data := map_sum dataHom f s

omit [DecidableEq ι] in
theorem sum_za {α : Type*} (s : Finset α) (f : α → FFrame ι) :
    (∑ a ∈ s, f a).za = ∑ a ∈ s, (f a).za := map_sum zaHom f s

omit [DecidableEq ι] in
theorem sum_xf {α : Type*} (s : Finset α) (f : α → FFrame ι) :
    (∑ a ∈ s, f a).xf = ∑ a ∈ s, (f a).xf := map_sum xfHom f s

end FFrame

/-- The gates of the flagged circuit: the controlled Pauli `k` and a flag gate. -/
inductive FGate (w : ℕ) where
  /-- The controlled Pauli `k` from the ancilla to the data qubit `pos k`. -/
  | ctrl (k : Fin w)
  /-- A flag gate `CNOT(a → f)`. -/
  | flag
  deriving DecidableEq

/-- The number of occurrences of each controlled gate in a list of gates, modulo two. -/
def FGate.ind (gs : List (FGate w)) : Fin w → F2 := fun k => (gs.count (.ctrl k) : F2)

/-- The number of flag gates in a list of gates, modulo two. -/
def FGate.nflag (gs : List (FGate w)) : F2 := (gs.count .flag : F2)

theorem FGate.ind_cons_ctrl (k : Fin w) (gs : List (FGate w)) :
    FGate.ind (.ctrl k :: gs) = Pi.single k 1 + FGate.ind gs := by
  funext k'
  by_cases h : k' = k
  · subst h
    simp [FGate.ind, add_comm]
  · simp [FGate.ind, h, Ne.symm h]

theorem FGate.ind_cons_flag (gs : List (FGate w)) : FGate.ind (.flag :: gs) = FGate.ind gs := by
  funext k
  simp [FGate.ind]

theorem FGate.nflag_cons_ctrl (k : Fin w) (gs : List (FGate w)) :
    FGate.nflag (.ctrl k :: gs) = FGate.nflag gs := by
  simp [FGate.nflag]

theorem FGate.nflag_cons_flag (gs : List (FGate w)) :
    FGate.nflag (.flag :: gs) = 1 + FGate.nflag gs := by
  simp [FGate.nflag, add_comm]

theorem FGate.ind_nil : FGate.ind ([] : List (FGate w)) = 0 := by
  funext k
  simp [FGate.ind]

namespace LocationFlagCircuit

variable (C : LocationFlagCircuit ι w)

/-- The Pauli of the controlled gate `k` on the data. -/
def gateOp (k : Fin w) : Symp ι F2 := push C.pos (mask (Pi.single k 1) C.ctrl)

/-- **The action of a gate on a frame**, by conjugation. -/
def act : FGate w → FFrame ι → FFrame ι
  | .ctrl k, F => ⟨F.data + F.xa • C.gateOp k, F.xa, F.za + Symp.form F.data (C.gateOp k),
      F.xf, F.zf⟩
  | .flag, F => ⟨F.data, F.xa, F.za + F.zf, F.xf + F.xa, F.zf⟩

theorem act_add (g : FGate w) (F G : FFrame ι) : C.act g (F + G) = C.act g F + C.act g G := by
  cases g <;> ext <;> simp [act, add_smul, map_add] <;> abel

theorem act_zero (g : FGate w) : C.act g 0 = 0 := by
  cases g <;> ext <;> simp [act]

/-- The action of a list of gates, applied in order. -/
def run (gs : List (FGate w)) (F : FFrame ι) : FFrame ι := gs.foldl (fun F g => C.act g F) F

omit [Fintype ι] in
theorem x_push_pos (k : Fin w) (u : Symp (Fin w) F2) : Symp.x (push C.pos u) (C.pos k) = u.x k := by
  rw [x_push]
  rw [show (univ.filter fun k' => C.pos k' = C.pos k) = {k} by
    ext k'; simp [C.pos_injective.eq_iff]]
  rw [sum_singleton]

omit [Fintype ι] in
theorem z_push_pos (k : Fin w) (u : Symp (Fin w) F2) : Symp.z (push C.pos u) (C.pos k) = u.z k := by
  rw [z_push]
  rw [show (univ.filter fun k' => C.pos k' = C.pos k) = {k} by
    ext k'; simp [C.pos_injective.eq_iff]]
  rw [sum_singleton]

/-- The Paulis of the controlled gates commute: masks of the same pattern have vanishing
symplectic form. -/
theorem form_push_mask (a b : Fin w → F2) :
    Symp.form (push C.pos (mask a C.ctrl)) (push C.pos (mask b C.ctrl)) = 0 := by
  rw [form_push]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [z_push_pos, x_push_pos]
  simp only [mask, Symp.x_mk, Symp.z_mk, Pi.mul_apply]
  rw [show a k * Symp.z C.ctrl k * (b k * Symp.x C.ctrl k) +
      a k * Symp.x C.ctrl k * (b k * Symp.z C.ctrl k) =
      a k * b k * Symp.x C.ctrl k * Symp.z C.ctrl k +
        a k * b k * Symp.x C.ctrl k * Symp.z C.ctrl k by ring]
  exact CharTwo.add_self_eq_zero _

/-- **The closed form of a list of gates**: `X_a` copies the controlled Paulis of the gates (each
counted modulo two) to the data and `X_f` once per flag gate; `Z_f` is copied to `Z_a` once per
flag gate; and the data error flips `Z_a` by its commutation with the controlled Paulis. -/
theorem run_eq (gs : List (FGate w)) (F : FFrame ι) :
    C.run gs F = ⟨F.data + F.xa • push C.pos (mask (FGate.ind gs) C.ctrl), F.xa,
      F.za + FGate.nflag gs * F.zf + Symp.form F.data (push C.pos (mask (FGate.ind gs) C.ctrl)),
      F.xf + FGate.nflag gs * F.xa, F.zf⟩ := by
  induction gs generalizing F with
  | nil =>
    rw [FGate.ind_nil, show (0 : Fin w → F2) = fun _ => 0 from rfl, mask_const, zero_smul,
      map_zero]
    ext1 <;> simp [run, FGate.nflag]
  | cons g gs ih =>
    change C.run gs (C.act g F) = _
    rw [ih]
    cases g with
    | ctrl k =>
      have hmask : push C.pos (mask (FGate.ind (.ctrl k :: gs)) C.ctrl) =
          C.gateOp k + push C.pos (mask (FGate.ind gs) C.ctrl) := by
        rw [FGate.ind_cons_ctrl, mask_add_left, map_add]
        rfl
      have hform : Symp.form (C.gateOp k) (push C.pos (mask (FGate.ind gs) C.ctrl)) = 0 :=
        C.form_push_mask _ _
      ext1
      · simp only [act, hmask, smul_add]
        abel
      · rfl
      · simp only [act, hmask, FGate.nflag_cons_ctrl, map_add, LinearMap.add_apply, map_smul,
          LinearMap.smul_apply, hform, smul_zero, add_zero]
        abel
      · simp only [act, FGate.nflag_cons_ctrl]
      · rfl
    | flag =>
      ext1
      · simp only [act, FGate.ind_cons_flag]
      · rfl
      · simp only [act, FGate.ind_cons_flag, FGate.nflag_cons_flag]
        ring
      · simp only [act, FGate.nflag_cons_flag]
        ring
      · rfl

theorem run_add (gs : List (FGate w)) (F G : FFrame ι) :
    C.run gs (F + G) = C.run gs F + C.run gs G := by
  rw [run_eq, run_eq, run_eq]
  ext1 <;> simp [add_smul, map_add] <;> ring_nf

end LocationFlagCircuit

/-! ### The schedule and the noisy run -/

/-- The gate at a location, if any. -/
def FLoc.gate? : FLoc w → Option (FGate w)
  | .gate k => some (.ctrl k)
  | .cnot _ => some .flag
  | _ => none

/-- The gates of a list of locations. -/
def FLoc.gates (Ls : List (FLoc w)) : List (FGate w) := Ls.filterMap FLoc.gate?

/-- **The schedule of the flagged circuit**: the preparations, the controlled gates in order with
flag gate `0` after gate `0` and flag gate `1` after gate `w - 2`, and the measurements. -/
def FLoc.events (w : ℕ) : List (FLoc w) :=
  [.prepA, .prepF] ++ (List.finRange w).flatMap (fun k =>
    .gate k :: ((if k.val = 0 then [FLoc.cnot 0] else []) ++
      (if k.val = w - 2 then [FLoc.cnot 1] else []))) ++ [.measA, .measF]

/-- The locations after the first occurrence of `L` in a list. -/
def FLoc.after (L : FLoc w) : List (FLoc w) → List (FLoc w)
  | [] => []
  | L' :: Ls => if L' = L then Ls else FLoc.after L Ls

/-- The controlled gates after a location, in the expected order: all of them after the
preparations, the gates `k > j` after gate `j`, and the gates after the gate that the flag gate
follows. -/
def afterInd : FLoc w → Fin w → F2
  | .prepA => 1
  | .prepF => 1
  | .gate j => tailPat _ j.val
  | .cnot i => tailPat _ (cnotAfter w i)
  | _ => 0

/-- The number of flag gates after a location, modulo two, in the expected order. -/
def afterFlags : FLoc w → F2
  | .prepA => 0
  | .prepF => 0
  | .gate j => if 0 < j.val ∧ j.val ≤ w - 2 then 1 else 0
  | .cnot i => if i = 0 then 1 else 0
  | _ => 0

/-- **The schedule has the expected order**: every location occurs exactly once, and the gates
after each location `L` (other than the measurements) are the controlled gates `afterInd L` and
`afterFlags L` flag gates, counted modulo two. -/
structure ScheduleOK (w : ℕ) : Prop where
  nodup : (FLoc.events w).Nodup
  mem : ∀ L, L ∈ FLoc.events w
  ind_all : FGate.ind (FLoc.gates (FLoc.events w)) = 1
  nflag_all : FGate.nflag (FLoc.gates (FLoc.events w)) = 0
  ind_after : ∀ L, L ≠ .measA → L ≠ .measF →
    FGate.ind (FLoc.gates (L.after (FLoc.events w))) = afterInd L
  nflag_after : ∀ L, L ≠ .measA → L ≠ .measF →
    FGate.nflag (FLoc.gates (L.after (FLoc.events w))) = afterFlags L
  measA_after : FLoc.gates (FLoc.measA.after (FLoc.events w)) = []
  measF_after : FLoc.gates (FLoc.measF.after (FLoc.events w)) = []

theorem scheduleOK_four : ScheduleOK 4 := ⟨by decide, by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩

theorem scheduleOK_six : ScheduleOK 6 := ⟨by decide, by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩

theorem scheduleOK_eight : ScheduleOK 8 := ⟨by decide, by decide, by decide, by decide,
  by decide, by decide, by decide, by decide⟩

namespace LocationFlagCircuit

variable (C : LocationFlagCircuit ι w)

/-- The frame of a fault at a location, on the qubits of the location. A measurement fault is a
Pauli operator right before the measurement: its component `0` is the part that flips the outcome
(`Z` on the ancilla, `X` on the flag) and its component `1` the other part. -/
def faultFrame : FLoc w → LocFault → FFrame ι
  | .prepA, v => ⟨0, v 0, v 1, 0, 0⟩
  | .prepF, v => ⟨0, 0, 0, v 2, v 3⟩
  | .gate k, v => ⟨push C.pos (single1 k (v 2) (v 3)), v 0, v 1, 0, 0⟩
  | .cnot _, v => ⟨0, v 0, v 1, v 2, v 3⟩
  | .measA, v => ⟨0, v 1, v 0, 0, 0⟩
  | .measF, v => ⟨0, 0, 0, v 0, v 1⟩

/-- One location: its gate, then its fault. -/
def stepLoc (φ : FLoc w → LocFault) (F : FFrame ι) (L : FLoc w) : FFrame ι :=
  (match L.gate? with
    | some g => C.act g F
    | none => F) + C.faultFrame L (φ L)

/-- **The noisy run** of a list of locations from the frame `F`. -/
def noisy (φ : FLoc w → LocFault) (Ls : List (FLoc w)) (F : FFrame ι) : FFrame ι :=
  Ls.foldl (C.stepLoc φ) F

/-- The input frame: the data error `e`, nothing on the ancilla and the flag. -/
def input (e : Symp ι F2) : FFrame ι := ⟨e, 0, 0, 0, 0⟩

/-- The contribution of the faults of a list of locations: each fault, run through the gates of the
later locations. -/
def contrib (φ : FLoc w → LocFault) : List (FLoc w) → FFrame ι
  | [] => 0
  | L :: Ls => C.run (FLoc.gates Ls) (C.faultFrame L (φ L)) + contrib φ Ls

theorem run_gates_cons (L : FLoc w) (Ls : List (FLoc w)) (F : FFrame ι) :
    C.run (FLoc.gates (L :: Ls)) F = C.run (FLoc.gates Ls)
      (match L.gate? with
        | some g => C.act g F
        | none => F) := by
  cases L <;> rfl

/-- **The noisy run is the ideal run of the input plus the run of the later gates on each
fault.** -/
theorem noisy_eq (φ : FLoc w → LocFault) (Ls : List (FLoc w)) (F : FFrame ι) :
    C.noisy φ Ls F = C.run (FLoc.gates Ls) F + C.contrib φ Ls := by
  induction Ls generalizing F with
  | nil => exact (add_zero F).symm
  | cons L Ls ih =>
    change C.noisy φ Ls (C.stepLoc φ F L) = _
    rw [ih, stepLoc, run_add, run_gates_cons, contrib, add_assoc]

omit [Fintype ι] [DecidableEq ι] in
theorem after_cons_self (L : FLoc w) (Ls : List (FLoc w)) : L.after (L :: Ls) = Ls := by
  simp [FLoc.after]

omit [Fintype ι] [DecidableEq ι] in
theorem after_cons_ne {L L' : FLoc w} (h : L ≠ L') (Ls : List (FLoc w)) :
    L'.after (L :: Ls) = L'.after Ls := by
  simp [FLoc.after, h]

/-- Without repeated locations, the contribution is the sum over the locations of the run of the
gates after each location on its fault. -/
theorem contrib_eq_sum (φ : FLoc w → LocFault) (Ls : List (FLoc w)) (h : Ls.Nodup) :
    C.contrib φ Ls =
      (Ls.map fun L => C.run (FLoc.gates (L.after Ls)) (C.faultFrame L (φ L))).sum := by
  induction Ls with
  | nil => rfl
  | cons L Ls ih =>
    rw [List.nodup_cons] at h
    rw [contrib, ih h.2, List.map_cons, List.sum_cons, after_cons_self]
    congr 2
    refine List.map_congr_left fun L' hL' => ?_
    rw [after_cons_ne (fun hLL => h.1 (by rwa [hLL]))]

theorem run_zero (gs : List (FGate w)) : C.run gs 0 = 0 := by
  rw [run_eq]
  ext1 <;> simp

/-- A single-qubit error on gate qubit `j` commutes with the controlled Paulis of the later
gates. -/
theorem form_single1_tailPat (j : Fin w) (u v : F2) :
    Symp.form (push C.pos (single1 j u v)) (push C.pos (mask (tailPat _ j.val) C.ctrl)) = 0 := by
  rw [form_push]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [z_push_pos, x_push_pos]
  by_cases hk : k = j
  · subst hk
    simp [mask, tailPat]
  · simp [single1, hk]

/-- **The effect of a single location fault**, derived from the gates after the location: the
data error, the outcome flip and the flag of `LocationFlagCircuit.dataEff`, `bitEff` and `flagEff`.
-/
theorem run_faultFrame (hS : ScheduleOK w) (L : FLoc w) (v : LocFault) :
    (C.run (FLoc.gates (L.after (FLoc.events w))) (C.faultFrame L v)).data = C.dataEff L v ∧
    (C.run (FLoc.gates (L.after (FLoc.events w))) (C.faultFrame L v)).za = bitEff L v ∧
    (C.run (FLoc.gates (L.after (FLoc.events w))) (C.faultFrame L v)).xf = flagEff L v := by
  rcases L with _ | _ | j | i | _ | _
  · rw [run_eq, hS.ind_after .prepA nofun nofun,
      hS.nflag_after .prepA nofun nofun]
    simp only [faultFrame, afterInd, afterFlags, dataEff, bitEff, flagEff, pauli]
    rw [show (1 : Fin w → F2) = fun _ => 1 from rfl, mask_const, one_smul]
    simp
  · rw [run_eq, hS.ind_after .prepF nofun nofun,
      hS.nflag_after .prepF nofun nofun]
    simp [faultFrame, afterInd, afterFlags, dataEff, bitEff, flagEff]
  · rw [run_eq, hS.ind_after (.gate j) nofun nofun,
      hS.nflag_after (.gate j) nofun nofun]
    simp only [faultFrame, afterInd, afterFlags, dataEff, bitEff, flagEff, C.form_single1_tailPat]
    refine ⟨add_comm _ _, by simp, ?_⟩
    split_ifs <;> simp
  · rw [run_eq, hS.ind_after (.cnot i) nofun nofun,
      hS.nflag_after (.cnot i) nofun nofun]
    simp only [faultFrame, afterInd, afterFlags, dataEff, bitEff, flagEff]
    refine ⟨by simp, ?_, ?_⟩ <;> split_ifs <;> simp [add_comm]
  · rw [run_eq, hS.measA_after]
    simp [faultFrame, dataEff, bitEff, flagEff, FGate.nflag, FGate.ind_nil, mask]
  · rw [run_eq, hS.measF_after]
    simp [faultFrame, dataEff, bitEff, flagEff, FGate.nflag, FGate.ind_nil, mask]

/-- **The noisy circuit is the flag gadget.** For a schedule with the expected order, the run of
the circuit with the fault `φ L` after each location `L` (before it for a measurement) from the
input error `e` ends with the data error of `LocationFlagCircuit.gadget`; the `X` measurement of the
ancilla, which reads the `Z` part on `a`, gives its outcome; and the `Z` measurement of the flag,
which reads the `X` part on `f`, gives its flag. -/
theorem noisyRun_eq_gadget (hS : ScheduleOK w) (e : Symp ι F2) (φ : FLoc w → LocFault) :
    (C.noisy φ (FLoc.events w) (input e)).data = C.gadget.out e φ ∧
    (C.noisy φ (FLoc.events w) (input e)).za = C.gadget.bit e φ ∧
    (C.noisy φ (FLoc.events w) (input e)).xf = C.gadget.flag φ := by
  have hsum : C.contrib φ (FLoc.events w) =
      ∑ L, C.run (FLoc.gates (L.after (FLoc.events w))) (C.faultFrame L (φ L)) := by
    rw [C.contrib_eq_sum φ _ hS.nodup, ← List.sum_toFinset _ hS.nodup]
    congr 1
    ext L
    simp [hS.mem L]
  have hin : C.run (FLoc.gates (FLoc.events w)) (input e) =
      ⟨e, 0, Symp.form e C.pauli, 0, 0⟩ := by
    rw [run_eq, hS.ind_all, hS.nflag_all]
    simp only [input, pauli]
    rw [show (1 : Fin w → F2) = fun _ => 1 from rfl, mask_const, one_smul]
    ext1 <;> simp
  rw [noisy_eq, hin, hsum]
  refine ⟨?_, ?_, ?_⟩
  · rw [FFrame.add_data, FFrame.sum_data]
    exact congrArg (e + ·) (Finset.sum_congr rfl fun L _ => (C.run_faultFrame hS L (φ L)).1)
  · rw [FFrame.add_za, FFrame.sum_za]
    exact congrArg (Symp.form e C.pauli + ·)
      (Finset.sum_congr rfl fun L _ => (C.run_faultFrame hS L (φ L)).2.1)
  · rw [FFrame.add_xf, FFrame.sum_xf]
    exact (zero_add _).trans
      (Finset.sum_congr rfl fun L _ => (C.run_faultFrame hS L (φ L)).2.2)

end LocationFlagCircuit

end FlagPropagation

end PauliFrame
