/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.ForMathlib.Probability.FiniteWeight
import FTQCLean.FT.Surface.Live.Bell.Routes

/-!
# Physical feedback faults and live readout

The last noisy operation can leave the code. We quantify the effect
of a single corner fault through the physical feedback and a full
destructive read, including a subsequent replacement.
-/

open Finset Matrix ZFrame SurfaceComputation
open LatticeSurgery.Seam.Persistent (shift)
open Toric.Extraction (sign_add)

namespace LatticeSurgery.Seam.Parallel.Bell

/-!
## A detectable residual and a correct logical readout can coexist

For a frame with nonzero X syndrome, an encoded state and its framed
state cannot both be in the code unless they have zero weight. The
logical readout nevertheless corrects every error below half distance.
-/

section Detected

open Memory.Extraction (MemoryDraw Stamp)
open SurfaceUniversal PatchRegister

variable {n m T : ℕ}

theorem read_small (e : PatchWord m) (h : 2 * hammingNorm e < m + 1) :
    ¬ Readout.Fails e := by
  intro bad
  let P := readProblem m
  let v := P.minWeightDecoder.decode (P.H *ᵥ e)
  have min := P.isMinWeight_minWeightDecoder
  have zero : P.H *ᵥ (e + v) = 0 := by
    rw [Matrix.mulVec_add, show P.H *ᵥ v = P.H *ᵥ e from min.1 e, F2.vec_add_self]
  have bound := (readProblem_distGE m (e + v) ⟨zero, bad⟩).trans (hammingNorm_add_le e v)
  have size : hammingNorm v ≤ hammingNorm e := min.2 _ _ rfl
  omega

theorem frame_outside (a : Frame n m) (i : Fin n)
    (seen : (readProblem m).H *ᵥ (a i).1 ≠ 0)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) (pos : 0 < mass (a.op *ᵥ ψ)) :
    a.op *ᵥ ψ ∉ surfRegCode n m := by
  intro inside
  let φ := Target.ket m .zero
  have z (y : PatchWord m) : Readout.actual i φ 0 y *ᵥ (a.op *ᵥ ψ) = 0 := by
    by_cases hy : y ∈ (surfaceCode m).C_Z.dual
    · let e := observed 0 (a i)
      have he : y + e ∉ (surfaceCode m).C_Z.dual := by
        intro hz
        apply seen
        have hz' := (mem_surfaceCode_C_Z_dual_iff _).mp hz
        rw [Matrix.mulVec_add, (mem_surfaceCode_C_Z_dual_iff _).mp hy, zero_add] at hz'
        rw [show e = (a i).1 from zero_add _] at hz'
        exact hz'
      have pass : Readout.actual i φ e y = Readout.ideal i φ (y + e) := by
        simpa only [add_assoc, F2.vec_add_self, add_zero] using Readout.actual_eq i φ e (y + e)
      rw [Matrix.mulVec_mulVec, read_pass, pass, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec,
        Readout.off_support i φ he enc, Matrix.mulVec_zero, smul_zero]
    · have clean : Readout.actual i φ 0 y = Readout.ideal i φ y := by
        simpa only [add_zero] using Readout.actual_eq i φ 0 y
      rw [clean, Readout.off_support i φ hy inside]
  rw [← mass_tp (Readout.tp_actual i (show mass φ = 1 from Target.norm m .zero) 0)] at pos
  simp only [z, mass_zero, sum_const_zero, lt_self_iff_false] at pos

end Detected

/-!
## A single physical X fault after the feedback Pauli

This is a mark on the actual feedback occurrence of one coordinate.
It contributes no error to the preceding memory history. Only the
output frame knows about it.
-/

section LastPulse

open Memory.Extraction (MemoryDraw Stamp)
open SurfaceUniversal PatchRegister

variable {n m T : ℕ}

namespace LastPulse

def marks (q : SurfaceQubit m) (v : Patches m) (t : Pulse) : Stamp :=
  if t = .feedback then ((if v = .inl q then 1 else 0, 0), 0) else 0

theorem one (q : SurfaceQubit m) (v : Patches m) (t : Pulse) :
    marks q v t ≠ 0 ↔ v = .inl q ∧ t = .feedback := by
  cases t <;> simp [marks]

def last (q : SurfaceQubit m) := packet (marks q)

theorem arrive (q : SurfaceQubit m) : (last q).arrive = 0 := by
  apply Prod.ext <;> funext v <;>
    simp [last, Draw.arrive, Draw.total, packet, layer, carryNext, carryFirst, incoming,
      create, consume, marks]

theorem release (q : SurfaceQubit m) :
    (last q).release = packMask (Pi.single q 1, 0) 0 := by
  apply Prod.ext <;> funext v <;> cases v <;>
    simp [last, Draw.release, Draw.total, packet, layer, carryNext, carryFirst, residual,
      create, consume, marks, packMask, Pi.single_apply]

def error (i j : Fin n) (q : SurfaceQubit m) : Frame n m :=
  (0 : Frame n m).place i j (last q).release

theorem at_error (i j : Fin n) (q : SurfaceQubit m) : error i j q i = (Pi.single q 1, 0) := by
  rw [error, release, Frame.place, ite_eq_left rfl]
  apply Prod.ext <;> funext v <;> simp [side, packMask, Pi.single_apply]

theorem corner_seen (a : ℕ) :
    (readProblem (a + 1)).H *ᵥ Pi.single (.inl (0, 0)) 1 ≠ 0 := by
  intro h
  have k : hgpHZ (openRepCheck (a + 1)) (openRepCheck (a + 1)) (0, 0) ⬝ᵥ
      Pi.single (.inl (0, 0)) 1 = 0 := congrFun h (0, 0)
  rw [dotProduct_single, mul_one] at k
  simp [openRepCheck] at k

end LastPulse

end LastPulse

/-!
## A detected fault on every positive-weight output of a live idle

All noisy extraction pulses are clean. We fire only the feedback
location at one corner on the first patch. Every other patch and every
spectator remain arbitrary and may be entangled with it.
-/

section UnitError

open Memory.Extraction (MemoryDraw Stamp)
open SurfaceUniversal PatchRegister

variable {n m T : ℕ}

open Memory.Extraction.MemoryDraw
open Memory (Gate)

namespace LastPulse

theorem edges_clear {P Q : Type} (f : FrameDem.Fault P Q T → F2) : edges f 0 0 = f := by
  funext w
  rcases w with ⟨i, q⟩|i <;> simp [edges]

theorem quiet (q : SurfaceQubit m) :
    ¬ (account (0 : MemoryDraw m T) 0 (last q).arrive).Fails := by
  rw [arrive]
  have eq : account (0 : MemoryDraw m T) 0 0 = induced (0 : MemoryDraw m T) := by
    simp only [account, induced, Prod.fst_zero, Prod.snd_zero, edges_clear]
  rw [eq]
  exact clean_good _ _

theorem blank (i j : Fin n) : afterPair .idle i j (0 : Frame n m) = 0 := by
  have h : afterGate .idle i (0 : Frame n m) = 0 := by
    funext k
    by_cases hi : k = i <;> simp [afterGate, Frame.set, rotate, had, hi]
  rw [afterPair, h]
  apply Prod.ext <;> funext v <;> cases v <;> rfl

variable {i j : Fin n}

theorem outside (h : i ≠ j) (a T : ℕ) {ψ : SurfReg n (a + 1) → ℂ}
    (enc : ψ ∈ surfRegCode n (a + 1)) (r : MemTape (a + 1) T) :
    let q : SurfaceQubit (a + 1) := .inl (0, 0)
    let χ := gate .idle i j 0 (last q) r *ᵥ ψ
    0 < mass χ → χ ∉ surfRegCode n (a + 1) := by
  intro q χ
  have good := gate_resolves .idle h (0 : MemoryDraw (a + 1) T) (last q) 0
    (by rw [blank]; exact quiet _)
  have hin := stays good (Gate.idle.maps i enc) r
  let ξ := compareGate .idle i j 0 (last q) 0 r *ᵥ (Gate.idle.ideal i (a + 1) *ᵥ ψ)
  have eq : χ = (error i j q).op *ᵥ ξ := by
    unfold χ ξ error
    rw [compareGate, Matrix.mulVec_mulVec ψ _ (Gate.idle.ideal i _), Matrix.mul_assoc,
      Gate.isometry, Matrix.mul_one, ← reframe, Frame.op_zero, Matrix.one_mulVec]
  rw [eq]
  apply frame_outside _ i _ hin
  rw [at_error]
  exact corner_seen a

end LastPulse

end UnitError

/-!
## Logical readout after a physical feedback fault

This regression composes the actual live idle with destructive
measurement and replacement. The next continuation may depend on
the logical bit and the entire surviving register. Even a T replacement
is allowed if its independently delivered ket is correct.
-/

section RecoveryRead

open Memory.Extraction (MemoryDraw Stamp)
open SurfaceUniversal PatchRegister

variable {n m T : ℕ}

open Memory (Gate)

namespace LastPulse

theorem cleared (i j : Fin n) (q : SurfaceQubit m) : (error i j q).set i 0 = 0 := by
  funext k
  by_cases hi : k = i
  · simp [Frame.set, hi]
  rw [Frame.set, Function.update_of_ne hi, error, Frame.place, ite_eq_right hi, release]
  split
  · apply Prod.ext <;> funext v <;> rfl
  · rfl

variable {i j : Fin n}

theorem read_after (h : i ≠ j) (T : ℕ) (d : EndDraw m)
    (ok : ¬ (account (0 : MemoryDraw m T) 0 d.arrive).Fails)
    (good : ¬ Readout.Fails (observed 0 ((0 : Frame n m).place i j d.release i)))
    (empty : ((0 : Frame n m).place i j d.release).set i 0 = 0)
    (dst : Target) {out : PatchWord m → ℂ} (unit : mass out = 1)
    (supply : ∃ c : ℂ, out = c • Target.ket m dst)
    {V : Follow n m} (hv : Homogeneous V)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    ∑ r : MemTape m T, ∑ y, V (Readout.decoded y)
        (Readout.actual i out 0 y *ᵥ (gate .idle i j 0 d r *ᵥ ψ)) =
      ∑ z, V (Readout.rawBit z) (Readout.ideal i (Target.ket m dst) z *ᵥ ψ) := by
  let C : Follow n m := fun _ χ =>
    ∑ y, V (Readout.decoded y) (Readout.actual i out 0 y *ᵥ χ)
  let D : Follow n m := fun _ χ =>
    ∑ z, V (Readout.rawBit z) (Readout.ideal i (Target.ket m dst) z *ᵥ χ)
  have hd : Homogeneous D := by
    intro b c χ
    simp only [D, Matrix.mulVec_smul, hv _, Finset.mul_sum]
  have next : Agrees ((0 : Frame n m).place i j d.release) C D := by
    intro b χ hχ
    refine read_agrees _ i dst unit supply 0 good hv hv ?_ hχ
    intro u φ _
    rw [empty, Frame.op_zero, Matrix.one_mulVec]
  have run := gate_agrees 0 .idle h (0 : MemoryDraw m T) d
    (by rw [blank]; exact ok) hd next enc
  simpa only [Frame.op_zero, Matrix.one_mulVec, Gate.ideal, Gate.matrix,
    onPatch_one, Fintype.sum_unique, D, C] using run

theorem read (h : i ≠ j) (T : ℕ) (q : SurfaceQubit m) (hm : 2 ≤ m)
    (dst : Target) {out : PatchWord m → ℂ} (unit : mass out = 1)
    (supply : ∃ c : ℂ, out = c • Target.ket m dst)
    {V : Follow n m} (hv : Homogeneous V)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    ∑ r : MemTape m T, ∑ y, V (Readout.decoded y)
        (Readout.actual i out 0 y *ᵥ (gate .idle i j 0 (last q) r *ᵥ ψ)) =
      ∑ z, V (Readout.rawBit z) (Readout.ideal i (Target.ket m dst) z *ᵥ ψ) := by
  refine read_after h T (last q) (quiet _) ?_ (cleared i j q) dst unit supply hv enc
  change ¬ Readout.Fails (observed 0 (error i j q i))
  rw [at_error, observed, zero_add]
  apply read_small
  rw [hammingNorm_single q one_ne_zero]
  omega

end LastPulse

end RecoveryRead

/-!
## A local-stochastic corner experiment on the terminal ledger

The set of possible occurrences is fixed. For any positive physical
rate up to one there is a path on its full location type with that
rate and one possible X mark. The reservation outside this terminal
can have arbitrary cardinality.
-/

section CornerLaw

open Memory.Extraction (MemoryDraw Stamp)
open SurfaceUniversal PatchRegister

variable {n m T : ℕ}

namespace LastPulse

def path {A : Type} (l : A) (b : Bool) : Finset A := if b then {l} else ∅

theorem coin {A : Type} [Fintype A] [DecidableEq A] (l : A)
    {p : ℝ} (hp : 0 ≤ p) (high : p ≤ 1) :
    IsLocalStochastic (fiberWeight (path l) (bernoulliWeight p)) (fun _ => p) where
  nonneg s := sum_nonneg fun b _ => by cases b <;> simp [bernoulliWeight, hp, sub_nonneg.mpr high]
  sum_eq_one := by
    have k := sum_fiberWeight_filter (path l) (bernoulliWeight p) (fun _ => True)
    simpa [Fintype.sum_bool, bernoulliWeight] using k
  sum_superset_le s := by
    rw [sum_fiberWeight_filter, Finset.sum_filter, Fintype.sum_bool]
    by_cases hs : s ⊆ {l}
    · rcases subset_singleton_iff.mp hs with rfl | rfl <;>
        simp [path, bernoulliWeight]
    · have ne : s ≠ ∅ := fun he => hs (he ▸ empty_subset _)
      simpa [path, bernoulliWeight, ne, hs] using
        (show 0 ≤ p ^ s.card by positivity)

variable {X R : Type} [DecidableEq R] [DecidableEq X]

def wire (u : R) (q : SurfaceQubit m) : X ⊕ Endpoint R m :=
  .inr ((u, .inl q), .feedback)

def label (_ : Endpoint R m) : Stamp := ((1, 0), 0)

theorem fired (u : R) (q : SurfaceQubit m) :
    packets (path (wire (X := X) u q) true) label u = last q := by
  apply congrArg packet
  funext v t
  cases t <;> simp [stampAt, path, wire, marks, label]
  split <;> rfl

end LastPulse

end CornerLaw

/-!
## Destructive readout with the same Bernoulli draw

The noisy path is used to select the terminal marks. Average over the
entire private memory tape and over the physical draw, with no
postselection on decoded success or on code membership.
-/

section CornerRead

open Memory.Extraction (MemoryDraw Stamp)
open SurfaceUniversal PatchRegister

variable {n m T : ℕ}

namespace LastPulse

variable {X R : Type} [DecidableEq X] [DecidableEq R]

def trial (X : Type) [DecidableEq X] (u : R) (q : SurfaceQubit m) (b : Bool) :=
  packets (path (wire (X := X) u q) b) label u

theorem clear (u : R) (q : SurfaceQubit m) :
    (trial X u q false).arrive = 0 ∧ (trial X u q false).release = 0 := by
  have hp (v : Patches m) := packet_clear
    (stampAt (path (wire (X := X) u q) false) label u) v (by simp [stampAt, path])
  exact ⟨Prod.ext (funext fun v => (hp v).1) (funext fun v => (hp v).2.1),
    Prod.ext (funext fun v => (hp v).2.2.1) (funext fun v => (hp v).2.2.2)⟩

variable {i j : Fin n}

theorem each_read (X : Type) [DecidableEq X] (h : i ≠ j) (T : ℕ)
    (u : R) (q : SurfaceQubit m) (hm : 2 ≤ m) (b : Bool)
    (dst : Target) {out : PatchWord m → ℂ} (unit : mass out = 1)
    (supply : ∃ c : ℂ, out = c • Target.ket m dst)
    {V : Follow n m} (hv : Homogeneous V)
    {ψ : SurfReg n m → ℂ} (enc : ψ ∈ surfRegCode n m) :
    ∑ r : MemTape m T, ∑ y, V (Readout.decoded y)
        (Readout.actual i out 0 y *ᵥ (gate .idle i j 0 (trial X u q b) r *ᵥ ψ)) =
      ∑ z, V (Readout.rawBit z) (Readout.ideal i (Target.ket m dst) z *ᵥ ψ) := by
  cases b with
  | true =>
    rw [trial, fired]
    exact read h T q hm dst unit supply hv enc
  | false =>
    obtain ⟨ha, hr⟩ := clear (X := X) u q
    have e : (0 : Frame n m).place i j (trial X u q false).release = 0 := by
      rw [hr]
      funext k
      rw [Frame.place]
      split_ifs <;> rfl
    refine read_after h T _ ?_ ?_ ?_ dst unit supply hv enc
    · simpa only [ha, arrive] using quiet (T := T) q
    · rw [e, observed, Pi.zero_apply, zero_add]
      exact read_small _ (by simp)
    · rw [e]
      funext k
      by_cases hki : k = i <;> simp [Frame.set, hki]

end LastPulse

end CornerRead

end LatticeSurgery.Seam.Parallel.Bell
