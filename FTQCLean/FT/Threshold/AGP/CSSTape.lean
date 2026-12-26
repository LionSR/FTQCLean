/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CSSReading
import FTQCLean.FT.Threshold.AGP.CSSFrameFaults

/-!
# The tape of the CSS circuit of an AGP exRec

In the shared CSS circuit (`CSSTower.Circuit`) a preparation or a measurement in the basis that a
picture does not see draws a uniform bit of the tape, which flips its qubit in that picture. The
frame model of the AGP certificates (`AGP.OneBlock.Spec.final`) has the zero tape. This file
writes a tape bit as a fault: the location with its tape bit made a fault (`AGP.Op.tapeOp`) is a
preparation in the basis of the picture or a rest, whose fault flips the qubit. So the run of the
CSS circuit with a tape is the frame run plus the state of the tape alone
(`AGP.OneBlock.Spec.tapeState`), a frame run of the locations with their tape made faults. A
function of the state that is additive and vanishes on the state of every single tape bit
(`AGP.OneBlock.Spec.TapeInv`, checked in the kernel on blocks of locations) does not see the tape.

## Main statements

* `AGP.step_tapeOp`, `AGP.run_cssProg_tape`: a tape bit is a fault, and a CSS run with a tape is
  a frame run of the locations with their tape made faults.
* `AGP.OneBlock.Spec.testBit_tapeState`: the state of the tape alone is the CSS run with the tape
  and no faults.
* `AGP.OneBlock.Spec.testBit_final_xor_tapeState`: the bits read from the CSS runs with frame
  faults and a tape (`AGP.OneBlock.Spec.cssBitTape`) are those of the frame state plus the state
  of the tape alone.
* `AGP.OneBlock.Spec.eq_zero_tapeState`: an additive function that does not see single tape bits
  does not see the tape.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 10.1, Section 12.3, Definition 14.1.
-/

namespace AGP

open FrameCircuit

/-! ### The tape as faults -/

/-- A location whose outcome in the picture `p` is a uniform bit of the tape: a preparation or a
measurement in the basis that the picture does not see. -/
def Op.isTape : Pic → Op → Bool
  | .X, .prepP _ | .X, .measX _ | .Z, .prep0 _ | .Z, .measZ _ => true
  | .X, .prep0 _ | .X, .measZ _ | .Z, .prepP _ | .Z, .measX _ => false
  | _, .cnot _ _ | _, .restG _ | _, .restM _ => false

/-- The location `o` with its tape bit in the picture `p` made a flip of its qubit: a
preparation in the other basis becomes one in the basis of the picture, a measurement in the
other basis a rest. -/
def Op.tapeOp : Pic → Op → Op
  | .X, .prepP q => .prep0 q
  | .X, .measX q => .restG q
  | .Z, .prep0 q => .prepP q
  | .Z, .measZ q => .restG q
  | .X, .prep0 q => .prep0 q
  | .X, .measZ q => .measZ q
  | .Z, .prepP q => .prepP q
  | .Z, .measX q => .measX q
  | _, .cnot c t => .cnot c t
  | _, .restG q => .restG q
  | _, .restM q => .restM q

/-- Making the tape a fault keeps the qubits of a location. -/
theorem Op.qubits_tapeOp (p : Pic) (o : Op) : (o.tapeOp p).qubits = o.qubits := by
  cases p <;> cases o <;> rfl

/-- Making the tape a fault keeps a location a CSS location. -/
theorem Op.IsCSSOn.tapeOp {m : ℕ} {o : Op} (h : o.IsCSSOn m) (p : Pic) :
    (o.tapeOp p).IsCSSOn m := by
  unfold Op.IsCSSOn
  rw [Op.qubits_tapeOp]
  exact h

/-- The low bit of a boolean. -/
private theorem testBit_toNat_zero (b : Bool) : b.toNat.testBit 0 = b := by
  cases b <;> rfl

/-- **A tape bit is a fault**: in the picture `p`, a location with the tape bit `w` and the CSS
fault of the component `k` takes the step of `AGP.Op.tapeOp` with the zero tape and the CSS
fault of `w` (at a location whose outcome is a tape bit) or of `k` (elsewhere). -/
theorem step_tapeOp {m : ℕ} [NeZero m] {L : Type} [DecidableEq L] (o : Op) (p : Pic) (l : L)
    (k : ℕ) (w : Bool) (s : CSSTower.PSt (Fin m) L) :
    CSSTower.step (p.basis o.basis) l (o.toCSS m) (o.pf p k) w s =
      CSSTower.step (p.basis (o.tapeOp p).basis) l ((o.tapeOp p).toCSS m)
        ((o.tapeOp p).pf p (if o.isTape p then w.toNat else k)) 0 s := by
  cases p <;> cases o <;>
    simp only [Op.tapeOp, Op.isTape, Op.toCSS, Op.pf, Op.basis, Pic.basis, Bool.not_false,
      Bool.not_true, Bool.false_eq_true, ↓reduceIte, testBit_toNat_zero] <;>
    (try split) <;>
    simp [CSSTower.step]

/-- **The CSS run with a tape is a frame run**: the locations `os` numbered from `l`, in the
picture `p` with the CSS faults of the components `φ` and the tape `ω`, act on the qubits as the
steps of the locations `AGP.Op.tapeOp p` with the components `ψ`: the tape bit at a location whose
outcome is a tape bit, `φ` elsewhere. -/
theorem run_cssProg_tape {m : ℕ} [NeZero m] {L : Type} [DecidableEq L] (lbl : ℕ → L) (p : Pic)
    (φ ψ : ℕ → ℕ) {β : L → Bool} {F : L → CSSTower.PF} {ω : L → Bool} (l : ℕ) (os : List Op)
    (h : ∀ i (hi : i < os.length), os[i].IsCSSOn m ∧ β (lbl (l + i)) = p.basis os[i].basis ∧
      F (lbl (l + i)) = os[i].pf p (φ (l + i)) ∧
      ψ (l + i) = if os[i].isTape p then (ω (lbl (l + i))).toNat else φ (l + i))
    {s : CSSTower.PSt (Fin m) L} {x : ℕ} (hs : ∀ q : Fin m, s.v q = x.testBit q) (q : Fin m) :
    (CSSTower.run β (cssProg m lbl l os) F ω s).v q =
      (run ψ (stepsFrom p l (os.map (Op.tapeOp p))) x).testBit q := by
  induction os generalizing l s x with
  | nil => exact hs q
  | cons o os ih =>
    obtain ⟨hok, hβ, hF, hψ⟩ := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hok hβ hF hψ
    rw [cssProg, CSSTower.run_cons, List.map_cons, stepsFrom, run_append, hβ, hF, step_tapeOp,
      ← hψ]
    refine ih (l + 1) (fun i hi => ?_) (step_toCSS (hok.tapeOp p) p (lbl l) l ψ hs)
    have := h (i + 1) (by simpa using hi)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- An additive function of the state vanishes on the final state of steps from `0` with fault
components `0` or `1` below `n`, when it vanishes on the final state of each single component
`1` that occurs. -/
theorem eq_zero_of_run_single {g : ℕ → ℕ} (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b)
    (ss : List Step) {φ : ℕ → ℕ} (n : ℕ)
    (hφ : ∀ i, φ i ≠ 0 → i < n ∧ φ i = 1 ∧ g (run (fun j => if j = i then 1 else 0) ss 0) = 0) :
    g (run φ ss 0) = 0 := by
  have g0 : g 0 = 0 := by simpa using hg 0 0
  suffices h : ∀ k, g (run (fun j => if j < k then φ j else 0) ss 0) = 0 by
    have e : φ = fun j => if j < n then φ j else 0 := funext fun j => by
      split_ifs with hj
      · rfl
      · by_contra h0
        exact hj (hφ j h0).1
    rw [e]
    exact h n
  intro k
  induction k with
  | zero => simpa [run_zero_zero] using g0
  | succ k ih =>
    have hsplit : (fun j => if j < k + 1 then φ j else 0) =
        fun j => (if j < k then φ j else 0) ^^^ (if j = k then φ k else 0) := funext fun j => by
      by_cases h1 : j < k
      · rw [ite_eq_left (by omega), ite_eq_left h1, ite_eq_right (by omega), Nat.xor_zero]
      · by_cases h2 : j = k
        · subst h2
          rw [ite_eq_left (by omega), ite_eq_right h1, ite_eq_left rfl, Nat.zero_xor]
        · rw [ite_eq_right (by omega), ite_eq_right h1, ite_eq_right h2, Nat.xor_zero]
    have hx := run_xor (fun j => if j < k then φ j else 0) (fun j => if j = k then φ k else 0) ss
      0 0
    rw [Nat.zero_xor] at hx
    rw [hsplit, hx, hg, ih, Nat.zero_xor]
    by_cases hk : φ k = 0
    · simpa [hk, run_zero_zero] using g0
    · obtain ⟨-, h1, h2⟩ := hφ k hk
      simpa [h1] using h2

namespace OneBlock

namespace Spec

variable (D : Spec)

/-! ### The tape of an exRec -/

/-- The frame circuit of the exRec in the picture `p` with its tape bits made faults
(`AGP.Op.tapeOp`). -/
def tapeSteps (p : Pic) : List Step :=
  stepsFrom p 0 (D.pre.map (Op.tapeOp p)) ++ snap D.Q D.w ++
    stepsFrom p D.pre.length (D.post.map (Op.tapeOp p))

/-- The fault components of the tape `ω` in the picture `p`: its bit at a location whose outcome
is a tape bit, `0` elsewhere. -/
def tapeFrame [NeZero D.n] (p : Pic) (ω : Fin D.n → Bool) (i : ℕ) : ℕ :=
  if (D.opAt i).isTape p && decide (i < D.n) then (ω (Fin.ofNat D.n i)).toNat else 0

/-- **The state of the tape alone** in the picture `p`: the final state of the frame circuit
with the tape bits made faults, from the zero state. -/
def tapeState [NeZero D.n] (p : Pic) (ω : Fin D.n → Bool) : ℕ :=
  run (D.tapeFrame p ω) (D.tapeSteps p) 0

/-- The state of the single tape bit at the location `i` alone in the picture `p`. -/
def tapeSingle (p : Pic) (i : ℕ) : ℕ :=
  run (fun j => if j = i then 1 else 0) (D.tapeSteps p) 0

/-- The check of a function `g` of the state on the tape bits at the locations
`a, …, a + k - 1`. -/
def tapeCheckOn (p : Pic) (g : ℕ → ℕ) (a k : ℕ) : Bool :=
  (List.range' a k).all fun i => !(D.opAt i).isTape p || g (D.tapeSingle p i) == 0

/-- **The tape is invisible to `g`** in the picture `p`: `g` vanishes on the state of every
single tape bit. -/
def TapeInv (p : Pic) (g : ℕ → ℕ) : Prop :=
  ∀ i < D.n, (D.opAt i).isTape p = true → g (D.tapeSingle p i) = 0
variable {D}

/-- The locations before the input boundary, with a tape. -/
theorem run_pre_tape [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (p : Pic) (ω : Fin D.n → Bool)
    {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ} (hs : ∀ q : Fin D.Q, s.v q = u.testBit q)
    (q : Fin D.Q) :
    (CSSTower.run (fun i : Fin D.n => p.basis (D.opAt i).basis)
      (cssProg D.Q (Fin.ofNat D.n) 0 D.pre) 0 ω s).v q =
      (run (D.tapeFrame p ω) (stepsFrom p 0 (D.pre.map (Op.tapeOp p))) u).testBit q := by
  refine run_cssProg_tape _ p (fun _ => 0) _ 0 D.pre (fun i hi => ?_) hs q
  have hn : i < D.n := by simp [Spec.n]; omega
  refine ⟨hD _ (List.mem_append_left _ (List.getElem_mem hi)), ?_, ?_, ?_⟩ <;>
    simp [Nat.mod_eq_of_lt hn, opAt_pre hi, tapeFrame, Op.pf_zero, hn]

/-- The locations after the input boundary, with a tape. -/
theorem run_post_tape [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (p : Pic) (ω : Fin D.n → Bool)
    {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {x : ℕ} (hs : ∀ q : Fin D.Q, s.v q = x.testBit q)
    (q : Fin D.Q) :
    (CSSTower.run (fun i : Fin D.n => p.basis (D.opAt i).basis)
      (cssProg D.Q (Fin.ofNat D.n) D.pre.length D.post) 0 ω s).v q =
      (run (D.tapeFrame p ω) (stepsFrom p D.pre.length (D.post.map (Op.tapeOp p))) x).testBit
        q := by
  refine run_cssProg_tape _ p (fun _ => 0) _ _ D.post (fun i hi => ?_) hs q
  have hn : D.pre.length + i < D.n := by simp [Spec.n]; omega
  refine ⟨hD _ (List.mem_append_right _ (List.getElem_mem hi)), ?_, ?_, ?_⟩ <;>
    simp [Nat.mod_eq_of_lt hn, opAt_post hi, tapeFrame, Op.pf_zero, hn]

/-- The qubits of the locations with their tape made faults are those of the exRec. -/
private theorem not_mem_qubits_map (hD : D.IsCSS) (p : Pic) {os : List Op}
    (hos : ∀ o ∈ os, o ∈ D.pre ++ D.post) {b : ℕ} (hb : D.Q ≤ b) :
    ∀ o ∈ os.map (Op.tapeOp p), b ∉ o.qubits := by
  intro o ho hmem
  obtain ⟨o', ho', rfl⟩ := List.mem_map.mp ho
  rw [Op.qubits_tapeOp] at hmem
  exact absurd ((hD o' (hos o' ho')).1 _ hmem) (by omega)

/-- **The qubits of the state of the tape alone** are those of the CSS run with the tape and no
faults. -/
theorem testBit_tapeState [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q) (p : Pic)
    (ω : Fin D.n → Bool) (q : Fin D.Q) :
    (D.tapeState p ω).testBit q =
      (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog 0 ω 0).v q := by
  change _ = (CSSTower.run (fun i : Fin D.n => p.basis (D.opAt i).basis)
    (cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post)) 0 ω 0).v q
  rw [tapeState, tapeSteps, run_append, run_append, ← Nat.zero_add D.pre.length, cssProg_append,
    CSSTower.run_append, Nat.zero_add]
  refine (run_post_tape hD p ω (fun q' => ?_) q).symm
  have hQ : ¬ D.Q ≤ (q' : ℕ) := by omega
  rw [testBit_run_snap _ hw,
    run_pre_tape hD p ω (u := 0) (fun q => by rw [Nat.zero_testBit]; rfl) q']
  simp [hQ]

/-- The input bits of the state of the tape alone are the data qubits of the CSS run with the
tape of the locations before the input boundary. -/
theorem testBit_tapeState_snap [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (p : Pic) (ω : Fin D.n → Bool) (q : Fin D.Q) (hq : (q : ℕ) < D.w) :
    (D.tapeState p ω).testBit (D.Q + q) =
      (CSSTower.run (fun i => p.basis (D.circuit.basis i)) (cssProg D.Q (Fin.ofNat D.n) 0 D.pre)
        0 ω 0).v q := by
  change _ = (CSSTower.run (fun i : Fin D.n => p.basis (D.opAt i).basis)
    (cssProg D.Q (Fin.ofNat D.n) 0 D.pre) 0 ω 0).v q
  rw [tapeState, tapeSteps, run_append, run_append,
    testBit_run_stepsFrom_of_notMem _ _ _ _ _
      (not_mem_qubits_map hD p (fun o ho => List.mem_append_right _ ho) (by omega)),
    testBit_run_snap _ hw,
    run_pre_tape hD p ω (u := 0) (fun q => by rw [Nat.zero_testBit]; rfl) q,
    testBit_run_stepsFrom_of_notMem _ _ _ _ _
      (not_mem_qubits_map hD p (fun o ho => List.mem_append_left _ ho) (by omega)),
    Nat.zero_testBit]
  simp [hq]

/-- The bits of the state of the tape alone above the input bits vanish. -/
theorem testBit_tapeState_of_le [NeZero D.n] (hD : D.IsCSS) (hw : D.w ≤ D.Q) (p : Pic)
    (ω : Fin D.n → Bool) {b : ℕ} (hb : D.Q + D.w ≤ b) : (D.tapeState p ω).testBit b = false := by
  rw [tapeState, tapeSteps, run_append, run_append,
    testBit_run_stepsFrom_of_notMem _ _ _ _ _
      (not_mem_qubits_map hD p (fun o ho => List.mem_append_right _ ho) (by omega)),
    testBit_run_snap _ hw,
    testBit_run_stepsFrom_of_notMem _ _ _ _ _
      (not_mem_qubits_map hD p (fun o ho => List.mem_append_left _ ho) (by omega)),
    Nat.zero_testBit, Bool.false_xor, decide_eq_false (by omega), Bool.false_and]

variable (D) in
/-- **The bit `b` of the frame state read from the CSS runs with the tape `ω`**: as
`AGP.OneBlock.Spec.cssBit`, for the runs with the tape `ω`. -/
def cssBitTape [NeZero D.n] [NeZero D.Q] (p : Pic) (φ : ℕ → ℕ) (ω : Fin D.n → Bool)
    (s : CSSTower.PSt (Fin D.Q) (Fin D.n)) (b : ℕ) : Bool :=
  if h : b < D.Q then
    (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog (D.pfault p φ) ω s).v
      ⟨b, h⟩
  else if h' : b - D.Q < D.w ∧ b - D.Q < D.Q then
    (CSSTower.run (fun i => p.basis (D.circuit.basis i)) (cssProg D.Q (Fin.ofNat D.n) 0 D.pre)
      (D.pfault p φ) ω s).v ⟨b - D.Q, h'.2⟩
  else false

/-- With the zero tape, the bits read from the CSS runs are those of
`AGP.OneBlock.Spec.cssBit`. -/
theorem cssBitTape_zero [NeZero D.n] [NeZero D.Q] (p : Pic) (φ : ℕ → ℕ)
    (s : CSSTower.PSt (Fin D.Q) (Fin D.n)) : D.cssBitTape p φ 0 s = D.cssBit p φ s :=
  rfl

/-- **The CSS run with a tape is the frame run plus the tape alone**: the bits read from the CSS
runs with the frame faults of `φ` and the tape `ω` are those of the frame state plus the state of
the tape alone. -/
theorem testBit_final_xor_tapeState [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q)
    (p : Pic) (φ : ℕ → ℕ) (ω : Fin D.n → Bool) {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ}
    (hs : ∀ q : Fin D.Q, s.v q = u.testBit q) (hu : u < 2 ^ D.Q) (b : ℕ) :
    (D.final p φ u ^^^ D.tapeState p ω).testBit b = D.cssBitTape p φ ω s b := by
  set β := fun i : Fin D.n => p.basis (D.opAt i).basis
  have hadd : ∀ P : List (Fin D.n × CSSTower.Op (Fin D.Q)),
      CSSTower.run β P (D.pfault p φ) ω s =
        CSSTower.run β P (D.pfault p φ) 0 s + CSSTower.run β P 0 ω 0 := fun P => by
    have h := CSSTower.run_add β P (D.pfault p φ) 0 0 ω s 0
    rwa [add_zero, zero_add, show s + 0 = s by ext <;> simp] at h
  rw [Nat.testBit_xor, testBit_final_eq_cssBit hD hw p φ hs hu b]
  unfold cssBit cssBitTape
  split_ifs with h h'
  · rw [testBit_tapeState hD hw p ω ⟨b, h⟩]
    change ((CSSTower.run β (cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post)) (D.pfault p φ) 0 s).v
        ⟨b, h⟩ ^^ (CSSTower.run β (cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post)) 0 ω 0).v
          ⟨b, h⟩) =
      (CSSTower.run β (cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post)) (D.pfault p φ) ω s).v
        ⟨b, h⟩
    rw [hadd, CSSTower.PSt.add_v, Pi.add_apply, Bool.add_eq_xor]
  · have hb : D.Q + (b - D.Q) = b := Nat.add_sub_cancel' (Nat.le_of_not_lt h)
    have ht := testBit_tapeState_snap hD hw p ω ⟨b - D.Q, h'.2⟩ h'.1
    simp only [hb] at ht
    rw [ht]
    change ((CSSTower.run β (cssProg D.Q (Fin.ofNat D.n) 0 D.pre) (D.pfault p φ) 0 s).v
        ⟨b - D.Q, h'.2⟩ ^^ (CSSTower.run β (cssProg D.Q (Fin.ofNat D.n) 0 D.pre) 0 ω 0).v
          ⟨b - D.Q, h'.2⟩) =
      (CSSTower.run β (cssProg D.Q (Fin.ofNat D.n) 0 D.pre) (D.pfault p φ) ω s).v ⟨b - D.Q, h'.2⟩
    rw [hadd, CSSTower.PSt.add_v, Pi.add_apply, Bool.add_eq_xor]
  · rw [testBit_tapeState_of_le hD hw p ω (by omega), Bool.false_xor]

/-! ### The features of the tape vanish -/

/-- The checks of `g` on consecutive blocks of `c` locations, covering the exRec, show that the
tape is invisible to `g`. -/
theorem tapeInv_of_chunks {p : Pic} {g : ℕ → ℕ} (c m : ℕ) (hm : D.n ≤ c * m)
    (h : ∀ a < m, D.tapeCheckOn p g (c * a) c = true) : D.TapeInv p g := by
  intro i hi ht
  have hc : 0 < c := Nat.pos_of_ne_zero fun h0 => by simp [h0] at hm; omega
  have h1 := Nat.div_add_mod i c
  have h2 := Nat.mod_lt i hc
  have := List.all_eq_true.mp (h (i / c) (Nat.div_lt_of_lt_mul (by omega))) i
    (List.mem_range'_1.mpr ⟨by omega, by omega⟩)
  simpa [ht] using this

/-- A statement for every `a < k * r` from `r` blocks of `k` consecutive numbers. -/
theorem forall_lt_mul_of_blocks {P : ℕ → Prop} {k r : ℕ} (h : ∀ j < r, ∀ a < k, P (k * j + a)) :
    ∀ a < k * r, P a := by
  intro a ha
  have hk : 0 < k := Nat.pos_of_ne_zero fun h0 => by simp [h0] at ha
  have := h (a / k) (Nat.div_lt_of_lt_mul ha) (a % k) (Nat.mod_lt a hk)
  rwa [Nat.div_add_mod] at this

/-- **The tape alone is invisible to `g`** when every single tape bit is. -/
theorem eq_zero_tapeState [NeZero D.n] {p : Pic} {g : ℕ → ℕ}
    (hg : ∀ a b, g (a ^^^ b) = g a ^^^ g b) (h : D.TapeInv p g) (ω : Fin D.n → Bool) :
    g (D.tapeState p ω) = 0 :=
  eq_zero_of_run_single hg _ D.n fun i hi => by
    unfold tapeFrame at hi ⊢
    split_ifs at hi ⊢ with hc
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨hc.2, ?_, ?_⟩
      · revert hi
        cases ω (Fin.ofNat D.n i) <;> simp
      · exact h i hc.2 hc.1
    · exact absurd rfl hi

end Spec

end OneBlock

end AGP
