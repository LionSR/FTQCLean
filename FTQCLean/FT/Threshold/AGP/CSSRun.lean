/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.CNOTSwitch
import FTQCLean.FT.Threshold.AGP.SwitchExRecs
import FTQCLean.FT.Tower.PauliCircuit

/-!
# The frame circuits of the AGP exRecs are runs of CSS circuits

The malignant pairs of the exRecs of the AGP simulation are counted in the Pauli-frame model of
`FTQCLean.FT.Threshold.AGP.CNOTExRec`: a list of steps on a bit vector, one list per picture
(`AGP.OneBlock.Spec.steps`). This file shows that these steps compute the run of the shared CSS
circuit class of `FTQCLean.FT.Tower.PauliCircuit` (`CSSTower.Circuit`, `CSSTower.run`) on the
same locations, so that the certificates count faults of that circuit model.

## The translation

A location of AGP (`AGP.Op`) on the qubits `0, …, Q - 1` is a location of `CSSTower.Op (Fin Q)`
with a basis bit (`AGP.Op.toCSS`, `AGP.Op.basis`):

| AGP | CSS location | basis |
|---|---|---|
| `prep0 q`, `prepP q` | `prep q` | `false`, `true` |
| `cnot c t` | `cnot c t` | `false` |
| `measZ q`, `measX q` | `meas q` | `false`, `true` |
| `restG q`, `restM q` | `wait q` | `false` |

The CSS circuit of an exRec (`AGP.OneBlock.Spec.circuit`) has the locations `pre ++ post` with the
labels `0, …, n - 1`; its record is its outcome. A fault component `f` of AGP at a location, whose
bit `j` flips the `j`-th qubit that the frame model lets the fault act on, is the CSS fault
`AGP.Op.pf p o f` of that picture: the flips of the qubits, and, at a measurement read in the
picture, the flip of the outcome equal to the flip of the measured qubit (`AGP.OneBlock.Spec.fault`
for both pictures). The input of the rectangle (the bits `Q, …, Q + w - 1`) is the state of the
data qubits after the locations `pre`.

## Main statements

* `AGP.OneBlock.Spec.testBit_final`: the bits `0, …, 125` of the final state of the frame circuit
  in the picture `p` are the qubits of the CSS run in that picture, with zero tape, from the input
  error.
* `AGP.OneBlock.Spec.testBit_final_snap`: the bits `Q, …, Q + w - 1` are the data qubits of the
  CSS run of the locations before the input boundary.
* `AGP.OneBlock.Spec.xRun_circuit`, `AGP.OneBlock.Spec.zRun_circuit`: the same for the `X` and `Z`
  pictures of a run of the circuit (`CSSTower.Circuit.xRun`, `CSSTower.Circuit.zRun`).
* `AGP.OneBlock.isCSS_cnotSSpec` and its companions: the exRecs of the simulation satisfy the
  hypothesis (their qubits are below `Q = 126` and every `CNOT` acts on two distinct qubits).

The frame model uses the zero tape: by the frame lemma `CSSTower.run_add` a faulty run is the
ideal run plus the run of its faults alone. The frame model lets no fault flip the bit that a
preparation or measurement randomizes (the uniform tape absorbs such a flip), and it takes the
flip of a measured qubit equal to the flip of its outcome; that these restrictions lose no
malignant set is proved in `FTQCLean.FT.Threshold.AGP.CSSFrameFaults`.

Source: P. Aliferis, D. Gottesman and J. Preskill, arXiv:quant-ph/0504218, §§8.1–8.3;
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 10.1, Section 12.3, Definition 14.1.
-/

namespace FrameCircuit

/-- The steps of a concatenation run one after the other. -/
theorem run_append (φ : ℕ → ℕ) (ss ts : List Step) (x : ℕ) :
    run φ (ss ++ ts) x = run φ ts (run φ ss x) := by
  induction ss generalizing x with
  | nil => rfl
  | cons st ss ih => exact ih _

end FrameCircuit

namespace AGP

open FrameCircuit

/-! ### Locations as CSS locations -/

/-- The qubits of a location. -/
def Op.qubits : Op → List ℕ
  | prep0 q | prepP q | measZ q | measX q | restG q | restM q => [q]
  | cnot c t => [c, t]

/-- A location is a location of a CSS circuit on the qubits `0, …, m - 1`: its qubits are below
`m` and pairwise distinct (a `CNOT` acts on two distinct qubits). -/
def Op.IsCSSOn (m : ℕ) (o : Op) : Prop :=
  (∀ q ∈ o.qubits, q < m) ∧ o.qubits.Nodup

instance (m : ℕ) : DecidablePred (Op.IsCSSOn m) := fun _ =>
  inferInstanceAs (Decidable (_ ∧ _))

/-- The basis bit of a location (`CSSTower.Circuit.basis`): `|+⟩` and `X` measurement. -/
def Op.basis : Op → Bool
  | prepP _ | measX _ => true
  | _ => false

/-- The basis bit in the picture `p`: the Z picture is the X picture with the opposite basis. -/
def Pic.basis : Pic → Bool → Bool
  | .X, b => b
  | .Z, b => !b

/-- **A location as a CSS location** on the qubits `Fin m` (faithful for `AGP.Op.IsCSSOn m`). -/
def Op.toCSS (m : ℕ) [NeZero m] : Op → CSSTower.Op (Fin m)
  | prep0 q | prepP q => .prep (Fin.ofNat m q)
  | cnot c t =>
    if h : Fin.ofNat m c = Fin.ofNat m t then .wait (Fin.ofNat m c) else .cnot _ _ h
  | measZ q | measX q => .meas (Fin.ofNat m q)
  | restG q | restM q => .wait (Fin.ofNat m q)

/-- **The CSS fault** in the picture `p` of the fault component `f` at the location `o`: bit `j`
of `f` flips the `j`-th qubit that the frame model lets the fault act on in that picture, and a
measurement read in that picture has its outcome flipped with its qubit. -/
def Op.pf : Pic → Op → ℕ → CSSTower.PF
  | .X, .prep0 _, f | .Z, .prepP _, f | _, .restG _, f | _, .restM _, f =>
    ((f.testBit 0, false), false)
  | _, .cnot _ _, f => ((f.testBit 0, f.testBit 1), false)
  | .X, .measZ _, f | .Z, .measX _, f => ((f.testBit 0, false), f.testBit 0)
  | .X, .prepP _, _ | .X, .measX _, _ | .Z, .prep0 _, _ | .Z, .measZ _, _ => 0

/-! ### One location -/

/-- A linear step flips bit `t` by bit `i`. -/
theorem testBit_apply_lin (φ : ℕ → ℕ) (i t x b : ℕ) :
    ((Step.lin i t).apply φ x).testBit b = (x.testBit b ^^ (x.testBit i && decide (t = b))) := by
  simp only [Step.apply, Nat.testBit_xor]
  split_ifs with h <;> simp [h, Nat.testBit_two_pow]

/-- A fault point flips the bits of the combination of its qubits. -/
theorem testBit_apply_fault (φ : ℕ → ℕ) (l : ℕ) (qs : List ℕ) (x b : ℕ) :
    ((Step.fault l qs).apply φ x).testBit b =
      (x.testBit b ^^ (combine (qs.map (2 ^ ·)) (φ l)).testBit b) := by
  simp only [Step.apply, Nat.testBit_xor]

/-- A fault point on one qubit flips it by bit `0` of the component. -/
theorem testBit_combine_one (a f b : ℕ) :
    (combine [2 ^ a] f).testBit b = (f.testBit 0 && decide (a = b)) := by
  simp only [combine_cons, combine_nil, Nat.xor_zero]
  split_ifs with h <;> simp [h, Nat.testBit_two_pow]

/-- A fault point on two qubits flips them by bits `0` and `1` of the component. -/
theorem testBit_combine_two (a c f b : ℕ) :
    (combine [2 ^ a, 2 ^ c] f).testBit b =
      ((f.testBit 0 && decide (a = b)) ^^ (f.testBit 1 && decide (c = b))) := by
  simp only [combine_cons, combine_nil, Nat.xor_zero, Nat.testBit_xor, Nat.testBit_shiftRight]
  split_ifs with h1 h2 h2 <;> simp_all [Nat.testBit_two_pow]

/-- An update at a qubit below `m`, read at the qubit `q`. -/
theorem update_ofNat {m : ℕ} [NeZero m] {α : Type} {a : ℕ} (ha : a < m) (g : Fin m → α)
    (v : α) (q : Fin m) :
    Function.update g (Fin.ofNat m a) v q = if a = (q : ℕ) then v else g q := by
  rw [Function.update_apply]
  congr 1
  simp only [Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt ha, eq_comm]

/-- **One location**: the steps of a location in the picture `p` act on the bits `0, …, m - 1`
as the CSS location in that picture, with its CSS fault and the zero tape. -/
theorem step_toCSS {m : ℕ} [NeZero m] {L : Type} [DecidableEq L] {o : Op} (ho : o.IsCSSOn m)
    (p : Pic) (l : L) (k : ℕ) (φ : ℕ → ℕ) {s : CSSTower.PSt (Fin m) L} {x : ℕ}
    (hs : ∀ q : Fin m, s.v q = x.testBit q) (q : Fin m) :
    (CSSTower.step (p.basis o.basis) l (o.toCSS m) (o.pf p (φ k)) 0 s).v q =
      (run φ (o.steps k p) x).testBit q := by
  obtain ⟨hlt, hnd⟩ := ho
  have hv : ∀ a < m, s.v (Fin.ofNat m a) = x.testBit a := fun a ha => by
    rw [hs, Fin.val_ofNat, Nat.mod_eq_of_lt ha]
  cases o <;> cases p <;>
    simp only [Op.qubits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq, List.nodup_cons, List.nodup_nil, and_true] at hlt hnd <;>
    simp only [CSSTower.step, Op.toCSS, Op.pf, Pic.basis, Op.basis, Op.steps, run_cons, run_nil,
      testBit_apply_lin, testBit_apply_fault, List.map_cons, List.map_nil, testBit_combine_one,
      testBit_combine_two, Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
      update_ofNat, hlt, hv, hs, Bool.add_eq_xor, Fin.ext_iff, Fin.val_ofNat, Nat.mod_eq_of_lt,
      hnd, dite_false, combine_nil, Nat.zero_testBit, Prod.fst_zero,
      show (0 : Bool) = false from rfl] <;>
    split_ifs <;> simp_all

/-- A bit that is not a qubit of a location is not changed by its steps. -/
theorem testBit_run_steps_of_notMem (φ : ℕ → ℕ) (o : Op) (k : ℕ) (p : Pic) (x : ℕ) {b : ℕ}
    (hb : b ∉ o.qubits) : (run φ (o.steps k p) x).testBit b = x.testBit b := by
  have hb' : ∀ q ∈ o.qubits, (q = b) = False := fun q hq => eq_false fun h => hb (h ▸ hq)
  cases o <;> cases p <;>
    simp only [Op.qubits, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hb' <;>
    simp [Op.steps, testBit_apply_lin, testBit_apply_fault, testBit_combine_one,
      testBit_combine_two, hb']

/-! ### Programs -/

/-- The steps of a concatenation of locations. -/
theorem stepsFrom_append (p : Pic) (l : ℕ) (os os' : List Op) :
    stepsFrom p l (os ++ os') = stepsFrom p l os ++ stepsFrom p (l + os.length) os' := by
  induction os generalizing l with
  | nil => rfl
  | cons o os ih =>
    simp only [List.cons_append, stepsFrom, ih, List.append_assoc, List.length_cons]
    rw [Nat.add_right_comm, Nat.add_assoc]

/-- The CSS program of the locations `os` numbered from `l`, with the label `lbl i` for the
location numbered `i`. -/
def cssProg (m : ℕ) [NeZero m] {L : Type} (lbl : ℕ → L) :
    ℕ → List Op → List (L × CSSTower.Op (Fin m))
  | _, [] => []
  | l, o :: os => (lbl l, o.toCSS m) :: cssProg m lbl (l + 1) os

/-- The CSS program of a concatenation of locations. -/
theorem cssProg_append (m : ℕ) [NeZero m] {L : Type} (lbl : ℕ → L) (l : ℕ)
    (os os' : List Op) :
    cssProg m lbl l (os ++ os') = cssProg m lbl l os ++ cssProg m lbl (l + os.length) os' := by
  induction os generalizing l with
  | nil => rfl
  | cons o os ih =>
    simp only [List.cons_append, cssProg, ih, List.length_cons]
    rw [Nat.add_right_comm, Nat.add_assoc]

/-- The labels of a CSS program. -/
theorem map_fst_cssProg (m : ℕ) [NeZero m] {L : Type} (lbl : ℕ → L) (l : ℕ) (os : List Op) :
    (cssProg m lbl l os).map Prod.fst = (List.range' l os.length).map lbl := by
  induction os generalizing l with
  | nil => rfl
  | cons o os ih => simp [cssProg, ih, List.range'_succ]

/-- **The frame circuit is the CSS run**: the steps of the locations `os` numbered from `l`, in
the picture `p` with the fault components `φ`, act on the bits `0, …, m - 1` as the CSS run of
their program in that picture, with their CSS faults and the zero tape. -/
theorem run_cssProg {m : ℕ} [NeZero m] {L : Type} [DecidableEq L] (lbl : ℕ → L) (p : Pic)
    (φ : ℕ → ℕ) {β : L → Bool} {F : L → CSSTower.PF} (l : ℕ) (os : List Op)
    (h : ∀ i (hi : i < os.length), os[i].IsCSSOn m ∧ β (lbl (l + i)) = p.basis os[i].basis ∧
      F (lbl (l + i)) = os[i].pf p (φ (l + i)))
    {s : CSSTower.PSt (Fin m) L} {x : ℕ} (hs : ∀ q : Fin m, s.v q = x.testBit q) (q : Fin m) :
    (CSSTower.run β (cssProg m lbl l os) F 0 s).v q =
      (run φ (stepsFrom p l os) x).testBit q := by
  induction os generalizing l s x with
  | nil => exact hs q
  | cons o os ih =>
    obtain ⟨hok, hβ, hF⟩ := h 0 (by simp)
    simp only [List.getElem_cons_zero, Nat.add_zero] at hok hβ hF
    rw [cssProg, CSSTower.run_cons, stepsFrom, run_append, Pi.zero_apply, hβ, hF]
    refine ih (l + 1) (fun i hi => ?_) (step_toCSS hok p (lbl l) l φ hs)
    have := h (i + 1) (by simpa using hi)
    simpa [Nat.add_assoc, Nat.add_comm 1 i] using this

/-- The steps of locations change no bit that is not one of their qubits. -/
theorem testBit_run_stepsFrom_of_notMem (φ : ℕ → ℕ) (p : Pic) (l : ℕ) (os : List Op) (x : ℕ)
    {b : ℕ} (hb : ∀ o ∈ os, b ∉ o.qubits) :
    (run φ (stepsFrom p l os) x).testBit b = x.testBit b := by
  induction os generalizing l x with
  | nil => rfl
  | cons o os ih =>
    rw [stepsFrom, run_append, ih _ _ (fun o' ho' => hb o' (List.mem_cons_of_mem _ ho')),
      testBit_run_steps_of_notMem _ _ _ _ _ (hb o List.mem_cons_self)]

/-- The copy of the bits `0, …, w - 1` into the bits `c, …, c + w - 1` adds bit `b - c` to each
bit `c ≤ b < c + w`. -/
theorem testBit_run_copy (φ : ℕ → ℕ) {c w : ℕ} (hw : w ≤ c) (x b : ℕ) :
    (run φ ((List.range w).map fun q => Step.lin q (c + q)) x).testBit b =
      (x.testBit b ^^ (decide (c ≤ b ∧ b < c + w) && x.testBit (b - c))) := by
  induction w generalizing b with
  | zero =>
    simp only [List.range_zero, List.map_nil, run_nil]
    rw [decide_eq_false (by omega), Bool.false_and, Bool.xor_false]
  | succ w ih =>
    rw [List.range_succ, List.map_append, run_append, List.map_singleton, run_cons, run_nil,
      testBit_apply_lin, ih (by omega), ih (by omega), decide_eq_false (p := c ≤ w ∧ w < c + w)
        (by omega), Bool.false_and, Bool.xor_false]
    by_cases h1 : b = c + w
    · subst h1
      rw [decide_eq_true rfl, decide_eq_false (by omega), decide_eq_true (by omega),
        Nat.add_sub_cancel_left]
      simp
    · rw [decide_eq_false (Ne.symm h1)]
      by_cases h2 : c ≤ b ∧ b < c + w
      · rw [decide_eq_true h2, decide_eq_true (by omega)]
        simp
      · rw [decide_eq_false h2, decide_eq_false (by omega)]
        simp

/-- The copy of the data bits into the input bits adds bit `b - Q` to each bit
`Q ≤ b < Q + w`. -/
theorem testBit_run_snap (φ : ℕ → ℕ) {Q w : ℕ} (hw : w ≤ Q) (x b : ℕ) :
    (run φ (OneBlock.snap Q w) x).testBit b =
      (x.testBit b ^^ (decide (Q ≤ b ∧ b < Q + w) && x.testBit (b - Q))) :=
  testBit_run_copy φ hw x b

/-! ### The CSS circuit of an exRec -/

namespace OneBlock.Spec

variable (D : Spec)

/-- The locations of the exRec act on distinct qubits below `Q`. -/
def IsCSS : Prop :=
  ∀ o ∈ D.pre ++ D.post, o.IsCSSOn D.Q

instance : Decidable D.IsCSS :=
  inferInstanceAs (Decidable (∀ o ∈ D.pre ++ D.post, o.IsCSSOn D.Q))

/-- The location numbered `i`. -/
def opAt (i : ℕ) : Op :=
  (D.pre ++ D.post).getD i (.restG 0)

/-- The exRec has `n` locations. -/
theorem length_ops : (D.pre ++ D.post).length = D.n :=
  List.length_append

/-- **The CSS circuit of an exRec** (`CSSTower.Circuit`): its locations `pre ++ post` on the
qubits `0, …, Q - 1`, labelled `0, …, n - 1`, with their basis bits; its outcome is its record. -/
def circuit [NeZero D.n] [NeZero D.Q] : CSSTower.Circuit (Fin D.n → Bool) where
  Q := Fin D.Q
  L := Fin D.n
  prog := cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post)
  nodup := by
    rw [map_fst_cssProg, length_ops]
    refine List.Nodup.map_on (fun a ha b hb hab => ?_) List.nodup_range'
    rw [List.mem_range'_1] at ha hb
    have := congrArg Fin.val hab
    rwa [Fin.val_ofNat, Fin.val_ofNat, Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt (by omega)] at this
  complete i := by
    rw [map_fst_cssProg, length_ops]
    exact List.mem_map.2 ⟨i, List.mem_range'_1.2 ⟨Nat.zero_le _, by simp⟩,
      Fin.ofNat_val_eq_self i⟩
  basis i := (D.opAt i).basis
  readout := id

/-- The CSS faults in the picture `p` of the fault components `φ`. -/
def pfault [NeZero D.n] (p : Pic) (φ : ℕ → ℕ) (i : Fin D.n) : CSSTower.PF :=
  (D.opAt i).pf p (φ i)

/-- The CSS fault of the circuit with the fault components `φX` and `φZ` of the two pictures. -/
def fault [NeZero D.n] (φX φZ : ℕ → ℕ) (i : Fin D.n) : CSSTower.Fault :=
  (D.pfault .X φX i, D.pfault .Z φZ i)

/-- The program of the circuit: the locations before the input boundary, then those after. -/
theorem circuit_prog [NeZero D.n] [NeZero D.Q] :
    D.circuit.prog =
      cssProg D.Q (Fin.ofNat D.n) 0 D.pre ++ cssProg D.Q (Fin.ofNat D.n) D.pre.length D.post := by
  rw [← Nat.zero_add D.pre.length]
  exact cssProg_append ..

variable {D}

/-- The location numbered `i` before the input boundary. -/
theorem opAt_pre {i : ℕ} (hi : i < D.pre.length) : D.opAt i = D.pre[i] := by
  rw [opAt, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_left hi]

/-- The location numbered `pre.length + i` after the input boundary. -/
theorem opAt_post {i : ℕ} (hi : i < D.post.length) :
    D.opAt (D.pre.length + i) = D.post[i] := by
  rw [opAt, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_append_right (by omega)]
  simp

/-- The label of a location number below `n`. -/
theorem val_ofNat_n [NeZero D.n] {j : ℕ} (hj : j < D.n) : (Fin.ofNat D.n j : ℕ) = j := by
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt hj]

/-- The locations before the input boundary. -/
theorem run_pre [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (p : Pic) (φ : ℕ → ℕ)
    {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ} (hs : ∀ q : Fin D.Q, s.v q = u.testBit q)
    (q : Fin D.Q) :
    (CSSTower.run (fun i : Fin D.n => p.basis (D.opAt i).basis)
      (cssProg D.Q (Fin.ofNat D.n) 0 D.pre) (D.pfault p φ) 0 s).v q =
      (run φ (stepsFrom p 0 D.pre) u).testBit q := by
  refine run_cssProg _ p φ 0 D.pre (fun i hi => ?_) hs q
  have hn : i < D.n := by simp [Spec.n]; omega
  simp only [Nat.zero_add, pfault, val_ofNat_n hn, opAt_pre hi]
  exact ⟨hD _ (List.mem_append_left _ (List.getElem_mem hi)), trivial, trivial⟩

/-- The locations after the input boundary. -/
theorem run_post [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (p : Pic) (φ : ℕ → ℕ)
    {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {x : ℕ} (hs : ∀ q : Fin D.Q, s.v q = x.testBit q)
    (q : Fin D.Q) :
    (CSSTower.run (fun i : Fin D.n => p.basis (D.opAt i).basis)
      (cssProg D.Q (Fin.ofNat D.n) D.pre.length D.post) (D.pfault p φ) 0 s).v q =
      (run φ (stepsFrom p D.pre.length D.post) x).testBit q := by
  refine run_cssProg _ p φ _ D.post (fun i hi => ?_) hs q
  have hn : D.pre.length + i < D.n := by simp [Spec.n]; omega
  simp only [pfault, val_ofNat_n hn, opAt_post hi]
  exact ⟨hD _ (List.mem_append_right _ (List.getElem_mem hi)), trivial, trivial⟩

/-- **The frame circuit of an exRec is a run of its CSS circuit**: the bits `0, …, 125` of the
final state in the picture `p`, with the fault components `φ` and the input error `u`, are the
qubits of the CSS run of the circuit in that picture, with the CSS faults of `φ` and the zero
tape, from a state whose qubits are the bits of `u`. -/
theorem testBit_final [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q) (p : Pic)
    (φ : ℕ → ℕ)
    {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ} (hs : ∀ q : Fin D.Q, s.v q = u.testBit q)
    (q : Fin D.Q) :
    (D.final p φ u).testBit q =
      (CSSTower.run (fun i => p.basis (D.circuit.basis i)) D.circuit.prog (D.pfault p φ) 0
        s).v q := by
  change _ = (CSSTower.run (fun i : Fin D.n => p.basis (D.opAt i).basis)
    (cssProg D.Q (Fin.ofNat D.n) 0 (D.pre ++ D.post)) (D.pfault p φ) 0 s).v q
  rw [final, steps, run_append, run_append, ← Nat.zero_add D.pre.length, cssProg_append,
    CSSTower.run_append, Nat.zero_add]
  refine (run_post hD p φ (fun q' => ?_) q).symm
  have hQ : ¬ D.Q ≤ (q' : ℕ) := by omega
  rw [testBit_run_snap _ hw, run_pre hD p φ hs q']
  simp [hQ]

/-- **The input of the rectangle** in the frame circuit: the bits `Q, …, Q + w - 1` of the final
state are the data qubits of the CSS run of the locations before the input boundary. -/
theorem testBit_final_snap [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q) (p : Pic)
    (φ : ℕ → ℕ)
    {s : CSSTower.PSt (Fin D.Q) (Fin D.n)} {u : ℕ} (hs : ∀ q : Fin D.Q, s.v q = u.testBit q)
    (hu : u < 2 ^ D.Q) (q : Fin D.Q) (hq : (q : ℕ) < D.w) :
    (D.final p φ u).testBit (D.Q + q) =
      (CSSTower.run (fun i => p.basis (D.circuit.basis i)) (cssProg D.Q (Fin.ofNat D.n) 0 D.pre)
        (D.pfault p φ) 0 s).v q := by
  change _ = (CSSTower.run (fun i : Fin D.n => p.basis (D.opAt i).basis)
    (cssProg D.Q (Fin.ofNat D.n) 0 D.pre) (D.pfault p φ) 0 s).v q
  rw [final, steps, run_append, run_append, testBit_run_stepsFrom_of_notMem,
    testBit_run_snap _ hw, run_pre hD p φ hs q, testBit_run_stepsFrom_of_notMem,
    Nat.testBit_lt_two_pow (lt_of_lt_of_le hu (Nat.pow_le_pow_right (by norm_num) (by omega)))]
  · simp [hq]
  · intro o ho hmem
    exact absurd ((hD o (List.mem_append_left _ ho)).1 _ hmem) (by omega)
  · intro o ho hmem
    exact absurd ((hD o (List.mem_append_right _ ho)).1 _ hmem) (by omega)

/-- **The X picture of a run of the circuit** with the faults of the components `φX` and `φZ`
and the zero tape is the frame circuit of the `X` picture without input error. -/
theorem xRun_circuit [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q) (φX φZ : ℕ → ℕ)
    (q : Fin D.Q) : (D.circuit.xRun (D.fault φX φZ) 0).v q = (D.final .X φX 0).testBit q :=
  (testBit_final hD hw .X φX (s := 0) (fun q => by rw [Nat.zero_testBit]; rfl) q).symm

/-- **The Z picture of a run of the circuit** with the faults of the components `φX` and `φZ`
and the zero tape is the frame circuit of the `Z` picture without input error. -/
theorem zRun_circuit [NeZero D.n] [NeZero D.Q] (hD : D.IsCSS) (hw : D.w ≤ D.Q) (φX φZ : ℕ → ℕ)
    (q : Fin D.Q) : (D.circuit.zRun (D.fault φX φZ) 0).v q = (D.final .Z φZ 0).testBit q :=
  (testBit_final hD hw .Z φZ (s := 0) (fun q => by rw [Nat.zero_testBit]; rfl) q).symm

end OneBlock.Spec

/-! ### The exRecs of the simulation -/

namespace OneBlock

/-- The frame circuit of the `CNOT` exRec of AGP Fig. 11 is that of any one-block exRec with its
locations and its two data blocks. -/
theorem steps_eq_spec_steps {D : Spec} (hw : D.w = 14) (hQ : D.Q = 126) (hpre : D.pre = leading)
    (hpost : D.post = trailing) (p : Pic) : AGP.steps p = D.steps p := by
  rw [Spec.steps, hw, hQ, hpre, hpost, length_leading]
  rfl

/-- The rest exRec is a CSS circuit on the qubits `0, …, 125`. -/
theorem isCSS_restSpec : restSpec.IsCSS := by decide +kernel

/-- The measurement exRecs are CSS circuits on the qubits `0, …, 125`. -/
theorem isCSS_measSpec (x : Bool) : (measSpec x).IsCSS := by cases x <;> decide +kernel

/-- The preparation exRecs are CSS circuits on the qubits `0, …, 125`. -/
theorem isCSS_prepSpec (plus : Bool) : (prepSpec plus).IsCSS := by cases plus <;> decide +kernel

/-- The rest exRec with switch locations is a CSS circuit on the qubits `0, …, 125`. -/
theorem isCSS_restSSpec : restSSpec.IsCSS := by decide +kernel

/-- The measurement exRecs with switch locations are CSS circuits. -/
theorem isCSS_measSSpec (x : Bool) : (measSSpec x).IsCSS := by cases x <;> decide +kernel

/-- The preparation exRecs with switch locations are CSS circuits. -/
theorem isCSS_prepSSpec (plus : Bool) : (prepSSpec plus).IsCSS := by
  cases plus <;> decide +kernel

/-- The `CNOT` exRec with switch locations is a CSS circuit on the qubits `0, …, 125`. -/
theorem isCSS_cnotSSpec : cnotSSpec.IsCSS := by decide +kernel

/-- The locations of the `CNOT` exRec of AGP Fig. 11 act on distinct qubits below `126`. -/
theorem isCSSOn_exRec : ∀ o ∈ leading ++ trailing, o.IsCSSOn 126 := by decide +kernel

end OneBlock

end AGP
