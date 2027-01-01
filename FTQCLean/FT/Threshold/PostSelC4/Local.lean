/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.PostSelC4.Compile
import FTQCLean.FT.Threshold.AGP.Compiled.PlaceRun

/-!
# The gadgets of the postselected `[[4, 2, 2]]` simulation on their own qubits

Every gadget of `FT(C)` (`PostSelC4.Compile.ft`) is a list of elementary locations placed on the
qubits of its blocks. This file runs each of them on its own qubits, the natural numbers, in one
picture (`PostSelC4.Compile.lrun`), and reads its blocks through the logical bit and the parity of
the picture: for the `X` picture the logical bit of a block is `Z_L = ZIZI` read on its bits
`0, 2`, for the `Z` picture `X_L = XXII` on its bits `0, 1`, and the parity is `ZZZZ` or `XXXX`.

The run is additive in the faults, the tape and the input (`CSSTower.run_add`), so a sum of bits
of the run is the sum of its values on the input alone, on the tape alone and on the faults alone.
The first two are checked in the kernel on single bits (`PostSelC4.Compile.lin_lrun`); the third
defines the effect of the faults of the gadget. In each picture:

* **the error detection** (`PostSelC4.Compile.edOps`) teleports the logical bit of its data block
  to its block `A₂` up to the logical outcome of its Bell measurement and the effect `edTau` of its
  faults (`PostSelC4.Compile.ed_logical`); the parity of `A₂` is the effect `edPar` of its faults
  (`PostSelC4.Compile.ed_parity`); its parity check records the parity of the data block plus the
  effect `edSig` of its faults (`PostSelC4.Compile.ed_check`). The tape does not enter;
* **the preparation gadget** puts on its block the logical bit of two tape bits in the picture in
  which the preparation is random and `0` in the other, up to the effect of its faults, and a block
  of parity given by its faults (`PostSelC4.Compile.prep_logical`, `PostSelC4.Compile.prep_parity`);
* **the `CNOT` gadget** adds the logical bit and the parity of the control block of the picture
  to its target block (`PostSelC4.Compile.cnot_logical`, `PostSelC4.Compile.cnot_parity`);
* **the measurement gadget** records, in the picture of its basis, the logical bit and the parity
  of its block (`PostSelC4.Compile.meas_logical`, `PostSelC4.Compile.meas_parity`);
* **the wait gadget** keeps its block (`PostSelC4.Compile.wait_logical`,
  `PostSelC4.Compile.wait_parity`).

A single faulty location never changes the logical bit of a block undetected: in the error
detection a change of the teleported logical bit changes its check or the parity of `A₂`
(`PostSelC4.Compile.ed_single`), and in the other gadgets a change of a logical bit changes the
parity of the same block (`PostSelC4.Compile.prep_single`, `PostSelC4.Compile.cnot_single`,
`PostSelC4.Compile.meas_single`, `PostSelC4.Compile.wait_single`). In the picture in which a
preparation is random a fault of its gadget is a change of its tape, and is not counted there.

## Main definitions

* `PostSelC4.Compile.lrun`: the run of a gadget on its own qubits in one picture.
* `PostSelC4.Compile.edTau`, `PostSelC4.Compile.edPar`, `PostSelC4.Compile.edSig`,
  `PostSelC4.Compile.gadLam`, `PostSelC4.Compile.gadMu`: the effects of the faults of a gadget.

## Main statements

* `PostSelC4.Compile.lin_lrun`: a sum of bits of a run from its values on single bits.
* The gadget identities and the single-fault statements listed above.

Source: P. Aliferis, D. Gottesman and J. Preskill, *Accuracy threshold for postselected quantum
computation*, arXiv:quant-ph/0703264, §§11.1, 11.2, 12.1 and Figs. 11, 12, 14; D. Gottesman,
*Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026), Definition 10.6,
L8834–9003.
-/

open CSSTower

namespace PostSelC4.Compile

/-! ### The run of a gadget on its own qubits -/

/-- The first `n` locations of `os`, numbered `0, …, n - 1`, on the qubits `ℕ`. -/
def lprog (os : List AGP.Op) (n : ℕ) : List (ℕ × CSSTower.Op ℕ) :=
  (List.range n).map fun a => (a, (os.getD a (.restG 0)).place id)

/-- The bases of the locations of `os` in the picture `p`. -/
def lbasis (os : List AGP.Op) (p : AGP.Pic) (a : ℕ) : Bool :=
  p.basis (os.getD a (.restG 0)).basis

/-- **The run of the gadget `os`** of `n` locations in the picture `p`, with the fault `f a` and
the tape bit `ω a` at the location `a`, from the bits `x` with an empty record. -/
def lrun (os : List AGP.Op) (n : ℕ) (p : AGP.Pic) (f : ℕ → PF) (ω : ℕ → Bool) (x : ℕ → Bool) :
    PSt ℕ ℕ :=
  run (lbasis os p) (lprog os n) f ω ⟨x, 0⟩

/-- The sum of the bits `x q`, `q ∈ qs`. -/
def bits (qs : List ℕ) (x : ℕ → Bool) : Bool :=
  (qs.map x).sum

/-- The sum of the bits of the qubits `qs` and of the records `as` of a state. -/
def lin (qs as : List ℕ) (s : PSt ℕ ℕ) : Bool :=
  bits qs s.v + bits as s.r

/-- The single bit `q`. -/
def e1 (q : ℕ) : ℕ → Bool :=
  fun i => decide (i = q)

theorem bits_add (qs : List ℕ) (x y : ℕ → Bool) : bits qs (x + y) = bits qs x + bits qs y := by
  unfold bits
  rw [show x + y = fun i => x i + y i from rfl, List.sum_map_add]

theorem bits_nil (x : ℕ → Bool) : bits [] x = 0 :=
  rfl

theorem bits_of_forall {qs : List ℕ} {x : ℕ → Bool} (h : ∀ q ∈ qs, x q = false) :
    bits qs x = false := by
  refine List.sum_eq_zero fun b hb => ?_
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hb
  exact h q hq

theorem bits_congr {qs : List ℕ} {x y : ℕ → Bool} (h : ∀ q ∈ qs, x q = y q) :
    bits qs x = bits qs y := by
  unfold bits
  rw [List.map_congr_left h]

theorem lin_add (qs as : List ℕ) (s t : PSt ℕ ℕ) :
    lin qs as (s + t) = lin qs as s + lin qs as t := by
  simp only [lin, PSt.add_v, PSt.add_r, bits_add]
  rw [add_add_add_comm]

theorem lin_congr {qs as : List ℕ} {s t : PSt ℕ ℕ} (hv : ∀ q ∈ qs, s.v q = t.v q)
    (hr : ∀ a ∈ as, s.r a = t.r a) : lin qs as s = lin qs as t := by
  unfold lin
  rw [bits_congr hv, bits_congr hr]

theorem lin_zero (qs as : List ℕ) : lin qs as 0 = 0 := by
  unfold lin
  rw [bits_of_forall (x := (0 : PSt ℕ ℕ).v) fun _ _ => rfl,
    bits_of_forall (x := (0 : PSt ℕ ℕ).r) fun _ _ => rfl]
  rfl

theorem lrun_add (os : List AGP.Op) (n : ℕ) (p : AGP.Pic) (f f' : ℕ → PF) (ω ω' x x' : ℕ → Bool) :
    lrun os n p (f + f') (ω + ω') (x + x') = lrun os n p f ω x + lrun os n p f' ω' x' := by
  unfold lrun
  rw [← run_add]
  rfl

theorem lrun_zero (os : List AGP.Op) (n : ℕ) (p : AGP.Pic) : lrun os n p 0 0 0 = 0 :=
  run_zero _ _

/-- **Two additive functions of bits agree** when they agree on the single bits below `N` and on
every family of bits vanishing below `N`. -/
theorem bits_ext {Φ Ψ : (ℕ → Bool) → Bool} (hΦ : ∀ x y, Φ (x + y) = Φ x + Φ y)
    (hΨ : ∀ x y, Ψ (x + y) = Ψ x + Ψ y) (N : ℕ)
    (hloc : ∀ x, (∀ q < N, x q = false) → Φ x = Ψ x) (hb : ∀ q < N, Φ (e1 q) = Ψ (e1 q))
    (x : ℕ → Bool) : Φ x = Ψ x := by
  suffices h : ∀ m, ∀ x : ℕ → Bool, (∀ q, m ≤ q → q < N → x q = false) → Φ x = Ψ x from
    h N x fun q h1 h2 => absurd h2 (Nat.not_lt.mpr h1)
  intro m
  induction m with
  | zero => exact fun x hx => hloc x fun q hq => hx q (Nat.zero_le q) hq
  | succ m ih =>
    intro x hx
    by_cases hm : m < N ∧ x m = true
    · have hy : x = (x + e1 m) + e1 m := by
        funext i
        simp only [Pi.add_apply]
        rw [add_assoc, CharTwo.add_self_eq_zero, add_zero]
      rw [hy, hΦ, hΨ, hb m hm.1, ih]
      intro q hq1 hq2
      simp only [Pi.add_apply, e1]
      rcases Nat.eq_or_lt_of_le hq1 with h | h
      · subst h
        rw [hm.2, decide_eq_true rfl]
        rfl
      · rw [hx q h hq2, decide_eq_false (by omega)]
        rfl
    · refine ih x fun q hq1 hq2 => ?_
      rcases Nat.eq_or_lt_of_le hq1 with h | h
      · subst h
        exact Bool.eq_false_iff.mpr fun hxq => hm ⟨hq2, hxq⟩
      · exact hx q h hq2

/-- The run of a gadget reads its input only on the qubits of its locations. -/
theorem lrun_congr_input {os : List AGP.Op} {n Nq : ℕ}
    (hU : ∀ a < n, ∀ q ∈ (os.getD a (.restG 0)).qubits, q < Nq) (p : AGP.Pic) (f : ℕ → PF)
    (ω : ℕ → Bool) {x y : ℕ → Bool} (hxy : ∀ q < Nq, x q = y q) :
    (∀ q < Nq, (lrun os n p f ω x).v q = (lrun os n p f ω y).v q) ∧
      ∀ a < n, (lrun os n p f ω x).r a = (lrun os n p f ω y).r a := by
  have h := AGP.run_place_agree (ι₁ := id) (ι₂ := id) (U := {q | q < Nq}) (Set.injOn_id _)
    (Set.injOn_id _) (lab₁ := id) (lab₂ := id) (R := {a | a < n}) (Set.injOn_id _)
    (Set.injOn_id _)
    (fun a => os.getD a (.restG 0)) (List.range n) (fun a ha => List.mem_range.mp ha)
    (fun a ha q hq => hU a (List.mem_range.mp ha) q hq) (β₁ := lbasis os p)
    (β₂ := lbasis os p) (fun _ _ => rfl) (F₁ := f) (F₂ := f) (fun _ _ => rfl) (ω₁ := ω)
    (ω₂ := ω) (fun _ _ => rfl) (s₁ := ⟨x, 0⟩) (s₂ := ⟨y, 0⟩) (fun q hq => hxy q hq)
    (fun _ _ => rfl)
  exact ⟨fun q hq => h.1 q hq, fun a ha => h.2 a ha⟩

/-- **A sum of bits of the run of a gadget** is the sum of its values on the input, the tape and
the faults, when its values on single input bits and single tape bits are the given sums. -/
theorem lin_lrun {os : List AGP.Op} {n Nq : ℕ} {p : AGP.Pic} {qs as bs ts : List ℕ}
    (hU : ∀ a < n, ∀ q ∈ (os.getD a (.restG 0)).qubits, q < Nq)
    (hqs : ∀ q ∈ qs, q < Nq) (has : ∀ a ∈ as, a < n) (hbs : ∀ q ∈ bs, q < Nq)
    (hts : ∀ a ∈ ts, a < n)
    (hx : ∀ q < Nq, lin qs as (lrun os n p 0 0 (e1 q)) = bits bs (e1 q))
    (hω : ∀ a < n, lin qs as (lrun os n p 0 (e1 a) 0) = bits ts (e1 a))
    (f : ℕ → PF) (ω x : ℕ → Bool) :
    lin qs as (lrun os n p f ω x) = bits bs x + bits ts ω + lin qs as (lrun os n p f 0 0) := by
  have hsplit : lrun os n p f ω x = lrun os n p 0 0 x + lrun os n p 0 ω 0 + lrun os n p f 0 0 := by
    rw [← lrun_add, ← lrun_add]
    simp
  have hin : lin qs as (lrun os n p 0 0 x) = bits bs x := by
    refine bits_ext (Φ := fun x => lin qs as (lrun os n p 0 0 x)) (Ψ := bits bs)
      (fun x y => ?_) (fun x y => bits_add bs x y) Nq (fun x hv => ?_) hx x
    · rw [← lin_add, ← lrun_add]
      simp
    · have h := lrun_congr_input hU p 0 0 (x := x) (y := 0) fun q hq => hv q hq
      rw [bits_of_forall fun q hq => hv q (hbs q hq)]
      rw [lin_congr (fun q hq => h.1 q (hqs q hq)) (fun a ha => h.2 a (has a ha)), lrun_zero,
        lin_zero]
      rfl
  have htape : lin qs as (lrun os n p 0 ω 0) = bits ts ω := by
    refine bits_ext (Φ := fun ω => lin qs as (lrun os n p 0 ω 0)) (Ψ := bits ts)
      (fun x y => ?_) (fun x y => bits_add ts x y) n (fun ω hω' => ?_) hω ω
    · rw [← lin_add, ← lrun_add]
      simp
    · rw [bits_of_forall fun a ha => hω' a (hts a ha)]
      have : lrun os n p 0 ω 0 = lrun os n p 0 0 0 := by
        unfold lrun
        refine run_congr (fun y hy => ?_) _
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hy
        exact ⟨rfl, rfl, hω' a (List.mem_range.mp ha)⟩
      rw [this, lrun_zero, lin_zero]
      rfl
  rw [hsplit, lin_add, lin_add, hin, htape]

/-! ### The blocks of a gadget -/

/-- The qubits of the logical bit of the local block `b` in the picture `p`: `Z_L = ZIZI` in the
`X` picture, `X_L = XXII` in the `Z` picture. -/
def lq : AGP.Pic → ℕ → List ℕ
  | .X, b => [4 * b, 4 * b + 2]
  | .Z, b => [4 * b, 4 * b + 1]

/-- The qubits of the local block `b`, whose sum is its parity. -/
def pq (b : ℕ) : List ℕ :=
  [4 * b, 4 * b + 1, 4 * b + 2, 4 * b + 3]

/-- The records of the logical outcome of the Bell measurement of an error detection in the picture
`p` (`PostSelC4.Compile.edLogical`). -/
def edLogA : AGP.Pic → List ℕ
  | .X => [24, 26]
  | .Z => [20, 21]

/-- The records of the parity check of an error detection in the picture `p`: `ZZZZ` on the `Z`
outcomes of `A₁`, `XXXX` on the `X` outcomes of the data. -/
def edChkA : AGP.Pic → List ℕ
  | .X => [24, 25, 26, 27]
  | .Z => [20, 21, 22, 23]

/-- The records of the logical outcome of a measurement gadget in the picture `p`
(`PostSelC4.Compile.measLogical`). -/
def measLogA : AGP.Pic → List ℕ
  | .X => [0, 2]
  | .Z => [0, 1]

/-- The tape bits of the logical bit of a preparation gadget of basis `b`, in the picture in which
it is random: the two `|+⟩` of `|+⟩_L |0⟩_T` for `b`, the two `|0⟩` of `|0⟩_L |+⟩_T` otherwise. -/
def prepTapeA (b : Bool) : List ℕ :=
  if b then [0, 3] else [1, 4]

/-- The preparation gadget of basis `b`. -/
def prepOps (b : Bool) : List AGP.Op :=
  (blockPrep false 0 (!b)).map Op.toAGP

/-- The `CNOT` gadget. -/
def cnotOps : List AGP.Op :=
  (List.range 4).map fun i => AGP.Op.cnot i (4 + i)

/-- The measurement gadget of basis `b`. -/
def measOps (b : Bool) : List AGP.Op :=
  (List.range 4).map fun i => if b then AGP.Op.measX i else AGP.Op.measZ i

/-- The wait gadget. -/
def waitOps : List AGP.Op :=
  (List.range 4).map AGP.Op.restG

theorem gadOps_prep (b : Bool) {Q : Type} (q : Q) : gadOps b (.prep q) = prepOps b := rfl

theorem gadOps_cnot (b : Bool) {Q : Type} (a c : Q) (h : a ≠ c) :
    gadOps b (.cnot a c h) = cnotOps := rfl

theorem gadOps_meas (b : Bool) {Q : Type} (q : Q) : gadOps b (.meas q) = measOps b := rfl

theorem gadOps_wait (b : Bool) {Q : Type} (q : Q) : gadOps b (.wait q) = waitOps := rfl

/-! ### The effects of the faults of a gadget -/

/-- The effect of the faults `f` of the error detection on the logical bit it teleports: the
logical bit of `A₂` plus the logical outcome of the Bell measurement, from no input. -/
def edTau (p : AGP.Pic) (f : ℕ → PF) : Bool :=
  lin (lq p 3) (edLogA p) (lrun edOps 28 p f 0 0)

/-- The parity of the block `A₂` that the faults `f` of the error detection leave. -/
def edPar (p : AGP.Pic) (f : ℕ → PF) : Bool :=
  lin (pq 3) [] (lrun edOps 28 p f 0 0)

/-- The effect of the faults `f` of the error detection on its parity check. -/
def edSig (p : AGP.Pic) (f : ℕ → PF) : Bool :=
  lin [] (edChkA p) (lrun edOps 28 p f 0 0)

/-- The effect of the faults `f` of the gadget `os` of `n` locations on the logical bit of its
local block `b`. -/
def gadLam (os : List AGP.Op) (n : ℕ) (p : AGP.Pic) (b : ℕ) (f : ℕ → PF) : Bool :=
  lin (lq p b) [] (lrun os n p f 0 0)

/-- The effect of the faults `f` of the gadget `os` of `n` locations on the parity of its local
block `b`. -/
def gadMu (os : List AGP.Op) (n : ℕ) (p : AGP.Pic) (b : ℕ) (f : ℕ → PF) : Bool :=
  lin (pq b) [] (lrun os n p f 0 0)

/-- The effect of the faults `f` of the measurement gadget of basis `b` on its logical outcome. -/
def measLam (b : Bool) (p : AGP.Pic) (f : ℕ → PF) : Bool :=
  lin [] (measLogA p) (lrun (measOps b) 4 p f 0 0)

/-- The effect of the faults `f` of the measurement gadget of basis `b` on the parity of its
outcomes. -/
def measMu (b : Bool) (p : AGP.Pic) (f : ℕ → PF) : Bool :=
  lin [] [0, 1, 2, 3] (lrun (measOps b) 4 p f 0 0)

/-! ### The error detection -/

theorem ed_logical (p : AGP.Pic) (f : ℕ → PF) (ω x : ℕ → Bool) :
    lin (lq p 3) (edLogA p) (lrun edOps 28 p f ω x) = bits (lq p 0) x + edTau p f := by
  have h := lin_lrun (os := edOps) (n := 28) (Nq := 16) (p := p) (qs := lq p 3) (as := edLogA p)
    (bs := lq p 0) (ts := []) (by decide +kernel) (by cases p <;> decide +kernel)
    (by cases p <;> decide +kernel) (by cases p <;> decide +kernel) (by decide +kernel)
    (by cases p <;> decide +kernel) (by cases p <;> decide +kernel) f ω x
  rw [h, edTau, bits_nil, add_zero]

theorem ed_parity (p : AGP.Pic) (f : ℕ → PF) (ω x : ℕ → Bool) :
    lin (pq 3) [] (lrun edOps 28 p f ω x) = edPar p f := by
  have h := lin_lrun (os := edOps) (n := 28) (Nq := 16) (p := p) (qs := pq 3) (as := [])
    (bs := []) (ts := []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by cases p <;> decide +kernel)
    (by cases p <;> decide +kernel) f ω x
  rw [h, edPar]
  simp only [bits_nil, zero_add]

theorem ed_check (p : AGP.Pic) (f : ℕ → PF) (ω x : ℕ → Bool) :
    lin [] (edChkA p) (lrun edOps 28 p f ω x) = bits (pq 0) x + edSig p f := by
  have h := lin_lrun (os := edOps) (n := 28) (Nq := 16) (p := p) (qs := []) (as := edChkA p)
    (bs := pq 0) (ts := []) (by decide +kernel) (by decide +kernel)
    (by cases p <;> decide +kernel) (by decide +kernel) (by decide +kernel)
    (by cases p <;> decide +kernel) (by cases p <;> decide +kernel) f ω x
  rw [h, edSig, bits_nil, add_zero]

/-- The fault `g` at the location `a` alone. -/
def sgl (a : ℕ) (g : PF) : ℕ → PF :=
  fun i => if i = a then g else 0

/-- **A single faulty location of the error detection** that changes the logical bit it teleports
changes its parity check or the parity of `A₂`. -/
theorem ed_single (p : AGP.Pic) : ∀ a < 28, ∀ g : PF, edTau p (sgl a g) = true →
    edSig p (sgl a g) = true ∨ edPar p (sgl a g) = true := by
  cases p <;> decide +kernel

/-! ### The gadgets of the locations -/

theorem prep_logical (b : Bool) (p : AGP.Pic) (f : ℕ → PF) (ω x : ℕ → Bool) :
    lin (lq p 0) [] (lrun (prepOps b) 6 p f ω x) =
      bits (if p.basis b then prepTapeA b else []) ω + gadLam (prepOps b) 6 p 0 f := by
  have h := lin_lrun (os := prepOps b) (n := 6) (Nq := 4) (p := p) (qs := lq p 0) (as := [])
    (bs := []) (ts := if p.basis b then prepTapeA b else []) (by cases b <;> decide +kernel)
    (by cases p <;> decide +kernel) (by decide +kernel) (by decide +kernel)
    (by cases p <;> cases b <;> decide +kernel) (by cases p <;> cases b <;> decide +kernel)
    (by cases p <;> cases b <;> decide +kernel) f ω x
  rw [h, gadLam, bits_nil, zero_add]

theorem prep_parity (b : Bool) (p : AGP.Pic) (f : ℕ → PF) (ω x : ℕ → Bool) :
    lin (pq 0) [] (lrun (prepOps b) 6 p f ω x) = gadMu (prepOps b) 6 p 0 f := by
  have h := lin_lrun (os := prepOps b) (n := 6) (Nq := 4) (p := p) (qs := pq 0) (as := [])
    (bs := []) (ts := []) (by cases b <;> decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by cases p <;> cases b <;> decide +kernel)
    (by cases p <;> cases b <;> decide +kernel) f ω x
  rw [h, gadMu]
  simp only [bits_nil, zero_add]

/-- The local block of the target of the `CNOT` gadget in the picture `p` receives the control:
block `1` in the `X` picture, block `0` in the `Z` picture. -/
theorem cnot_logical (p : AGP.Pic) (i : ℕ) (hi : i < 2) (f : ℕ → PF) (ω x : ℕ → Bool) :
    lin (lq p i) [] (lrun cnotOps 4 p f ω x) =
      bits (lq p i ++ if (p.basis false) = decide (i = 0) then lq p (1 - i) else []) x +
        gadLam cnotOps 4 p i f := by
  have h := lin_lrun (os := cnotOps) (n := 4) (Nq := 8) (p := p) (qs := lq p i) (as := [])
    (bs := lq p i ++ if (p.basis false) = decide (i = 0) then lq p (1 - i) else []) (ts := [])
    (by decide +kernel) (by interval_cases i <;> cases p <;> decide +kernel) (by decide +kernel)
    (by interval_cases i <;> cases p <;> decide +kernel) (by decide +kernel)
    (by interval_cases i <;> cases p <;> decide +kernel)
    (by interval_cases i <;> cases p <;> decide +kernel) f ω x
  rw [h, gadLam, bits_nil, add_zero]

theorem cnot_parity (p : AGP.Pic) (i : ℕ) (hi : i < 2) (f : ℕ → PF) (ω x : ℕ → Bool) :
    lin (pq i) [] (lrun cnotOps 4 p f ω x) =
      bits (pq i ++ if (p.basis false) = decide (i = 0) then pq (1 - i) else []) x +
        gadMu cnotOps 4 p i f := by
  have h := lin_lrun (os := cnotOps) (n := 4) (Nq := 8) (p := p) (qs := pq i) (as := [])
    (bs := pq i ++ if (p.basis false) = decide (i = 0) then pq (1 - i) else []) (ts := [])
    (by decide +kernel) (by interval_cases i <;> decide +kernel) (by decide +kernel)
    (by interval_cases i <;> cases p <;> decide +kernel) (by decide +kernel)
    (by interval_cases i <;> cases p <;> decide +kernel)
    (by interval_cases i <;> cases p <;> decide +kernel) f ω x
  rw [h, gadMu, bits_nil, add_zero]

theorem meas_logical (b : Bool) (p : AGP.Pic) (hb : p.basis b = false) (f : ℕ → PF)
    (ω x : ℕ → Bool) :
    lin [] (measLogA p) (lrun (measOps b) 4 p f ω x) = bits (lq p 0) x + measLam b p f := by
  have h := lin_lrun (os := measOps b) (n := 4) (Nq := 4) (p := p) (qs := []) (as := measLogA p)
    (bs := lq p 0) (ts := []) (by cases b <;> decide +kernel) (by decide +kernel)
    (by cases p <;> decide +kernel) (by cases p <;> decide +kernel) (by decide +kernel)
    (by cases p <;> cases b <;> first | exact absurd hb (by decide) | decide +kernel)
    (by cases p <;> cases b <;> first | exact absurd hb (by decide) | decide +kernel) f ω x
  rw [h, measLam, bits_nil, add_zero]

theorem meas_parity (b : Bool) (p : AGP.Pic) (hb : p.basis b = false) (f : ℕ → PF)
    (ω x : ℕ → Bool) :
    lin [] [0, 1, 2, 3] (lrun (measOps b) 4 p f ω x) = bits (pq 0) x + measMu b p f := by
  have h := lin_lrun (os := measOps b) (n := 4) (Nq := 4) (p := p) (qs := []) (as := [0, 1, 2, 3])
    (bs := pq 0) (ts := []) (by cases b <;> decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by cases p <;> cases b <;> first | exact absurd hb (by decide) | decide +kernel)
    (by cases p <;> cases b <;> first | exact absurd hb (by decide) | decide +kernel) f ω x
  rw [h, measMu, bits_nil, add_zero]

theorem wait_logical (p : AGP.Pic) (f : ℕ → PF) (ω x : ℕ → Bool) :
    lin (lq p 0) [] (lrun waitOps 4 p f ω x) = bits (lq p 0) x + gadLam waitOps 4 p 0 f := by
  have h := lin_lrun (os := waitOps) (n := 4) (Nq := 4) (p := p) (qs := lq p 0) (as := [])
    (bs := lq p 0) (ts := []) (by decide +kernel) (by cases p <;> decide +kernel)
    (by decide +kernel) (by cases p <;> decide +kernel) (by decide +kernel)
    (by cases p <;> decide +kernel) (by cases p <;> decide +kernel) f ω x
  rw [h, gadLam, bits_nil, add_zero]

theorem wait_parity (p : AGP.Pic) (f : ℕ → PF) (ω x : ℕ → Bool) :
    lin (pq 0) [] (lrun waitOps 4 p f ω x) = bits (pq 0) x + gadMu waitOps 4 p 0 f := by
  have h := lin_lrun (os := waitOps) (n := 4) (Nq := 4) (p := p) (qs := pq 0) (as := [])
    (bs := pq 0) (ts := []) (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by cases p <;> decide +kernel)
    (by cases p <;> decide +kernel) f ω x
  rw [h, gadMu, bits_nil, add_zero]

/-! ### Single faults in the gadgets of the locations -/

/-- A single faulty location of a preparation gadget, in the picture in which the preparation is
not random, changes the logical bit of its block only with its parity. -/
theorem prep_single (b : Bool) (p : AGP.Pic) (hb : p.basis b = false) :
    ∀ a < 6, ∀ g : PF, gadLam (prepOps b) 6 p 0 (sgl a g) = true →
      gadMu (prepOps b) 6 p 0 (sgl a g) = true := by
  cases p <;> cases b <;> first | exact absurd hb (by decide) | decide +kernel

theorem cnot_single (p : AGP.Pic) : ∀ i < 2, ∀ a < 4, ∀ g : PF,
    gadLam cnotOps 4 p i (sgl a g) = true → gadMu cnotOps 4 p i (sgl a g) = true := by
  cases p <;> decide +kernel

theorem meas_single (b : Bool) (p : AGP.Pic) : ∀ a < 4, ∀ g : PF,
    measLam b p (sgl a g) = true → measMu b p (sgl a g) = true := by
  cases p <;> cases b <;> decide +kernel

theorem wait_single (p : AGP.Pic) : ∀ a < 4, ∀ g : PF,
    gadLam waitOps 4 p 0 (sgl a g) = true → gadMu waitOps 4 p 0 (sgl a g) = true := by
  cases p <;> decide +kernel

end PostSelC4.Compile
