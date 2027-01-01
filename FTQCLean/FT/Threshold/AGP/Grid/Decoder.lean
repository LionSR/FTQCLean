/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Threshold.AGP.Grid.Gadgets

/-!
# The decoder of the placed gadgets on one block

In one picture the state of the decoder on a block is a triple `(e, u, v)`: the correction `e`, a
class of errors of the block (the syndrome, and the parity with weight `8`), and the classes `u`,
`v` of the errors which the ancillas are known to have passed to the block since its last
syndrome. The EC gadget gives a syndrome `s` and a class `w`. The decoder corrects by the lightest
error with the syndrome `s`; if `s` is the syndrome of an even error among `u`, `v`, it corrects by
that error, which has the other parity.

If the block has the class `c`, its logical value is that of `c + e` after an ideal decoding
(`AGP.Grid.logic`). This file proves how the logical value changes along an EC gadget and a `CNOT`:
it changes by the defects `AGP.Grid.dfO` and `AGP.Grid.dfT`, which are functions of the faults of
the exRec only.

## Main definitions

* `AGP.Grid.cb`, `AGP.Grid.nx`: the parity of the correction, one EC gadget of the decoder.
* `AGP.Grid.logic`: the logical value of a block.
* `AGP.Grid.hd`: the syndrome and the known errors after an EC gadget with the faults `x`.
* `AGP.Grid.dfO`, `AGP.Grid.dfT`: the defects of the simulation of a location.

## Main statements

* `AGP.Grid.logic_nx`: **the logical value along an EC gadget.**

Source: D. P. DiVincenzo and P. Aliferis, arXiv:quant-ph/0607047 (the decoding of the ancillas);
D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of 31 March 2026),
Section 12.3.
-/

namespace AGP

namespace Grid

/-- The parity of the correction for the syndrome `s` when the errors `u`, `v` are known. -/
def cb (s u v : ℕ) : Bool := s != 0 && s != u && s != v

/-- **The decoder through an EC gadget** with the numbers `x` of its record: `x / 16 % 8` is the
syndrome and `x / 128` the class of the error of the ancilla, which reaches the block after the
syndrome in the `X` picture and before it in the `Z` picture. -/
def nx : Pic → ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | .X, x, (e, u, v) =>
    let t := e % 8 ^^^ (x >>> 4) % 8
    (e ^^^ t ^^^ (if cb t u v then 8 else 0), x >>> 7, 0)
  | .Z, x, (e, _, _) =>
    let t := e % 8 ^^^ (x >>> 4) % 8
    (e ^^^ t ^^^ (if cb t (x >>> 7) 0 then 8 else 0), 0, 0)

/-- **The logical value** of a block of the class `c` with the state `d` of the decoder. -/
def logic (c : ℕ) (d : ℕ × ℕ × ℕ) : Bool :=
  (c ^^^ d.1).testBit 3 ^^ cb ((c ^^^ d.1) % 8) d.2.1 d.2.2

/-- **The state after an EC gadget** with the faults `x`: the syndrome of the class of the block
with the correction, and the known errors. -/
def hd : Pic → ℕ → ℕ × ℕ × ℕ
  | .X, x => ((x >>> 4 ^^^ x) % 8, x >>> 7, 0)
  | .Z, x => ((x >>> 4 ^^^ x) % 8, 0, 0)

/-- The parity of the correction in the EC gadget with the faults `x`, from the state `h`. -/
def cx : Pic → ℕ → ℕ × ℕ × ℕ → Bool
  | .X, x, (s, u, v) => cb (s ^^^ (x >>> 4) % 8) u v
  | .Z, x, (s, _, _) => cb (s ^^^ (x >>> 4) % 8) (x >>> 7) 0

/-- The parity of the ideal correction in the state `h`. -/
def cs (h : ℕ × ℕ × ℕ) : Bool := cb h.1 h.2.1 h.2.2

/-- **The defect of a location on one block** in the picture `p`, with the faults `x` of its
leading EC gadget, the class `g` of the faults of its gadget and the faults `y` of its trailing EC
gadget: the flip of the logical value of the block by the simulation. -/
def dfO (p : Pic) (x g y : ℕ) : Bool :=
  let h := hd p x
  cs h ^^ g.testBit 3 ^^ y.testBit 3 ^^ cx p y (h.1 ^^^ g % 8, h.2) ^^ cs (hd p y)

/-- **The defect of a `CNOT` on its target** in the picture `p`, with the faults `x`, `x'` of the
leading EC gadgets of the control and of the target, the class `g` of the faults of the gadget on
the target and the faults `y` of the trailing EC gadget of the target. -/
def dfT (p : Pic) (x x' g y : ℕ) : Bool :=
  let h := hd p x
  let h' := hd p x'
  cs h ^^ cs h' ^^ g.testBit 3 ^^ y.testBit 3 ^^
    cx p y (h'.1 ^^^ h.1 ^^^ g % 8, h'.2.1, h.2.1) ^^ cs (hd p y)

/-! ### Bits -/

theorem testBit_three_mod_eight (a : ℕ) : (a % 8).testBit 3 = false := by
  rw [show 8 = 2 ^ 3 from rfl, Nat.testBit_mod_two_pow]
  simp

theorem xor_mod_eight (a b : ℕ) : (a ^^^ b) % 8 = a % 8 ^^^ b % 8 := by
  rw [show 8 = 2 ^ 3 from rfl, Nat.xor_mod_two_pow]

theorem xor_mod_eight_lt (a b : ℕ) : a % 8 ^^^ b % 8 < 8 :=
  Nat.xor_lt_two_pow (n := 3) (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))

theorem mod_eight_xor_mod_eight (a b : ℕ) : (a % 8 ^^^ b % 8) % 8 = a % 8 ^^^ b % 8 :=
  Nat.mod_eq_of_lt (xor_mod_eight_lt a b)

theorem ite_eight_mod (b : Bool) : (if b then 8 else 0) % 8 = 0 := by cases b <;> rfl

theorem ite_eight_testBit (b : Bool) : (if b then 8 else 0 : ℕ).testBit 3 = b := by
  cases b <;> rfl

/-! ### The logical value along the gadgets -/

/-- **The logical value along an EC gadget**: a block of the class `c` with the state `d` of the
decoder gets the class `c + x % 16` and the record `c % 8` in the syndrome, plus the faults `x`.
Its logical value changes by a function of the faults and of the state `h` before the gadget, and
the state after the gadget depends on the faults only. -/
theorem logic_nx (p : Pic) {c c' x r : ℕ} (d : ℕ × ℕ × ℕ) (hc : c' = c ^^^ x % 16)
    (hs : (r >>> 4) % 8 = c % 8 ^^^ (x >>> 4) % 8) (hw : r >>> 7 = x >>> 7) :
    logic c' (nx p r d) = (logic c d ^^ cs ((c ^^^ d.1) % 8, d.2) ^^ x.testBit 3 ^^
        cx p x ((c ^^^ d.1) % 8, d.2) ^^ cs (hd p x)) ∧
      ((c' ^^^ (nx p r d).1) % 8, (nx p r d).2) = hd p x := by
  obtain ⟨e, u, v⟩ := d
  have h16 : (x % 16) % 8 = x % 8 := Nat.mod_mod_of_dvd _ (by norm_num)
  have h163 : (x % 16).testBit 3 = x.testBit 3 := by
    rw [show 16 = 2 ^ 4 from rfl, Nat.testBit_mod_two_pow]
    simp
  have hm : ∀ b : Bool, (c' ^^^ (e ^^^ (e % 8 ^^^ (r >>> 4) % 8) ^^^ (if b then 8 else 0))) % 8 =
      (x >>> 4 ^^^ x) % 8 := by
    intro b
    simp only [hc, hs, xor_mod_eight, ite_eight_mod, h16, Nat.mod_mod, Nat.xor_zero]
    generalize c % 8 = a, e % 8 = b, x % 8 = d, x >>> 4 % 8 = f
    calc _ = (a ^^^ a) ^^^ (b ^^^ b) ^^^ (f ^^^ d) := by ac_rfl
      _ = _ := by simp
  have hb : ∀ b : Bool,
      (c' ^^^ (e ^^^ (e % 8 ^^^ (r >>> 4) % 8) ^^^ (if b then 8 else 0))).testBit 3 =
        ((c ^^^ e).testBit 3 ^^ x.testBit 3 ^^ b) := by
    intro b
    simp only [hc, Nat.testBit_xor, ite_eight_testBit, testBit_three_mod_eight, h163,
      Bool.xor_false]
    cases c.testBit 3 <;> cases e.testBit 3 <;> cases x.testBit 3 <;> cases b <;> rfl
  have ht : e % 8 ^^^ (r >>> 4) % 8 = (c ^^^ e) % 8 ^^^ (x >>> 4) % 8 := by
    rw [hs, xor_mod_eight]
    ac_rfl
  cases p
  · refine ⟨?_, by simp only [nx, hm, hd, hw]⟩
    simp only [logic, nx, hb, hm]
    simp only [cx, cs, hd, ht, hw]
    generalize cb ((c ^^^ e) % 8) u v = a, cb _ u v = b, cb _ _ 0 = f, (c ^^^ e).testBit 3 = g,
      x.testBit 3 = h
    cases a <;> cases b <;> cases f <;> cases g <;> cases h <;> rfl
  · refine ⟨?_, by simp only [nx, hm, hd]⟩
    simp only [logic, nx, hb, hm]
    simp only [cx, cs, hd, ht, hw]
    generalize cb ((c ^^^ e) % 8) u v = a, cb _ (x >>> 7) 0 = b, cb _ 0 0 = f,
      (c ^^^ e).testBit 3 = g, x.testBit 3 = h
    cases a <;> cases b <;> cases f <;> cases g <;> cases h <;> rfl

/-- The logical value of a block after faults of the class `g`. -/
theorem logic_xor (c g : ℕ) (d : ℕ × ℕ × ℕ) :
    logic (c ^^^ g) d = (logic c d ^^ cs ((c ^^^ d.1) % 8, d.2) ^^ g.testBit 3 ^^
      cs ((c ^^^ d.1) % 8 ^^^ g % 8, d.2)) := by
  have h : c ^^^ g ^^^ d.1 = c ^^^ d.1 ^^^ g := by ac_rfl
  simp only [logic, cs, h, xor_mod_eight (c ^^^ d.1) g, Nat.testBit_xor (c ^^^ d.1) g]
  generalize cb ((c ^^^ d.1) % 8) d.2.1 d.2.2 = a, cb _ d.2.1 d.2.2 = b, (c ^^^ d.1).testBit 3 = e
  cases a <;> cases b <;> cases e <;> cases g.testBit 3 <;> rfl

/-- An EC gadget without faults leaves a defect equal to that of an ideal decoding. -/
theorem dfO_zero (p : Pic) (x g : ℕ) :
    dfO p x g 0 = (cs (hd p x) ^^ g.testBit 3 ^^ cs ((hd p x).1 ^^^ g % 8, (hd p x).2)) := by
  cases p <;> simp [dfO, hd, cx, cs, cb]

/-- **The defect on one block**: the logical value of a block with the state `hd p x`, after faults
of the class `g` and an EC gadget with the faults `y`. -/
theorem logic_dfO {p : Pic} {c c' x g y r : ℕ} {d : ℕ × ℕ × ℕ}
    (hx : ((c ^^^ d.1) % 8, d.2) = hd p x) (hc : c' = c ^^^ g ^^^ y % 16)
    (hs : (r >>> 4) % 8 = (c ^^^ g) % 8 ^^^ (y >>> 4) % 8) (hw : r >>> 7 = y >>> 7) :
    logic c' (nx p r d) = (logic c d ^^ dfO p x g y) ∧
      ((c' ^^^ (nx p r d).1) % 8, (nx p r d).2) = hd p y := by
  obtain ⟨h1, h2⟩ := logic_nx p d hc hs hw
  refine ⟨?_, h2⟩
  have h3 : (c ^^^ g ^^^ d.1) % 8 = (hd p x).1 ^^^ g % 8 := by
    rw [← hx, ← xor_mod_eight]
    congr 1
    ac_rfl
  have h4 : d.2 = (hd p x).2 := (congrArg Prod.snd hx :)
  rw [h1, logic_xor, h3, hx, dfO]
  have h5 : (c ^^^ d.1) % 8 = (hd p x).1 := (congrArg Prod.fst hx :)
  rw [h5, h4]
  simp only []
  generalize logic c d = a, cs (hd p x) = b,
    cs ((hd p x).1 ^^^ g % 8, (hd p x).2) = e, cx p y _ = f, cs (hd p y) = k,
    g.testBit 3 = m, y.testBit 3 = n
  cases a <;> cases b <;> cases e <;> cases f <;> cases k <;> cases m <;> cases n <;> rfl

/-- **The defect of a `CNOT` on its target.** -/
theorem logic_dfT {p : Pic} {c₁ c c' x₁ x g y r : ℕ} {d₁ d : ℕ × ℕ × ℕ}
    (hx₁ : ((c₁ ^^^ d₁.1) % 8, d₁.2) = hd p x₁) (hx : ((c ^^^ d.1) % 8, d.2) = hd p x)
    (hc : c' = c ^^^ c₁ ^^^ g ^^^ y % 16)
    (hs : (r >>> 4) % 8 = (c ^^^ c₁ ^^^ g) % 8 ^^^ (y >>> 4) % 8) (hw : r >>> 7 = y >>> 7) :
    logic c' (nx p r (d.1 ^^^ d₁.1, d.2.1, d₁.2.1)) =
        (logic c d ^^ logic c₁ d₁ ^^ dfT p x₁ x g y) ∧
      ((c' ^^^ (nx p r (d.1 ^^^ d₁.1, d.2.1, d₁.2.1)).1) % 8,
        (nx p r (d.1 ^^^ d₁.1, d.2.1, d₁.2.1)).2) = hd p y := by
  obtain ⟨h1, h2⟩ := logic_nx p (d.1 ^^^ d₁.1, d.2.1, d₁.2.1) hc hs hw
  refine ⟨?_, h2⟩
  obtain ⟨e₁, u₁, v₁⟩ := d₁
  obtain ⟨e, u, v⟩ := d
  have h3 : (c ^^^ c₁ ^^^ g ^^^ (e ^^^ e₁)) % 8 = (hd p x).1 ^^^ (hd p x₁).1 ^^^ g % 8 := by
    rw [← hx, ← hx₁, ← xor_mod_eight, ← xor_mod_eight]
    congr 1
    ac_rfl
  have h3' : (c ^^^ c₁ ^^^ g ^^^ (e ^^^ e₁)).testBit 3 =
      ((c ^^^ e).testBit 3 ^^ (c₁ ^^^ e₁).testBit 3 ^^ g.testBit 3) := by
    rw [← Nat.testBit_xor, ← Nat.testBit_xor]
    congr 1
    ac_rfl
  have h4 : (u, v) = (hd p x).2 := (congrArg Prod.snd hx :)
  have h5 : (c ^^^ e) % 8 = (hd p x).1 := (congrArg Prod.fst hx :)
  have h4₁ : (u₁, v₁) = (hd p x₁).2 := (congrArg Prod.snd hx₁ :)
  have h5₁ : (c₁ ^^^ e₁) % 8 = (hd p x₁).1 := (congrArg Prod.fst hx₁ :)
  have hu : u = (hd p x).2.1 := (congrArg Prod.fst h4 :)
  have hu₁ : u₁ = (hd p x₁).2.1 := (congrArg Prod.fst h4₁ :)
  have hv : v = (hd p x).2.2 := (congrArg Prod.snd h4 :)
  have hv₁ : v₁ = (hd p x₁).2.2 := (congrArg Prod.snd h4₁ :)
  rw [h1]
  simp only [logic, h3, h3', h5, h5₁, dfT, cs, hu, hu₁, hv, hv₁]
  generalize cb _ (hd p x).2.1 (hd p x₁).2.1 = a, cb _ (hd p x).2.1 (hd p x).2.2 = b,
    cb _ (hd p x₁).2.1 (hd p x₁).2.2 = m, cx p y _ = f, cb _ (hd p y).2.1 (hd p y).2.2 = k,
    (c ^^^ e).testBit 3 = n, (c₁ ^^^ e₁).testBit 3 = q, g.testBit 3 = i, y.testBit 3 = j
  cases a <;> cases b <;> cases m <;> cases f <;> cases k <;> cases n <;> cases q <;> cases i <;>
    cases j <;> rfl

/-- The defect of a measurement: the logical value read from the record of a block with the state
`hd p x`, of the class `c + g`. -/
theorem logic_dfO_zero {p : Pic} {c x g : ℕ} {d : ℕ × ℕ × ℕ}
    (hx : ((c ^^^ d.1) % 8, d.2) = hd p x) :
    logic (c ^^^ g) d = (logic c d ^^ dfO p x g 0) := by
  have h4 : d.2 = (hd p x).2 := (congrArg Prod.snd hx :)
  have h5 : (c ^^^ d.1) % 8 = (hd p x).1 := (congrArg Prod.fst hx :)
  rw [logic_xor, hx, dfO_zero, h5, h4]
  generalize logic c d = a, cs (hd p x) = b,
    cs ((hd p x).1 ^^^ g % 8, (hd p x).2) = e, g.testBit 3 = m
  cases a <;> cases b <;> cases e <;> cases m <;> rfl

/-- The logical value of a fresh block after an EC gadget. -/
theorem logic_dfO_fresh {p : Pic} {c' g y r : ℕ} (hc : c' = g ^^^ y % 16)
    (hs : (r >>> 4) % 8 = g % 8 ^^^ (y >>> 4) % 8) (hw : r >>> 7 = y >>> 7) :
    logic c' (nx p r (0, 0, 0)) = dfO p 0 g y ∧
      ((c' ^^^ (nx p r (0, 0, 0)).1) % 8, (nx p r (0, 0, 0)).2) = hd p y := by
  have h := logic_dfO (p := p) (c := 0) (c' := c') (x := 0) (g := g) (y := y) (r := r)
    (d := (0, 0, 0)) (by cases p <;> rfl) (by simpa using hc) (by simpa using hs) hw
  simpa [logic, cb] using h

/-- A flip of the parity of the gadget flips the defect. -/
theorem dfO_xor_eight (p : Pic) (x g y : ℕ) : dfO p x (g ^^^ 8) y = !dfO p x g y := by
  have h : (g ^^^ 8) % 8 = g % 8 := by rw [xor_mod_eight]; simp
  have h' : (g ^^^ 8).testBit 3 = !g.testBit 3 := by
    rw [Nat.testBit_xor]
    simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
  simp only [dfO, h, h']
  generalize cs (hd p x) = b, cx p y _ = f, cs (hd p y) = k, g.testBit 3 = m, y.testBit 3 = n
  cases b <;> cases f <;> cases k <;> cases m <;> cases n <;> rfl

end Grid

end AGP
