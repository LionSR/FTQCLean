/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Tower.AGP.Effect

/-!
# The signatures of the faults in an error correction

The words by which the faults of an error correction act (`AGP.eres`, `AGP.einn`, `AGP.ev`) enter
the correctness of an extended rectangle only through their classes modulo the simplex code, that
is through the syndrome and the parity: four bits, packed into a number below 16 (`AGP.cl`). The
packed words of the 142 locations are listed in `AGP.tabEX` and `AGP.tabEZ`; `AGP.mem_tabE` checks
the lists against the circuit in the kernel.

Source: P. Aliferis, D. Gottesman, J. Preskill, arXiv:quant-ph/0504218v3, Section 8.2 and
Appendix A (the count of malignant pairs, which the paper does by computer).
-/

open Finset

namespace AGP

open CSSTower

/-! ### Classes of words -/

/-- The class of a word modulo the simplex code: the syndrome and the parity, packed. -/
def cl (w : W7) : ℕ :=
  (syn w 0).toNat + 2 * (syn w 1).toNat + 4 * (syn w 2).toNat + 8 * (par w).toNat

theorem cl_lt (w : W7) : cl w < 16 := by
  unfold cl
  have := (syn w 0).toNat_le
  have := (syn w 1).toNat_le
  have := (syn w 2).toNat_le
  have := (par w).toNat_le
  omega

theorem cl_add (v w : W7) : cl (v + w) = cl v ^^^ cl w := by
  simp only [cl, syn_add, par_add, Pi.add_apply]
  generalize syn v 0 = a, syn v 1 = b, syn v 2 = c, par v = d, syn w 0 = a', syn w 1 = b',
    syn w 2 = c', par w = d'
  revert a b c d a' b' c' d'
  decide

@[simp]
theorem cl_zero : cl 0 = 0 := by decide

theorem cl_eq_zero_iff (w : W7) : cl w = 0 ↔ Exact w 0 := by
  constructor
  · intro h
    have h0 : syn w 0 = false ∧ syn w 1 = false ∧ syn w 2 = false ∧ par w = false := by
      revert h
      unfold cl
      generalize syn w 0 = a, syn w 1 = b, syn w 2 = c, par w = d
      revert a b c d
      decide
    refine ⟨funext fun k => ?_, h0.2.2.2⟩
    fin_cases k
    · exact h0.1
    · exact h0.2.1
    · exact h0.2.2.1
  · rintro ⟨h1, h2⟩
    simp only [cl, h1, h2]
    rfl

/-- The value to which the words of a class decode: the bits of `510 = 111111110` in base two. -/
theorem dec_eq_testBit (w : W7) : dec w = Nat.testBit 510 (cl w) := by
  revert w
  decide +kernel

/-- A list of words, packed. -/
def packL : List W7 → ℕ
  | [] => 0
  | w :: ws => cl w + 16 * packL ws

theorem packL_mod (w : W7) (ws : List W7) : packL (w :: ws) % 16 = cl w := by
  have := cl_lt w
  simp only [packL]
  omega

theorem packL_div (w : W7) (ws : List W7) : packL (w :: ws) / 16 = packL ws := by
  have := cl_lt w
  simp only [packL]
  omega

theorem xor_pack {a a' b b' : ℕ} (ha : a < 16) (ha' : a' < 16) :
    (a + 16 * b) ^^^ (a' + 16 * b') = (a ^^^ a') + 16 * (b ^^^ b') := by
  have h : ∀ x y : ℕ, x < 16 → x + 16 * y = 2 ^ 4 * y ||| x := fun x y hx => by
    rw [← Nat.two_pow_add_eq_or_of_lt (i := 4) (by omega)]
    omega
  have hx : a ^^^ a' < 16 := Nat.xor_lt_two_pow (n := 4) ha ha'
  rw [h _ _ ha, h _ _ ha', h _ _ hx]
  refine Nat.eq_of_testBit_eq fun i => ?_
  simp only [Nat.testBit_xor, Nat.testBit_or, Nat.testBit_two_pow_mul]
  by_cases hi : 4 ≤ i
  · have hz : ∀ x : ℕ, x < 16 → x.testBit i = false := fun x hx =>
      Nat.testBit_lt_two_pow (hx.trans_le (Nat.pow_le_pow_right (n := 2) (by decide) hi))
    simp [hi, hz _ ha, hz _ ha']
  · simp [hi]

theorem packL_add : ∀ ws vs : List W7, ws.length = vs.length →
    packL (List.zipWith (· + ·) ws vs) = packL ws ^^^ packL vs
  | [], [], _ => rfl
  | w :: ws, v :: vs, h => by
    rw [List.zipWith_cons_cons, packL, packL_add ws vs (by simpa using h), cl_add, packL, packL,
      xor_pack (cl_lt w) (cl_lt v)]

/-! ### The faults in an attempt -/

/-- Evaluate a bit before it is used, which saves the kernel from evaluating it repeatedly. -/
def force {α : Type} (b : Bool) (k : Bool → α) : α :=
  match b with
  | true => k true
  | false => k false

/-- `AGP.cl`, with every letter of the word evaluated once. -/
def clF (w : W7) : ℕ :=
  force (w 0) fun a => force (w 1) fun b => force (w 2) fun c => force (w 3) fun d =>
    force (w 4) fun e => force (w 5) fun f => force (w 6) fun g => cl ![a, b, c, d, e, f, g]

theorem clF_eq (w : W7) : clF w = cl w := by
  revert w
  decide +kernel

/-- The fault with the given part in the picture `p` and no other part. -/
def inj (p : Bool) (f : PF) : Fault :=
  if p then (0, f) else (f, 0)

/-- The three flips of a fault in one picture: the first wire, the second wire, the record. -/
def flp : Fin 3 → PF :=
  ![((true, false), false), ((false, true), false), ((false, false), true)]

/-- The classes of the ancilla error in the checked picture, plus 16 times the classes of the
verification, for the three flips at every location of an attempt. -/
def tabC : List (List ℕ) := [
  [0, 0, 0], [0, 0, 0], [187, 0, 0], [0, 0, 0], [221, 0, 0], [238, 0, 0], [255, 0, 0], [187, 187,
  0], [238, 238, 0], [255, 255, 0], [102, 221, 0], [17, 255, 0], [17, 238, 0], [187, 0, 0], [170,
  187, 0], [204, 221, 0], [153, 255, 0], [238, 0, 0], [0, 0, 0], [0, 0, 0], [176, 0, 0], [0, 0,
  0], [208, 0, 0], [224, 0, 0], [240, 0, 0], [176, 176, 0], [224, 224, 0], [240, 240, 0], [96,
  208, 0], [16, 240, 0], [16, 224, 0], [176, 0, 0], [160, 176, 0], [192, 208, 0], [144, 240, 0],
  [224, 0, 0], [9, 144, 0], [10, 160, 0], [11, 176, 0], [12, 192, 0], [13, 208, 0], [14, 224, 0],
  [15, 240, 0], [0, 0, 144], [0, 0, 160], [0, 0, 176], [0, 0, 192], [0, 0, 208], [0, 0, 224], [0,
  0, 240], [9, 0, 0], [10, 0, 0], [11, 0, 0], [12, 0, 0], [13, 0, 0], [14, 0, 0], [15, 0, 0]]

/-- The classes of the ancilla error in the other picture. -/
def tabD : List (List ℕ) := [
  [9, 0, 0], [10, 0, 0], [0, 0, 0], [12, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [9, 1, 0], [12,
  4, 0], [10, 10, 0], [9, 1, 0], [12, 6, 0], [10, 14, 0], [1, 0, 0], [10, 11, 0], [12, 13, 0], [9,
  15, 0], [14, 0, 0], [9, 0, 0], [10, 0, 0], [0, 0, 0], [12, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0,
  0], [9, 1, 0], [12, 4, 0], [10, 10, 0], [9, 1, 0], [12, 6, 0], [10, 14, 0], [1, 0, 0], [10, 11,
  0], [12, 13, 0], [9, 15, 0], [14, 0, 0], [9, 0, 0], [10, 0, 0], [11, 0, 0], [12, 0, 0], [13, 0,
  0], [14, 0, 0], [15, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0], [0, 0, 0],
  [0, 0, 0], [9, 0, 0], [10, 0, 0], [11, 0, 0], [12, 0, 0], [13, 0, 0], [14, 0, 0], [15, 0, 0]]

/-- One flip at one location of an attempt to prepare `|0̄⟩`. -/
def one (p : Bool) (x : AL) (k : Fin 3) : AL → Fault :=
  clean false (Pi.single x (inj p (flp k)))

/-- The entries of a table for a location of an attempt. -/
def look (t : List (List ℕ)) (x : AL) (k : Fin 3) : ℕ :=
  (t.getD (attL.idxOf x) []).getD k 0

set_option maxRecDepth 100000 in
theorem tabC_aw : (attL.all fun x => (List.finRange 3).all fun k =>
    clF (aw false false (one false x k) 0) == look tabC x k % 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tabC_vw : (attL.all fun x => (List.finRange 3).all fun k =>
    clF (vw false (one false x k) 0) == look tabC x k / 16) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem tabD_aw : (attL.all fun x => (List.finRange 3).all fun k =>
    clF (aw false true (one true x k) 0) == look tabD x k) = true := by
  decide +kernel

end AGP
