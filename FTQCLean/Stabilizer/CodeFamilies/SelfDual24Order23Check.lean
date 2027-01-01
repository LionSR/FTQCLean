/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Binary.F2
import FTQCLean.Symplectic.Weight
import FTQCLean.Symplectic.Reindex
import FTQCLean.Stabilizer.CodeFamilies.SelfDual24Order23Data

/-!
# Cyclic shifts of 24 qubits, bit masks and the kernel checks for the order-23 case

This file sets up the computations behind `FTQCLean.Stabilizer.CodeFamilies.SelfDual24Order23`.

* `rot j`, `Sh j`: the shift by `j` of the first 23 sites; site 23 is fixed. `Sh j` preserves
  the symplectic form, and its adjoint is the shift by `-j`.
* `act p`: the action of the polynomial with bit mask `p`, `∑_{j ∈ p} Sh j`.
* `vec x z`: the symplectic vector with bit masks `x`, `z`. `act_vec`, `form_vec` and
  `weight_vec` compute the action, the form and the weight on bit masks.
* `e1N`, `e2N`: the idempotents of `F2[x]/(x^23 - 1)` with 11-dimensional ideals.
* `combN c`: the element with coordinates `c < 2048` of the image of `act e1N`, a field with
  2048 elements; `good_act` says every vector `act e1N v` has such coordinates.
* `rowOK`: the check of one row of `witnessTable`; the 16 chunks are checked by `decide +kernel`.
-/

namespace SelfDual24

open Symp

/-- The symplectic space of 24 qubits over `F2`. -/
abbrev V : Type := Symp (Fin 24) F2

/-! ### The cyclic shift -/

/-- The index map of the cyclic shift by `j`: site `i < 23` goes to `i + j mod 23`; site 23 is
fixed. -/
def rot (j : ℕ) (i : Fin 24) : Fin 24 :=
  if h : i.val < 23 then ⟨(i.val + j) % 23, by omega⟩ else i

theorem rot_val_of_lt (j : ℕ) (i : Fin 24) (h : i.val < 23) : (rot j i).val = (i.val + j) % 23 :=
  by simp [rot, h]

theorem rot_of_not_lt (j : ℕ) (i : Fin 24) (h : ¬ i.val < 23) : rot j i = i := by
  simp [rot, h]

theorem rot_rot (a b : ℕ) (i : Fin 24) : rot b (rot a i) = rot (a + b) i := by
  by_cases h : i.val < 23
  · have h1 : (rot a i).val < 23 := by rw [rot_val_of_lt a i h]; omega
    apply Fin.ext
    rw [rot_val_of_lt b _ h1, rot_val_of_lt a i h, rot_val_of_lt _ i h]
    omega
  · rw [rot_of_not_lt a i h, rot_of_not_lt b i h, rot_of_not_lt _ i h]

theorem rot_inv (j : ℕ) (hj : j < 23) (i : Fin 24) : rot ((23 - j) % 23) (rot j i) = i := by
  rw [rot_rot]
  by_cases h : i.val < 23
  · apply Fin.ext
    rw [rot_val_of_lt _ i h]
    omega
  · exact rot_of_not_lt _ i h

theorem rot_bijective (j : ℕ) (hj : j < 23) : Function.Bijective (rot j) :=
  Finite.injective_iff_bijective.mp (Function.LeftInverse.injective (rot_inv j hj))

theorem rot_congr {a b : ℕ} (h : a % 23 = b % 23) (i : Fin 24) : rot a i = rot b i := by
  by_cases hi : i.val < 23
  · apply Fin.ext
    rw [rot_val_of_lt a i hi, rot_val_of_lt b i hi]
    omega
  · rw [rot_of_not_lt a i hi, rot_of_not_lt b i hi]

theorem rot_zero (i : Fin 24) : rot 0 i = i := by
  by_cases hi : i.val < 23
  · apply Fin.ext
    rw [rot_val_of_lt 0 i hi]
    omega
  · exact rot_of_not_lt 0 i hi

/-- The cyclic shift by `j` on symplectic vectors: `(Sh j v) i = v (rot j i)`. -/
def Sh (j : ℕ) : V →ₗ[F2] V := comap (rot j)

@[simp] theorem Sh_apply_inl (j : ℕ) (v : V) (i : Fin 24) :
    Sh j v (Sum.inl i) = v (Sum.inl (rot j i)) := rfl

@[simp] theorem Sh_apply_inr (j : ℕ) (v : V) (i : Fin 24) :
    Sh j v (Sum.inr i) = v (Sum.inr (rot j i)) := rfl

theorem Sh_Sh (a b : ℕ) (v : V) : Sh a (Sh b v) = Sh (a + b) v := by
  funext s
  rcases s with i | i <;> simp [rot_rot]

theorem Sh_congr {a b : ℕ} (h : a % 23 = b % 23) (v : V) : Sh a v = Sh b v := by
  funext s
  rcases s with i | i <;> simp [rot_congr h]

theorem Sh_zero (v : V) : Sh 0 v = v := by
  funext s
  rcases s with i | i <;> simp [rot_zero]

theorem Sh_comm (a b : ℕ) (v : V) : Sh a (Sh b v) = Sh b (Sh a v) := by
  rw [Sh_Sh, Sh_Sh, Nat.add_comm]

theorem Sh_mem {C : Submodule F2 V} (hS : ∀ v ∈ C, Sh 1 v ∈ C) :
    ∀ j : ℕ, ∀ v ∈ C, Sh j v ∈ C := by
  intro j
  induction j with
  | zero => intro v hv; rwa [Sh_zero]
  | succ n ih =>
    intro v hv
    have h := hS _ (ih v hv)
    rwa [Sh_Sh, Nat.add_comm] at h

theorem sum_rot (j : ℕ) (hj : j < 23) (f : Fin 24 → F2) :
    ∑ i, f (rot j i) = ∑ i, f i :=
  (rot_bijective j hj).sum_comp f

theorem form_Sh_Sh (j : ℕ) (hj : j < 23) (v w : V) : form (Sh j v) (Sh j w) = form v w := by
  rw [form_eq_add, form_eq_add]
  simp only [dotProduct, x_apply, z_apply, Sh_apply_inl, Sh_apply_inr]
  rw [sum_rot j hj (fun i => v (Sum.inl i) * w (Sum.inr i)),
    sum_rot j hj (fun i => w (Sum.inl i) * v (Sum.inr i))]

/-- The shift by `j` is adjoint to the shift by `-j`. -/
theorem form_Sh_left (j : ℕ) (hj : j < 23) (v w : V) :
    form (Sh j v) w = form v (Sh ((23 - j) % 23) w) := by
  conv_lhs => rw [show w = Sh j (Sh ((23 - j) % 23) w) by
    rw [Sh_Sh, Sh_congr (b := 0) (by omega), Sh_zero]]
  exact form_Sh_Sh j hj v _

/-! ### Polynomial action -/

/-- The exponents `j < n` with bit `j` of `p` set. -/
def supp (n p : ℕ) : Finset ℕ := (Finset.range n).filter fun j => p.testBit j

/-- The action of the polynomial `∑_{j ∈ p} x^j`, with `x` the shift `Sh 1`. -/
def act (p : ℕ) : V →ₗ[F2] V := ∑ j ∈ supp 23 p, Sh j

theorem act_apply (p : ℕ) (v : V) : act p v = ∑ j ∈ supp 23 p, Sh j v := by
  simp [act, LinearMap.sum_apply]

theorem act_mem {C : Submodule F2 V} (hS : ∀ v ∈ C, Sh 1 v ∈ C) (p : ℕ) {v : V} (hv : v ∈ C) :
    act p v ∈ C := by
  rw [act_apply]
  exact Submodule.sum_mem _ fun j _ => Sh_mem hS j v hv

theorem act_comm (p q : ℕ) (v : V) : act p (act q v) = act q (act p v) := by
  simp only [act_apply, map_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => Sh_comm j k v

/-! ### Bit masks -/

/-- The vector of a bit mask on the 24 sites. -/
def bf (n : ℕ) (i : Fin 24) : F2 := if n.testBit i.val then 1 else 0

/-- The symplectic vector with `x` part `x` and `z` part `z`, as bit masks. -/
def vec (x z : ℕ) : V := mk (bf x) (bf z)

theorem bf_xor (a b : ℕ) : bf (a ^^^ b) = bf a + bf b := by
  funext i
  simp only [bf, Nat.testBit_xor, Pi.add_apply]
  cases a.testBit i.val <;> cases b.testBit i.val <;> decide

theorem bf_zero : bf 0 = 0 := by
  funext i
  simp [bf]

theorem vec_add (a b c d : ℕ) : vec a b + vec c d = vec (a ^^^ c) (b ^^^ d) := by
  simp [vec, bf_xor]

theorem vec_zero : vec 0 0 = 0 := by
  simp [vec, bf_zero]

/-- The cyclic shift by `j` of the low 23 bits of a mask; bit 23 is kept. -/
def rotN (j x : ℕ) : ℕ :=
  (((x % 2 ^ 23) >>> j ||| (x % 2 ^ 23) <<< (23 - j)) % 2 ^ 23) ||| (x &&& 2 ^ 23)

theorem testBit_rotN (j x : ℕ) (hj : j < 23) (i : Fin 24) :
    (rotN j x).testBit i.val = x.testBit (rot j i).val := by
  by_cases hi : i.val < 23
  · rw [rot_val_of_lt j i hi]
    simp only [rotN, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_shiftRight,
      Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow]
    by_cases h2 : i.val + j < 23
    · rw [Nat.mod_eq_of_lt h2]
      simp [hi, h2, show ¬ (23 - j ≤ i.val) by omega, show ¬ (23 = i.val) by omega,
        Nat.add_comm j]
    · rw [show (i.val + j) % 23 = i.val - (23 - j) by omega]
      simp [hi, show ¬ (j + i.val < 23) by omega, show 23 - j ≤ i.val by omega,
        show i.val - (23 - j) < 23 by omega, show ¬ (23 = i.val) by omega]
  · have h23 : i.val = 23 := by omega
    rw [rot_of_not_lt j i hi, h23]
    simp only [rotN, Nat.testBit_or, Nat.testBit_mod_two_pow, Nat.testBit_and, Nat.testBit_two_pow]
    simp

theorem Sh_vec (j x z : ℕ) (hj : j < 23) : Sh j (vec x z) = vec (rotN j x) (rotN j z) := by
  funext s
  rcases s with i | i <;> simp [vec, bf, testBit_rotN _ _ hj]

/-- The product of the polynomial `p` and the mask `x`, over the first `n` bits of `p`. -/
def cmulAux (p x : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => cmulAux p x n ^^^ (if p.testBit n then rotN n x else 0)

/-- The mask of `act p (vec x z)` in each component: `act_vec`. -/
def cmulN (p x : ℕ) : ℕ := cmulAux p x 23

theorem sum_Sh_vec (p x z : ℕ) : ∀ n ≤ 23,
    ∑ j ∈ supp n p, Sh j (vec x z) = vec (cmulAux p x n) (cmulAux p z n)
  | 0, _ => by simp [supp, cmulAux, vec_zero]
  | n + 1, hn => by
    have ih := sum_Sh_vec p x z n (by omega)
    simp only [supp, Finset.range_add_one, Finset.filter_insert] at ih ⊢
    by_cases hb : p.testBit n
    · simp only [hb, ↓reduceIte]
      rw [Finset.sum_insert (by simp), ih, Sh_vec _ _ _ (by omega), vec_add]
      simp [cmulAux, hb, Nat.xor_comm]
    · simp only [hb, Bool.false_eq_true, ↓reduceIte]
      rw [ih]
      simp [cmulAux, hb]

theorem act_vec (p x z : ℕ) : act p (vec x z) = vec (cmulN p x) (cmulN p z) := by
  rw [act_apply]
  exact sum_Sh_vec p x z 23 le_rfl

/-! ### Form and weight of bit masks -/

theorem ite_add_ite (a b : Bool) :
    ((if a then (1 : F2) else 0) + if b then 1 else 0) = if xor a b then 1 else 0 := by
  cases a <;> cases b <;> decide

/-- The parity of the first `n` bits of `m`. -/
def parAux (m : ℕ) : ℕ → Bool
  | 0 => false
  | n + 1 => xor (parAux m n) (m.testBit n)

theorem sum_range_bit (m : ℕ) : ∀ n,
    ∑ i ∈ Finset.range n, (if m.testBit i then (1 : F2) else 0) = if parAux m n then 1 else 0
  | 0 => by simp [parAux]
  | n + 1 => by
    rw [Finset.sum_range_succ, sum_range_bit m n, ite_add_ite]
    rfl

theorem dotProduct_bf (a b : ℕ) :
    bf a ⬝ᵥ bf b = if parAux (a &&& b) 24 then 1 else 0 := by
  rw [← sum_range_bit, ← Fin.sum_univ_eq_sum_range
    (fun i => if (a &&& b).testBit i then (1 : F2) else 0) 24]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [bf, Nat.testBit_and]
  rcases Bool.eq_false_or_eq_true (a.testBit i.val) with h | h <;>
    rcases Bool.eq_false_or_eq_true (b.testBit i.val) with h' | h' <;> simp [h, h']

/-- The symplectic form of two vectors given by masks. -/
def formB (vx vz wx wz : ℕ) : Bool := xor (parAux (vx &&& wz) 24) (parAux (wx &&& vz) 24)

theorem form_vec (vx vz wx wz : ℕ) :
    form (vec vx vz) (vec wx wz) = if formB vx vz wx wz then 1 else 0 := by
  rw [form_eq_add]
  simp only [vec, x_mk, z_mk, dotProduct_bf, formB]
  exact ite_add_ite _ _

/-- The number of set bits among the first `n` bits of `m`. -/
def popAux (m : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => popAux m n + if m.testBit n then 1 else 0

theorem sum_range_pop (m : ℕ) : ∀ n,
    ∑ i ∈ Finset.range n, (if m.testBit i then 1 else 0) = popAux m n
  | 0 => by simp [popAux]
  | n + 1 => by rw [Finset.sum_range_succ, sum_range_pop m n]; rfl

theorem weight_vec (x z : ℕ) : weight (vec x z) = popAux (x ||| z) 24 := by
  rw [← sum_range_pop, ← Fin.sum_univ_eq_sum_range (fun i => if (x ||| z).testBit i then 1 else 0),
    weight, support, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [vec, mk_inl, mk_inr, bf, Nat.testBit_or]
  rcases Bool.eq_false_or_eq_true (x.testBit i.val) with h | h <;>
    rcases Bool.eq_false_or_eq_true (z.testBit i.val) with h' | h' <;> simp [h, h']

theorem cmulAux_zero (p : ℕ) : ∀ n, cmulAux p 0 n = 0
  | 0 => rfl
  | n + 1 => by
    have h0 : rotN n 0 = 0 := by simp [rotN]
    simp [cmulAux, cmulAux_zero p n, h0]

theorem cmulN_zero (p : ℕ) : cmulN p 0 = 0 := cmulAux_zero p 23

theorem V_sub_eq_add (v w : V) : v - w = v + w := by
  rw [sub_eq_add_neg]
  congr 1
  funext s
  exact F2.neg_eq _

theorem vec_congr {a b a' b' : ℕ} (ha : bf a = bf a') (hb : bf b = bf b') :
    vec a b = vec a' b' := by
  simp [vec, ha, hb]

/-! ### The idempotents and the field `e₁ R` -/

/-- The idempotent `e₁` of `F2[x]/(x^23 - 1)` whose ideal has dimension 11 (bit mask). -/
def e1N : ℕ := 8047777

/-- The idempotent `e₂`, the image of `e₁` under `x ↦ x⁻¹`. It is also the unit `u` of the
ring `{cmulN e1N X}`. -/
def e2N : ℕ := 340831

/-- The element of the 11-dimensional image of `act e1N` with coordinates `c` (11 bits) in the
basis `cmulN e1N (2^i)`, `i < 11`, over the first `n` bits. -/
def combAux (c : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => combAux c n ^^^ (if c.testBit n then cmulN e1N (2 ^ n) else 0)

/-- The element with coordinates `c`. -/
def combN (c : ℕ) : ℕ := combAux c 11

theorem bf_ite (b : Bool) (t : ℕ) : bf (if b then t else 0) = if b then bf t else 0 := by
  cases b <;> simp [bf_zero]

theorem bf_combAux (c : ℕ) : ∀ n,
    bf (combAux c n) = ∑ i ∈ Finset.range n, if c.testBit i then bf (cmulN e1N (2 ^ i)) else 0
  | 0 => by simp [combAux, bf_zero]
  | n + 1 => by rw [combAux, bf_xor, bf_combAux c n, bf_ite, Finset.sum_range_succ]

theorem bf_combN_xor (a b : ℕ) : bf (combN (a ^^^ b)) = bf (combN a) + bf (combN b) := by
  simp only [combN, bf_combAux, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Nat.testBit_xor]
  cases a.testBit i <;> cases b.testBit i <;> simp [F2.vec_add_self]

/-- The coordinates of `cmulN e1N (2^k)`, `k < 24`. -/
def coordTable : List ℕ :=
  [1, 2, 4, 8, 16, 32, 64, 128, 256, 512, 1024, 739, 1478, 367, 734, 1468, 411, 822, 1644, 1595,
    1685, 1993, 1393, 0]

theorem coordTable_spec : ∀ k : Fin 24,
    cmulN e1N (2 ^ k.val) = combN (coordTable.getD k.val 0) ∧ coordTable.getD k.val 0 < 2048 := by
  decide +kernel

theorem combN_zero : combN 0 = 0 := by decide +kernel

/-- A vector in the image of `act e1N`, with its coordinates. -/
def Good (w : V) : Prop := ∃ cx < 2048, ∃ cz < 2048, w = vec (combN cx) (combN cz)

theorem good_zero : Good 0 := ⟨0, by norm_num, 0, by norm_num, by rw [combN_zero, vec_zero]⟩

theorem good_add {w w' : V} (h : Good w) (h' : Good w') : Good (w + w') := by
  obtain ⟨a, ha, b, hb, rfl⟩ := h
  obtain ⟨a', ha', b', hb', rfl⟩ := h'
  refine ⟨a ^^^ a', Nat.xor_lt_two_pow (n := 11) ha ha', b ^^^ b',
    Nat.xor_lt_two_pow (n := 11) hb hb', ?_⟩
  rw [vec_add]
  exact vec_congr (by rw [bf_xor, bf_combN_xor]) (by rw [bf_xor, bf_combN_xor])

theorem good_smul (a : F2) {w : V} (h : Good w) : Good (a • w) := by
  rcases F2.eq_zero_or_eq_one a with rfl | rfl
  · rw [zero_smul]; exact good_zero
  · rwa [one_smul]

theorem single_inl (i : Fin 24) :
    (Pi.single (Sum.inl i) 1 : V) = vec (2 ^ i.val) 0 := by
  funext s
  rcases s with j | j <;> simp [vec, bf, bf_zero, Nat.testBit_two_pow, Pi.single_apply, Fin.ext_iff,
    eq_comm]

theorem single_inr (i : Fin 24) :
    (Pi.single (Sum.inr i) 1 : V) = vec 0 (2 ^ i.val) := by
  funext s
  rcases s with j | j <;> simp [vec, bf, bf_zero, Nat.testBit_two_pow, Pi.single_apply, Fin.ext_iff,
    eq_comm]

/-- Every vector in the image of `act e1N` has coordinates. -/
theorem good_act (v : V) : Good (act e1N v) := by
  rw [pi_eq_sum_univ v, map_sum]
  refine Finset.sum_induction _ Good (fun _ _ => good_add) good_zero fun s _ => ?_
  rw [map_smul]
  refine good_smul _ ?_
  have hs : (fun j => if s = j then (1 : F2) else 0) = Pi.single s 1 := by
    funext j; simp [Pi.single_apply, eq_comm]
  rw [hs]
  rcases s with i | i
  · rw [single_inl, act_vec, cmulN_zero, (coordTable_spec i).1, ← combN_zero]
    exact ⟨_, (coordTable_spec i).2, 0, by norm_num, rfl⟩
  · rw [single_inr, act_vec, cmulN_zero, (coordTable_spec i).1, ← combN_zero]
    exact ⟨0, by norm_num, _, (coordTable_spec i).2, rfl⟩

/-! ### Kernel checks -/

/-- The reverse `a(x⁻¹)` of a polynomial, as a bit mask, over the first `n` bits. -/
def revAux (a : ℕ) : ℕ → ℕ
  | 0 => 0
  | n + 1 => revAux a n ||| (if a.testBit n then 2 ^ ((23 - n) % 23) else 0)

/-- The reverse `a(x⁻¹)` of a polynomial: `cmulN (revN a) b` is the product `a b`. -/
def revN (a : ℕ) : ℕ := revAux a 23

/-- The check of one row `(c, q, p, wx, wz)` of the witness table, for `a = combN c`:
`q a = u` if `c ≠ 0`; `a u = a`; `a ≠ 0` if `c ≠ 0`; and the word `(wx | wz)` has weight at
most 8 and is `act p (u | a) + v` with `e₂ v = v` and `v` orthogonal to every shift of
`(u | a)`. -/
def rowOK (r : ℕ × ℕ × ℕ × ℕ × ℕ) : Bool :=
  let a := combN r.1
  let vx := r.2.2.2.1 ^^^ cmulN r.2.2.1 e2N
  let vz := r.2.2.2.2 ^^^ cmulN r.2.2.1 a
  (r.1 == 0 || cmulN r.2.1 a == e2N) && (cmulN (revN a) e2N == a) &&
    (r.1 == 0 || popAux (a ||| 0) 24 != 0) &&
    (cmulN e2N vx == vx) && (cmulN e2N vz == vz) &&
    (List.range 23).all (fun j => !formB vx vz (rotN j e2N) (rotN j a)) &&
    decide (popAux (r.2.2.2.1 ||| r.2.2.2.2) 24 ≤ 8) && (popAux (r.2.2.2.1 ||| r.2.2.2.2) 24 != 0)

theorem chunk0_ok : witnessChunk0.all rowOK = true := by decide +kernel

theorem chunk1_ok : witnessChunk1.all rowOK = true := by decide +kernel

theorem chunk2_ok : witnessChunk2.all rowOK = true := by decide +kernel

theorem chunk3_ok : witnessChunk3.all rowOK = true := by decide +kernel

theorem chunk4_ok : witnessChunk4.all rowOK = true := by decide +kernel

theorem chunk5_ok : witnessChunk5.all rowOK = true := by decide +kernel

theorem chunk6_ok : witnessChunk6.all rowOK = true := by decide +kernel

theorem chunk7_ok : witnessChunk7.all rowOK = true := by decide +kernel

theorem chunk8_ok : witnessChunk8.all rowOK = true := by decide +kernel

theorem chunk9_ok : witnessChunk9.all rowOK = true := by decide +kernel

theorem chunk10_ok : witnessChunk10.all rowOK = true := by decide +kernel

theorem chunk11_ok : witnessChunk11.all rowOK = true := by decide +kernel

theorem chunk12_ok : witnessChunk12.all rowOK = true := by decide +kernel

theorem chunk13_ok : witnessChunk13.all rowOK = true := by decide +kernel

theorem chunk14_ok : witnessChunk14.all rowOK = true := by decide +kernel

theorem chunk15_ok : witnessChunk15.all rowOK = true := by decide +kernel

theorem chunk0_fst : witnessChunk0.map (·.1) = List.range' 0 128 := by
  decide +kernel

theorem chunk1_fst : witnessChunk1.map (·.1) = List.range' 128 128 := by
  decide +kernel

theorem chunk2_fst : witnessChunk2.map (·.1) = List.range' 256 128 := by
  decide +kernel

theorem chunk3_fst : witnessChunk3.map (·.1) = List.range' 384 128 := by
  decide +kernel

theorem chunk4_fst : witnessChunk4.map (·.1) = List.range' 512 128 := by
  decide +kernel

theorem chunk5_fst : witnessChunk5.map (·.1) = List.range' 640 128 := by
  decide +kernel

theorem chunk6_fst : witnessChunk6.map (·.1) = List.range' 768 128 := by
  decide +kernel

theorem chunk7_fst : witnessChunk7.map (·.1) = List.range' 896 128 := by
  decide +kernel

theorem chunk8_fst : witnessChunk8.map (·.1) = List.range' 1024 128 := by
  decide +kernel

theorem chunk9_fst : witnessChunk9.map (·.1) = List.range' 1152 128 := by
  decide +kernel

theorem chunk10_fst : witnessChunk10.map (·.1) = List.range' 1280 128 := by
  decide +kernel

theorem chunk11_fst : witnessChunk11.map (·.1) = List.range' 1408 128 := by
  decide +kernel

theorem chunk12_fst : witnessChunk12.map (·.1) = List.range' 1536 128 := by
  decide +kernel

theorem chunk13_fst : witnessChunk13.map (·.1) = List.range' 1664 128 := by
  decide +kernel

theorem chunk14_fst : witnessChunk14.map (·.1) = List.range' 1792 128 := by
  decide +kernel

theorem chunk15_fst : witnessChunk15.map (·.1) = List.range' 1920 128 := by
  decide +kernel

end SelfDual24
