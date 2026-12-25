/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Stabilizer.ChamonTransfer
import FTQCLean.Stabilizer.XYZProductRelations

/-!
# The Chamon code encodes `4 gcd(L₁, L₂, L₃)` qubits

Breuckmann and Eberhardt (arXiv:2103.06309v2, §4.6, L623) state, after Bravyi–Leemhuis–Terhal
(arXiv:1006.4871), that the Chamon code, the XYZ product of three cyclic repetition codes of
lengths `L₁, L₂, L₃` (`XYZProduct.chamon`), encodes `4 gcd(L₁, L₂, L₃)` logical qubits. This file
proves it (`XYZProduct.numLogical_chamon`).

By `XYZProduct.numLogical_chamon_eq_finrank_relations` the number of logical qubits is the
dimension of the relations among the generators. The cells of the XYZ product of three cyclic
repetition codes are the sites of the `2L₁ × 2L₂ × 2L₃` torus (bit `b ↦ 2b`, check `c ↦ 2c + 1`
on each axis, `CycleTransfer.axisEquiv`), the generators sit at the odd sites, and a relation is
a function `r` on the odd sites with `X r = Y r = Z r` at the even sites, `X`, `Y`, `Z` the shift
sums along the three axes. Extending by zero, the relations are the solutions of
`X r = Y r = Z r` on the torus supported on the odd sites (`CycleTransfer.finrank_ker_genMap`).
The solutions split by the parity of the sites, and translation along an axis exchanges the two
parities, so the odd ones are half of all solutions: `4 gcd(L₁, L₂, L₃)` by
`CycleTransfer.finrank_torusSol`.

## Main definitions

* `CycleTransfer.par`: the parity of a site of the torus.
* `CycleTransfer.oddSol`, `CycleTransfer.evenSol`: the solutions supported on the odd (even)
  sites.
* `CycleTransfer.axisEquiv`: the vertices of the Tanner graph of the cyclic repetition code of
  length `L` as the cycle `ℤ_{2L}`.

## Main statements

* `CycleTransfer.finrank_oddSol`: `4 gcd(L₁, L₂, L₃)` odd solutions.
* `XYZProduct.numLogical_chamon`: the Chamon code encodes `4 gcd(L₁, L₂, L₃)` qubits.
-/

open Module

namespace CycleTransfer

section Halving

variable {L₁ L₂ L₃ : ℕ}

/-- Solutions on the torus, coordinatewise (review §4.6, L617–623): `X r = Y r` and
`Y r = Z r` at every site. -/
theorem mem_torusSol_iff (r : ZMod (2 * L₁) → ZMod (2 * L₂) → ZMod (2 * L₃) → F2) :
    r ∈ torusSol L₁ L₂ L₃ ↔
      (∀ i j k, r (i + 1) j k + r (i - 1) j k = r i (j + 1) k + r i (j - 1) k) ∧
      (∀ i j k, r i (j + 1) k + r i (j - 1) k = r i j (k + 1) + r i j (k - 1)) := by
  constructor
  · rintro ⟨hW, hrec⟩
    refine ⟨fun i j k => ?_, fun i j k => ?_⟩
    · simpa using congrFun (congrFun (hrec i) j) k
    · simpa using congrFun ((hW i).2 j) k
  · rintro ⟨ha, hb⟩
    exact ⟨fun i => ⟨fun _ => Submodule.mem_top, fun j => funext fun k => by simpa using hb i j k⟩,
      fun i => funext fun j => funext fun k => by simpa using ha i j k⟩

/-- The reduction `ℤ_{2L} → ℤ_2`. -/
abbrev cast2 (L : ℕ) : ZMod (2 * L) →+* ZMod 2 := ZMod.castHom (dvd_mul_right 2 L) (ZMod 2)

/-- The **parity** of a site of the `2L₁ × 2L₂ × 2L₃` torus: qubits of the Chamon code sit at
the even sites, generators at the odd ones (review §4.6, L617–623). -/
def par (i : ZMod (2 * L₁)) (j : ZMod (2 * L₂)) (k : ZMod (2 * L₃)) : ZMod 2 :=
  cast2 L₁ i + cast2 L₂ j + cast2 L₃ k

/-- The parity of `i + 1` is the opposite of that of `i`. -/
theorem cast2_add_one (L : ℕ) (i : ZMod (2 * L)) : cast2 L (i + 1) = cast2 L i + 1 := by
  rw [map_add, map_one]

/-- The parity of `i - 1` is the opposite of that of `i`. -/
theorem cast2_sub_one (L : ℕ) (i : ZMod (2 * L)) : cast2 L (i - 1) = cast2 L i + 1 := by
  rw [map_sub, map_one, CharTwo.sub_eq_add]

/-- An element of `ℤ_2` is `0` or `1`. -/
theorem zmod2_eq_zero_or_one (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x; decide

variable (L₁ L₂ L₃) in
/-- The functions supported on the sites of parity `p`. -/
def supp (p : ZMod 2) :
    Submodule F2 (ZMod (2 * L₁) → ZMod (2 * L₂) → ZMod (2 * L₃) → F2) where
  carrier := {r | ∀ i j k, par i j k ≠ p → r i j k = 0}
  add_mem' hr hs i j k h := by simp [hr i j k h, hs i j k h]
  zero_mem' _ _ _ _ := rfl
  smul_mem' c r hr i j k h := by simp [hr i j k h]

variable (L₁ L₂ L₃) in
/-- The **odd solutions**: solutions of `X r = Y r = Z r` supported on the odd sites, the
relations among the generators of the Chamon code (review §4.6, L617–623). -/
def oddSol := torusSol L₁ L₂ L₃ ⊓ supp L₁ L₂ L₃ 1

variable (L₁ L₂ L₃) in
/-- The solutions supported on the even sites. -/
def evenSol := torusSol L₁ L₂ L₃ ⊓ supp L₁ L₂ L₃ 0

/-- The part of `r` on the sites of parity `p`. -/
def proj (p : ZMod 2) (r : ZMod (2 * L₁) → ZMod (2 * L₂) → ZMod (2 * L₃) → F2) :
    ZMod (2 * L₁) → ZMod (2 * L₂) → ZMod (2 * L₃) → F2 :=
  fun i j k => if par i j k = p then r i j k else 0

/-- The part of `r` on the sites of parity `p` is supported there. -/
theorem proj_mem_supp (p : ZMod 2) (r : ZMod (2 * L₁) → ZMod (2 * L₂) → ZMod (2 * L₃) → F2) :
    proj p r ∈ supp L₁ L₂ L₃ p := fun i j k h => by simp [proj, h]

/-- The parity classes of a solution are solutions: each equation at a site involves only the
sites of the opposite parity (review §4.6, L617–623). -/
theorem proj_mem_torusSol (p : ZMod 2) {r : ZMod (2 * L₁) → ZMod (2 * L₂) → ZMod (2 * L₃) → F2}
    (hr : r ∈ torusSol L₁ L₂ L₃) : proj p r ∈ torusSol L₁ L₂ L₃ := by
  rw [mem_torusSol_iff] at hr ⊢
  refine ⟨fun i j k => ?_, fun i j k => ?_⟩
  · have e : cast2 L₁ i + (cast2 L₂ j + 1) + cast2 L₃ k =
        cast2 L₁ i + 1 + cast2 L₂ j + cast2 L₃ k := by ring
    simp only [proj, par, cast2_add_one, cast2_sub_one, e]
    split_ifs
    · exact hr.1 i j k
    · simp
  · have e : cast2 L₁ i + cast2 L₂ j + (cast2 L₃ k + 1) =
        cast2 L₁ i + (cast2 L₂ j + 1) + cast2 L₃ k := by ring
    simp only [proj, par, cast2_add_one, cast2_sub_one, e]
    split_ifs
    · exact hr.2 i j k
    · simp

/-- A function is the sum of its odd and even parts. -/
theorem proj_add_proj (r : ZMod (2 * L₁) → ZMod (2 * L₂) → ZMod (2 * L₃) → F2) :
    proj 1 r + proj 0 r = r := by
  funext i j k
  simp only [Pi.add_apply, proj]
  rcases zmod2_eq_zero_or_one (par i j k) with h | h <;> simp [h]

/-- Every solution is the sum of an odd and an even solution (review §4.6, L617–623). -/
theorem oddSol_sup_evenSol : oddSol L₁ L₂ L₃ ⊔ evenSol L₁ L₂ L₃ = torusSol L₁ L₂ L₃ := by
  apply le_antisymm
  · exact sup_le inf_le_left inf_le_left
  · intro r hr
    rw [← proj_add_proj r]
    exact Submodule.add_mem_sup ⟨proj_mem_torusSol 1 hr, proj_mem_supp 1 r⟩
      ⟨proj_mem_torusSol 0 hr, proj_mem_supp 0 r⟩

/-- No nonzero solution is both odd and even. -/
theorem oddSol_inf_evenSol : oddSol L₁ L₂ L₃ ⊓ evenSol L₁ L₂ L₃ = ⊥ := by
  rw [eq_bot_iff]
  rintro r ⟨⟨-, h1⟩, ⟨-, h0⟩⟩
  rw [Submodule.mem_bot]
  funext i j k
  rcases zmod2_eq_zero_or_one (par i j k) with h | h
  · exact h1 i j k (by rw [h]; decide)
  · exact h0 i j k (by rw [h]; decide)

/-- Translating along the first axis by `1` changes the parity of the support. -/
theorem translate_mem_supp {p q : ZMod 2} (hpq : q = p + 1)
    {r : ZMod (2 * L₁) → ZMod (2 * L₂) → ZMod (2 * L₃) → F2} (hr : r ∈ supp L₁ L₂ L₃ p) :
    (fun i => r (i + 1)) ∈ supp L₁ L₂ L₃ q := by
  intro i j k h
  refine hr (i + 1) j k fun h' => h ?_
  simp only [par, cast2_add_one] at h' ⊢
  rw [hpq, ← h']; grind

/-- Translating along the first axis by `-1` changes the parity of the support. -/
theorem translate_neg_mem_supp {p q : ZMod 2} (hpq : q = p + 1)
    {r : ZMod (2 * L₁) → ZMod (2 * L₂) → ZMod (2 * L₃) → F2} (hr : r ∈ supp L₁ L₂ L₃ p) :
    (fun i => r (i - 1)) ∈ supp L₁ L₂ L₃ q := by
  intro i j k h
  refine hr (i - 1) j k fun h' => h ?_
  simp only [par, cast2_sub_one] at h' ⊢
  rw [hpq, ← h']; grind

/-- Translation along the first axis exchanges the odd and the even solutions (review §4.6,
L617–623). -/
def oddEvenEquiv : oddSol L₁ L₂ L₃ ≃ₗ[F2] evenSol L₁ L₂ L₃ where
  toFun r := ⟨fun i => r.val (i + 1), translate_mem_perSol r.property.1 1,
    translate_mem_supp (by decide) r.property.2⟩
  invFun r := ⟨fun i => r.val (i - 1), by
    simpa [sub_eq_add_neg] using translate_mem_perSol r.property.1 (-1),
    translate_neg_mem_supp (by decide) r.property.2⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv r := Subtype.ext (funext fun i => by simp)
  right_inv r := Subtype.ext (funext fun i => by simp)

/-- **The odd solutions on the torus**: `4 gcd(L₁, L₂, L₃)` of them, half of the solutions
of `X r = Y r = Z r` (Bravyi–Leemhuis–Terhal, arXiv:1006.4871; review §4.6, L623). -/
theorem finrank_oddSol [NeZero L₁] [NeZero L₂] [NeZero L₃] :
    finrank F2 (oddSol L₁ L₂ L₃) = 4 * Nat.gcd (Nat.gcd L₁ L₂) L₃ := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq (oddSol L₁ L₂ L₃) (evenSol L₁ L₂ L₃)
  rw [oddSol_sup_evenSol, oddSol_inf_evenSol, finrank_bot, add_zero, finrank_torusSol,
    ← (oddEvenEquiv (L₁ := L₁) (L₂ := L₂) (L₃ := L₃)).finrank_eq] at h
  omega

end Halving

section Axis

variable {L : ℕ}

/-- The entries of the cyclic repetition check matrix: check `c` meets bits `c` and `c + 1`. -/
theorem ringRepCheck_apply' (hL : 2 ≤ L) (c b : Fin L) :
    ringRepCheck L hL c b = if b = c ∨ b.val = (c.val + 1) % L then 1 else 0 := by
  simp only [ringRepCheck, Matrix.of_apply, Fin.ext_iff]; rfl

/-- The cyclic successor of `c < L`, as a natural number. -/
theorem succ_mod_eq {c : ℕ} (hc : c < L) : (c + 1) % L = if c + 1 = L then 0 else c + 1 := by
  split_ifs with h
  · rw [h, Nat.mod_self]
  · exact Nat.mod_eq_of_lt (by omega)

/-- The cyclic predecessor in `Fin L`. -/
def prevF (b : Fin L) : Fin L := ⟨(b.val + L - 1) % L, Nat.mod_lt _ (by have := b.isLt; omega)⟩

/-- The cyclic successor in `Fin L`. -/
def nextF (b : Fin L) : Fin L := ⟨(b.val + 1) % L, Nat.mod_lt _ (by have := b.isLt; omega)⟩

/-- The cyclic predecessor of `b`, as a natural number. -/
theorem prevF_val (b : Fin L) : (prevF b).val = if b.val = 0 then L - 1 else b.val - 1 := by
  have := b.isLt
  simp only [prevF]
  split_ifs with h
  · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
  · rw [show b.val + L - 1 = (b.val - 1) + L by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-- A column of the cyclic repetition check matrix: bit `b` lies on checks `b` and `b - 1`
(review §4.6, L623). -/
theorem sum_ringRepCheck_col (hL : 2 ≤ L) (b : Fin L) (g : Fin L → F2) :
    ∑ c, ringRepCheck L hL c b * g c = g b + g (prevF b) := by
  have hb := b.isLt
  have hpv := prevF_val b
  have hne : b ≠ prevF b := by
    intro h; have := congrArg Fin.val h; rw [hpv] at this; split_ifs at this <;> omega
  rw [Fintype.sum_eq_add b (prevF b) hne]
  · rw [ringRepCheck_apply', ringRepCheck_apply', ite_eq_left (Or.inl rfl), ite_eq_left (Or.inr ?_),
      one_mul, one_mul]
    rw [succ_mod_eq (prevF b).isLt, hpv]
    split_ifs <;> omega
  · rintro c ⟨h1, h2⟩
    rw [ringRepCheck_apply', ite_eq_right, zero_mul]
    rintro (h | h)
    · exact h1 h.symm
    · apply h2
      apply Fin.ext
      have hc := c.isLt
      rw [succ_mod_eq hc] at h
      rw [hpv]
      split_ifs at h ⊢ <;> omega

/-- A row of the cyclic repetition check matrix: check `c` meets bits `c` and `c + 1`. -/
theorem sum_ringRepCheck_row (hL : 2 ≤ L) (c : Fin L) (g : Fin L → F2) :
    ∑ b, ringRepCheck L hL c b * g b = g c + g (nextF c) := by
  have hc := c.isLt
  have hnv : (nextF c).val = if c.val + 1 = L then 0 else c.val + 1 := succ_mod_eq hc
  have hne : c ≠ nextF c := by
    intro h; have := congrArg Fin.val h; rw [hnv] at this; split_ifs at this <;> omega
  rw [Fintype.sum_eq_add c (nextF c) hne]
  · rw [ringRepCheck_apply', ringRepCheck_apply', ite_eq_left (Or.inl rfl),
      ite_eq_left (show _ ∨ (nextF c).val = (c.val + 1) % L from Or.inr rfl), one_mul, one_mul]
  · rintro b ⟨h1, h2⟩
    rw [ringRepCheck_apply', ite_eq_right, zero_mul]
    rintro (h | h)
    · exact h1 h
    · exact h2 (Fin.ext h)

variable (L) in
/-- **The Tanner graph of the cyclic repetition code of length `L` is the cycle `ℤ_{2L}`**: bit
`b ↦ 2b`, check `c ↦ 2c + 1` (Bravyi–Leemhuis–Terhal, arXiv:1006.4871; review §4.6, L623). -/
def axisEquiv [NeZero L] : Fin L ⊕ Fin L ≃ ZMod (2 * L) where
  toFun := Sum.elim (fun b => ((2 * b.val : ℕ) : ZMod (2 * L)))
    (fun c => ((2 * c.val + 1 : ℕ) : ZMod (2 * L)))
  invFun t := if t.val % 2 = 0 then Sum.inl ⟨t.val / 2, by have := ZMod.val_lt t; omega⟩
    else Sum.inr ⟨t.val / 2, by have := ZMod.val_lt t; omega⟩
  left_inv a := by
    have : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
    rcases a with b | c
    · have hb := b.isLt
      simp only [Sum.elim_inl, ZMod.val_natCast, Nat.mod_eq_of_lt (show 2 * b.val < 2 * L by
        omega)]
      rw [ite_eq_left (by omega)]
      exact congrArg Sum.inl (Fin.ext (by simp only; omega))
    · have hc := c.isLt
      simp only [Sum.elim_inr, ZMod.val_natCast, Nat.mod_eq_of_lt (show 2 * c.val + 1 < 2 * L by
        omega)]
      rw [ite_eq_right (by omega)]
      exact congrArg Sum.inr (Fin.ext (by simp only; omega))
  right_inv t := by
    have : NeZero (2 * L) := ⟨by have := NeZero.ne L; omega⟩
    dsimp only
    split_ifs with h
    · simp only [Sum.elim_inl]
      rw [show 2 * (t.val / 2) = t.val by omega, ZMod.natCast_zmod_val]
    · simp only [Sum.elim_inr]
      rw [show 2 * (t.val / 2) + 1 = t.val by omega, ZMod.natCast_zmod_val]

/-- Bit `b` sits at position `2b` of the cycle. -/
@[simp] theorem axisEquiv_inl [NeZero L] (b : Fin L) :
    axisEquiv L (Sum.inl b) = ((2 * b.val : ℕ) : ZMod (2 * L)) := rfl

/-- Check `c` sits at position `2c + 1` of the cycle. -/
@[simp] theorem axisEquiv_inr [NeZero L] (c : Fin L) :
    axisEquiv L (Sum.inr c) = ((2 * c.val + 1 : ℕ) : ZMod (2 * L)) := rfl

/-- The level of a vertex of the Tanner graph is the parity of its position on the cycle. -/
theorem level_eq_cast2 [NeZero L] (a : Fin L ⊕ Fin L) :
    XYZProduct.level a = cast2 L (axisEquiv L a) := by
  have h2 : (2 : ZMod 2) = 0 := by decide
  rcases a with b | c
  · change (0 : ZMod 2) = cast2 L ((2 * b.val : ℕ) : ZMod (2 * L))
    rw [map_natCast]; push_cast; rw [h2, zero_mul]
  · change (1 : ZMod 2) = cast2 L ((2 * c.val + 1 : ℕ) : ZMod (2 * L))
    rw [map_natCast]; push_cast; rw [h2, zero_mul, zero_add]

/-- Natural numbers that differ by `2L` have the same image in `ℤ_{2L}`. -/
theorem natCast_eq_of (x y : ℕ) (h : x = y ∨ x = y + 2 * L ∨ y = x + 2 * L) :
    ((x : ℕ) : ZMod (2 * L)) = (y : ZMod (2 * L)) := by
  rcases h with h | h | h
  · rw [h]
  · rw [h, Nat.cast_add, ZMod.natCast_self, add_zero]
  · rw [h, Nat.cast_add, ZMod.natCast_self, add_zero]

/-- **Neighbour sums on the Tanner graph of the cyclic repetition code** (review §4.6, L623): the
two neighbours of a vertex at position `t` of the cycle are at `t + 1` and `t - 1`. -/
theorem sum_adj_mul [NeZero L] (hL : 2 ≤ L) (f : ZMod (2 * L) → F2) (b : Fin L ⊕ Fin L) :
    ∑ a, XYZProduct.adj (ringRepCheck L hL) a b * f (axisEquiv L a) =
      f (axisEquiv L b + 1) + f (axisEquiv L b - 1) := by
  rw [Fintype.sum_sum_type]
  rcases b with b | c
  · simp only [XYZProduct.adj, zero_mul, Finset.sum_const_zero, zero_add]
    rw [sum_ringRepCheck_col hL b (fun c => f (axisEquiv L (Sum.inr c)))]
    congr 2
    · simp only [axisEquiv_inr, axisEquiv_inl]; push_cast; ring
    · simp only [axisEquiv_inr, axisEquiv_inl]
      rw [eq_sub_iff_add_eq, show ((2 * (prevF b).val + 1 : ℕ) : ZMod (2 * L)) + 1 =
        ((2 * (prevF b).val + 1 + 1 : ℕ) : ZMod (2 * L)) by push_cast; ring]
      apply natCast_eq_of
      have hb := b.isLt
      rw [prevF_val]
      split_ifs <;> omega
  · simp only [XYZProduct.adj, zero_mul, Finset.sum_const_zero, add_zero]
    rw [sum_ringRepCheck_row hL c (fun b => f (axisEquiv L (Sum.inl b))), add_comm]
    congr 2
    · simp only [axisEquiv_inr, axisEquiv_inl]
      rw [show ((2 * c.val + 1 : ℕ) : ZMod (2 * L)) + 1 =
        ((2 * c.val + 1 + 1 : ℕ) : ZMod (2 * L)) by push_cast; ring]
      apply natCast_eq_of
      have hc := c.isLt
      rw [show (nextF c).val = if c.val + 1 = L then 0 else c.val + 1 from succ_mod_eq hc]
      split_ifs <;> omega
    · simp only [axisEquiv_inr, axisEquiv_inl]; push_cast; ring

end Axis

end CycleTransfer

namespace XYZProduct

open CycleTransfer

section Chamon

variable {L₁ L₂ L₃ : ℕ} [NeZero L₁] [NeZero L₂] [NeZero L₃]

/-- The parity of a cell of the Chamon code is the parity of its site on the torus. -/
theorem parity_eq_par (y : Cell (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃)) :
    parity y = par (axisEquiv L₁ y.1) (axisEquiv L₂ y.2.1) (axisEquiv L₃ y.2.2) := by
  simp only [parity, par, level_eq_cast2]

variable (L₁ L₂ L₃) in
/-- A function on the generators of the Chamon code, extended by zero to the sites of the torus
(review §4.6, L617–623). -/
def extendCheck :
    (Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃) → F2) →ₗ[F2]
      (ZMod (2 * L₁) → ZMod (2 * L₂) → ZMod (2 * L₃) → F2) where
  toFun c i j k :=
    if h : parity ((axisEquiv L₁).symm i, (axisEquiv L₂).symm j, (axisEquiv L₃).symm k) = 1 then
      c ⟨_, h⟩ else 0
  map_add' c c' := by funext i j k; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' a c := by funext i j k; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp

/-- The extension by zero at the site of a cell (review §4.6, L617–623). -/
theorem extendCheck_apply (c : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃) → F2)
    (y : Cell (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃)) :
    extendCheck L₁ L₂ L₃ c (axisEquiv L₁ y.1) (axisEquiv L₂ y.2.1) (axisEquiv L₃ y.2.2) =
      if h : parity y = 1 then c ⟨y, h⟩ else 0 := by
  simp [extendCheck]

/-- The extension by zero is supported on the odd sites. -/
theorem extendCheck_mem_supp
    (c : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃) → F2) :
    extendCheck L₁ L₂ L₃ c ∈ supp L₁ L₂ L₃ 1 := by
  intro i j k h
  obtain ⟨a, rfl⟩ := (axisEquiv L₁).surjective i
  obtain ⟨b, rfl⟩ := (axisEquiv L₂).surjective j
  obtain ⟨d, rfl⟩ := (axisEquiv L₃).surjective k
  rw [extendCheck_apply (y := (a, b, d)), dite_eq_right]
  rwa [parity_eq_par]

/-- A sum over the generators is a sum over all cells of the extension by zero. -/
theorem sum_check_mul (c : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃) → F2)
    (g : Cell (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃) → F2) :
    ∑ x : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃), c x * g x.val =
      ∑ y, extendCheck L₁ L₂ L₃ c (axisEquiv L₁ y.1) (axisEquiv L₂ y.2.1)
        (axisEquiv L₃ y.2.2) * g y := by
  simp only [extendCheck_apply]
  conv_rhs => rw [← Fintype.sum_subtype_add_sum_subtype (fun y => parity y = 1)]
  rw [Finset.sum_eq_zero (fun (y : {y : Cell (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃)
    (Fin L₃) // ¬parity y = 1}) _ => by rw [dite_eq_right y.property, zero_mul]), add_zero]
  exact Finset.sum_congr rfl fun x _ => by rw [dite_eq_left x.property]

/-- The `X`-part of the generators of the Chamon code at a cell is the shift sum along axis `1`
of the extended coefficients (review §4.6, L617–623). -/
theorem sum_dir₁ (h₁ : 2 ≤ L₁)
    (c : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃) → F2)
    (q : Cell (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃)) :
    ∑ x : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃),
        c x * dir₁ (ringRepCheck L₁ h₁) x.val q =
      extendCheck L₁ L₂ L₃ c (axisEquiv L₁ q.1 + 1) (axisEquiv L₂ q.2.1) (axisEquiv L₃ q.2.2) +
      extendCheck L₁ L₂ L₃ c (axisEquiv L₁ q.1 - 1) (axisEquiv L₂ q.2.1) (axisEquiv L₃ q.2.2) := by
  rw [sum_check_mul c (fun y => dir₁ (ringRepCheck L₁ h₁) y q), Fintype.sum_prod_type,
    ← sum_adj_mul h₁ (fun t =>
    extendCheck L₁ L₂ L₃ c t (axisEquiv L₂ q.2.1) (axisEquiv L₃ q.2.2)) q.1]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single q.2 (fun p hp => by simp [dir₁, hp])]
  simp [dir₁, mul_comm]

/-- The `Y`-direction sum of the generators at a cell is the shift sum along axis `2` of
the extended coefficients (review §4.6, L617–623). -/
theorem sum_dir₂ (h₂ : 2 ≤ L₂)
    (c : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃) → F2)
    (q : Cell (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃)) :
    ∑ x : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃),
        c x * dir₂ (ringRepCheck L₂ h₂) x.val q =
      extendCheck L₁ L₂ L₃ c (axisEquiv L₁ q.1) (axisEquiv L₂ q.2.1 + 1) (axisEquiv L₃ q.2.2) +
      extendCheck L₁ L₂ L₃ c (axisEquiv L₁ q.1) (axisEquiv L₂ q.2.1 - 1) (axisEquiv L₃ q.2.2) := by
  rw [sum_check_mul c (fun y => dir₂ (ringRepCheck L₂ h₂) y q), Fintype.sum_prod_type,
    Fintype.sum_eq_single q.1 (fun a ha => Finset.sum_eq_zero fun p _ => by simp [dir₂, ha]),
    Fintype.sum_prod_type,
    ← sum_adj_mul h₂ (fun t => extendCheck L₁ L₂ L₃ c (axisEquiv L₁ q.1) t
      (axisEquiv L₃ q.2.2)) q.2.1]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Fintype.sum_eq_single q.2.2 (fun d hd => by simp [dir₂, hd])]
  simp [dir₂, mul_comm]

/-- The `Z`-direction sum of the generators at a cell is the shift sum along axis `3` of
the extended coefficients (review §4.6, L617–623). -/
theorem sum_dir₃ (h₃ : 2 ≤ L₃)
    (c : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃) → F2)
    (q : Cell (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃)) :
    ∑ x : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃),
        c x * dir₃ (ringRepCheck L₃ h₃) x.val q =
      extendCheck L₁ L₂ L₃ c (axisEquiv L₁ q.1) (axisEquiv L₂ q.2.1) (axisEquiv L₃ q.2.2 + 1) +
      extendCheck L₁ L₂ L₃ c (axisEquiv L₁ q.1) (axisEquiv L₂ q.2.1) (axisEquiv L₃ q.2.2 - 1) := by
  rw [sum_check_mul c (fun y => dir₃ (ringRepCheck L₃ h₃) y q), Fintype.sum_prod_type,
    Fintype.sum_eq_single q.1 (fun a ha => Finset.sum_eq_zero fun p _ => by simp [dir₃, ha]),
    Fintype.sum_prod_type,
    Fintype.sum_eq_single q.2.1 (fun b hb => Finset.sum_eq_zero fun d _ => by simp [dir₃, hb]),
    ← sum_adj_mul h₃ (fun t => extendCheck L₁ L₂ L₃ c (axisEquiv L₁ q.1)
      (axisEquiv L₂ q.2.1) t) q.2.2]
  refine Finset.sum_congr rfl fun d _ => ?_
  simp [dir₃, mul_comm]

omit [NeZero L₁] [NeZero L₂] [NeZero L₃] in
/-- The `X`-part of a product of generators of an XYZ product (review §4.6, L617–620). -/
theorem genMap_inl (H₁ : Matrix (Fin L₁) (Fin L₁) F2) (H₂ : Matrix (Fin L₂) (Fin L₂) F2)
    (H₃ : Matrix (Fin L₃) (Fin L₃) F2)
    (c : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃) → F2)
    (q : Qubit (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃)) :
    genMap H₁ H₂ H₃ c (Sum.inl q) =
      (∑ x : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃),
          c x * dir₁ H₁ x.val q.val) +
      ∑ x : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃),
          c x * dir₂ H₂ x.val q.val := by
  simp only [genMap, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, gen,
    Symp.mk, Sum.elim_inl, smul_eq_mul, mul_add, Finset.sum_add_distrib]

omit [NeZero L₁] [NeZero L₂] [NeZero L₃] in
/-- The `Z`-part of a product of generators of an XYZ product (review §4.6, L617–620). -/
theorem genMap_inr (H₁ : Matrix (Fin L₁) (Fin L₁) F2) (H₂ : Matrix (Fin L₂) (Fin L₂) F2)
    (H₃ : Matrix (Fin L₃) (Fin L₃) F2)
    (c : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃) → F2)
    (q : Qubit (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃)) :
    genMap H₁ H₂ H₃ c (Sum.inr q) =
      (∑ x : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃),
          c x * dir₂ H₂ x.val q.val) +
      ∑ x : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃),
          c x * dir₃ H₃ x.val q.val := by
  simp only [genMap, Fintype.linearCombination_apply, Finset.sum_apply, Pi.smul_apply, gen,
    Symp.mk, Sum.elim_inr, smul_eq_mul, mul_add, Finset.sum_add_distrib]

/-- **Relations of the Chamon code are odd solutions on the torus** (review §4.6, L617–623;
Bravyi–Leemhuis–Terhal, arXiv:1006.4871): a combination `c` of generators is trivial exactly
when its extension by zero satisfies `X r = Y r = Z r` on the torus. -/
theorem mem_ker_genMap_iff (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃)
    (c : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃) → F2) :
    c ∈ LinearMap.ker (genMap (ringRepCheck L₁ h₁) (ringRepCheck L₂ h₂) (ringRepCheck L₃ h₃)) ↔
      extendCheck L₁ L₂ L₃ c ∈ torusSol L₁ L₂ L₃ := by
  set R := extendCheck L₁ L₂ L₃ c
  have hR := extendCheck_mem_supp c
  rw [LinearMap.mem_ker, mem_torusSol_iff]
  constructor
  · intro hc
    have key : ∀ q : Qubit (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃),
        genMap (ringRepCheck L₁ h₁) (ringRepCheck L₂ h₂) (ringRepCheck L₃ h₃) c (Sum.inl q) = 0 ∧
        genMap (ringRepCheck L₁ h₁) (ringRepCheck L₂ h₂) (ringRepCheck L₃ h₃) c (Sum.inr q) = 0 :=
      fun q => ⟨congrFun hc _, congrFun hc _⟩
    have hodd : ∀ i j k, par i j k = 1 →
        R (i + 1) j k = 0 ∧ R (i - 1) j k = 0 ∧ R i (j + 1) k = 0 ∧ R i (j - 1) k = 0 ∧
          R i j (k + 1) = 0 ∧ R i j (k - 1) = 0 := by
      intro i j k h
      refine ⟨hR _ _ _ ?_, hR _ _ _ ?_, hR _ _ _ ?_, hR _ _ _ ?_, hR _ _ _ ?_, hR _ _ _ ?_⟩ <;>
      · simp only [par, cast2_add_one, cast2_sub_one] at h ⊢
        grind
    refine ⟨fun i j k => ?_, fun i j k => ?_⟩
    · obtain ⟨a, rfl⟩ := (axisEquiv L₁).surjective i
      obtain ⟨b, rfl⟩ := (axisEquiv L₂).surjective j
      obtain ⟨d, rfl⟩ := (axisEquiv L₃).surjective k
      rcases zmod2_eq_zero_or_one (parity ((a, b, d) :
        Cell (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃))) with hp | hp
      · have h := (key ⟨(a, b, d), hp⟩).1
        rw [genMap_inl, sum_dir₁ h₁, sum_dir₂ h₂] at h
        exact eq_of_add_eq_zero h
      · rw [parity_eq_par] at hp
        obtain ⟨e1, e2, e3, e4, -, -⟩ := hodd _ _ _ hp
        simp only [R] at e1 e2 e3 e4 ⊢
        rw [e1, e2, e3, e4]
    · obtain ⟨a, rfl⟩ := (axisEquiv L₁).surjective i
      obtain ⟨b, rfl⟩ := (axisEquiv L₂).surjective j
      obtain ⟨d, rfl⟩ := (axisEquiv L₃).surjective k
      rcases zmod2_eq_zero_or_one (parity ((a, b, d) :
        Cell (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃))) with hp | hp
      · have h := (key ⟨(a, b, d), hp⟩).2
        rw [genMap_inr, sum_dir₂ h₂, sum_dir₃ h₃] at h
        exact eq_of_add_eq_zero h
      · rw [parity_eq_par] at hp
        obtain ⟨-, -, e3, e4, e5, e6⟩ := hodd _ _ _ hp
        simp only [R] at e3 e4 e5 e6 ⊢
        rw [e3, e4, e5, e6]
  · rintro ⟨ha, hb⟩
    funext v
    rcases v with q | q
    · rw [genMap_inl, sum_dir₁ h₁, sum_dir₂ h₂, ha, CycleTransfer.add_self_eq_zero]; rfl
    · rw [genMap_inr, sum_dir₂ h₂, sum_dir₃ h₃, hb, CycleTransfer.add_self_eq_zero]; rfl

/-- The extension by zero is injective. -/
theorem extendCheck_injective :
    Function.Injective (extendCheck L₁ L₂ L₃) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro c hc
  funext x
  have h := congrFun (congrFun (congrFun hc (axisEquiv L₁ x.val.1)) (axisEquiv L₂ x.val.2.1))
    (axisEquiv L₃ x.val.2.2)
  rw [extendCheck_apply, dite_eq_left x.property] at h
  exact h

/-- **The relations of the Chamon code** are the odd solutions on the torus (review §4.6,
L617–623; Bravyi–Leemhuis–Terhal, arXiv:1006.4871). -/
theorem map_ker_genMap (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    (LinearMap.ker (genMap (ringRepCheck L₁ h₁) (ringRepCheck L₂ h₂)
      (ringRepCheck L₃ h₃))).map (extendCheck L₁ L₂ L₃) = oddSol L₁ L₂ L₃ := by
  apply le_antisymm
  · rintro _ ⟨c, hc, rfl⟩
    exact ⟨(mem_ker_genMap_iff h₁ h₂ h₃ c).mp hc, extendCheck_mem_supp c⟩
  · rintro r ⟨hr, hsupp⟩
    let c : Check (Fin L₁) (Fin L₁) (Fin L₂) (Fin L₂) (Fin L₃) (Fin L₃) → F2 :=
      fun x => r (axisEquiv L₁ x.val.1) (axisEquiv L₂ x.val.2.1) (axisEquiv L₃ x.val.2.2)
    have hext : extendCheck L₁ L₂ L₃ c = r := by
      funext i j k
      obtain ⟨a, rfl⟩ := (axisEquiv L₁).surjective i
      obtain ⟨b, rfl⟩ := (axisEquiv L₂).surjective j
      obtain ⟨d, rfl⟩ := (axisEquiv L₃).surjective k
      rw [extendCheck_apply (y := (a, b, d))]
      split_ifs with hp
      · rfl
      · rw [parity_eq_par] at hp
        exact (hsupp _ _ _ hp).symm
    refine ⟨c, ?_, hext⟩
    rw [SetLike.mem_coe, mem_ker_genMap_iff h₁ h₂ h₃, hext]
    exact hr

/-- **The Chamon code encodes `4 gcd(L₁, L₂, L₃)` logical qubits** (Bravyi–Leemhuis–Terhal,
arXiv:1006.4871; Breuckmann–Eberhardt, arXiv:2103.06309v2, §4.6, L623): the XYZ product of the
cyclic repetition codes of lengths `L₁, L₂, L₃ ≥ 2`, on the `2L₁ × 2L₂ × 2L₃` torus. -/
theorem numLogical_chamon (L₁ L₂ L₃ : ℕ) (h₁ : 2 ≤ L₁) (h₂ : 2 ≤ L₂) (h₃ : 2 ≤ L₃) :
    (chamon L₁ L₂ L₃ h₁ h₂ h₃).numLogical = 4 * Nat.gcd (Nat.gcd L₁ L₂) L₃ := by
  have : NeZero L₁ := ⟨by omega⟩
  have : NeZero L₂ := ⟨by omega⟩
  have : NeZero L₃ := ⟨by omega⟩
  rw [numLogical_chamon_eq_finrank_relations, ← finrank_oddSol, ← map_ker_genMap h₁ h₂ h₃]
  exact (Submodule.equivMapOfInjective _ extendCheck_injective _).finrank_eq

end Chamon

end XYZProduct
