/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.Classical.Designs.MacNeish

/-!
# The Bose–Shrikhande–Parker theorem on orthogonal Latin squares

Euler conjectured in 1782 that no pair of mutually orthogonal Latin squares (`HasMOLS n 2`) exists
for any order `n ≡ 2 (mod 4)`. Tarry (1900) confirmed nonexistence for `n = 6`, and
`LatinSquares.not_hasMOLS_two_two` rules out `n = 2`. Bose, Shrikhande, and Parker (1960) disproved
Euler's conjecture for every other order: `HasMOLS n 2` holds for all `n ≠ 2, 6`.

## Proof outline

1. **Idempotent pairs of orders `4` and `5`** (`idemFour`, `idemFive`): explicit pairs `(I₁, I₂)`
   of orthogonal Latin squares satisfying `I₁ x x = x` and `I₂ x x = x` (from `GF(4)` and
   `ZMod 5`).
2. **Truncated transversal design construction** (`HasMOLS.four_mul_add`): given `HasMOLS m 3`,
   `HasMOLS u 2`, and `u ≤ m`, taking the transversal design `TD(5, m)` from `LatinSquares.word`,
   truncating its fifth group to size `u`, filling blocks of size `4` and `5` with idempotent pairs,
   and filling each group with a pair of order `m` or `u` produces `HasMOLS (4 * m + u) 2`.
3. **Linear cyclic starter construction** (`hasMOLS_two_of_linearCyclicStarter`): given a modulus
   `m`, `r` infinity points with `HasMOLS r 2`, units `α, α - 1, β, β - 1, β - α` in `ZMod m`,
   disjoint injective arrays `U, V : Fin r → ZMod m`, and a permutation `p : Equiv.Perm (Fin r)`
   matching the `2r` missing differences, a cyclic linear construction on `ZMod m ⊕ Fin r` produces
   `HasMOLS (m + r) 2`. Nine small starters settle `n ∈ {10, 14, 18, 22, 26, 34, 38, 46, 58}`.
4. **Induction** (`hasMOLS_two_of_ne_two_ne_six`): combining MacNeish's theorem (`n % 4 ≠ 2`),
   products, the nine starters, and `4 * m + u` (with `Nat.Coprime m 6` giving `HasMOLS m 3` for
   all `n ≥ 130` via a 4-integer window) establishes `HasMOLS n 2` for every `n ≠ 2, 6`.

## References

* R. C. Bose, S. S. Shrikhande, and E. T. Parker, *Further results on the construction of mutually
  orthogonal Latin squares and the falsity of Euler's conjecture*, Canad. J. Math. 12 (1960),
  189–203.
* D. R. Stinson, *Combinatorial Designs: Constructions and Analysis*, Springer (2004), Ch. 6.
-/

open Finset

namespace LatinSquares

/-! ### Helper for two-element families -/

private theorem Orthogonal.symm {α : Type*} {L₁ L₂ : α → α → α} (h : Orthogonal L₁ L₂) :
    Orthogonal L₂ L₁ :=
  (Equiv.prodComm α α).bijective.comp h

private theorem hasMOLS_two_of_pair {α : Type} [Fintype α] {n : ℕ}
    (hcard : Fintype.card α = n) (L₁ L₂ : α → α → α)
    (hL₁ : IsLatin L₁) (hL₂ : IsLatin L₂) (hO : Orthogonal L₁ L₂) :
    HasMOLS n 2 := by
  refine ⟨α, inferInstance, fun i => if i = 0 then L₁ else L₂, hcard, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa using hL₁
    · simpa using hL₂
  · intro a b hab
    fin_cases a <;> fin_cases b
    · exact absurd rfl hab
    · exact hO
    · exact hO.symm
    · exact absurd rfl hab

/-! ### Idempotent orthogonal Latin squares of orders 4 and 5 -/

section Idempotent

/-- An idempotent pair of orthogonal Latin squares on `α`. -/
private structure IdemMOLS2 (α : Type*) where
  L₁ : α → α → α
  L₂ : α → α → α
  latin₁ : IsLatin L₁
  latin₂ : IsLatin L₂
  orth : Orthogonal L₁ L₂
  idem₁ : ∀ x, L₁ x x = x
  idem₂ : ∀ x, L₂ x x = x

private theorem IdemMOLS2.L₁_ne_left {α : Type*} (I : IdemMOLS2 α) {x y : α} (h : x ≠ y) :
    I.L₁ x y ≠ x := by
  intro heq
  exact h (I.latin₁.1 x |>.1 (I.idem₁ x |>.trans heq.symm))

private theorem IdemMOLS2.L₁_ne_right {α : Type*} (I : IdemMOLS2 α) {x y : α} (h : x ≠ y) :
    I.L₁ x y ≠ y := by
  intro heq
  exact h (I.latin₁.2 y |>.1 (heq.trans (I.idem₁ y).symm))

private theorem IdemMOLS2.L₂_ne_left {α : Type*} (I : IdemMOLS2 α) {x y : α} (h : x ≠ y) :
    I.L₂ x y ≠ x := by
  intro heq
  exact h (I.latin₂.1 x |>.1 (I.idem₂ x |>.trans heq.symm))

private theorem IdemMOLS2.L₂_ne_right {α : Type*} (I : IdemMOLS2 α) {x y : α} (h : x ≠ y) :
    I.L₂ x y ≠ y := by
  intro heq
  exact h (I.latin₂.2 y |>.1 (heq.trans (I.idem₂ y).symm))

private theorem IdemMOLS2.L₁_ne_L₂ {α : Type*} (I : IdemMOLS2 α) {x y : α} (h : x ≠ y) :
    I.L₁ x y ≠ I.L₂ x y := by
  intro heq
  have hp : (I.L₁ x y, I.L₂ x y) =
      (I.L₁ (I.L₁ x y) (I.L₁ x y), I.L₂ (I.L₁ x y) (I.L₁ x y)) := by
    rw [I.idem₁, I.idem₂, heq]
  have hxy := I.orth.1 (a₁ := (x, y)) (a₂ := (I.L₁ x y, I.L₁ x y)) hp
  simp only [Prod.mk.injEq] at hxy
  exact h (hxy.1.trans hxy.2.symm)

private def IdemMOLS2.equiv {α β : Type*} (I : IdemMOLS2 α) (e : α ≃ β) : IdemMOLS2 β where
  L₁ x y := e (I.L₁ (e.symm x) (e.symm y))
  L₂ x y := e (I.L₂ (e.symm x) (e.symm y))
  latin₁ :=
    ⟨fun x => e.bijective.comp ((I.latin₁.1 (e.symm x)).comp e.symm.bijective),
     fun y => e.bijective.comp ((I.latin₁.2 (e.symm y)).comp e.symm.bijective)⟩
  latin₂ :=
    ⟨fun x => e.bijective.comp ((I.latin₂.1 (e.symm x)).comp e.symm.bijective),
     fun y => e.bijective.comp ((I.latin₂.2 (e.symm y)).comp e.symm.bijective)⟩
  orth :=
    (e.bijective.prodMap e.bijective).comp
      (I.orth.comp (e.symm.bijective.prodMap e.symm.bijective))
  idem₁ x := by rw [I.idem₁, e.apply_symm_apply]
  idem₂ x := by rw [I.idem₂, e.apply_symm_apply]

/-- `GF(4)` addition on `Fin 4` (bitwise XOR). -/
private def gf4Add (a b : Fin 4) : Fin 4 :=
  ⟨a.val ^^^ b.val, by fin_cases a <;> fin_cases b <;> decide⟩

/-- Multiplication by `ω` in `GF(4)` on `Fin 4`. -/
private def gf4MulW : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 2
  | 2 => 3
  | 3 => 1

/-- Multiplication by `ω²` in `GF(4)` on `Fin 4`. -/
private def gf4MulW2 : Fin 4 → Fin 4
  | 0 => 0
  | 1 => 3
  | 2 => 1
  | 3 => 2

private def idem4L₁ (a b : Fin 4) : Fin 4 := gf4Add (gf4MulW a) (gf4MulW2 b)
private def idem4L₂ (a b : Fin 4) : Fin 4 := gf4Add (gf4MulW2 a) (gf4MulW b)

private theorem idem4_latin₁ : IsLatin idem4L₁ :=
  ⟨fun x => Finite.injective_iff_bijective.1 (by revert x; decide),
   fun y => Finite.injective_iff_bijective.1 (by revert y; decide)⟩

private theorem idem4_latin₂ : IsLatin idem4L₂ :=
  ⟨fun x => Finite.injective_iff_bijective.1 (by revert x; decide),
   fun y => Finite.injective_iff_bijective.1 (by revert y; decide)⟩

private theorem idem4_orth : Orthogonal idem4L₁ idem4L₂ :=
  Finite.injective_iff_bijective.1 (by decide)

/-- Idempotent pair of orthogonal Latin squares of order `4` (from `GF(4)`). -/
private def idemMOLS2Four : IdemMOLS2 (Fin 4) where
  L₁ := idem4L₁
  L₂ := idem4L₂
  latin₁ := idem4_latin₁
  latin₂ := idem4_latin₂
  orth := idem4_orth
  idem₁ := by decide
  idem₂ := by decide

private def idem5L₁ (a b : ZMod 5) : ZMod 5 := 2 * a + 4 * b
private def idem5L₂ (a b : ZMod 5) : ZMod 5 := 3 * a + 3 * b

private theorem idem5_latin₁ : IsLatin idem5L₁ :=
  ⟨fun x => Finite.injective_iff_bijective.1 (by revert x; decide),
   fun y => Finite.injective_iff_bijective.1 (by revert y; decide)⟩

private theorem idem5_latin₂ : IsLatin idem5L₂ :=
  ⟨fun x => Finite.injective_iff_bijective.1 (by revert x; decide),
   fun y => Finite.injective_iff_bijective.1 (by revert y; decide)⟩

private theorem idem5_orth : Orthogonal idem5L₁ idem5L₂ :=
  Finite.injective_iff_bijective.1 (by decide)

/-- Idempotent pair of orthogonal Latin squares of order `5` (from `ZMod 5`). -/
private def idemMOLS2Five : IdemMOLS2 (ZMod 5) where
  L₁ := idem5L₁
  L₂ := idem5L₂
  latin₁ := idem5_latin₁
  latin₂ := idem5_latin₂
  orth := idem5_orth
  idem₁ := by decide
  idem₂ := by decide

/-- Equivalence `Fin 4 ≃ Bool ⊕ Fin 2`. -/
private def equivFour : Fin 4 ≃ Bool ⊕ Fin 2 where
  toFun
    | 0 => Sum.inl false
    | 1 => Sum.inl true
    | 2 => Sum.inr 0
    | 3 => Sum.inr 1
  invFun
    | Sum.inl false => 0
    | Sum.inl true => 1
    | Sum.inr 0 => 2
    | Sum.inr 1 => 3
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by
    rcases x with (_ | _) | j
    · rfl
    · rfl
    · fin_cases j <;> rfl

/-- Equivalence `ZMod 5 ≃ Bool ⊕ Fin 3`. -/
private def equivFive : ZMod 5 ≃ Bool ⊕ Fin 3 where
  toFun x :=
    match x.val with
    | 0 => Sum.inl false
    | 1 => Sum.inl true
    | 2 => Sum.inr 0
    | 3 => Sum.inr 1
    | _ => Sum.inr 2
  invFun
    | Sum.inl false => 0
    | Sum.inl true => 1
    | Sum.inr 0 => 2
    | Sum.inr 1 => 3
    | Sum.inr 2 => 4
  left_inv x := by fin_cases x <;> rfl
  right_inv x := by
    rcases x with (_ | _) | j
    · rfl
    · rfl
    · fin_cases j <;> rfl

private def idemFour : IdemMOLS2 (Bool ⊕ Fin 2) := idemMOLS2Four.equiv equivFour
private def idemFive : IdemMOLS2 (Bool ⊕ Fin 3) := idemMOLS2Five.equiv equivFive

end Idempotent

/-! ### Truncated transversal design `TD(5, m)` → `HasMOLS (4 * m + u) 2` -/

section TruncatedTD

/-- Embed the 4 non-truncated group labels `Bool ⊕ Fin 2` into `Bool ⊕ Fin 3`. -/
private def embFour : Bool ⊕ Fin 2 → Bool ⊕ Fin 3
  | Sum.inl b => Sum.inl b
  | Sum.inr j => Sum.inr j.castSucc

private theorem embFour_injective : Function.Injective embFour := by
  intro a b h
  rcases a with b₁ | j₁ <;> rcases b with b₂ | j₂
  · exact congrArg Sum.inl (Sum.inl.inj h)
  · exact nomatch h
  · exact nomatch h
  · exact congrArg Sum.inr (Fin.castSucc_injective 2 (Sum.inr.inj h))

private theorem embFour_ne_last (g : Bool ⊕ Fin 2) : embFour g ≠ Sum.inr 2 := by
  rcases g with b | j
  · simp [embFour]
  · fin_cases j <;> decide

/-- Inverse of `embFour` on group labels other than `Sum.inr 2`. -/
private def unembFour : (g : Bool ⊕ Fin 3) → g ≠ Sum.inr 2 → Bool ⊕ Fin 2
  | Sum.inl b, _ => Sum.inl b
  | Sum.inr 0, _ => Sum.inr 0
  | Sum.inr 1, _ => Sum.inr 1
  | Sum.inr 2, h => absurd rfl h

private theorem embFour_unembFour {g : Bool ⊕ Fin 3} (hg : g ≠ Sum.inr 2) :
    embFour (unembFour g hg) = g := by
  rcases g with b | j
  · rfl
  · fin_cases j
    · rfl
    · rfl
    · exact absurd rfl hg

/-- Data for a truncated transversal design `TD(5, m)` with fifth group truncated to `β ↪ α`. -/
private structure TD5Ctx where
  α : Type
  β : Type
  [fα : Fintype α]
  [fβ : Fintype β]
  [dα : DecidableEq α]
  [dβ : DecidableEq β]
  L : Fin 3 → α → α → α
  M : Fin 2 → β → β → β
  hL : ∀ a, IsLatin (L a)
  hLo : ∀ a b, a ≠ b → Orthogonal (L a) (L b)
  hM : ∀ a, IsLatin (M a)
  hMo : ∀ a b, a ≠ b → Orthogonal (M a) (M b)
  ι : β ↪ α

attribute [instance] TD5Ctx.fα TD5Ctx.fβ TD5Ctx.dα TD5Ctx.dβ

private abbrev TD5Ctx.V (C : TD5Ctx) : Type := ((Bool ⊕ Fin 2) × C.α) ⊕ C.β

private def TD5Ctx.grp (C : TD5Ctx) : C.V → Bool ⊕ Fin 3
  | Sum.inl (g, _) => embFour g
  | Sum.inr _ => Sum.inr 2

private def TD5Ctx.coord (C : TD5Ctx) : C.V → C.α
  | Sum.inl (_, a) => a
  | Sum.inr b => C.ι b

private theorem TD5Ctx.V_ext (C : TD5Ctx) {x y : C.V}
    (hg : C.grp x = C.grp y) (hc : C.coord x = C.coord y) : x = y := by
  rcases x with ⟨g₁, a₁⟩ | b₁ <;> rcases y with ⟨g₂, a₂⟩ | b₂
  · exact congrArg Sum.inl (Prod.ext (embFour_injective hg) hc)
  · exact absurd hg (embFour_ne_last g₁)
  · exact absurd hg.symm (embFour_ne_last g₂)
  · exact congrArg Sum.inr (C.ι.injective hc)

private theorem TD5Ctx.pairBij (C : TD5Ctx) {g₁ g₂ : Bool ⊕ Fin 3} (hne : g₁ ≠ g₂) :
    Function.Bijective (fun p : C.α × C.α => (word C.L p g₁, word C.L p g₂)) := by
  refine Finite.injective_iff_bijective.1 fun p p' hp => ?_
  simp only [Prod.mk.injEq] at hp
  exact eq_of_agree_two C.hL C.hLo hne hp.1 hp.2

private noncomputable def TD5Ctx.blk (C : TD5Ctx) (x y : C.V) (h : C.grp x ≠ C.grp y) :
    C.α × C.α :=
  Classical.choose ((C.pairBij h).2 (C.coord x, C.coord y))

private theorem TD5Ctx.blk_spec (C : TD5Ctx) {x y : C.V} (h : C.grp x ≠ C.grp y) :
    word C.L (C.blk x y h) (C.grp x) = C.coord x ∧
      word C.L (C.blk x y h) (C.grp y) = C.coord y :=
  Prod.mk.inj (Classical.choose_spec ((C.pairBij h).2 (C.coord x, C.coord y)))

private theorem TD5Ctx.blk_unique (C : TD5Ctx) {p : C.α × C.α} {x y : C.V}
    (h : C.grp x ≠ C.grp y)
    (hx : word C.L p (C.grp x) = C.coord x) (hy : word C.L p (C.grp y) = C.coord y) :
    p = C.blk x y h :=
  (C.pairBij h).1 (Prod.ext (hx.trans (C.blk_spec h).1.symm) (hy.trans (C.blk_spec h).2.symm))

private theorem TD5Ctx.grp_ne_last_of_miss (C : TD5Ctx) {p : C.α × C.α} {v : C.V}
    (hv : word C.L p (C.grp v) = C.coord v)
    (hmiss : ¬ ∃ b : C.β, C.ι b = word C.L p (Sum.inr 2)) :
    C.grp v ≠ Sum.inr 2 := by
  intro hg
  rcases v with ⟨g, _⟩ | b
  · exact embFour_ne_last g hg
  · exact hmiss ⟨b, hv.symm⟩

private noncomputable def TD5Ctx.pt5 (C : TD5Ctx) (p : C.α × C.α)
    (hp : ∃ b : C.β, C.ι b = word C.L p (Sum.inr 2)) (g : Bool ⊕ Fin 3) : C.V :=
  if hg : g = Sum.inr 2 then Sum.inr (Classical.choose hp)
  else Sum.inl (unembFour g hg, word C.L p g)

private theorem TD5Ctx.pt5_grp (C : TD5Ctx) (p : C.α × C.α)
    (hp : ∃ b : C.β, C.ι b = word C.L p (Sum.inr 2)) (g : Bool ⊕ Fin 3) :
    C.grp (C.pt5 p hp g) = g := by
  by_cases hg : g = Sum.inr 2
  · subst hg; simp [TD5Ctx.pt5, TD5Ctx.grp]
  · simp [TD5Ctx.pt5, hg, TD5Ctx.grp, embFour_unembFour]

private theorem TD5Ctx.pt5_coord (C : TD5Ctx) (p : C.α × C.α)
    (hp : ∃ b : C.β, C.ι b = word C.L p (Sum.inr 2)) (g : Bool ⊕ Fin 3) :
    C.coord (C.pt5 p hp g) = word C.L p g := by
  by_cases hg : g = Sum.inr 2
  · subst hg; simp [TD5Ctx.pt5, TD5Ctx.coord, Classical.choose_spec hp]
  · simp [TD5Ctx.pt5, hg, TD5Ctx.coord]

private def TD5Ctx.pt4 (C : TD5Ctx) (p : C.α × C.α) (g : Bool ⊕ Fin 2) : C.V :=
  Sum.inl (g, word C.L p (embFour g))

private theorem TD5Ctx.pt4_grp (C : TD5Ctx) (p : C.α × C.α) (g : Bool ⊕ Fin 2) :
    C.grp (C.pt4 p g) = embFour g := rfl

private theorem TD5Ctx.pt4_coord (C : TD5Ctx) (p : C.α × C.α) (g : Bool ⊕ Fin 2) :
    C.coord (C.pt4 p g) = word C.L p (embFour g) := rfl

private noncomputable def TD5Ctx.sq (C : TD5Ctx) (s : Bool) (x y : C.V) : C.V := by
  classical
  exact if h : C.grp x = C.grp y then
    match x, y with
    | Sum.inl (g, a₁), Sum.inl (_, a₂) => Sum.inl (g, C.L (if s then 1 else 0) a₁ a₂)
    | Sum.inr b₁, Sum.inr b₂ => Sum.inr (C.M (if s then 1 else 0) b₁ b₂)
    | Sum.inl (g, _), Sum.inr _ => absurd h (embFour_ne_last g)
    | Sum.inr _, Sum.inl (g, _) => absurd h.symm (embFour_ne_last g)
  else
    let p := C.blk x y h
    if hp : ∃ b : C.β, C.ι b = word C.L p (Sum.inr 2) then
      C.pt5 p hp (if s then idemFive.L₂ (C.grp x) (C.grp y) else idemFive.L₁ (C.grp x) (C.grp y))
    else
      have hx : C.grp x ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h).1 hp
      have hy : C.grp y ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h).2 hp
      C.pt4 p (if s then idemFour.L₂ (unembFour (C.grp x) hx) (unembFour (C.grp y) hy)
               else idemFour.L₁ (unembFour (C.grp x) hx) (unembFour (C.grp y) hy))

private theorem TD5Ctx.sq_same_inl (C : TD5Ctx) (s : Bool) (g : Bool ⊕ Fin 2) (a₁ a₂ : C.α) :
    C.sq s (Sum.inl (g, a₁)) (Sum.inl (g, a₂)) = Sum.inl (g, C.L (if s then 1 else 0) a₁ a₂) := by
  have h : C.grp (Sum.inl (g, a₁)) = C.grp (Sum.inl (g, a₂)) := rfl
  simp only [TD5Ctx.sq, h, ↓reduceDIte]

private theorem TD5Ctx.sq_same_inr (C : TD5Ctx) (s : Bool) (b₁ b₂ : C.β) :
    C.sq s (Sum.inr b₁) (Sum.inr b₂) = Sum.inr (C.M (if s then 1 else 0) b₁ b₂) := by
  have h : C.grp (Sum.inr b₁) = C.grp (Sum.inr b₂) := rfl
  simp only [TD5Ctx.sq, h, ↓reduceDIte]

private theorem TD5Ctx.sq_diff_hit (C : TD5Ctx) (s : Bool) {x y : C.V}
    (h : C.grp x ≠ C.grp y) (hp : ∃ b : C.β, C.ι b = word C.L (C.blk x y h) (Sum.inr 2)) :
    C.sq s x y = C.pt5 (C.blk x y h) hp
      (if s then idemFive.L₂ (C.grp x) (C.grp y) else idemFive.L₁ (C.grp x) (C.grp y)) := by
  simp only [TD5Ctx.sq, h, hp, ↓reduceDIte]

private theorem TD5Ctx.sq_diff_miss (C : TD5Ctx) (s : Bool) {x y : C.V}
    (h : C.grp x ≠ C.grp y) (hp : ¬ ∃ b : C.β, C.ι b = word C.L (C.blk x y h) (Sum.inr 2)) :
    C.sq s x y = C.pt4 (C.blk x y h)
      (if s then idemFour.L₂ (unembFour (C.grp x) (C.grp_ne_last_of_miss (C.blk_spec h).1 hp))
        (unembFour (C.grp y) (C.grp_ne_last_of_miss (C.blk_spec h).2 hp))
       else idemFour.L₁ (unembFour (C.grp x) (C.grp_ne_last_of_miss (C.blk_spec h).1 hp))
        (unembFour (C.grp y) (C.grp_ne_last_of_miss (C.blk_spec h).2 hp))) := by
  simp only [TD5Ctx.sq, h, hp, ↓reduceDIte]

private theorem TD5Ctx.sq_same_grp (C : TD5Ctx) (s : Bool) {x y : C.V}
    (h : C.grp x = C.grp y) : C.grp (C.sq s x y) = C.grp x := by
  rcases x with ⟨g₁, a₁⟩ | b₁ <;> rcases y with ⟨g₂, a₂⟩ | b₂
  · have hg : g₁ = g₂ := embFour_injective h
    subst hg; rw [C.sq_same_inl]; rfl
  · exact absurd h (embFour_ne_last g₁)
  · exact absurd h.symm (embFour_ne_last g₂)
  · rw [C.sq_same_inr]; rfl

private theorem TD5Ctx.sq_diff_on_blk (C : TD5Ctx) (s : Bool) {x y : C.V}
    (h : C.grp x ≠ C.grp y) :
    word C.L (C.blk x y h) (C.grp (C.sq s x y)) = C.coord (C.sq s x y) := by
  by_cases hp : ∃ b : C.β, C.ι b = word C.L (C.blk x y h) (Sum.inr 2)
  · rw [C.sq_diff_hit s h hp, C.pt5_grp, C.pt5_coord]
  · rw [C.sq_diff_miss s h hp, C.pt4_grp, C.pt4_coord]

private theorem TD5Ctx.sq_diff_ne_left (C : TD5Ctx) (s : Bool) {x y : C.V}
    (h : C.grp x ≠ C.grp y) : C.grp (C.sq s x y) ≠ C.grp x := by
  by_cases hp : ∃ b : C.β, C.ι b = word C.L (C.blk x y h) (Sum.inr 2)
  · rw [C.sq_diff_hit s h hp, C.pt5_grp]
    cases s
    · exact idemFive.L₁_ne_left h
    · exact idemFive.L₂_ne_left h
  · rw [C.sq_diff_miss s h hp, C.pt4_grp]
    have hx : C.grp x ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h).1 hp
    have hy : C.grp y ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h).2 hp
    have hne4 : unembFour (C.grp x) hx ≠ unembFour (C.grp y) hy := fun he =>
      h (by rw [← embFour_unembFour hx, ← embFour_unembFour hy, he])
    intro heq
    have h' := embFour_injective (heq.trans (embFour_unembFour hx).symm)
    cases s
    · exact idemFour.L₁_ne_left hne4 (by simpa using h')
    · exact idemFour.L₂_ne_left hne4 (by simpa using h')

private theorem TD5Ctx.sq_diff_ne_right (C : TD5Ctx) (s : Bool) {x y : C.V}
    (h : C.grp x ≠ C.grp y) : C.grp (C.sq s x y) ≠ C.grp y := by
  by_cases hp : ∃ b : C.β, C.ι b = word C.L (C.blk x y h) (Sum.inr 2)
  · rw [C.sq_diff_hit s h hp, C.pt5_grp]
    cases s
    · exact idemFive.L₁_ne_right h
    · exact idemFive.L₂_ne_right h
  · rw [C.sq_diff_miss s h hp, C.pt4_grp]
    have hx : C.grp x ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h).1 hp
    have hy : C.grp y ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h).2 hp
    have hne4 : unembFour (C.grp x) hx ≠ unembFour (C.grp y) hy := fun he =>
      h (by rw [← embFour_unembFour hx, ← embFour_unembFour hy, he])
    intro heq
    have h' := embFour_injective (heq.trans (embFour_unembFour hy).symm)
    cases s
    · exact idemFour.L₁_ne_right hne4 (by simpa using h')
    · exact idemFour.L₂_ne_right hne4 (by simpa using h')

private theorem TD5Ctx.sq_diff_ne_other (C : TD5Ctx) {x y : C.V} (h : C.grp x ≠ C.grp y) :
    C.grp (C.sq false x y) ≠ C.grp (C.sq true x y) := by
  by_cases hp : ∃ b : C.β, C.ι b = word C.L (C.blk x y h) (Sum.inr 2)
  · rw [C.sq_diff_hit false h hp, C.sq_diff_hit true h hp, C.pt5_grp, C.pt5_grp]
    exact idemFive.L₁_ne_L₂ h
  · rw [C.sq_diff_miss false h hp, C.sq_diff_miss true h hp, C.pt4_grp, C.pt4_grp]
    have hx : C.grp x ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h).1 hp
    have hy : C.grp y ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h).2 hp
    have hne4 : unembFour (C.grp x) hx ≠ unembFour (C.grp y) hy := fun he =>
      h (by rw [← embFour_unembFour hx, ← embFour_unembFour hy, he])
    intro heq
    exact idemFour.L₁_ne_L₂ hne4 (embFour_injective heq)

private theorem TD5Ctx.sq_isLatin (C : TD5Ctx) (s : Bool) : IsLatin (C.sq s) := by
  refine ⟨fun x => Finite.injective_iff_bijective.1 fun y₁ y₂ heq => ?_,
          fun y => Finite.injective_iff_bijective.1 fun x₁ x₂ heq => ?_⟩
  · by_cases h1 : C.grp x = C.grp y₁
    · have h2 : C.grp x = C.grp y₂ := by
        by_contra h2
        exact C.sq_diff_ne_left s h2 (by rw [← heq, C.sq_same_grp s h1])
      rcases x with ⟨gx, ax⟩ | bx <;> rcases y₁ with ⟨g1, a1⟩ | b1 <;>
        rcases y₂ with ⟨g2, a2⟩ | b2
      · have hg1 : gx = g1 := embFour_injective h1
        have hg2 : gx = g2 := embFour_injective h2
        subst hg1; subst hg2
        rw [C.sq_same_inl, C.sq_same_inl] at heq
        have ha : C.L (if s = true then 1 else 0) ax a1 =
            C.L (if s = true then 1 else 0) ax a2 :=
          congrArg Prod.snd (Sum.inl.inj heq)
        exact congrArg Sum.inl (Prod.ext rfl ((C.hL _).1 ax |>.1 ha))
      · exact absurd h2 (embFour_ne_last gx)
      · exact absurd h1 (embFour_ne_last gx)
      · exact absurd h1 (embFour_ne_last gx)
      · exact absurd h1.symm (embFour_ne_last g1)
      · exact absurd h1.symm (embFour_ne_last g1)
      · exact absurd h2.symm (embFour_ne_last g2)
      · rw [C.sq_same_inr, C.sq_same_inr] at heq
        exact congrArg Sum.inr ((C.hM _).1 bx |>.1 (Sum.inr.inj heq))
    · have h2 : C.grp x ≠ C.grp y₂ := fun h2 =>
        C.sq_diff_ne_left s h1 (by rw [heq, C.sq_same_grp s h2])
      have hne_xz : C.grp x ≠ C.grp (C.sq s x y₁) := (C.sq_diff_ne_left s h1).symm
      have hblk_eq : C.blk x y₁ h1 = C.blk x y₂ h2 := by
        have hp1 := C.blk_unique hne_xz (C.blk_spec h1).1 (C.sq_diff_on_blk s h1)
        have hp2 := C.blk_unique hne_xz (C.blk_spec h2).1 (by rw [heq]; exact C.sq_diff_on_blk s h2)
        exact hp1.trans hp2.symm
      have hgrpeq : C.grp (C.sq s x y₁) = C.grp (C.sq s x y₂) := congrArg C.grp heq
      have hgy : C.grp y₁ = C.grp y₂ := by
        by_cases hp : ∃ b : C.β, C.ι b = word C.L (C.blk x y₂ h2) (Sum.inr 2)
        · have hp1 : ∃ b : C.β, C.ι b = word C.L (C.blk x y₁ h1) (Sum.inr 2) := hblk_eq ▸ hp
          rw [C.sq_diff_hit s h1 hp1, C.sq_diff_hit s h2 hp, C.pt5_grp, C.pt5_grp] at hgrpeq
          cases s
          · exact (idemFive.latin₁.1 (C.grp x)).1 (by simpa using hgrpeq)
          · exact (idemFive.latin₂.1 (C.grp x)).1 (by simpa using hgrpeq)
        · have hp1 : ¬ ∃ b : C.β, C.ι b = word C.L (C.blk x y₁ h1) (Sum.inr 2) := hblk_eq ▸ hp
          rw [C.sq_diff_miss s h1 hp1, C.sq_diff_miss s h2 hp, C.pt4_grp, C.pt4_grp] at hgrpeq
          have h4 := embFour_injective hgrpeq
          have hx : C.grp x ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h1).1 hp1
          have hy1 : C.grp y₁ ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h1).2 hp1
          have hy2 : C.grp y₂ ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h2).2 hp
          have hun : unembFour (C.grp y₁) hy1 = unembFour (C.grp y₂) hy2 := by
            cases s
            · exact (idemFour.latin₁.1 (unembFour (C.grp x) hx)).1 (by simpa using h4)
            · exact (idemFour.latin₂.1 (unembFour (C.grp x) hx)).1 (by simpa using h4)
          rw [← embFour_unembFour hy1, ← embFour_unembFour hy2, hun]
      exact C.V_ext hgy (by rw [← (C.blk_spec h1).2, ← (C.blk_spec h2).2, hblk_eq, hgy])
  · by_cases h1 : C.grp x₁ = C.grp y
    · have h2 : C.grp x₂ = C.grp y := by
        by_contra h2
        exact C.sq_diff_ne_right s h2 (by rw [← heq, C.sq_same_grp s h1, h1])
      rcases x₁ with ⟨g1, a1⟩ | b1 <;> rcases x₂ with ⟨g2, a2⟩ | b2 <;>
        rcases y with ⟨gy, ay⟩ | by_
      · have hg1 : g1 = gy := embFour_injective h1
        have hg2 : g2 = gy := embFour_injective h2
        subst hg1; subst hg2
        rw [C.sq_same_inl, C.sq_same_inl] at heq
        have ha : C.L (if s = true then 1 else 0) a1 ay =
            C.L (if s = true then 1 else 0) a2 ay :=
          congrArg Prod.snd (Sum.inl.inj heq)
        exact congrArg Sum.inl (Prod.ext rfl ((C.hL _).2 ay |>.1 ha))
      · exact absurd h1 (embFour_ne_last g1)
      · exact absurd h2.symm (embFour_ne_last gy)
      · exact absurd h1 (embFour_ne_last g1)
      · exact absurd h1.symm (embFour_ne_last gy)
      · exact absurd h2 (embFour_ne_last g2)
      · exact absurd h1.symm (embFour_ne_last gy)
      · rw [C.sq_same_inr, C.sq_same_inr] at heq
        exact congrArg Sum.inr ((C.hM _).2 by_ |>.1 (Sum.inr.inj heq))
    · have h2 : C.grp x₂ ≠ C.grp y := fun h2 =>
        C.sq_diff_ne_right s h1 (by rw [heq, C.sq_same_grp s h2, h2])
      have hne_yz : C.grp y ≠ C.grp (C.sq s x₁ y) := (C.sq_diff_ne_right s h1).symm
      have hblk_eq : C.blk x₁ y h1 = C.blk x₂ y h2 := by
        have hp1 := C.blk_unique hne_yz (C.blk_spec h1).2 (C.sq_diff_on_blk s h1)
        have hp2 := C.blk_unique hne_yz (C.blk_spec h2).2 (by rw [heq]; exact C.sq_diff_on_blk s h2)
        exact hp1.trans hp2.symm
      have hgrpeq : C.grp (C.sq s x₁ y) = C.grp (C.sq s x₂ y) := congrArg C.grp heq
      have hgx : C.grp x₁ = C.grp x₂ := by
        by_cases hp : ∃ b : C.β, C.ι b = word C.L (C.blk x₂ y h2) (Sum.inr 2)
        · have hp1 : ∃ b : C.β, C.ι b = word C.L (C.blk x₁ y h1) (Sum.inr 2) := hblk_eq ▸ hp
          rw [C.sq_diff_hit s h1 hp1, C.sq_diff_hit s h2 hp, C.pt5_grp, C.pt5_grp] at hgrpeq
          cases s
          · exact (idemFive.latin₁.2 (C.grp y)).1 (by simpa using hgrpeq)
          · exact (idemFive.latin₂.2 (C.grp y)).1 (by simpa using hgrpeq)
        · have hp1 : ¬ ∃ b : C.β, C.ι b = word C.L (C.blk x₁ y h1) (Sum.inr 2) := hblk_eq ▸ hp
          rw [C.sq_diff_miss s h1 hp1, C.sq_diff_miss s h2 hp, C.pt4_grp, C.pt4_grp] at hgrpeq
          have h4 := embFour_injective hgrpeq
          have hy : C.grp y ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h1).2 hp1
          have hx1 : C.grp x₁ ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h1).1 hp1
          have hx2 : C.grp x₂ ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h2).1 hp
          have hun : unembFour (C.grp x₁) hx1 = unembFour (C.grp x₂) hx2 := by
            cases s
            · exact (idemFour.latin₁.2 (unembFour (C.grp y) hy)).1 (by simpa using h4)
            · exact (idemFour.latin₂.2 (unembFour (C.grp y) hy)).1 (by simpa using h4)
          rw [← embFour_unembFour hx1, ← embFour_unembFour hx2, hun]
      exact C.V_ext hgx (by rw [← (C.blk_spec h1).1, ← (C.blk_spec h2).1, hblk_eq, hgx])

private theorem TD5Ctx.sq_orthogonal (C : TD5Ctx) : Orthogonal (C.sq false) (C.sq true) := by
  refine Finite.injective_iff_bijective.1 fun ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ heq => ?_
  simp only [Prod.mk.injEq] at heq
  obtain ⟨heq₁, heq₂⟩ := heq
  by_cases h1 : C.grp x₁ = C.grp y₁
  · have h2 : C.grp x₂ = C.grp y₂ := by
      by_contra h2
      apply C.sq_diff_ne_other h2
      rw [← heq₁, ← heq₂, C.sq_same_grp false h1, C.sq_same_grp true h1]
    have hgx12 : C.grp x₁ = C.grp x₂ := by
      rw [← C.sq_same_grp false h1, heq₁, C.sq_same_grp false h2]
    rcases x₁ with ⟨gx1, ax1⟩ | bx1 <;> rcases y₁ with ⟨gy1, ay1⟩ | by1 <;>
      rcases x₂ with ⟨gx2, ax2⟩ | bx2 <;> rcases y₂ with ⟨gy2, ay2⟩ | by2
    · have hg1 : gx1 = gy1 := embFour_injective h1
      have hg2 : gx2 = gy2 := embFour_injective h2
      have hg12 : gx1 = gx2 := embFour_injective hgx12
      subst hg1; subst hg2; subst hg12
      rw [C.sq_same_inl, C.sq_same_inl] at heq₁
      rw [C.sq_same_inl, C.sq_same_inl] at heq₂
      have ha1 : C.L 0 ax1 ay1 = C.L 0 ax2 ay2 := by
        simpa using congrArg Prod.snd (Sum.inl.inj heq₁)
      have ha2 : C.L 1 ax1 ay1 = C.L 1 ax2 ay2 := by
        simpa using congrArg Prod.snd (Sum.inl.inj heq₂)
      have hpair := (C.hLo 0 1 (by decide)).1 (a₁ := (ax1, ay1)) (a₂ := (ax2, ay2))
        (Prod.ext ha1 ha2)
      simp only [Prod.mk.injEq] at hpair
      exact Prod.ext (congrArg Sum.inl (Prod.ext rfl hpair.1))
        (congrArg Sum.inl (Prod.ext rfl hpair.2))
    · exact absurd h2 (embFour_ne_last gx2)
    · exact absurd h2.symm (embFour_ne_last gy2)
    · exact absurd hgx12 (embFour_ne_last gx1)
    · exact absurd h1 (embFour_ne_last gx1)
    · exact absurd h1 (embFour_ne_last gx1)
    · exact absurd h1 (embFour_ne_last gx1)
    · exact absurd h1 (embFour_ne_last gx1)
    · exact absurd h1.symm (embFour_ne_last gy1)
    · exact absurd h1.symm (embFour_ne_last gy1)
    · exact absurd h1.symm (embFour_ne_last gy1)
    · exact absurd h1.symm (embFour_ne_last gy1)
    · exact absurd hgx12.symm (embFour_ne_last gx2)
    · exact absurd hgx12.symm (embFour_ne_last gx2)
    · exact absurd h2.symm (embFour_ne_last gy2)
    · rw [C.sq_same_inr, C.sq_same_inr] at heq₁
      rw [C.sq_same_inr, C.sq_same_inr] at heq₂
      have hb1 : C.M 0 bx1 by1 = C.M 0 bx2 by2 := by simpa using Sum.inr.inj heq₁
      have hb2 : C.M 1 bx1 by1 = C.M 1 bx2 by2 := by simpa using Sum.inr.inj heq₂
      have hpair := (C.hMo 0 1 (by decide)).1 (a₁ := (bx1, by1)) (a₂ := (bx2, by2))
        (Prod.ext hb1 hb2)
      simp only [Prod.mk.injEq] at hpair
      exact Prod.ext (congrArg Sum.inr hpair.1) (congrArg Sum.inr hpair.2)
  · have h2 : C.grp x₂ ≠ C.grp y₂ := fun h2 =>
      C.sq_diff_ne_other h1 (by rw [heq₁, heq₂, C.sq_same_grp false h2, C.sq_same_grp true h2])
    have hne_z : C.grp (C.sq false x₁ y₁) ≠ C.grp (C.sq true x₁ y₁) := C.sq_diff_ne_other h1
    have hblk_eq : C.blk x₁ y₁ h1 = C.blk x₂ y₂ h2 := by
      have hp1 := C.blk_unique hne_z (C.sq_diff_on_blk false h1) (C.sq_diff_on_blk true h1)
      have hp2 := C.blk_unique hne_z (by rw [heq₁]; exact C.sq_diff_on_blk false h2)
        (by rw [heq₂]; exact C.sq_diff_on_blk true h2)
      exact hp1.trans hp2.symm
    have hg1 : C.grp (C.sq false x₁ y₁) = C.grp (C.sq false x₂ y₂) := congrArg C.grp heq₁
    have hg2 : C.grp (C.sq true x₁ y₁) = C.grp (C.sq true x₂ y₂) := congrArg C.grp heq₂
    have hgxy : C.grp x₁ = C.grp x₂ ∧ C.grp y₁ = C.grp y₂ := by
      by_cases hp : ∃ b : C.β, C.ι b = word C.L (C.blk x₂ y₂ h2) (Sum.inr 2)
      · have hp1 : ∃ b : C.β, C.ι b = word C.L (C.blk x₁ y₁ h1) (Sum.inr 2) := hblk_eq ▸ hp
        rw [C.sq_diff_hit false h1 hp1, C.sq_diff_hit false h2 hp, C.pt5_grp, C.pt5_grp] at hg1
        rw [C.sq_diff_hit true h1 hp1, C.sq_diff_hit true h2 hp, C.pt5_grp, C.pt5_grp] at hg2
        exact Prod.mk.inj (idemFive.orth.1 (a₁ := (C.grp x₁, C.grp y₁))
          (a₂ := (C.grp x₂, C.grp y₂)) (Prod.ext (by simpa using hg1) (by simpa using hg2)))
      · have hp1 : ¬ ∃ b : C.β, C.ι b = word C.L (C.blk x₁ y₁ h1) (Sum.inr 2) := hblk_eq ▸ hp
        rw [C.sq_diff_miss false h1 hp1, C.sq_diff_miss false h2 hp, C.pt4_grp, C.pt4_grp] at hg1
        rw [C.sq_diff_miss true h1 hp1, C.sq_diff_miss true h2 hp, C.pt4_grp, C.pt4_grp] at hg2
        have h1' := embFour_injective hg1
        have h2' := embFour_injective hg2
        have hx1 : C.grp x₁ ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h1).1 hp1
        have hy1 : C.grp y₁ ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h1).2 hp1
        have hx2 : C.grp x₂ ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h2).1 hp
        have hy2 : C.grp y₂ ≠ Sum.inr 2 := C.grp_ne_last_of_miss (C.blk_spec h2).2 hp
        have hp4 := Prod.mk.inj (idemFour.orth.1
          (a₁ := (unembFour (C.grp x₁) hx1, unembFour (C.grp y₁) hy1))
          (a₂ := (unembFour (C.grp x₂) hx2, unembFour (C.grp y₂) hy2))
          (Prod.ext (by simpa using h1') (by simpa using h2')))
        exact ⟨by rw [← embFour_unembFour hx1, ← embFour_unembFour hx2, hp4.1],
               by rw [← embFour_unembFour hy1, ← embFour_unembFour hy2, hp4.2]⟩
    exact Prod.ext
      (C.V_ext hgxy.1 (by rw [← (C.blk_spec h1).1, ← (C.blk_spec h2).1, hblk_eq, hgxy.1]))
      (C.V_ext hgxy.2 (by rw [← (C.blk_spec h1).2, ← (C.blk_spec h2).2, hblk_eq, hgxy.2]))

/-- **Truncated transversal design (`TD(5, m)` with one truncated group):**
if `HasMOLS m 3`, `HasMOLS u 2`, and `u ≤ m`, then `HasMOLS (4 * m + u) 2`. -/
theorem HasMOLS.four_mul_add {m u : ℕ} (hm : HasMOLS m 3) (hu : HasMOLS u 2) (hle : u ≤ m) :
    HasMOLS (4 * m + u) 2 := by
  classical
  obtain ⟨α, iα, L, hα, hL, hLo⟩ := hm
  obtain ⟨β, iβ, M, hβ, hM, hMo⟩ := hu
  let C : TD5Ctx :=
    { α := α, β := β, L := L, M := M, hL := hL, hLo := hLo, hM := hM, hMo := hMo,
      ι := ((Fintype.equivFinOfCardEq hβ).toEmbedding.trans (Fin.castLEEmb hle)).trans
        (Fintype.equivFinOfCardEq hα).symm.toEmbedding }
  have hcardV : Fintype.card C.V = 4 * m + u := by
    simp [TD5Ctx.V, C, Fintype.card_sum, Fintype.card_prod, hα, hβ]
  exact hasMOLS_two_of_pair hcardV (C.sq false) (C.sq true) (C.sq_isLatin false)
    (C.sq_isLatin true) C.sq_orthogonal

end TruncatedTD

/-! ### Linear cyclic starter construction → `HasMOLS (m + r) 2` -/

section LinearCyclicStarter

/-- A linear cyclic starter on `ZMod m` with `r` infinity points: yields `HasMOLS (m + r) 2`
whenever `HasMOLS r 2` holds. -/
theorem hasMOLS_two_of_linearCyclicStarter {m r : ℕ} [NeZero m]
    (hr : HasMOLS r 2)
    (α β αInv α1Inv βInv β1Inv βαInv : ZMod m)
    (hα : α * αInv = 1) (hα1 : (α - 1) * α1Inv = 1)
    (hβ : β * βInv = 1) (hβ1 : (β - 1) * β1Inv = 1)
    (hβα : (β - α) * βαInv = 1)
    (U V : Fin r → ZMod m) (p : Equiv.Perm (Fin r))
    (hU : Function.Injective U) (hV : Function.Injective V)
    (hdisj : ∀ i j, U i ≠ V j)
    (hmatchU : ∀ i : Fin r,
      (∃ j : Fin r, β * V j - α * U j = (β - α) * U i) ∨
      (∃ j : Fin r, (β - 1) * V (p j) - (α - 1) * U j = (β - α) * U i))
    (hmatchV : ∀ i : Fin r,
      (∃ j : Fin r, β * V j - α * U j = (β - α) * V i) ∨
      (∃ j : Fin r, (β - 1) * V (p j) - (α - 1) * U j = (β - α) * V i)) :
    HasMOLS (m + r) 2 := by
  classical
  obtain ⟨γ, iγ, M, hγ, hM, hMo⟩ := hr
  let eγ : γ ≃ Fin r := Fintype.equivFinOfCardEq hγ
  let M₁ : Fin r → Fin r → Fin r := fun i j => eγ (M 0 (eγ.symm i) (eγ.symm j))
  let M₂ : Fin r → Fin r → Fin r := fun i j => eγ (M 1 (eγ.symm i) (eγ.symm j))
  have hM₁ : IsLatin M₁ :=
    ⟨fun x => eγ.bijective.comp (((hM 0).1 (eγ.symm x)).comp eγ.symm.bijective),
     fun y => eγ.bijective.comp (((hM 0).2 (eγ.symm y)).comp eγ.symm.bijective)⟩
  have hM₂ : IsLatin M₂ :=
    ⟨fun x => eγ.bijective.comp (((hM 1).1 (eγ.symm x)).comp eγ.symm.bijective),
     fun y => eγ.bijective.comp (((hM 1).2 (eγ.symm y)).comp eγ.symm.bijective)⟩
  have hMO : Orthogonal M₁ M₂ :=
    (eγ.bijective.prodMap eγ.bijective).comp
      ((hMo 0 1 (by decide)).comp (eγ.symm.bijective.prodMap eγ.symm.bijective))
  let W := ZMod m ⊕ Fin r
  have hcardW : Fintype.card W = m + r := by
    simp [W, Fintype.card_sum, ZMod.card, Fintype.card_fin]
  let L₁ : W → W → W
    | Sum.inl x, Sum.inl y =>
        if h : ∃ i : Fin r, U i = y - x then Sum.inr (Classical.choose h)
        else Sum.inl (x + α * (y - x))
    | Sum.inl x, Sum.inr i => Sum.inl (x + α * U i)
    | Sum.inr i, Sum.inl y => Sum.inl (y + (α - 1) * U i)
    | Sum.inr i, Sum.inr j => Sum.inr (M₁ i j)
  let L₂ : W → W → W
    | Sum.inl x, Sum.inl y =>
        if h : ∃ i : Fin r, V i = y - x then Sum.inr (Classical.choose h)
        else Sum.inl (x + β * (y - x))
    | Sum.inl x, Sum.inr i => Sum.inl (x + β * V i)
    | Sum.inr i, Sum.inl y => Sum.inl (y + (β - 1) * V (p i))
    | Sum.inr i, Sum.inr j => Sum.inr (M₂ i j)
  have hL₁_hit : ∀ (x y : ZMod m) (i : Fin r), y - x = U i →
      L₁ (Sum.inl x) (Sum.inl y) = Sum.inr i := by
    intro x y i hxy
    have hex : ∃ j : Fin r, U j = y - x := ⟨i, hxy.symm⟩
    simp only [L₁, hex, ↓reduceDIte]
    exact congrArg Sum.inr (hU ((Classical.choose_spec hex).trans hxy))
  have hL₁_miss : ∀ (x y : ZMod m), (∀ i : Fin r, U i ≠ y - x) →
      L₁ (Sum.inl x) (Sum.inl y) = Sum.inl (x + α * (y - x)) := by
    intro x y hne
    have hnot : ¬ ∃ i : Fin r, U i = y - x := fun ⟨i, hi⟩ => hne i hi
    simp only [L₁, hnot, ↓reduceDIte]
  have hL₂_hit : ∀ (x y : ZMod m) (i : Fin r), y - x = V i →
      L₂ (Sum.inl x) (Sum.inl y) = Sum.inr i := by
    intro x y i hxy
    have hex : ∃ j : Fin r, V j = y - x := ⟨i, hxy.symm⟩
    simp only [L₂, hex, ↓reduceDIte]
    exact congrArg Sum.inr (hV ((Classical.choose_spec hex).trans hxy))
  have hL₂_miss : ∀ (x y : ZMod m), (∀ i : Fin r, V i ≠ y - x) →
      L₂ (Sum.inl x) (Sum.inl y) = Sum.inl (x + β * (y - x)) := by
    intro x y hne
    have hnot : ¬ ∃ i : Fin r, V i = y - x := fun ⟨i, hi⟩ => hne i hi
    simp only [L₂, hnot, ↓reduceDIte]
  have hL₁ : IsLatin L₁ := by
    refine ⟨fun a => Finite.surjective_iff_bijective.1 fun w => ?_,
            fun b => Finite.surjective_iff_bijective.1 fun w => ?_⟩
    · rcases a with x | i <;> rcases w with z | j
      · let d := αInv * (z - x)
        have hαd : α * d = z - x := by
          dsimp [d]; rw [← mul_assoc, hα, one_mul]
        by_cases hex : ∃ k : Fin r, U k = d
        · obtain ⟨k, hk⟩ := hex
          exact ⟨Sum.inr k, by simp [L₁, hk, hαd]⟩
        · refine ⟨Sum.inl (x + d), ?_⟩
          rw [hL₁_miss x (x + d) (fun k hk => hex ⟨k, by simpa using hk⟩)]
          simp [hαd]
      · exact ⟨Sum.inl (x + U j), hL₁_hit x (x + U j) j (by ring)⟩
      · exact ⟨Sum.inl (z - (α - 1) * U i), by simp [L₁]⟩
      · obtain ⟨k, hk⟩ := (hM₁.1 i).2 j
        exact ⟨Sum.inr k, by simp [L₁, hk]⟩
    · rcases b with y | j <;> rcases w with z | i
      · let d := α1Inv * (z - y)
        have hα1d : (α - 1) * d = z - y := by
          dsimp [d]; rw [← mul_assoc, hα1, one_mul]
        by_cases hex : ∃ k : Fin r, U k = d
        · obtain ⟨k, hk⟩ := hex
          exact ⟨Sum.inr k, by simp [L₁, hk, hα1d]⟩
        · refine ⟨Sum.inl (y - d), ?_⟩
          rw [hL₁_miss (y - d) y (fun k hk => hex ⟨k, by simpa using hk⟩)]
          have : y - d + α * (y - (y - d)) = y + (α - 1) * d := by ring
          rw [this, hα1d]; ring_nf
      · exact ⟨Sum.inl (y - U i), hL₁_hit (y - U i) y i (by ring)⟩
      · exact ⟨Sum.inl (z - α * U j), by simp [L₁]⟩
      · obtain ⟨k, hk⟩ := (hM₁.2 j).2 i
        exact ⟨Sum.inr k, by simp [L₁, hk]⟩
  have hL₂ : IsLatin L₂ := by
    refine ⟨fun a => Finite.surjective_iff_bijective.1 fun w => ?_,
            fun b => Finite.surjective_iff_bijective.1 fun w => ?_⟩
    · rcases a with x | i <;> rcases w with z | j
      · let d := βInv * (z - x)
        have hβd : β * d = z - x := by
          dsimp [d]; rw [← mul_assoc, hβ, one_mul]
        by_cases hex : ∃ k : Fin r, V k = d
        · obtain ⟨k, hk⟩ := hex
          exact ⟨Sum.inr k, by simp [L₂, hk, hβd]⟩
        · refine ⟨Sum.inl (x + d), ?_⟩
          rw [hL₂_miss x (x + d) (fun k hk => hex ⟨k, by simpa using hk⟩)]
          simp [hβd]
      · exact ⟨Sum.inl (x + V j), hL₂_hit x (x + V j) j (by ring)⟩
      · exact ⟨Sum.inl (z - (β - 1) * V (p i)), by simp [L₂]⟩
      · obtain ⟨k, hk⟩ := (hM₂.1 i).2 j
        exact ⟨Sum.inr k, by simp [L₂, hk]⟩
    · rcases b with y | j <;> rcases w with z | i
      · let d := β1Inv * (z - y)
        have hβ1d : (β - 1) * d = z - y := by
          dsimp [d]; rw [← mul_assoc, hβ1, one_mul]
        by_cases hex : ∃ k : Fin r, V k = d
        · obtain ⟨k, hk⟩ := hex
          exact ⟨Sum.inr (p.symm k), by simp [L₂, hk, hβ1d]⟩
        · refine ⟨Sum.inl (y - d), ?_⟩
          rw [hL₂_miss (y - d) y (fun k hk => hex ⟨k, by simpa using hk⟩)]
          have : y - d + β * (y - (y - d)) = y + (β - 1) * d := by ring
          rw [this, hβ1d]; ring_nf
      · exact ⟨Sum.inl (y - V i), hL₂_hit (y - V i) y i (by ring)⟩
      · exact ⟨Sum.inl (z - β * V j), by simp [L₂]⟩
      · obtain ⟨k, hk⟩ := (hM₂.2 j).2 i
        exact ⟨Sum.inr k, by simp [L₂, hk]⟩
  have hO : Orthogonal L₁ L₂ := by
    refine Finite.surjective_iff_bijective.1 fun ⟨w₁, w₂⟩ => ?_
    rcases w₁ with z₁ | i <;> rcases w₂ with z₂ | j
    · let d := βαInv * (z₂ - z₁)
      have hβαd : (β - α) * d = z₂ - z₁ := by
        dsimp [d]; rw [← mul_assoc, hβα, one_mul]
      by_cases hU' : ∃ i : Fin r, U i = d
      · obtain ⟨i, hi⟩ := hU'
        rw [← hi] at hβαd
        rcases hmatchU i with ⟨j, hj⟩ | ⟨j, hj⟩
        · refine ⟨(Sum.inl (z₁ - α * U j), Sum.inr j), ?_⟩
          exact Prod.ext (congrArg Sum.inl (by ring))
            (congrArg Sum.inl (by linear_combination hj + hβαd))
        · refine ⟨(Sum.inr j, Sum.inl (z₁ - (α - 1) * U j)), ?_⟩
          exact Prod.ext (congrArg Sum.inl (by ring))
            (congrArg Sum.inl (by linear_combination hj + hβαd))
      · by_cases hV' : ∃ i : Fin r, V i = d
        · obtain ⟨i, hi⟩ := hV'
          rw [← hi] at hβαd
          rcases hmatchV i with ⟨j, hj⟩ | ⟨j, hj⟩
          · refine ⟨(Sum.inl (z₁ - α * U j), Sum.inr j), ?_⟩
            exact Prod.ext (congrArg Sum.inl (by ring))
              (congrArg Sum.inl (by linear_combination hj + hβαd))
          · refine ⟨(Sum.inr j, Sum.inl (z₁ - (α - 1) * U j)), ?_⟩
            exact Prod.ext (congrArg Sum.inl (by ring))
              (congrArg Sum.inl (by linear_combination hj + hβαd))
        · refine ⟨(Sum.inl (z₁ - α * d), Sum.inl (z₁ - α * d + d)), ?_⟩
          have hsub : z₁ - α * d + d - (z₁ - α * d) = d := by ring
          rw [hL₁_miss _ _ (fun i hi => hU' ⟨i, hi.trans hsub⟩),
              hL₂_miss _ _ (fun i hi => hV' ⟨i, hi.trans hsub⟩), hsub]
          exact Prod.ext (congrArg Sum.inl (by ring))
            (congrArg Sum.inl (by linear_combination hβαd))
    · refine ⟨(Sum.inl (z₁ - α * V j), Sum.inl (z₁ - α * V j + V j)), ?_⟩
      have hsub : z₁ - α * V j + V j - (z₁ - α * V j) = V j := by ring
      rw [hL₁_miss _ _ (fun i hi => hdisj i j (hi.trans hsub)),
          hL₂_hit _ _ j hsub, hsub]
      exact Prod.ext (congrArg Sum.inl (by ring)) rfl
    · refine ⟨(Sum.inl (z₂ - β * U i), Sum.inl (z₂ - β * U i + U i)), ?_⟩
      have hsub : z₂ - β * U i + U i - (z₂ - β * U i) = U i := by ring
      rw [hL₁_hit _ _ i hsub,
          hL₂_miss _ _ (fun j hj => (hdisj i j).symm (hj.trans hsub)), hsub]
      exact Prod.ext rfl (congrArg Sum.inl (by ring))
    · obtain ⟨⟨i', j'⟩, hij⟩ := hMO.2 (i, j)
      simp only [Prod.mk.injEq] at hij
      exact ⟨(Sum.inr i', Sum.inr j'),
        Prod.ext (congrArg Sum.inr hij.1) (congrArg Sum.inr hij.2)⟩
  exact hasMOLS_two_of_pair hcardW L₁ L₂ hL₁ hL₂ hO

/-- Helper to build an `Equiv.Perm (Fin r)` from a finite function checked by `decide`. -/
private def mkPerm {r : ℕ} (f g : Fin r → Fin r)
    (hfg : ∀ i, g (f i) = i) (hgf : ∀ i, f (g i) = i) : Equiv.Perm (Fin r) where
  toFun := f
  invFun := g
  left_inv := hfg
  right_inv := hgf

private theorem hasMOLS_two_10 : HasMOLS 10 2 :=
  hasMOLS_two_of_linearCyclicStarter (m := 7) (r := 3) (hasMOLS_two 3 (by decide))
    2 3 4 1 5 4 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 1, 3] ![5, 4, 2]
    (mkPerm ![2, 0, 1] ![1, 2, 0] (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem hasMOLS_two_14 : HasMOLS 14 2 :=
  hasMOLS_two_of_linearCyclicStarter (m := 11) (r := 3) (hasMOLS_two 3 (by decide))
    2 7 6 1 8 2 9 (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 6, 4] ![7, 2, 1]
    (mkPerm ![0, 2, 1] ![0, 2, 1] (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem hasMOLS_two_18 : HasMOLS 18 2 :=
  hasMOLS_two_of_linearCyclicStarter (m := 13) (r := 5) (hasMOLS_two 5 (by decide))
    2 3 7 1 9 7 1 (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 12, 1, 3, 4] ![7, 10, 2, 6, 8]
    (mkPerm ![1, 3, 4, 2, 0] ![4, 0, 3, 1, 2] (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem hasMOLS_two_22 : HasMOLS 22 2 :=
  hasMOLS_two_of_linearCyclicStarter (m := 19) (r := 3) (hasMOLS_two 3 (by decide))
    2 10 10 1 2 17 12 (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 10, 4] ![3, 12, 18]
    (mkPerm ![1, 2, 0] ![2, 0, 1] (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem hasMOLS_two_26 : HasMOLS 26 2 :=
  hasMOLS_two_of_linearCyclicStarter (m := 23) (r := 3) (hasMOLS_two 3 (by decide))
    2 21 12 1 11 15 17 (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 5, 6] ![21, 14, 22]
    (mkPerm ![2, 1, 0] ![2, 1, 0] (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem hasMOLS_two_34 : HasMOLS 34 2 :=
  hasMOLS_two_of_linearCyclicStarter (m := 31) (r := 3) (hasMOLS_two 3 (by decide))
    4 16 8 21 2 29 13 (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 27, 20] ![28, 14, 5]
    (mkPerm ![2, 0, 1] ![1, 2, 0] (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem hasMOLS_two_38 : HasMOLS 38 2 :=
  hasMOLS_two_of_linearCyclicStarter (m := 35) (r := 3) (hasMOLS_two 3 (by decide))
    2 34 18 1 34 17 23 (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 29, 6] ![34, 9, 23]
    (mkPerm ![1, 0, 2] ![1, 0, 2] (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem hasMOLS_two_46 : HasMOLS 46 2 :=
  hasMOLS_two_of_linearCyclicStarter (m := 43) (r := 3) (hasMOLS_two 3 (by decide))
    5 33 26 11 30 39 20 (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 39, 7] ![32, 2, 12]
    (mkPerm ![0, 2, 1] ![0, 2, 1] (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

private theorem hasMOLS_two_58 : HasMOLS 58 2 :=
  hasMOLS_two_of_linearCyclicStarter (m := 55) (r := 3) (hasMOLS_two 3 (by decide))
    2 29 28 1 19 2 53 (by decide) (by decide) (by decide) (by decide) (by decide)
    ![0, 23, 54] ![1, 52, 46]
    (mkPerm ![0, 2, 1] ![0, 2, 1] (by decide) (by decide))
    (by decide) (by decide) (by decide) (by decide) (by decide)

end LinearCyclicStarter

/-! ### Three MOLS for numbers coprime to `6`, and the Bose–Shrikhande–Parker theorem -/

/-- Every natural number coprime to `6` admits `3` mutually orthogonal Latin squares
(since every prime factor is at least `5`, so every prime power factor `p^e ≥ 5` gives `≥ 4`
MOLS). -/
theorem hasMOLS_three_of_coprime_six {m : ℕ} (hm : Nat.Coprime m 6) : HasMOLS m 3 := by
  induction m using Nat.recOnPrimeCoprime with
  | zero => simp at hm
  | prime_pow p e hp =>
    rcases Nat.eq_zero_or_pos e with rfl | he
    · simpa using hasMOLS_one 3
    refine (hasMOLS_prime_pow hp he.ne').mono ?_
    have hp_cop : Nat.Coprime p 6 := (Nat.coprime_pow_left_iff he p 6).1 hm
    have hp2 : p ≠ 2 := by
      rintro rfl; exact absurd hp_cop (by decide)
    have hp3 : p ≠ 3 := by
      rintro rfl; exact absurd hp_cop (by decide)
    have hp5 : 5 ≤ p := by
      have h2 := hp.two_le
      have hp4 : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
      omega
    have : p ≤ p ^ e := Nat.le_self_pow he.ne' p
    omega
  | coprime a b ha hb hab iha ihb =>
    have h := Nat.coprime_mul_iff_left.1 hm
    exact (iha h.1).mul (ihb h.2)

private theorem hasMOLS_three_of_mod_six {m : ℕ} (h : m % 6 = 1 ∨ m % 6 = 5) : HasMOLS m 3 := by
  apply hasMOLS_three_of_coprime_six
  rw [Nat.coprime_comm, Nat.coprime_iff_gcd_eq_one, Nat.gcd_rec]
  rcases h with h1 | h5
  · simp [h1]
  · simp [h5]

private theorem hasMOLS_three_16 : HasMOLS 16 3 := by
  have h := hasMOLS_prime_pow (p := 2) (e := 4) Nat.prime_two (by decide)
  exact h.mono (by decide)

private theorem hasMOLS_two_small_mod4_eq_2 {n : ℕ} (hmod : n % 4 = 2) (hlt : n < 130)
    (h2 : n ≠ 2) (h6 : n ≠ 6) : HasMOLS n 2 := by
  have hcases :
      n = 10 ∨ n = 14 ∨ n = 18 ∨ n = 22 ∨ n = 26 ∨ n = 30 ∨ n = 34 ∨ n = 38 ∨ n = 42 ∨
      n = 46 ∨ n = 50 ∨ n = 54 ∨ n = 58 ∨ n = 62 ∨ n = 66 ∨ n = 70 ∨ n = 74 ∨ n = 78 ∨
      n = 82 ∨ n = 86 ∨ n = 90 ∨ n = 94 ∨ n = 98 ∨ n = 102 ∨ n = 106 ∨ n = 110 ∨ n = 114 ∨
      n = 118 ∨ n = 122 ∨ n = 126 := by omega
  rcases hcases with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hasMOLS_two_10
  · exact hasMOLS_two_14
  · exact hasMOLS_two_18
  · exact hasMOLS_two_22
  · exact hasMOLS_two_26
  · exact (hasMOLS_two 3 (by decide)).mul hasMOLS_two_10
  · exact hasMOLS_two_34
  · exact hasMOLS_two_38
  · exact (hasMOLS_two 3 (by decide)).mul hasMOLS_two_14
  · exact hasMOLS_two_46
  · exact (hasMOLS_two 5 (by decide)).mul hasMOLS_two_10
  · exact (hasMOLS_two 3 (by decide)).mul hasMOLS_two_18
  · exact hasMOLS_two_58
  · exact (hasMOLS_three_of_mod_six (m := 13) (by decide)).four_mul_add hasMOLS_two_10 (by omega)
  · exact (hasMOLS_two 3 (by decide)).mul hasMOLS_two_22
  · exact (hasMOLS_two 7 (by decide)).mul hasMOLS_two_10
  · exact hasMOLS_three_16.four_mul_add hasMOLS_two_10 (by omega)
  · exact (hasMOLS_two 3 (by decide)).mul hasMOLS_two_26
  · exact (hasMOLS_three_of_mod_six (m := 17) (by decide)).four_mul_add hasMOLS_two_14 (by omega)
  · exact (hasMOLS_three_of_mod_six (m := 19) (by decide)).four_mul_add hasMOLS_two_10 (by omega)
  · exact (hasMOLS_two 9 (by decide)).mul hasMOLS_two_10
  · exact (hasMOLS_three_of_mod_six (m := 19) (by decide)).four_mul_add hasMOLS_two_18 (by omega)
  · exact (hasMOLS_two 7 (by decide)).mul hasMOLS_two_14
  · exact (hasMOLS_two 3 (by decide)).mul hasMOLS_two_34
  · exact (hasMOLS_three_of_mod_six (m := 23) (by decide)).four_mul_add hasMOLS_two_14 (by omega)
  · exact (hasMOLS_two 11 (by decide)).mul hasMOLS_two_10
  · exact (hasMOLS_two 3 (by decide)).mul hasMOLS_two_38
  · exact (hasMOLS_three_of_mod_six (m := 25) (by decide)).four_mul_add hasMOLS_two_18 (by omega)
  · exact (hasMOLS_three_of_mod_six (m := 25) (by decide)).four_mul_add hasMOLS_two_22 (by omega)
  · exact (hasMOLS_two 9 (by decide)).mul hasMOLS_two_14

/-- **Bose–Shrikhande–Parker theorem (1960):** a pair of mutually orthogonal Latin squares of
order `n` exists for every natural number `n ≠ 2, 6`, disproving Euler's conjecture for all
orders `n ≡ 2 (mod 4)` with `n ≥ 10`. -/
theorem hasMOLS_two_of_ne_two_ne_six : ∀ n : ℕ, n ≠ 2 → n ≠ 6 → HasMOLS n 2 := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h2 h6
    by_cases hmod : n % 4 ≠ 2
    · exact hasMOLS_two n hmod
    · push Not at hmod
      by_cases hlt : n < 130
      · exact hasMOLS_two_small_mod4_eq_2 hmod hlt h2 h6
      · have hge : 130 ≤ n := Nat.le_of_not_lt hlt
        set lo := (n + 4) / 5
        have hexm : ∃ m : ℕ, (m % 6 = 1 ∨ m % 6 = 5) ∧ 4 * m + 10 ≤ n ∧ n ≤ 5 * m := by
          have hmod6 : lo % 6 = 0 ∨ lo % 6 = 1 ∨ lo % 6 = 2 ∨
              lo % 6 = 3 ∨ lo % 6 = 4 ∨ lo % 6 = 5 := by omega
          rcases hmod6 with h | h | h | h | h | h
          · exact ⟨lo + 1, Or.inl (by omega), by omega, by omega⟩
          · exact ⟨lo, Or.inl h, by omega, by omega⟩
          · exact ⟨lo + 3, Or.inr (by omega), by omega, by omega⟩
          · exact ⟨lo + 2, Or.inr (by omega), by omega, by omega⟩
          · exact ⟨lo + 1, Or.inr (by omega), by omega, by omega⟩
          · exact ⟨lo, Or.inr h, by omega, by omega⟩
        obtain ⟨m, hm6, h4m, h5m⟩ := hexm
        set u := n - 4 * m
        have hu_eq : 4 * m + u = n := by omega
        have hu_lt : u < n := by omega
        have hu_le : u ≤ m := by omega
        have hu2 : u ≠ 2 := by omega
        have hu6 : u ≠ 6 := by omega
        rw [← hu_eq]
        exact (hasMOLS_three_of_mod_six hm6).four_mul_add (ih u hu_lt hu2 hu6) hu_le

end LatinSquares
