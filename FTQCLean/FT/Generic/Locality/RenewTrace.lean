/-
Copyright (c) 2026 FTQCLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: FTQCLean contributors
-/
import FTQCLean.FT.Generic.Kit.Base
import FTQCLean.FT.ExRec.Hilbert.Memory.ClassicalMemory

/-!
# Systems with several copies, one of them current

A system that is reset may be replaced by a new system in `|0⟩` (Gottesman, Section 15.2.2: the
ancillas that move a qubit along a line are used again for the next gate). This file has the matrix
part of the comparison. The systems of a register `B` have the copies `P`, and `c b` is the current
copy of `b`. The state of the current copies is the partial trace over the other ones, and every
copy has its own environment.

## Main definitions

* `Kit.Renew.keep`, `Kit.Renew.tr`: an operator on the current copies; the state of the current
  copies.
* `Kit.Renew.Fresh`: copies in `|0⟩`.

## Main statements

* `Kit.Renew.tr_conj`: a block-local operator on current copies acts on their state.
* `Kit.Renew.tr_reset`, `Kit.Renew.tr_reset_loc`: **the first location on new copies in `|0⟩`, if
  it is a reset, is a reset of the systems**.
* `Kit.Renew.sum_tr_diag`: the readout of the current copies.

Source: D. Gottesman, *Surviving as a Quantum Computer in a Classical World* (draft of
31 March 2026), Definitions 10.1, 10.3, Section 15.2.2.
-/

open Finset Matrix
open scoped Kronecker ComplexOrder

namespace HilbertMB

open HilbertStrip

namespace Kit

namespace Renew

variable {B P Lb Eb : Type}

/-- The current copy of every system. -/
def cur (c : B → P) : B ↪ B × P := ⟨fun x => (x, c x), fun _ _ h => congrArg Prod.fst h⟩

variable [DecidableEq P]

/-- The configuration `σ` on the current copies and `w` on the other ones. -/
def put (c : B → P) (w : B × P → Lb) (σ : B → Lb) : B × P → Lb :=
  fun x => if x.2 = c x.1 then σ x.1 else w x

theorem put_cur (c : B → P) (w : B × P → Lb) (σ : B → Lb) (x : B) : put c w σ (x, c x) = σ x :=
  ite_eq_left rfl

theorem put_of_ne {c : B → P} (w : B × P → Lb) (σ : B → Lb) {x : B × P} (h : x.2 ≠ c x.1) :
    put c w σ x = w x :=
  ite_eq_right h

/-- A configuration in terms of its values on the current copies. -/
theorem put_eq {c : B → P} {w ν : B × P → Lb} (h : ∀ x : B × P, x.2 ≠ c x.1 → ν x = w x) :
    put c w (fun x => ν (x, c x)) = ν := by
  funext x
  by_cases hx : x.2 = c x.1
  · obtain ⟨x, p⟩ := x
    obtain rfl : p = c x := hx
    exact put_cur _ _ _ _
  · rw [put_of_ne _ _ hx, h x hx]

/-- A configuration of the systems and the environments of their copies, with the other copies in
`w`. -/
def emb (c : B → P) (w : B × P → Lb) (a : (B → Lb) × (B → P → Eb)) :
    (B × P → Lb) × (B × P → Eb) :=
  (put c w a.1, fun x => a.2 x.1 x.2)

theorem emb_injective (c : B → P) (w : B × P → Lb) :
    Function.Injective (emb (Eb := Eb) c w) := fun a b h => by
  refine Prod.ext (funext fun x => ?_) (funext fun x => funext fun p => ?_)
  · have := congrFun (congrArg Prod.fst h) (x, c x)
    exact (put_cur c w a.1 x).symm.trans (this.trans (put_cur c w b.1 x))
  · exact congrFun (congrArg Prod.snd h) (x, p)

/-- The configurations with the other copies in `w`. -/
theorem exists_emb {c : B → P} {w : B × P → Lb} {a : (B × P → Lb) × (B × P → Eb)}
    (h : ∀ x : B × P, x.2 ≠ c x.1 → a.1 x = w x) : ∃ a', emb c w a' = a :=
  ⟨(fun x => a.1 (x, c x), fun x p => a.2 (x, p)), Prod.ext (put_eq h) rfl⟩

variable [Fintype B] [DecidableEq B] [Fintype P] [Fintype Lb] [DecidableEq Lb] [Inhabited Lb]
  [Fintype Eb] [DecidableEq Eb]

/-- An operator on the current copies, the other copies being in `|0⟩`. -/
def keep (c : B → P)
    (N : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ) :
    Matrix ((B → Lb) × (B → P → Eb)) ((B → Lb) × (B → P → Eb)) ℂ :=
  N.submatrix (emb c fun _ => default) (emb c fun _ => default)

/-- **The state of the current copies**: the partial trace over the other ones. -/
def tr (c : B → P)
    (ρ : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ) :
    Matrix ((B → Lb) × (B → P → Eb)) ((B → Lb) × (B → P → Eb)) ℂ :=
  ∑ w : B × P → Lb with ∀ x, w (x, c x) = default, ρ.submatrix (emb c w) (emb c w)

omit [Fintype B] [DecidableEq B] [Fintype P] [Fintype Lb] [Fintype Eb] [DecidableEq Eb]
  [DecidableEq P] [DecidableEq Lb] [Inhabited Lb] in
/-- A block-local operator is the identity off its blocks. -/
theorem apply_eq_zero {V : Type}
    {N : Matrix ((V → Lb) × (V → Eb)) ((V → Lb) × (V → Eb)) ℂ} {S : Finset V}
    (hN : IsBlockLocal N S) {a b : (V → Lb) × (V → Eb)} {y : V} (hy : y ∉ S)
    (h : a.1 y ≠ b.1 y ∨ a.2 y ≠ b.2 y) : N a b = 0 :=
  hN.1 (fun v => (a.1 v, a.2 v)) (fun v => (b.1 v, b.2 v))
    ⟨y, hy, fun e => h.elim (fun h => h (congrArg Prod.fst e)) fun h => h (congrArg Prod.snd e)⟩

omit [Fintype B] [DecidableEq B] [Fintype P] [Fintype Lb] [Fintype Eb] [DecidableEq Eb]
  [DecidableEq Lb] in
/-- The entries of an operator on current copies do not depend on the other ones. -/
theorem apply_emb {c : B → P}
    {N : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ}
    {S : Finset (B × P)} (hN : IsBlockLocal N S) (hS : ∀ y ∈ S, y.2 = c y.1) (w : B × P → Lb)
    (a b : (B → Lb) × (B → P → Eb)) : N (emb c w a) (emb c w b) = keep c N a b := by
  refine hN.apply_eq (σ := fun v => ((emb c w a).1 v, (emb c w a).2 v))
    (τ := fun v => ((emb c w b).1 v, (emb c w b).2 v))
    (σ' := fun v => ((emb c (fun _ => default) a).1 v, (emb c (fun _ => default) a).2 v))
    (τ' := fun v => ((emb c (fun _ => default) b).1 v, (emb c (fun _ => default) b).2 v))
    (fun y hy => ?_) (fun y hy => ?_) fun y _ => ?_
  · exact Prod.ext ((ite_eq_left (hS y hy)).trans (ite_eq_left (hS y hy)).symm) rfl
  · exact Prod.ext ((ite_eq_left (hS y hy)).trans (ite_eq_left (hS y hy)).symm) rfl
  · by_cases hy : y.2 = c y.1
    · simp only [emb, put, hy, ite_true, Prod.mk.injEq]
    · simp only [emb, put, hy, ite_false, Prod.mk.injEq]

/-- **An operator on current copies commutes with the choice of the other copies.** -/
theorem submatrix_emb_id {c : B → P}
    {N : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ}
    {S : Finset (B × P)} (hN : IsBlockLocal N S) (hS : ∀ y ∈ S, y.2 = c y.1) (w : B × P → Lb) :
    N.submatrix (emb c w) id = keep c N *
      (1 : Matrix ((B × P → Lb) × (B × P → Eb)) _ ℂ).submatrix (emb c w) id := by
  ext a b
  have h1 : (keep c N * (1 : Matrix ((B × P → Lb) × (B × P → Eb)) _ ℂ).submatrix (emb c w) id) a b =
      ∑ z, if emb c w z = b then keep c N a z else 0 := by
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [submatrix_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero]
    rfl
  rw [h1]
  change N (emb c w a) b = _
  by_cases hb : ∀ x : B × P, x.2 ≠ c x.1 → b.1 x = w x
  · obtain ⟨b, rfl⟩ := exists_emb hb
    rw [apply_emb hN hS, Finset.sum_eq_single b
      (fun b' _ h => ite_eq_right fun e => h (emb_injective c w e))
      (fun h => absurd (mem_univ b) h), ite_eq_left rfl]
  · push Not at hb
    obtain ⟨x, hx, hbx⟩ := hb
    have hx' : (emb c w a).1 x = w x := put_of_ne _ _ hx
    rw [apply_eq_zero hN (fun h => hx (hS x h)) (Or.inl fun e => hbx (e.symm.trans hx')),
      Finset.sum_eq_zero fun b' _ => ite_eq_right fun e => hbx ?_]
    rw [← e]
    exact put_of_ne _ _ hx

omit [DecidableEq Eb] in
/-- **A location acting on current copies acts on their state.** -/
theorem tr_conj {c : B → P}
    {N : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ}
    {S : Finset (B × P)} (hN : IsBlockLocal N S) (hS : ∀ y ∈ S, y.2 = c y.1)
    (ρ : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ) :
    tr c (N * ρ * Nᴴ) = keep c N * tr c ρ * (keep c N)ᴴ := by
  classical
  unfold tr
  rw [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun w _ => ?_
  have h1 : (N * ρ * Nᴴ).submatrix (emb c w) (emb c w) =
      N.submatrix (emb c w) id * ρ * (N.submatrix (emb c w) id)ᴴ := rfl
  let u : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ := 1
  have h2 : ρ.submatrix (emb c w) (emb c w) =
      u.submatrix (emb c w) id * ρ * (u.submatrix (emb c w) id)ᴴ := by
    have h : (u * ρ * uᴴ).submatrix (emb c w) (emb c w) = ρ.submatrix (emb c w) (emb c w) := by
      rw [conjTranspose_one, Matrix.one_mul, Matrix.mul_one]
    exact h.symm
  rw [h1, h2, submatrix_emb_id hN hS, conjTranspose_mul]
  simp only [Matrix.mul_assoc]
  rfl

/-- **A trace-preserving location on current copies is trace preserving on them.** -/
theorem sum_keep {c : B → P} {I : Type} [Fintype I]
    {N : I → Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ}
    {S : Finset (B × P)} (hN : ∀ k, IsBlockLocal (N k) S) (hS : ∀ y ∈ S, y.2 = c y.1)
    (h : ∑ k, (N k)ᴴ * N k = 1) : ∑ k, (keep c (N k))ᴴ * keep c (N k) = 1 := by
  let f : (B → Lb) × (B → P → Eb) → (B × P → Lb) × (B × P → Eb) := emb c fun _ => default
  have h1 : (1 : Matrix ((B × P → Lb) × (B × P → Eb)) _ ℂ).submatrix f f = 1 :=
    submatrix_one _ (emb_injective c _)
  rw [← h1, ← h]
  ext a b
  simp only [Matrix.sum_apply, submatrix_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h2 : (N k)ᴴ.submatrix f id = keep c (N k)ᴴ *
      (1 : Matrix ((B × P → Lb) × (B × P → Eb)) _ ℂ).submatrix f id :=
    submatrix_emb_id (N := (N k)ᴴ) (hN k).conjTranspose hS _
  have h3 : ((N k)ᴴ * N k).submatrix f f = (N k)ᴴ.submatrix f id * (N k).submatrix id f := rfl
  have h4 : (1 : Matrix ((B × P → Lb) × (B × P → Eb)) _ ℂ).submatrix f id *
      (N k).submatrix id f = keep c (N k) := by
    conv_rhs => rw [← Matrix.one_mul (N k)]
    rfl
  change ((keep c (N k))ᴴ * keep c (N k)) a b = ((N k)ᴴ * N k).submatrix f f a b
  rw [h3, h2, Matrix.mul_assoc, h4]
  rfl

/-- A configuration of the systems with their environments, the other copies being in `|0⟩`. -/
def emb1 (c : B → P) (σ : B → Lb × (P → Eb)) : B × P → Lb × Eb :=
  fun y => (put c (fun _ => default) (fun b => (σ b).1) y, (σ y.1).2 y.2)

omit [Fintype B] [DecidableEq B] [Fintype P] [Fintype Lb] [Fintype Eb] [DecidableEq Eb]
  [DecidableEq Lb] in
/-- **An operator on the current copies of `T` acts on `T`.** -/
theorem isBlockLocal_keep {c : B → P}
    {N : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ} {T : Finset B}
    (hN : IsBlockLocal N (T.map (cur c))) : IsBlockLocal (keep c N) T := by
  have hm : ∀ {x : B} {p : P}, (x, p) ∈ T.map (cur c) → x ∈ T ∧ p = c x := fun h => by
    obtain ⟨x', hx', h⟩ := mem_map.1 h
    cases h
    exact ⟨hx', rfl⟩
  have hk : ∀ σ τ : B → Lb × (P → Eb), regroupOp (keep c N) σ τ =
      regroupOp N (emb1 c σ) (emb1 c τ) := fun _ _ => rfl
  have hcur : ∀ (σ : B → Lb × (P → Eb)) x, (emb1 c σ (x, c x)).1 = (σ x).1 := fun σ x =>
    put_cur c (fun _ => default) (fun b => (σ b).1) x
  have hne : ∀ (σ : B → Lb × (P → Eb)) x p, p ≠ c x → (emb1 c σ (x, p)).1 = default :=
    fun σ x p h =>
      put_of_ne (x := (x, p)) (fun _ => default) (fun b => (σ b).1) h
  refine ⟨fun σ τ ⟨x, hx, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · rw [hk]
    by_cases h : (σ x).2 = (τ x).2
    · refine hN.1 _ _ ⟨(x, c x), fun h => hx (hm h).1, fun e => hne (Prod.ext ?_ h)⟩
      rw [← hcur, ← hcur, e]
    · obtain ⟨p, hp⟩ := Function.ne_iff.1 h
      exact hN.1 _ _ ⟨(x, p), fun h => hx (hm h).1, fun e => hp (congrArg Prod.snd e)⟩
  · rw [hk, hk]
    refine Matrix.IsSupportedOn.apply_eq hN (fun y hy => ?_) (fun y hy => ?_) fun y hy => ?_
    · obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      exact Prod.ext ((hcur σ x).trans ((congrArg Prod.fst (h1 x hx)).trans (hcur σ' x).symm))
        (congrFun (congrArg Prod.snd (h1 x hx)) (c x))
    · obtain ⟨x, hx, rfl⟩ := mem_map.1 hy
      exact Prod.ext ((hcur τ x).trans ((congrArg Prod.fst (h2 x hx)).trans (hcur τ' x).symm))
        (congrFun (congrArg Prod.snd (h2 x hx)) (c x))
    · obtain ⟨x, p⟩ := y
      by_cases hx : x ∈ T
      · have hp : p ≠ c x := fun e => hy (mem_map.2 ⟨x, hx, by rw [e]; rfl⟩)
        have e1 : (emb1 c σ (x, p)).2 = (emb1 c σ' (x, p)).2 := congrArg (fun q => q.2 p) (h1 x hx)
        have e2 : (emb1 c τ (x, p)).2 = (emb1 c τ' (x, p)).2 := congrArg (fun q => q.2 p) (h2 x hx)
        rw [Prod.ext_iff, Prod.ext_iff, hne _ _ _ hp, hne _ _ _ hp, hne _ _ _ hp, hne _ _ _ hp, e1,
          e2]
      · have e : ∀ σ τ : B → Lb × (P → Eb), σ x = τ x → emb1 c σ (x, p) = emb1 c τ (x, p) :=
          fun σ τ h => by
            refine Prod.ext ?_ (congrArg (fun q => q.2 p) h)
            by_cases hp : p = c x
            · rw [hp, hcur, hcur, h]
            · rw [hne _ _ _ hp, hne _ _ _ hp]
        exact iff_of_true (e _ _ (h3 x hx)) (e _ _ (h4 x hx))

omit [Fintype Lb] [Fintype Eb] [DecidableEq Eb] in
/-- A gate on the current copies beside an operator on the environments. -/
theorem keep_kronecker (c : B → P) (X : Matrix (B → Lb) (B → Lb) ℂ)
    (A : Matrix (B × P → Eb) (B × P → Eb) ℂ) :
    keep c (lift (cur c) X ⊗ₖ A) =
      X ⊗ₖ A.submatrix (fun e x => e x.1 x.2) fun e x => e x.1 x.2 := by
  ext a b
  change lift (cur c) X (put c _ a.1) (put c _ b.1) * _ = X a.1 b.1 * _
  congr 1
  rw [lift_apply, ite_eq_left fun x hx => ?_]
  · congr 1 <;> exact funext fun x => put_cur _ _ _ x
  · have hx' : x.2 ≠ c x.1 := fun h => hx x.1 (Prod.ext rfl h.symm)
    rw [put_of_ne _ _ hx', put_of_ne _ _ hx']

/-! ### Resets -/

omit [Fintype B] [Fintype P] [Fintype Lb] [DecidableEq Lb] [Inhabited Lb] [DecidableEq B] in
theorem put_put (c : B → P) (w : B × P → Lb) (σ τ : B → Lb) : put c (put c w σ) τ = put c w τ := by
  funext x
  by_cases hx : x.2 = c x.1
  · exact (ite_eq_left hx).trans (ite_eq_left hx).symm
  · rw [put_of_ne _ _ hx, put_of_ne _ _ hx, put_of_ne _ _ hx]

omit [Fintype Eb] [DecidableEq Eb] in
/-- The entries of the state of the current copies. -/
theorem tr_apply (c : B → P)
    (ρ : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ)
    (a b : (B → Lb) × (B → P → Eb)) :
    tr c ρ a b = ∑ ν : B × P → Lb, if ∀ x, ν (x, c x) = a.1 x then
      ρ (ν, fun x => a.2 x.1 x.2) (put c ν b.1, fun x => b.2 x.1 x.2) else 0 := by
  unfold tr
  rw [Matrix.sum_apply, ← Finset.sum_filter]
  refine Finset.sum_nbij' (fun w => put c w a.1) (fun ν => put c ν fun _ => default)
    (fun w _ => ?_) (fun ν _ => ?_) (fun w hw => ?_) (fun ν hν => ?_) fun w _ => ?_
  · simp [put_cur]
  · simp [put_cur]
  · have hw' : ∀ x, w (x, c x) = default := by simpa using hw
    rw [put_put, ← funext hw']
    exact put_eq fun _ _ => rfl
  · have hν' : ∀ x, ν (x, c x) = a.1 x := by simpa using hν
    rw [put_put, ← funext hν']
    exact put_eq fun _ _ => rfl
  · rw [put_put]
    rfl

omit [Fintype Eb] [DecidableEq Eb] in
/-- The state of the current copies is additive. -/
theorem tr_sum (c : B → P) {I : Type} (s : Finset I)
    (f : I → Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ) :
    tr c (∑ i ∈ s, f i) = ∑ i ∈ s, tr c (f i) := by
  ext a b
  simp only [tr, Matrix.sum_apply, submatrix_apply]
  exact Finset.sum_comm

omit [Fintype Eb] [DecidableEq Eb] in
theorem tr_zero (c : B → P) :
    tr c (0 : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ) = 0 := by
  simpa using tr_sum c (∅ : Finset ℕ) fun _ => 0

/-- **The copies `c'` of the systems `T` are in `|0⟩`.** -/
def Fresh (T : Finset B) (c' : B → P)
    (ρ : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ) : Prop :=
  ∀ a b, (∃ x ∈ T, a.1 (x, c' x) ≠ default ∨ b.1 (x, c' x) ≠ default) → ρ a b = 0

section Reset

variable {α O : Type} [Fintype α] [DecidableEq α] [Fintype O] (pos : α ↪ B)
  {G : O → Matrix (α → Lb) (α → Lb) ℂ}

omit [Fintype O] [Fintype B] [DecidableEq B] in
variable {pos} in
/-- **The instrument of a reset**: it forgets the state and leaves `|0⟩`. -/
theorem sum_reset [Fintype O] (hG0 : ∀ o x y, x ≠ (fun _ => default) → G o x y = 0)
    (hG : ∑ o, (G o)ᴴ * G o = 1) (x y x' y' : α → Lb) :
    ∑ o, G o x y * star (G o x' y') =
      if x = (fun _ => default) ∧ x' = (fun _ => default) ∧ y = y' then 1 else 0 := by
  by_cases hx : x = fun _ => default
  · by_cases hx' : x' = fun _ => default
    · subst hx hx'
      have h := congrFun (congrFun hG y') y
      rw [Matrix.sum_apply, Matrix.one_apply] at h
      simp only [true_and, eq_comm (a := y)]
      rw [← h]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [Matrix.mul_apply, Finset.sum_eq_single fun _ => default]
      · rw [conjTranspose_apply, mul_comm]
      · intro z _ hz
        rw [hG0 o z y hz, mul_zero]
      · exact fun h => absurd (mem_univ _) h
    · rw [ite_eq_right fun h => hx' h.2.1]
      exact Finset.sum_eq_zero fun o _ => by rw [hG0 o x' y' hx', star_zero, mul_zero]
  · rw [ite_eq_right fun h => hx h.1]
    exact Finset.sum_eq_zero fun o _ => by rw [hG0 o x y hx, zero_mul]

/-- The instrument of a reset placed on the systems of `pos`. -/
theorem sum_lift_reset (hG0 : ∀ o x y, x ≠ (fun _ => default) → G o x y = 0)
    (hG : ∑ o, (G o)ᴴ * G o = 1) (σ τ σ' τ' : B → Lb) :
    ∑ o, lift pos (G o) σ τ * star (lift pos (G o) σ' τ') =
      if ((∀ a, σ (pos a) = default) ∧ ∀ x, (∀ a, pos a ≠ x) → σ x = τ x) ∧
        ((∀ a, σ' (pos a) = default) ∧ ∀ x, (∀ a, pos a ≠ x) → σ' x = τ' x) ∧
          ∀ a, τ (pos a) = τ' (pos a) then 1 else 0 := by
  simp only [lift_apply]
  by_cases h : ∀ x, (∀ a, pos a ≠ x) → σ x = τ x
  · by_cases h' : ∀ x, (∀ a, pos a ≠ x) → σ' x = τ' x
    · simp only [ite_eq_left h, ite_eq_left h']
      rw [sum_reset hG0 hG]
      refine if_congr ?_ rfl rfl
      simp only [funext_iff, Function.comp_apply]
      tauto
    · rw [ite_eq_right fun e => h' e.2.1.2]
      exact Finset.sum_eq_zero fun o _ => by rw [ite_eq_right h', star_zero, mul_zero]
  · rw [ite_eq_right fun e => h e.1.2]
    exact Finset.sum_eq_zero fun o _ => by rw [ite_eq_right h, zero_mul]

omit [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P] [Fintype Lb] [DecidableEq Lb]
  [Inhabited Lb] [Fintype Eb] [DecidableEq Eb] in
/-- Gates on the register between two operators. -/
theorem kronecker_one_conj_apply {L R : Type} [Fintype L] [Fintype R] [DecidableEq R]
    (X : Matrix L L ℂ) (M : Matrix (L × R) (L × R) ℂ) (a b : L × R) :
    ((X ⊗ₖ (1 : Matrix R R ℂ)) * M * (X ⊗ₖ (1 : Matrix R R ℂ))ᴴ) a b =
      ∑ τ, ∑ τ', X a.1 τ * star (X b.1 τ') * M (τ, a.2) (τ', b.2) := by
  obtain ⟨σ, e⟩ := a
  obtain ⟨σ', e'⟩ := b
  rw [Finset.sum_comm]
  simp only [Matrix.mul_apply, Fintype.sum_prod_type, kroneckerMap_apply, conjTranspose_apply,
    Matrix.one_apply, apply_ite star, star_zero, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    Finset.sum_ite_eq, mem_univ, ite_true, Finset.sum_mul]
  exact Finset.sum_congr rfl fun τ' _ => Finset.sum_congr rfl fun τ _ => by ring

variable {pos}

/-- **Starting to use new copies is the reset of the systems**: if the current copies of the
systems of `pos` change to copies in `|0⟩`, the state of the current copies is reset there. -/
theorem tr_reset (hG0 : ∀ o x y, x ≠ (fun _ => default) → G o x y = 0)
    (hG : ∑ o, (G o)ᴴ * G o = 1) {c c' : B → P} (h1 : ∀ x, (∀ a, pos a ≠ x) → c' x = c x)
    (h2 : ∀ a, c' (pos a) ≠ c (pos a))
    {ρ : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ}
    (hρ : Fresh (univ.map pos) c' ρ) :
    tr c' ρ = ∑ o, (lift pos (G o) ⊗ₖ (1 : Matrix (B → P → Eb) _ ℂ)) * tr c ρ *
      (lift pos (G o) ⊗ₖ (1 : Matrix (B → P → Eb) _ ℂ))ᴴ := by
  have hmem : ∀ {x}, (∃ a, pos a = x) → x ∈ univ.map pos := fun ⟨a, ha⟩ =>
    ha ▸ mem_map_of_mem _ (mem_univ a)
  ext a b
  obtain ⟨σ, e⟩ := a
  obtain ⟨σ', e'⟩ := b
  rw [tr_apply, Matrix.sum_apply]
  simp only [kronecker_one_conj_apply]
  rw [Finset.sum_comm]
  conv_rhs =>
    enter [2, τ]
    rw [Finset.sum_comm]
    enter [2, τ']
    rw [← Finset.sum_mul, sum_lift_reset pos hG0 hG]
  -- the entries of the old state
  have h3 : ∀ τ τ' : B → Lb, tr c ρ (τ, e) (τ', e') = ∑ ν : B × P → Lb,
      if τ = fun x => ν (x, c x) then
        ρ (ν, fun x => e x.1 x.2) (put c ν τ', fun x => e' x.1 x.2) else 0 := fun τ τ' => by
    rw [tr_apply]
    exact Finset.sum_congr rfl fun ν _ => if_congr
      ⟨fun h => funext fun x => (h x).symm, fun h x => (congrFun h x).symm⟩ rfl rfl
  simp only [h3, Finset.mul_sum, mul_ite, mul_zero]
  conv_rhs =>
    enter [2, τ]
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq', mem_univ, ite_true]
  -- one configuration of all copies
  by_cases hf : ∃ a, ν (pos a, c' (pos a)) ≠ default
  · obtain ⟨a, ha⟩ := hf
    have hz : ∀ y, ρ (ν, fun x => e x.1 x.2) y = 0 := fun y =>
      hρ _ _ ⟨pos a, hmem ⟨a, rfl⟩, Or.inl ha⟩
    simp only [hz, mul_zero, ite_self, Finset.sum_const_zero]
  push Not at hf
  by_cases hσ' : ∀ a, σ' (pos a) = default
  swap
  · push Not at hσ'
    obtain ⟨a, ha⟩ := hσ'
    rw [hρ _ _ ⟨pos a, hmem ⟨a, rfl⟩, Or.inr (by
      change put c' ν σ' (pos a, c' (pos a)) ≠ default
      rwa [put_cur])⟩, ite_self]
    refine (Finset.sum_eq_zero fun τ' _ => ?_).symm
    rw [ite_eq_right fun h => ha (h.2.1.1 a), zero_mul]
  by_cases h : (∀ a, σ (pos a) = default) ∧ ∀ x, (∀ a, pos a ≠ x) → σ x = ν (x, c x)
  · have hc : ∀ x, ν (x, c' x) = σ x := fun x => by
      by_cases hx : ∃ a, pos a = x
      · obtain ⟨a, rfl⟩ := hx
        rw [hf a, h.1 a]
      · push Not at hx
        rw [h1 x hx, h.2 x hx]
    let τ₀ : B → Lb := fun x => if ∃ a, pos a = x then ν (x, c x) else σ' x
    have hin : ∀ a, τ₀ (pos a) = ν (pos a, c (pos a)) := fun a => ite_eq_left ⟨a, rfl⟩
    have hout : ∀ x, (∀ a, pos a ≠ x) → τ₀ x = σ' x := fun x hx =>
      ite_eq_right fun ⟨a, ha⟩ => hx a ha
    have hput : put c ν τ₀ = put c' ν σ' := by
      funext y
      obtain ⟨x, p⟩ := y
      by_cases hx : ∃ a, pos a = x
      · obtain ⟨a, rfl⟩ := hx
        by_cases hp : p = c (pos a)
        · subst hp
          rw [put_cur, hin, put_of_ne _ _ fun e => h2 a e.symm]
        · rw [put_of_ne _ _ hp]
          by_cases hp' : p = c' (pos a)
          · subst hp'
            rw [put_cur, hf a, hσ' a]
          · rw [put_of_ne _ _ hp']
      · push Not at hx
        by_cases hp : p = c x
        · subst hp
          rw [put_cur, hout x hx]
          have := put_cur c' ν σ' x
          rw [h1 x hx] at this
          exact this.symm
        · rw [put_of_ne _ _ hp, put_of_ne _ _ fun e : p = c' x => hp (e.trans (h1 x hx))]
    rw [ite_eq_left hc, Finset.sum_eq_single τ₀ (fun τ' _ hne => ?_)
      fun h => absurd (mem_univ _) h, ite_eq_left ⟨h, ⟨hσ', fun x hx => (hout x hx).symm⟩,
        fun a => (hin a).symm⟩, one_mul, hput]
    rw [ite_eq_right fun e => hne (funext fun x => ?_), zero_mul]
    by_cases hx : ∃ a, pos a = x
    · obtain ⟨a, rfl⟩ := hx
      rw [hin a, e.2.2 a]
    · push Not at hx
      rw [hout x hx, e.2.1.2 x hx]
  · rw [ite_eq_right fun hc => h ⟨fun a => by rw [← hc, hf a], fun x hx => by
      rw [← hc x, h1 x hx]⟩]
    refine (Finset.sum_eq_zero fun τ' _ => ?_).symm
    rw [ite_eq_right fun e => h e.1, zero_mul]

end Reset

/-! ### The location of a reset in the two circuits -/

section ResetLoc

variable {α O I : Type} [Fintype α] [DecidableEq α] [Fintype O] [Fintype I] {pos : α ↪ B}
  {G : O → Matrix (α → Lb) (α → Lb) ℂ} {c c' : B → P}

/-- The action of a location on the environments when all systems are in `|0⟩` before and
after it. -/
def sl (N : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ) :
    Matrix (B → P → Eb) (B → P → Eb) ℂ :=
  N.submatrix (fun e => (fun _ => default, fun x => e x.1 x.2))
    fun e => (fun _ => default, fun x => e x.1 x.2)

omit [Fintype B] [DecidableEq B] [Fintype P] [DecidableEq P] [Fintype Lb] [DecidableEq Lb]
  [Fintype Eb] [DecidableEq Eb] in
/-- The action on the environments of a block-local location is on its blocks. -/
theorem isSupportedOn_sl
    {N : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ} {T : Finset B}
    (hN : IsBlockLocal N (T.map (cur c'))) :
    Matrix.IsSupportedOn (X := fun _ : B => P → Eb) (sl N) T := by
  have hm : ∀ {x : B} {p : P}, (x, p) ∈ T.map (cur c') → x ∈ T := fun h => by
    obtain ⟨x', hx', h⟩ := mem_map.1 h
    cases h
    exact hx'
  have hk : ∀ σ τ : B → P → Eb, sl N σ τ = regroupOp N (fun y => (default, σ y.1 y.2))
      fun y => (default, τ y.1 y.2) := fun _ _ => rfl
  refine ⟨fun σ τ ⟨x, hx, hne⟩ => ?_, fun σ τ σ' τ' h1 h2 h3 h4 => ?_⟩
  · obtain ⟨p, hp⟩ := Function.ne_iff.1 hne
    exact apply_eq_zero hN (y := (x, p)) (fun h => hx (hm h)) (Or.inr hp)
  · rw [hk, hk]
    refine Matrix.IsSupportedOn.apply_eq hN (fun y hy => ?_) (fun y hy => ?_) fun y _ => ?_
    · exact Prod.ext rfl (congrFun (h1 y.1 (hm hy)) y.2)
    · exact Prod.ext rfl (congrFun (h2 y.1 (hm hy)) y.2)
    · simp only [Prod.mk.injEq, true_and]
      by_cases hx : y.1 ∈ T
      · rw [h1 y.1 hx, h2 y.1 hx]
      · rw [h3 y.1 hx, h4 y.1 hx]
        exact iff_of_true rfl rfl

variable {op : I → Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ}
  {cl : I → O} {A : I → Matrix (B × P → Eb) (B × P → Eb) ℂ}

omit [Fintype Lb] [Fintype Eb] [DecidableEq Eb] [Fintype O] [Fintype I] [DecidableEq α] in
/-- The action on the environments of an ideal location. -/
theorem sl_eq (hop : ∀ k, op k = lift (cur c') (lift pos (G (cl k))) ⊗ₖ A k) (k : I) :
    sl (op k) = (G (cl k) (fun _ => default) fun _ => default) •
      (A k).submatrix (fun e x => e x.1 x.2) fun e x => e x.1 x.2 := by
  ext e e'
  change op k _ _ = _ * _
  rw [hop, kroneckerMap_apply, lift_apply, ite_eq_left fun _ _ => rfl, lift_apply,
    ite_eq_left fun _ _ => rfl]
  rfl

/-- The action on the environments of an ideal reset is trace preserving. -/
theorem sum_sl [DecidableEq O] (hG0 : ∀ o x y, x ≠ (fun _ => default) → G o x y = 0)
    (hG : ∑ o, (G o)ᴴ * G o = 1)
    (hop : ∀ k, op k = lift (cur c') (lift pos (G (cl k))) ⊗ₖ A k)
    (hA : ∀ a, ∑ k with cl k = a, (A k)ᴴ * A k = 1) :
    ∑ k, (sl (op k))ᴴ * sl (op k) = 1 := by
  let e : (B → P → Eb) ≃ (B × P → Eb) := (Equiv.curry B P Eb).symm
  have h1 : ∀ k, (sl (op k))ᴴ * sl (op k) =
      (G (cl k) (fun _ => default) (fun _ => default) *
        star (G (cl k) (fun _ => default) fun _ => default)) • ((A k)ᴴ * A k).submatrix e e := by
    intro k
    rw [sl_eq hop, conjTranspose_smul, smul_mul_smul_comm, mul_comm (star _)]
    congr 1
    exact submatrix_mul_equiv (A k)ᴴ (A k) e e e
  simp only [h1]
  rw [← Finset.sum_fiberwise univ cl]
  have h2 : ∀ a, ∑ k with cl k = a, (G (cl k) (fun _ => default) (fun _ => default) *
        star (G (cl k) (fun _ => default) fun _ => default)) • ((A k)ᴴ * A k).submatrix e e =
      (G a (fun _ => default) (fun _ => default) *
        star (G a (fun _ => default) fun _ => default)) • 1 := fun a => by
    rw [Finset.sum_congr rfl fun k hk => by rw [(mem_filter.1 hk).2], ← Finset.smul_sum]
    congr 1
    have h3 := congrArg (fun N : Matrix (B × P → Eb) (B × P → Eb) ℂ => N.submatrix e e) (hA a)
    simp only [submatrix_one_equiv] at h3
    rw [← h3]
    ext x y
    simp only [Matrix.sum_apply, submatrix_apply]
  simp only [h2]
  rw [← Finset.sum_smul, sum_reset hG0 hG, ite_eq_left ⟨rfl, rfl, rfl⟩, one_smul]

omit [DecidableEq Eb] [DecidableEq α] [Fintype O] [Fintype I] in
/-- On copies in `|0⟩` an ideal reset acts on the environments only. -/
theorem mul_of_fresh (hG0 : ∀ o x y, x ≠ (fun _ => default) → G o x y = 0)
    (hop : ∀ k, op k = lift (cur c') (lift pos (G (cl k))) ⊗ₖ A k) (k : I)
    {ρ : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ}
    (hρ : Fresh (univ.map pos) c' ρ) :
    op k * ρ = ((1 : Matrix (B × P → Lb) _ ℂ) ⊗ₖ (G (cl k) (fun _ => default) (fun _ => default) •
      A k)) * ρ := by
  ext a b
  rw [Matrix.mul_apply, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun z _ => ?_
  by_cases hz : ∃ a, z.1 (pos a, c' (pos a)) ≠ default
  · obtain ⟨a', ha'⟩ := hz
    rw [hρ z b ⟨pos a', mem_map_of_mem _ (mem_univ a'), Or.inl ha'⟩, mul_zero, mul_zero]
  · push Not at hz
    congr 1
    rw [hop, kroneckerMap_apply, kroneckerMap_apply, ← lift_trans, lift_apply, Matrix.one_apply]
    have hz' : z.1 ∘ (pos.trans (cur c')) = fun _ => default := funext hz
    by_cases h : a.1 = z.1
    · rw [ite_eq_left fun b _ => congrFun h b, ite_eq_left h, h, hz', one_mul]
      rfl
    · rw [ite_eq_right h, zero_mul]
      split_ifs with h'
      · rw [hG0, zero_mul]
        intro h0
        refine h (funext fun y => ?_)
        by_cases hy : ∃ a', pos.trans (cur c') a' = y
        · obtain ⟨a', rfl⟩ := hy
          exact (congrFun h0 a').trans (hz a').symm
        · push Not at hy
          exact h' y hy
      · exact zero_mul _

omit [DecidableEq Eb] in
/-- **An ideal reset of new copies in `|0⟩` is an ideal reset of the systems.** -/
theorem tr_reset_loc (hG0 : ∀ o x y, x ≠ (fun _ => default) → G o x y = 0)
    (hG : ∑ o, (G o)ᴴ * G o = 1) (h1 : ∀ x, (∀ a, pos a ≠ x) → c' x = c x)
    (h2 : ∀ a, c' (pos a) ≠ c (pos a))
    (hop : ∀ k, op k = lift (cur c') (lift pos (G (cl k))) ⊗ₖ A k)
    (hl : ∀ k, IsBlockLocal (op k) ((univ.map pos).map (cur c')))
    {ρ : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ}
    (hρ : Fresh (univ.map pos) c' ρ) :
    tr c' (∑ k, op k * ρ * (op k)ᴴ) =
      ∑ q : O × I, (lift pos (G q.1) ⊗ₖ sl (op q.2)) * tr c ρ *
        (lift pos (G q.1) ⊗ₖ sl (op q.2))ᴴ := by
  classical
  rw [tr_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun k _ => ?_
  let A' : Matrix (B × P → Eb) (B × P → Eb) ℂ :=
    G (cl k) (fun _ => default) (fun _ => default) • A k
  let N : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ := 1 ⊗ₖ A'
  have hρ' : Fresh (univ.map pos) c' ρᴴ := fun a b ⟨x, hx, h⟩ => by
    rw [conjTranspose_apply, hρ b a ⟨x, hx, h.symm⟩, star_zero]
  have e1 : op k * ρ * (op k)ᴴ = N * ρ * Nᴴ := by
    rw [mul_of_fresh hG0 hop k hρ, Matrix.mul_assoc, Matrix.mul_assoc]
    congr 1
    have h := congrArg conjTranspose (mul_of_fresh hG0 hop k hρ')
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using h
  have hA' : ∀ e f, A' e f = op k (fun _ => default, e) (fun _ => default, f) := fun e f => by
    rw [hop, kroneckerMap_apply, lift_apply, ite_eq_left fun _ _ => rfl, lift_apply,
      ite_eq_left fun _ _ => rfl]
    rfl
  have hN : IsBlockLocal N ((univ.map pos).map (cur c')) := by
    refine isBlockLocal_kronecker (Matrix.isSupportedOn_one _) ⟨?_, ?_⟩
    · rintro e f ⟨y, hy, hne⟩
      rw [hA']
      exact apply_eq_zero (hl k) hy (Or.inr hne)
    · intro e f e' f' i1 i2 i3 i4
      rw [hA', hA']
      exact (hl k).2 (fun y => (default, e y)) (fun y => (default, f y))
        (fun y => (default, e' y)) (fun y => (default, f' y))
        (fun y hy => congrArg (Prod.mk _) (i1 y hy)) (fun y hy => congrArg (Prod.mk _) (i2 y hy))
        (fun y hy => congrArg (Prod.mk _) (i3 y hy)) fun y hy => congrArg (Prod.mk _) (i4 y hy)
  have hk : keep c' N = (1 : Matrix (B → Lb) _ ℂ) ⊗ₖ sl (op k) := by
    have h := keep_kronecker c' (1 : Matrix (B → Lb) (B → Lb) ℂ) A'
    rw [lift_one] at h
    rw [h]
    congr 1
    ext e f
    exact hA' _ _
  have hS : ∀ y ∈ (univ.map pos).map (cur c'), y.2 = c' y.1 := fun y hy => by
    obtain ⟨x, -, rfl⟩ := mem_map.1 hy
    rfl
  rw [e1, tr_conj hN hS, hk, tr_reset hG0 hG h1 h2 hρ, Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun o _ => ?_
  have h3 : lift pos (G o) ⊗ₖ sl (op k) =
      ((1 : Matrix (B → Lb) _ ℂ) ⊗ₖ sl (op k)) *
        (lift pos (G o) ⊗ₖ (1 : Matrix (B → P → Eb) _ ℂ)) := by
    rw [← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [h3, conjTranspose_mul]
  simp only [Matrix.mul_assoc]

end ResetLoc

omit [DecidableEq Eb] in
/-- **The state of the current copies has the readout of the current copies.** -/
theorem sum_tr_diag (c : B → P) (p : (B → Lb) → Prop) [DecidablePred p]
    (ρ : Matrix ((B × P → Lb) × (B × P → Eb)) ((B × P → Lb) × (B × P → Eb)) ℂ) :
    ∑ σ with p σ, ∑ e, (tr c ρ (σ, e) (σ, e)).re =
      ∑ ν with p (fun x => ν (x, c x)), ∑ f, (ρ (ν, f) (ν, f)).re := by
  have h1 : ∀ (σ : B → Lb) (e : B → P → Eb), (tr c ρ (σ, e) (σ, e)).re =
      ∑ ν : B × P → Lb, if (fun x => ν (x, c x)) = σ then
        (ρ (ν, fun x => e x.1 x.2) (ν, fun x => e x.1 x.2)).re else 0 := fun σ e => by
    rw [tr_apply, Complex.re_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    by_cases h : (fun x => ν (x, c x)) = σ
    · rw [ite_eq_left (congrFun h), ite_eq_left h]
      subst h
      rw [put_eq fun _ _ => rfl]
    · rw [ite_eq_right fun h' => h (funext h'), ite_eq_right h, Complex.zero_re]
  simp only [h1]
  rw [Finset.sum_filter, Finset.sum_filter]
  have h2 : ∀ σ : B → Lb, (if p σ then ∑ e : B → P → Eb, ∑ ν : B × P → Lb,
      (if (fun x => ν (x, c x)) = σ then
        (ρ (ν, fun x => e x.1 x.2) (ν, fun x => e x.1 x.2)).re else 0) else 0) =
      ∑ ν : B × P → Lb, if (fun x => ν (x, c x)) = σ then
        (if p (fun x => ν (x, c x)) then ∑ f, (ρ (ν, f) (ν, f)).re else 0) else 0 := fun σ => by
    rw [Finset.sum_comm]
    split_ifs with hp
    · refine Finset.sum_congr rfl fun ν _ => ?_
      split_ifs with h h'
      · exact Equiv.sum_comp (Equiv.curry B P Eb).symm fun f => (ρ (ν, f) (ν, f)).re
      · exact absurd (h ▸ hp) h'
      · exact Finset.sum_const_zero
    · refine (Finset.sum_eq_zero fun ν _ => ?_).symm
      split_ifs with h h'
      · exact absurd (h ▸ h') hp
      · rfl
      · rfl
  simp only [h2]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true]

omit [Fintype Eb] [DecidableEq Eb] in
/-- The state of the current copies of a register in `|0⟩` is `|0⟩`. -/
theorem tr_input (c : B → P) (env : Matrix (B × P → Eb) (B × P → Eb) ℂ) :
    tr c (vecMulVec (Pi.single (fun _ => default) 1 : (B × P → Lb) → ℂ)
        (star (Pi.single (fun _ => default) 1)) ⊗ₖ env) =
      vecMulVec (Pi.single (fun _ => default) 1 : (B → Lb) → ℂ)
        (star (Pi.single (fun _ => default) 1)) ⊗ₖ
          env.submatrix (Equiv.curry B P Eb).symm (Equiv.curry B P Eb).symm := by
  ext a b
  rw [tr_apply, Finset.sum_eq_single fun _ => default, kroneckerMap_apply, kroneckerMap_apply,
    vecMulVec_apply, vecMulVec_apply, Pi.star_apply, Pi.star_apply, submatrix_apply]
  · by_cases ha : a.1 = fun _ => default
    · rw [ite_eq_left fun x => (congrFun ha x).symm, ha, Pi.single_eq_same, Pi.single_eq_same]
      congr 3
      by_cases hb : b.1 = fun _ => default
      · rw [hb, put_eq fun _ _ => rfl, Pi.single_eq_same, Pi.single_eq_same]
      · rw [Pi.single_eq_of_ne hb, Pi.single_eq_of_ne]
        intro h
        refine hb (funext fun x => ?_)
        rw [← put_cur c (fun _ => default) b.1 x]
        exact congrFun h _
    · rw [ite_eq_right fun h => ha (funext fun x => (h x).symm), Pi.single_eq_of_ne ha, zero_mul,
        zero_mul]
  · intro ν _ hν
    rw [kroneckerMap_apply, vecMulVec_apply]
    dsimp only
    rw [Pi.single_eq_of_ne hν, zero_mul, zero_mul, ite_self]
  · exact fun h => absurd (mem_univ _) h

end Renew

end Kit

end HilbertMB
